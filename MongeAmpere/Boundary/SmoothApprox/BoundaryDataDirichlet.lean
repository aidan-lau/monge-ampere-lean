/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.SmoothApprox.ViscosityOfClassical
public import MongeAmpere.Boundary.SmoothApprox.FrontierConvergence
public import MongeAmpere.Boundary.SmoothApprox.DirichletLimit
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Dirichlet problem with Def. 2.5 data on a general convex domain

The Dirichlet problem ([S] = O. Savin, JAMS 26 (2013), arXiv 1101.5436, Def. 2.5, Prop. 2.6, Thm
2.7): for a bounded open convex `Ω` and boundary data `G` that is the restriction to `∂Ω` of a
continuous function on `ℝⁿ`, there is a convex viscosity solution of `det D²w = 1` in `Ω` with
`w = G` on `∂Ω` in the sense of [S] Def. 2.5 (`exists_boundary_dirichlet`); it is unique
(`eqOn_of_hasBdryData`).

Route (§3.3): outer approximants `Ω ⊆ D_m ⊆ Ω + B_{1/(m+1)}` in the class of (F7)
(`exists_outerApprox`: `exists_faceApprox` for a translate of `Ω` inside a big ball,
`isSmoothUniformlyConvexDomain_preimage_add`), mollified data `g_m` with `|g_m - G| ≤ 1/(m+1)` on
a ball (`exists_smooth_near_continuous`), the smooth solutions of (F7) on `D_m`
(`exists_dirichlet_extension`, `viscosity_of_dirichlet`), and the limit `exists_limit_solution`
(frontier and data convergence from `Boundary/SmoothApprox/FrontierConvergence.lean`).

The data hypothesis is exactly §3.3's: `G` continuous on `ℝⁿ` (Def. 2.5 then replaces `G|_{∂Ω}`
by its convex envelope; no convexity compatibility of `G` is needed for existence).
-/

public section

open Set Metric Filter Topology EMetric MeasureTheory
open scoped InnerProductSpace ContDiff ENNReal Convolution

namespace MongeAmpere.SmoothApproximation

open MongeAmpere MongeAmpere.BoundaryViscosity MongeAmpere.HalfDomainPogorelov

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-! ### Translates of (F7) domains -/

/-- The class of (F7) is invariant under translation: `{x | c + x ∈ U}`. -/
theorem isSmoothUniformlyConvexDomain_preimage_add {U : Set E}
    (hU : MongeAmpere.IsSmoothUniformlyConvexDomain U) (c : E) :
    MongeAmpere.IsSmoothUniformlyConvexDomain ((fun x => c + x) ⁻¹' U) := by
  obtain ⟨hUo, ⟨x₀, hx₀⟩, hUb, hUc, O, r, hO, hUO, hr, hUeq, hfr⟩ := hU
  set T := Homeomorph.addLeft c with hT
  have hTc : (⇑T : E → E) = fun x => c + x := rfl
  have hcl : closure ((fun x => c + x) ⁻¹' U) = (fun x => c + x) ⁻¹' closure U := by
    rw [← hTc, T.preimage_closure]
  have hfr' : frontier ((fun x => c + x) ⁻¹' U) = (fun x => c + x) ⁻¹' frontier U := by
    rw [← hTc, T.preimage_frontier]
  have hgrad : ∀ x, gradient (fun y => r (c + y)) x = gradient r (c + x) := fun x => by
    simp only [gradient, fderiv_comp_add_left]
  have hgrad' : gradient (fun y => r (c + y)) = fun x => gradient r (c + x) := funext hgrad
  refine ⟨hUo.preimage (by fun_prop), ⟨x₀ - c, by simpa using hx₀⟩, ?_,
    hUc.translate_preimage_right c, (fun x => c + x) ⁻¹' O, fun x => r (c + x),
    hO.preimage (by fun_prop), by rw [hcl]; exact preimage_mono hUO,
    hr.comp (by fun_prop : ContDiff ℝ ∞ fun x : E => c + x).contDiffOn
      (fun x hx => hx), ?_, ?_⟩
  · obtain ⟨R, hR⟩ := hUb.subset_closedBall 0
    refine (isBounded_closedBall (x := (0 : E)) (r := R + ‖c‖)).subset fun x hx => ?_
    have := hR hx
    rw [mem_closedBall, dist_zero_right] at this ⊢
    calc ‖x‖ = ‖(c + x) - c‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖c + x‖ + ‖c‖ := norm_sub_le _ _
      _ ≤ R + ‖c‖ := by linarith
  · ext x; simp only [mem_preimage, mem_ofPred_eq]; rw [hUeq]; rfl
  · intro x hx
    rw [hfr'] at hx
    obtain ⟨h1, h2⟩ := hfr (c + x) hx
    refine ⟨by rw [hgrad]; exact h1, fun v hv hvt => ?_⟩
    rw [hgrad] at hvt
    rw [hgrad', fderiv_comp_add_left]
    exact h2 v hv hvt

/-- **Outer approximants.** A bounded open convex `Ω` with `B_r(p) ⊆ Ω ⊆ B_R` lies in a domain `D`
of the class of (F7) with every point of `D` within `ε` of `Ω`. -/
theorem exists_outerApprox [NeZero n] {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) {p : E}
    {r R : ℝ} (hr : 0 < r) (hball : ball p r ⊆ Ω) (hR : Ω ⊆ ball 0 R) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : Set E, MongeAmpere.IsSmoothUniformlyConvexDomain D ∧ Ω ⊆ D ∧
      ∀ x ∈ D, ∃ y ∈ Ω, ‖x - y‖ < ε := by
  have hpΩ : p ∈ Ω := hball (mem_ball_self hr)
  have hR0 : 0 < R := (norm_nonneg p).trans_lt (by simpa using hR hpΩ)
  set e : E := EuclideanSpace.single 0 1 with he_def
  have he : ‖e‖ = 1 := by simp [he_def]
  set c : E := R • e with hc
  -- the translate `Ω + c` lies in `B^{1/R} = B_R(c)`
  set Ω' : Set E := (fun x => -c + x) ⁻¹' Ω with hΩ'
  have hρ : ∀ x : E, ‖-c + x‖ < R → rhoDelta (1 / R) e x < 0 := by
    intro x hx
    have h1 : ‖-c + x‖ ^ 2 = ‖x‖ ^ 2 - 2 * R * ⟪x, e⟫_ℝ + R ^ 2 := by
      rw [neg_add_eq_sub, norm_sub_sq_real, hc, real_inner_smul_right, norm_smul, he,
        Real.norm_of_nonneg hR0.le]
      ring
    have h2 : ‖-c + x‖ ^ 2 < R ^ 2 := by
      have := norm_nonneg (-c + x); nlinarith
    rw [rhoDelta_def]
    have h3 : 1 / R / 2 * ‖x‖ ^ 2 - ⟪x, e⟫_ℝ = (‖-c + x‖ ^ 2 - R ^ 2) / (2 * R) := by
      rw [h1]; field_simp; ring
    rw [h3]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hcn : ‖c‖ = R := by rw [hc, norm_smul, he, Real.norm_of_nonneg hR0.le, mul_one]
  have hΩ'o : IsOpen Ω' := hΩo.preimage (by fun_prop)
  have hΩ'c : Convex ℝ Ω' := hΩc.translate_preimage_right (-c)
  have hball' : ball (c + p) r ⊆ Ω' := fun y hy => hball (by
    rw [mem_ball, dist_eq_norm] at hy ⊢
    rwa [show -c + y - p = y - (c + p) by abel])
  have hR' : Ω' ⊆ ball 0 (2 * R) := fun x hx => by
    have := hR hx
    rw [mem_ball, dist_zero_right] at this ⊢
    calc ‖x‖ = ‖c + (-c + x)‖ := by rw [add_neg_cancel_left]
      _ ≤ ‖c‖ + ‖-c + x‖ := norm_add_le _ _
      _ < 2 * R := by rw [hcn]; linarith
  have hΩ'ρ : ∀ x ∈ Ω', rhoDelta (1 / R) e x < 0 := fun x hx => hρ x (by
    have := hR hx; rwa [mem_ball, dist_zero_right] at this)
  obtain ⟨D', hD', hin, -, hnear⟩ := exists_faceApprox hΩ'o hΩ'c hr hball' hR'
    (by positivity : (0 : ℝ) < 1 / R) hε e ⟨c + p, hball' (mem_ball_self hr),
      hΩ'ρ _ (hball' (mem_ball_self hr))⟩
  refine ⟨(fun x => c + x) ⁻¹' D', isSmoothUniformlyConvexDomain_preimage_add hD' c,
    fun x hx => ?_, fun x hx => ?_⟩
  · have hx' : c + x ∈ Ω' := by simpa [hΩ'] using hx
    exact hin _ hx' (hΩ'ρ _ hx')
  · obtain ⟨y, hy, hxy⟩ := hnear _ hx
    refine ⟨-c + y, hy, ?_⟩
    rwa [show x - (-c + y) = c + x - y by abel]

/-! ### Mollified data -/

/-- A continuous function is uniformly within `η > 0` of a `C^∞` function on a closed ball. -/
theorem exists_smooth_near_continuous {G : E → ℝ} (hG : Continuous G) (R : ℝ) {η : ℝ}
    (hη : 0 < η) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ ∀ x ∈ closedBall (0 : E) R, |g x - G x| ≤ η := by
  obtain ⟨δ, hδ, hδG⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : E) (R + 1)).uniformContinuousOn_of_continuous
      hG.continuousOn) η hη
  set ρ : ℝ := min δ 1 with hρ
  have hρ0 : 0 < ρ := lt_min hδ one_pos
  let φ : ContDiffBump (0 : E) := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  refine ⟨φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G,
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hG.locallyIntegrable, fun x hx => ?_⟩
  rw [← Real.dist_eq]
  refine φ.dist_normed_convolution_le hG.aestronglyMeasurable fun y hy => ?_
  have hy' : dist y x < ρ := mem_ball.1 hy
  have hxR : x ∈ closedBall (0 : E) (R + 1) := closedBall_subset_closedBall (by linarith) hx
  have hyR : y ∈ closedBall (0 : E) (R + 1) := by
    rw [mem_closedBall, dist_zero_right] at hx ⊢
    have : ‖y - x‖ < 1 := by rw [← dist_eq_norm]; exact hy'.trans_le (min_le_right _ _)
    calc ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ R + 1 := by linarith
  exact (hδG y hyR x hxR (hy'.trans_le (min_le_left _ _))).le

/-! ### Existence -/

/-- **`infra:boundary_dirichlet`** (§3.3). Let `Ω` be a nonempty bounded open convex set and `G`
continuous on `ℝⁿ`. There is a convex `w` with `1 ≤ det D²w ≤ 1` in `Ω` (viscosity) and `w = G`
on `∂Ω` in the sense of [S] Def. 2.5. Moreover `w` is the limit ([S] Def. 2.3, whole sequence) of
the smooth solutions `u_m` (`C^∞` and convex on `D̄_m`, `det D²u_m = 1`) on (F7) domains
`Ω ⊆ D_m`, `D_m` within `1/(m + 1)` of `Ω`. -/
theorem exists_boundary_dirichlet [NeZero n] {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hΩne : Ω.Nonempty) (hΩb : Bornology.IsBounded Ω) {G : E → ℝ} (hG : Continuous G) :
    ∃ (w : E → ℝ) (D : ℕ → Set E) (u : ℕ → E → ℝ),
      ConvexOn ℝ Ω w ∧ DetHessianGE Ω w 1 ∧ DetHessianLE Ω w 1 ∧
      HasBdryData Ω w (fun x => (G x : EReal)) ∧
      (∀ m, MongeAmpere.IsSmoothUniformlyConvexDomain (D m) ∧ Ω ⊆ D m ∧
        (∀ x ∈ D m, ∃ y ∈ Ω, ‖x - y‖ < 1 / ((m : ℝ) + 1)) ∧
        ContDiffOn ℝ ∞ (u m) (closure (D m)) ∧ ConvexOn ℝ (closure (D m)) (u m) ∧
        ∀ x ∈ D m, (hessian (u m) x).det = 1) ∧
      GraphTendsto D u Ω w := by
  obtain ⟨p, hp⟩ := hΩne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩo p hp
  obtain ⟨R, hR⟩ := hΩb.subset_ball 0
  have hR0 : 0 < R := (norm_nonneg p).trans_lt (by simpa using hR hp)
  set t : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) with ht
  have ht0 : ∀ m, 0 < t m := fun m => by positivity
  have ht1 : ∀ m, t m ≤ 1 := fun m => by
    simp only [ht]; rw [div_le_one (by positivity)]; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have htt : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose D hD hΩD hnear using fun m => exists_outerApprox hΩo hΩc hr hball hR (ht0 m)
  choose g hgs hgG using fun m => exists_smooth_near_continuous hG (R + 1) (ht0 m)
  choose V u hV hDV hu2 hus hconv hdet hbd _huniq using fun m =>
    exists_dirichlet_extension (hD m) one_pos (hgs m) 2
  -- geometry
  have hDR : ∀ m, D m ⊆ ball 0 (R + 1) := fun m x hx => by
    obtain ⟨y, hy, hxy⟩ := hnear m x hx
    have := hR hy
    rw [mem_ball, dist_zero_right] at this ⊢
    calc ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
      _ < R + 1 := by linarith [ht1 m]
  have hclR : ∀ m, closure (D m) ⊆ closedBall 0 (R + 1) := fun m =>
    closure_minimal ((hDR m).trans ball_subset_closedBall) isClosed_closedBall
  have hΩR : closure Ω ⊆ closedBall 0 (R + 1) :=
    closure_minimal (hR.trans (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith)))) isClosed_closedBall
  have hself : ∀ m, ∀ x ∈ Ω, ∃ y ∈ D m, ‖x - y‖ < t m := fun m x hx =>
    ⟨x, hΩD m hx, by rw [sub_self, norm_zero]; exact ht0 m⟩
  have hcl : Tendsto (fun m => hausdorffEDist (closure (D m)) (closure Ω)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.tendsto_ofReal htt) (fun _ => bot_le) fun m => ?_
    rw [hausdorffEDist_closure]
    refine hausdorffEDist_le_ofReal (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨y, hy, hxy⟩ := hnear m x hx; exact ⟨y, hy, hxy.le⟩
    · obtain ⟨y, hy, hxy⟩ := hself m x hx; exact ⟨y, hy, hxy.le⟩
  have hfr1 : ∀ m, ∀ z ∈ frontier (D m), ∃ w ∈ frontier Ω, ‖z - w‖ ≤ 2 * t m := by
    intro m z hz
    obtain ⟨w, hw, hzw⟩ := exists_frontier_near hΩo (hD m).1 (hD m).2.2.2.1 (ht0 m).le (ht0 m)
      (hnear m) (hself m) z hz
    exact ⟨w, hw, hzw.trans_eq (by ring)⟩
  have hfr2 : ∀ m, ∀ w ∈ frontier Ω, ∃ z ∈ frontier (D m), ‖w - z‖ ≤ 2 * t m := by
    intro m w hw
    obtain ⟨z, hz, hwz⟩ := exists_frontier_near (hD m).1 hΩo hΩc (ht0 m).le (ht0 m)
      (hself m) (hnear m) w hw
    exact ⟨z, hz, hwz.trans_eq (by ring)⟩
  have hdata : DataTendsto D (fun m x => (g m x : EReal)) Ω fun x => (G x : EReal) :=
    dataTendsto_of_frontier hG.continuousOn
      (fun m => frontier_subset_closure.trans (hclR m)) (frontier_subset_closure.trans hΩR)
      hfr1 hfr2 hgG (by simpa using htt.const_mul 2) htt
  -- bound on the data
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) (R + 1)).exists_bound_of_continuousOn
    hG.continuousOn
  have hgM : ∀ m, ∀ x ∈ frontier (D m), |g m x| ≤ C + 1 := fun m x hx => by
    have hx' := hclR m (frontier_subset_closure hx)
    have h1 := hgG m x hx'
    have h2 := hC x hx'
    rw [Real.norm_eq_abs] at h2
    have h3 := abs_sub_abs_le_abs_sub (g m x) (G x)
    linarith [ht1 m]
  have hvisc := fun m => viscosity_of_dirichlet (hD m).1 (hD m).2.2.2.1 (hDV m)
    ((hu2 m).of_le (by norm_num)) (hconv m) (hdet m) (hbd m)
  obtain ⟨w, hw, hGE, hLE, hwbd, hconvg⟩ := exists_limit_solution (D := D) (u := u) (g := g)
    (z := fun _ => p) (hDo := fun m => (hD m).1) (fun m => (hD m).2.2.2.1) hDR hr
    (fun m => hball.trans (hΩD m)) hΩo hΩc ⟨p, hp⟩ hΩb one_pos
    (fun m => (hconv m).subset subset_closure (hD m).2.2.2.1) (fun m => (hvisc m).1)
    (fun m => (hvisc m).2.1) (fun m => (hvisc m).2.2.2) hgM hcl hdata
  exact ⟨w, D, u, hw, hGE, hLE, hwbd,
    fun m => ⟨hD m, hΩD m, hnear m, hus m, hconv m, hdet m⟩, hconvg⟩

end MongeAmpere.SmoothApproximation

end
