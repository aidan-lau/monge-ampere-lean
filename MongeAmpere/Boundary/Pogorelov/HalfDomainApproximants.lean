/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pogorelov.HalfDomainData
public import MongeAmpere.Boundary.SmoothApprox.HalfDomainLimit
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Approximants for [S] Thm 6.4 with Savin's data, and their limit

Source ([S] = O. Savin, JAMS 26 (2013), arXiv 1101.5436, Thm 6.4 and its proof: "We approximate `u`
on `∂Ω` by a sequence of smooth functions `u_m` on `∂Ω_m`, with `Ω_m` smooth, uniformly convex, so
that `u_m, Ω_m` satisfy the conditions of Remark 6.3").

`exists_savinLimit`: for `Ω` open convex with `B_k⁺ ⊆ Ω ⊆ B_{1/k}⁺`, the domains `D_m`
(`exists_halfDomainApprox`, big-ball face with `δ_m = halfDelta k m`) carry (F7) solutions `u_m`
with the smooth data `approxData (m + 1) η_m` (`η_m = 4/(k(m + 2))`), which satisfy
`HalfDomainSetting δ_m (k/2) e D_m V_m u_m` (through `halfDomainSetting_of_dirichlet`) and converge
([S] Def. 2.3, whole sequence) to the unique convex viscosity solution `w` of `det D²w = 1` in `Ω`
with Savin's data `savinData e` (Def. 2.5).

Reused: `exists_halfDomainApprox` (only its domain `D_m`; its solution with `capData` is discarded),
`halfDomainSetting_of_dirichlet`, `exists_mem_approx_near`, `exists_frontier_near`,
`viscosity_of_dirichlet`, `exists_limit_solution`. New: the data convergence `dataTendsto_savin`
(`HalfDomainData`).
-/

public section

open Set Metric Filter Topology EMetric
open scoped InnerProductSpace ContDiff ENNReal

namespace MongeAmpere.HalfDomainViscosity

open MongeAmpere MongeAmpere.BoundaryViscosity MongeAmpere.HalfDomainPogorelov MongeAmpere.SmoothApproximation

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

private theorem tendsto_inv_add_two' :
    Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (fun m => by positivity)
    fun m => one_div_le_one_div_of_le (by positivity) (by linarith)

/-- `0 ∈ ∂Ω` when `B_k⁺ ⊆ Ω ⊆ {x_n > 0}`. -/
theorem zero_mem_frontier {k : ℝ} {e : E} {Ω : Set E} (he : ‖e‖ = 1) (hk : 0 < k)
    (hin : ∀ x : E, ‖x‖ < k → 0 < ⟪x, e⟫_ℝ → x ∈ Ω) (hpos : ∀ x ∈ Ω, 0 < ⟪x, e⟫_ℝ) :
    (0 : E) ∈ frontier Ω := by
  refine ⟨Metric.mem_closure_iff.2 fun ε hε => ?_, fun h0 => ?_⟩
  · set s : ℝ := min ε k / 2 with hs
    have hs0 : 0 < s := by positivity
    have hsε : s < ε := by have := min_le_left ε k; linarith
    have hsk : s < k := by have := min_le_right ε k; linarith
    have hsn : ‖s • e‖ = s := by rw [norm_smul, he, Real.norm_of_nonneg hs0.le, mul_one]
    have hse : ⟪s • e, e⟫_ℝ = s := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring
    refine ⟨s • e, hin _ (by rw [hsn]; exact hsk) (by rw [hse]; exact hs0), ?_⟩
    rw [dist_zero_left, hsn]; exact hsε
  · have h := hpos 0 (interior_subset h0)
    simp at h

/-- `0 ≤ x_n` on `Ω̄` when `Ω ⊆ {x_n > 0}`. -/
theorem inner_nonneg_of_mem_closure {e : E} {Ω : Set E} (hpos : ∀ x ∈ Ω, 0 < ⟪x, e⟫_ℝ)
    {x : E} (hx : x ∈ closure Ω) : 0 ≤ ⟪x, e⟫_ℝ := by
  have hc : closure Ω ⊆ {y : E | 0 ≤ ⟪y, e⟫_ℝ} :=
    closure_minimal (fun y hy => (hpos y hy).le)
      (isClosed_le continuous_const (continuous_id.inner continuous_const))
  exact hc hx

/-- **The approximation of [S] Thm 6.4 with Savin's data** (see the module docstring). -/
theorem exists_savinLimit {k : ℝ} {e : E} {Ω : Set E} (he : ‖e‖ = 1) (hk : 0 < k)
    (hk1 : k ≤ 1) (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hin : ∀ x : E, ‖x‖ < k → 0 < ⟪x, e⟫_ℝ → x ∈ Ω) (hout : ∀ x ∈ Ω, ‖x‖ < 1 / k)
    (hpos : ∀ x ∈ Ω, 0 < ⟪x, e⟫_ℝ) :
    ∃ (D V : ℕ → Set E) (u : ℕ → E → ℝ) (w : E → ℝ),
      (∀ m, HalfDomainSetting (halfDelta k m) (k / 2) e (D m) (V m) (u m) ∧
        ∀ x ∈ Ω, rhoDelta (halfDelta k m) e x < 0 → x ∈ D m) ∧
      ConvexOn ℝ Ω w ∧ DetHessianGE Ω w 1 ∧ DetHessianLE Ω w 1 ∧
      HasBdryData Ω w (fun x => (savinData e x : EReal)) ∧ GraphTendsto D u Ω w := by
  have hNZ : NeZero n := ⟨by
    rintro rfl
    have h0 : e = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero] at he
    exact zero_ne_one he⟩
  have hδ : ∀ m : ℕ, 0 < halfDelta k m := fun m => by rw [halfDelta_def]; positivity
  have hε : ∀ m : ℕ, 0 < 1 / (k * ((m : ℝ) + 2)) := fun m => by positivity
  have hεk : ∀ m : ℕ, 1 / (k * ((m : ℝ) + 2)) ≤ 1 / k := fun m =>
    one_div_le_one_div_of_le hk (by nlinarith)
  choose D V₀ u₀ hD hset₀ hΩD hnear hsm₀ hbd₀ using fun m : ℕ =>
    exists_halfDomainApprox he hk hk1 hΩo hΩc hin hout (hδ m) (hε m) (hεk m)
  -- rates
  set t : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 2) with ht
  have ht0 : ∀ m, 0 < t m := fun m => by simp only [ht]; positivity
  set η : ℕ → ℝ := fun m => 4 * t m / k with hη
  have hη0 : ∀ m, 0 < η m := fun m => by simp only [hη]; have := ht0 m; positivity
  set j : ℕ → ℝ := fun m => (m : ℝ) + 1 with hj
  have hj1 : ∀ m, 1 ≤ j m := fun m => by
    simp only [hj]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  -- the new solutions with data `approxData`
  have hsol : ∀ m : ℕ, ∃ (V : Set E) (u : E → ℝ),
      HalfDomainSetting (halfDelta k m) (k / 2) e (D m) V u ∧
        ∀ x ∈ frontier (D m), u x = approxData (j m) (η m) e x := by
    intro m
    have hδη : halfDelta k m / 2 ≤ η m := by
      have h1 : halfDelta k m = k ^ 3 * t m / 2 := by
        rw [halfDelta_def]; simp only [ht]; field_simp
      rw [h1]
      simp only [hη]
      rw [div_le_div_iff₀ (by norm_num) hk]
      have hk4 : k ^ 4 ≤ 1 := pow_le_one₀ hk.le hk1
      have := ht0 m
      nlinarith
    obtain ⟨V, u, hset, -, hbd, -⟩ := halfDomainSetting_of_dirichlet (hD m) he (hδ m).le
      (by positivity) (by linarith) (hset₀ m).mem_of_lt (hset₀ m).norm_lt
      (hset₀ m).rhoDelta_neg (contDiff_approxData (j m) (η m) e)
      (fun x _ h0 hx1 => by
        rw [rhoDelta_def] at h0
        have hxe : ⟪x, e⟫_ℝ ≤ η m := by
          have : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
          have : halfDelta k m / 2 * ‖x‖ ^ 2 ≤ halfDelta k m / 2 :=
            mul_le_of_le_one_right (by linarith [hδ m]) this
          linarith
        rw [approxData_eq_capRamp (hη0 m) hxe, capRamp_of_le (by linarith [hj1 m])]
        have := faceQuad_le e x
        have : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
        linarith)
      (fun x _ => min_le_approxData (j := j m) (by linarith [hj1 m]) (η m) e x)
      (fun x _ => approxData_le_two (hj1 m) (η m) e x)
    exact ⟨V, u, hset, hbd⟩
  choose V u hset hbd using hsol
  refine ⟨D, V, u, ?_⟩
  have hεt : ∀ m : ℕ, 1 / (k * ((m : ℝ) + 2)) = t m / k := fun m => by
    simp only [ht]; field_simp
  have hnear' : ∀ m, ∀ x ∈ Ω, ∃ y ∈ D m, ‖x - y‖ < 2 * t m / k := fun m x hx => by
    obtain ⟨y, hyΩ, hρ, hxy⟩ := exists_mem_approx_near he hk hk1 hΩc hin hout hpos m x hx
    exact ⟨y, hΩD m y hyΩ hρ, hxy⟩
  have hnearD : ∀ m, ∀ x ∈ D m, ∃ y ∈ Ω, ‖x - y‖ < t m / k := fun m x hx => by
    rw [← hεt]; exact hnear m x hx
  have htk : Tendsto (fun m => 3 / k * t m) atTop (𝓝 0) := by
    have h := tendsto_inv_add_two'.const_mul (3 / k)
    rw [mul_zero] at h
    exact h
  -- the domains lie in `B_{2/k}`
  have hDR : ∀ m, D m ⊆ ball 0 (1 / (k / 2)) := fun m x hx => by
    rw [mem_ball, dist_zero_right]; exact (hset m).norm_lt x hx
  have hclR : ∀ m, closure (D m) ⊆ closedBall 0 (1 / (k / 2)) := fun m =>
    closure_minimal ((hDR m).trans ball_subset_closedBall) isClosed_closedBall
  have hΩR : closure Ω ⊆ closedBall 0 (1 / (k / 2)) := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    rw [mem_closedBall, dist_zero_right]
    have h2 : 1 / k ≤ 1 / (k / 2) := one_div_le_one_div_of_le (by positivity) (by linarith)
    exact (hout x hx).le.trans h2
  -- the uniform interior ball `B_{k/4}((k/2) e)`
  set p : E := (k / 2) • e with hp
  have hpe : ⟪p, e⟫_ℝ = k / 2 := by
    rw [hp, real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring
  have hpn : ‖p‖ = k / 2 := by
    rw [hp, norm_smul, he, Real.norm_of_nonneg (by positivity)]; ring
  have hball : ∀ m, ball p (k / 4) ⊆ D m := by
    intro m y hy
    rw [mem_ball, dist_eq_norm] at hy
    have hyn : ‖y‖ < k := by
      calc ‖y‖ = ‖(y - p) + p‖ := by rw [sub_add_cancel]
        _ ≤ ‖y - p‖ + ‖p‖ := norm_add_le _ _
        _ < k := by rw [hpn]; linarith
    have hye : k / 4 < ⟪y, e⟫_ℝ := by
      have h1 : ⟪y, e⟫_ℝ = ⟪y - p, e⟫_ℝ + ⟪p, e⟫_ℝ := by rw [← inner_add_left, sub_add_cancel]
      have h3 := abs_real_inner_le_norm (y - p) e
      rw [he, mul_one] at h3
      rw [h1, hpe]; linarith [neg_abs_le ⟪y - p, e⟫_ℝ]
    refine hΩD m y (hin y hyn (by linarith)) ?_
    rw [rhoDelta_def]
    have hδ1 : halfDelta k m ≤ k / 4 := by
      rw [halfDelta_def, div_le_div_iff₀ (by positivity) (by norm_num)]
      have hk2 : k ^ 2 ≤ 1 := by nlinarith
      have : k ^ 3 ≤ k := by nlinarith
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    have hy1 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
    have : halfDelta k m / 2 * ‖y‖ ^ 2 ≤ k / 8 := by
      have := mul_le_mul_of_nonneg_left hy1 (by linarith [hδ m] : 0 ≤ halfDelta k m / 2)
      linarith
    linarith
  -- viscosity form of the approximating problems
  have hvisc := fun m => viscosity_of_dirichlet (hset m).isOpen (hset m).convex
    (hset m).closure_subset ((hset m).contDiffOn.of_le (by norm_num)) (hset m).convexOn
    (hset m).det_eq (hbd m)
  have hdat : ∀ m, ∀ x : E, |approxData (j m) (η m) e x| ≤ 2 := fun m x => by
    have h1 := min_le_approxData (j := j m) (by linarith [hj1 m]) (η m) e x
    have h2 := approxData_le_two (hj1 m) (η m) e x
    have h3 : 0 ≤ min 1 (faceQuad e x) := le_min zero_le_one (faceQuad_nonneg he x)
    rw [abs_le]; constructor <;> linarith
  -- closures converge
  have hcl : Tendsto (fun m => hausdorffEDist (closure (D m)) (closure Ω)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.tendsto_ofReal htk) (fun _ => bot_le) fun m => ?_
    rw [hausdorffEDist_closure]
    refine hausdorffEDist_le_ofReal (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨y, hy, hxy⟩ := hnearD m x hx
      refine ⟨y, hy, hxy.le.trans ?_⟩
      have := ht0 m
      rw [div_eq_mul_inv, div_eq_mul_inv]; nlinarith [inv_pos.2 hk]
    · obtain ⟨y, hy, hxy⟩ := hnear' m x hx
      refine ⟨y, hy, hxy.le.trans ?_⟩
      have := ht0 m
      rw [div_eq_mul_inv, div_eq_mul_inv]; nlinarith [inv_pos.2 hk]
  -- frontiers converge
  have hfr1 : ∀ m, ∀ z ∈ frontier (D m), ∃ w ∈ frontier Ω, ‖z - w‖ ≤ 3 / k * t m := by
    intro m z hz
    obtain ⟨w, hw, hzw⟩ := exists_frontier_near hΩo (hset m).isOpen (hset m).convex
      (by have := ht0 m; positivity : (0 : ℝ) ≤ t m / k)
      (by have := ht0 m; positivity : (0 : ℝ) < 2 * t m / k) (hnearD m) (hnear' m) z hz
    exact ⟨w, hw, hzw.trans_eq (by ring)⟩
  have hfr2 : ∀ m, ∀ w ∈ frontier Ω, ∃ z ∈ frontier (D m), ‖w - z‖ ≤ 3 / k * t m := by
    intro m w hw
    obtain ⟨z, hz, hwz⟩ := exists_frontier_near (hset m).isOpen hΩo hΩc
      (by have := ht0 m; positivity : (0 : ℝ) ≤ 2 * t m / k)
      (by have := ht0 m; positivity : (0 : ℝ) < t m / k) (hnear' m) (hnearD m) w hw
    exact ⟨z, hz, hwz.trans_eq (by ring)⟩
  have hΩb : Bornology.IsBounded Ω := (isBounded_ball (x := (0 : E)) (r := 1 / k)).subset
    fun x hx => by rw [mem_ball, dist_zero_right]; exact hout x hx
  have hηt : Tendsto η atTop (𝓝 0) := by
    have h := tendsto_inv_add_two'.const_mul (4 / k)
    rw [mul_zero] at h
    refine h.congr fun m => ?_
    simp only [hη, ht]; ring
  have hjt : Tendsto (fun m => 1 / j m) atTop (𝓝 0) := by
    simp only [hj]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hdata : DataTendsto D (fun m x => (approxData (j m) (η m) e x : EReal)) Ω
      fun x => (savinData e x : EReal) :=
    dataTendsto_savin he hΩb (fun x hx => inner_nonneg_of_mem_closure hpos
        (frontier_subset_closure hx)) (zero_mem_frontier he hk hin hpos)
      (fun m => frontier_subset_closure.trans (hclR m)) (frontier_subset_closure.trans hΩR)
      hfr1 hfr2 hη0
      (fun m => by
        simp only [hη]
        have := ht0 m
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hk hk]
        nlinarith)
      hj1 hηt hjt
  have hΩne : Ω.Nonempty := ⟨p, hin p (by rw [hpn]; linarith) (by rw [hpe]; positivity)⟩
  obtain ⟨w, hw, hGE, hLE, hwbd, hconv⟩ := exists_limit_solution (D := D) (u := u)
    (g := fun m => approxData (j m) (η m) e) (G := savinData e) (M := 2) (z := fun _ => p)
    (fun m => (hset m).isOpen) (fun m => (hset m).convex) hDR (by positivity : (0 : ℝ) < k / 4)
    hball hΩo hΩc hΩne hΩb one_pos (fun m => (hset m).convexOn_Ω) (fun m => (hvisc m).1)
    (fun m => (hvisc m).2.1) (fun m => (hvisc m).2.2.2) (fun m x _ => hdat m x) hcl hdata
  exact ⟨w, fun m => ⟨hset m, hΩD m⟩, hw, hGE, hLE, hwbd, hconv⟩

end MongeAmpere.HalfDomainViscosity

end
