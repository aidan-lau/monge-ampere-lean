/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pogorelov.TangentialEquation
public import MongeAmpere.Boundary.Pogorelov.HessianHolderNearFace
import MongeAmpere.Elliptic.LinearDirichlet.HalfBallVariableCoefficients
import MongeAmpere.Dirichlet.Smooth.Continuity.CofactorCoefficients
import MongeAmpere.Elliptic.LinearDirichlet.C2AlphaComposition

/-!
# Boundary Schauder for the tangential functions: `|D²φ_τ| ≤ C` near the face

`exists_norm_fderiv_fderiv_tangentPhi_le`: there are `r > 0`, `C` depending only on `n, k` such
that `‖D²φ_τ(x)‖ ≤ C` for `x ∈ Ω`, `|x| < r`, every tangential `τ` (`τ ⊥ e`, `|τ| ≤ 1`) and every
half-domain setting with `δ ≤ min(1/2, deltaSmall n k)`.

Proof. Pull `φ_τ` back by the polynomial chart of `Boundary/Pogorelov/PolynomialFaceChart.lean`:
`ψ = φ_τ ∘ G` on the flat half ball `B_{r₁}⁺ = B_{r₁} ∩ {⟪ζ, e₀⟫ > 0}`. By MA's transformation rule
`linOp_comp` (applied to `P`, whose second derivative is constant) and the equation of `φ_τ`
(`linOp_invCoef_tangentPhi`), `ψ` solves `â : D²ψ + b̂ · Dψ = f` with `â = (DP a DPᵀ) ∘ G`,
`b̂ = (a : D²P) ∘ G`, `f = (∑ aᵢⱼ tᵢⱼ) ∘ G`, all `C^{α₀}` with constants from `n, k` (`α₀` and the
`C^{2,α₀}` bound of item 3, `G` is `8/7`-Lipschitz), `â` uniformly elliptic (`sum_chartA_bootP`,
`norm_bootDP_adj_ge`), `ψ = 0` on the flat part, `|ψ| ≤ C_T r₀`. MA's absorbed half-ball estimate
`exists_hasC2AlphaBound_halfBall_var_ball` (normal `e₀`, so the constants do not depend on `e`)
bounds `D²ψ`, and the chain rule for `φ_τ = ψ ∘ P` bounds `D²φ_τ`.
-/

public section

open Set Metric Filter Topology
open scoped InnerProductSpace

namespace MongeAmpere.HalfDomainPogorelov

open MongeAmpere

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

namespace HalfDomainSetting

variable {δ k : ℝ} {e : EuclideanSpace ℝ (Fin n)} {Ω V : Set (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → ℝ}

/-- `φ_τ ∈ C³(V)`. -/
theorem contDiffOn_tangentPhi (h : HalfDomainSetting δ k e Ω V u) (τ : E) :
    ContDiffOn ℝ 3 (tangentPhi δ e τ u) V :=
  ((h.contDiffOn.fderiv_of_isOpen h.isOpen_V (m := 3) (by norm_num)).clm_apply
    (contDiff_tangentField δ e τ).contDiffOn).sub (contDiff_tangentData δ e τ).contDiffOn

theorem invCoef_isSymm (h : HalfDomainSetting δ k e Ω V u) {x : E} (hx : x ∈ closure Ω) :
    (invCoef u x).IsSymm := Matrix.IsSymm.ext fun i j => by
  rw [invCoef_apply, invCoef_apply, h.inner_inverse_hessian_symm hx, real_inner_comm]

end HalfDomainSetting

variable [NeZero n]

theorem chartA_bootP (u : E → ℝ) (δ : ℝ) (e x : E) (k l : Fin n) :
    chartA (invCoef u) (bootP δ e) x k l =
      ∑ i, ∑ j, invCoef u x i j * bootDP δ e x (stdE i) k * bootDP δ e x (stdE j) l := by
  simp [chartA, fderiv_bootP]

theorem chartB_bootP (u : E → ℝ) (δ : ℝ) (e x : E) (k : Fin n) :
    chartB (invCoef u) 0 (bootP δ e) x k =
      ∑ i, ∑ j, invCoef u x i j * (-(δ * ⟪(stdE i : E), stdE j⟫_ℝ) * chartQ e e k) := by
  simp only [chartB, fderiv_fderiv_bootP_apply]
  simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  simp

/-- **Ellipticity of the pulled-back coefficients**: `∑ (chartA a P x)ₖₗ ξₖ ξₗ = ⟪A w, w⟫` with
`A = (D²u(x))⁻¹` and `w = Q_e ξ - δ ⟪e, Q_e ξ⟫ x` (the adjoint of `DP(x)` applied to `ξ`). -/
theorem sum_chartA_bootP (u : E → ℝ) (δ : ℝ) (e x ξ : E) :
    ∑ k, ∑ l, chartA (invCoef u) (bootP δ e) x k l * ξ k * ξ l =
      ⟪Ring.inverse (hessian u x) (chartQ e ξ - (δ * ⟪e, chartQ e ξ⟫_ℝ) • x),
        chartQ e ξ - (δ * ⟪e, chartQ e ξ⟫_ℝ) • x⟫_ℝ := by
  set w : E := chartQ e ξ - (δ * ⟪e, chartQ e ξ⟫_ℝ) • x with hw
  set M := Ring.inverse (hessian u x)
  have hrow : ∀ i, ∑ k, bootDP δ e x (stdE i) k * ξ k = w i := fun i => by
    rw [← inner_eq_sum_mul, inner_bootDP, inner_stdE]
  have hA : ⟪M w, w⟫_ℝ = ∑ i, ∑ j, invCoef u x i j * w i * w j := by
    conv_lhs => rw [← sum_smul_stdE w]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, invCoef_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hA]
  simp only [chartA_bootP, Finset.sum_mul]
  rw [sum_four_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← hrow i, ← hrow j, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- The entries of `DP` are `C^α` on `B̄_{1/4}` (Lipschitz, bounded by `2`). -/
theorem holder2_bootDP {δ : ℝ} {e : E} (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) {s : Set E} (hs : ∀ x ∈ s, ‖x‖ ≤ 1 / 4) (i k : Fin n) :
    Holder2 s (fun x => bootDP δ e x (stdE i) k) α 2 2 := by
  intro x hx y hy
  have hx1 := hs x hx
  have hy1 := hs y hy
  refine ⟨(abs_apply_le_norm _ k).trans ((norm_bootDP_apply_le he hδ hδ2 (by linarith) _).trans
    (by rw [norm_stdE, mul_one])), ?_⟩
  have hd : dist x y ≤ 2 := by
    rw [dist_eq_norm]; exact (norm_sub_le _ _).trans (by linarith)
  have h1 : |bootDP δ e x (stdE i) k - bootDP δ e y (stdE i) k| ≤ dist x y := by
    rw [← PiLp.sub_apply]
    refine (abs_apply_le_norm _ k).trans ((norm_bootDP_sub_apply_le he hδ hδ2 x y _).trans ?_)
    rw [norm_stdE, mul_one, dist_eq_norm]
  exact h1.trans (rpow_two_mul_le dist_nonneg hd hα₀ hα₁)

theorem abs_chartB_const_le {δ : ℝ} {e : E} (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2)
    (i j k : Fin n) : |-(δ * ⟪(stdE i : E), stdE j⟫_ℝ) * chartQ e e k| ≤ 1 := by
  have h1 : |⟪(stdE i : E), stdE j⟫_ℝ| ≤ 1 :=
    (abs_real_inner_le_norm _ _).trans (by rw [norm_stdE, norm_stdE, mul_one])
  have h2 : |chartQ e e k| ≤ 1 := (abs_apply_le_norm _ k).trans (by rw [norm_chartQ, he])
  rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hδ]
  have : δ * |⟪(stdE i : E), stdE j⟫_ℝ| ≤ 1 := by nlinarith [abs_nonneg ⟪(stdE i : E), stdE j⟫_ℝ]
  calc δ * |⟪(stdE i : E), stdE j⟫_ℝ| * |chartQ e e k| ≤ 1 * 1 :=
        mul_le_mul this h2 (abs_nonneg _) zero_le_one
    _ = 1 := by norm_num

namespace HalfDomainSetting

variable {δ k : ℝ} {e : EuclideanSpace ℝ (Fin n)} {Ω V : Set (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → ℝ}

/-- `G` maps the closed flat half ball `B̄_{r₁} ∩ {⟪ζ, e₀⟫ ≥ 0}` into `Ω̄ ∩ B̄_{r₀}`. -/
theorem bootG_facts (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2) {r₀ r₁ : ℝ}
    (hr₀4 : r₀ ≤ 1 / 4) (hr₁6 : r₁ ≤ r₀ / 6) (hr₁k : r₁ ≤ k / 16) {ζ : E} (hζ : ‖ζ‖ ≤ r₁)
    (hnn : 0 ≤ ⟪ζ, chartE0⟫_ℝ) :
    bootG δ e ζ ∈ closure Ω ∧ ‖bootG δ e ζ‖ ≤ r₀ ∧
      2 * δ * bootS δ e (chartQ e ζ) ≤ 1 / 2 ∧ ‖ζ‖ ≤ 1 / 24 := by
  have hk := h.k_pos
  have h8 : ‖ζ‖ ≤ 1 / 8 := by linarith
  exact ⟨h.bootG_mem_closure hδ2 (by linarith) hnn,
    (norm_bootG_le h.norm_e h.delta_nonneg hδ2 h8).trans (by linarith),
    two_mul_bootS_le h.norm_e h.delta_nonneg hδ2 h8, by linarith⟩

/-- Ellipticity of the pulled-back coefficients at `y ∈ Ω̄ ∩ B̄_{r₃}`, `|y| ≤ 1/4`. -/
theorem ellip_chartA_bootP (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2)
    (hδs : δ ≤ deltaSmall n k) {y : E} (hy : y ∈ closure Ω) (hy4 : ‖y‖ ≤ 1 / 4)
    (hyP : ‖y‖ ≤ pogRadius n k) (ξ : E) :
    (hessBound n k)⁻¹ * (49 / 64) * ‖ξ‖ ^ 2 ≤
      ∑ i, ∑ j, chartA (invCoef u) (bootP δ e) y i j * ξ i * ξ j := by
  have hK3 := hessBound_pos n h.k_pos
  rw [sum_chartA_bootP]
  set w : E := chartQ e ξ - (δ * ⟪e, chartQ e ξ⟫_ℝ) • y
  have hE := (h.ellipticCoeff_inverse_hessian hδ2 hδs hy hyP w).1
  have hw := norm_bootDP_adj_ge h.norm_e h.delta_nonneg hδ2 hy4 ξ
  have hw2 : (7 / 8 * ‖ξ‖) ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (by positivity) hw 2
  calc (hessBound n k)⁻¹ * (49 / 64) * ‖ξ‖ ^ 2 = (hessBound n k)⁻¹ * (7 / 8 * ‖ξ‖) ^ 2 := by
        ring
    _ ≤ (hessBound n k)⁻¹ * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_left hw2 (by positivity)
    _ ≤ _ := hE

/-- **The equation of `ψ = φ_τ ∘ G` on the flat side.** -/
theorem linOp_bootPullback (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2)
    (hδs : δ ≤ deltaSmall n k) (τ : E) {O : Set E} (hO : IsOpen O)
    (hψ : ContDiffOn ℝ 2 (fun ζ => tangentPhi δ e τ u (bootG δ e ζ)) O) {ζ : E} (hζO : ζ ∈ O)
    (hs : 2 * δ * bootS δ e (chartQ e ζ) ≤ 1) (hGΩ : bootG δ e ζ ∈ Ω)
    (hGP : ‖bootG δ e ζ‖ ≤ pogRadius n k) (hG1 : ‖bootG δ e ζ‖ < 1) :
    linOp (fun ζ => chartA (invCoef u) (bootP δ e) (bootG δ e ζ))
        (fun ζ => chartB (invCoef u) 0 (bootP δ e) (bootG δ e ζ))
        (fun ζ => tangentPhi δ e τ u (bootG δ e ζ)) ζ =
      ∑ i, ∑ j, invCoef u (bootG δ e ζ) i j * tanQ δ e τ i j := by
  have he := h.norm_e
  set x := bootG δ e ζ with hx
  have hPx : bootP δ e x = ζ := bootP_bootG he hs
  have hO' : IsOpen (bootP δ e ⁻¹' O) := hO.preimage (contDiff_bootP (δ := δ) (e := e)).continuous
  have key := linOp_comp hO hO' hψ ((contDiff_bootP (δ := δ) (e := e)).of_le le_top).contDiffOn
    (fun y hy => hy) (invCoef u) 0 (x := x) (by change bootP δ e x ∈ O; rw [hPx]; exact hζO)
  rw [hPx] at key
  have hev : (fun y => tangentPhi δ e τ u (bootG δ e (bootP δ e y))) =ᶠ[𝓝 x]
      tangentPhi δ e τ u := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hG1)] with y hy
    have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.1 hy
    have : δ * ⟪y, e⟫_ℝ ≤ 1 := by
      have h1 := abs_real_inner_le_norm y e
      rw [he, mul_one] at h1
      have := h.delta_nonneg
      nlinarith [abs_le.1 h1]
    rw [bootG_bootP he this]
  rw [linOp_congr_of_eventuallyEq _ _ hev,
    h.linOp_invCoef_tangentPhi hδ2 hδs τ (x := x) hGΩ hGP] at key
  rw [key]
  rfl

/-- The open set on which `ψ = φ_τ ∘ G` is `C³`; it contains the closed flat half ball. -/
theorem exists_open_contDiffOn_bootPullback (h : HalfDomainSetting δ k e Ω V u)
    (hδ2 : δ ≤ 1 / 2) (τ : E) {r₀ r₁ : ℝ} (hr₀4 : r₀ ≤ 1 / 4) (hr₁6 : r₁ ≤ r₀ / 6)
    (hr₁k : r₁ ≤ k / 16) :
    ∃ O : Set E, IsOpen O ∧ ContDiffOn ℝ 3 (fun ζ => tangentPhi δ e τ u (bootG δ e ζ)) O ∧
      ∀ ζ : E, ‖ζ‖ ≤ r₁ → 0 ≤ ⟪ζ, chartE0⟫_ℝ → ζ ∈ O := by
  set O₁ : Set E := {ζ | 0 < 1 - 2 * δ * bootS δ e (chartQ e ζ)} with hO₁
  have hO₁o : IsOpen O₁ := isOpen_lt continuous_const
    (continuous_const.sub (continuous_const.mul
      ((contDiff_bootS δ e).continuous.comp (chartQ e).continuous)))
  have hGc : ContinuousOn (bootG δ e) O₁ := fun ζ hζ =>
    (contDiffAt_bootG hζ (m := 0)).continuousAt.continuousWithinAt
  refine ⟨O₁ ∩ bootG δ e ⁻¹' V, hGc.isOpen_inter_preimage hO₁o h.isOpen_V,
    (h.contDiffOn_tangentPhi τ).comp (fun ζ hζ => (contDiffAt_bootG hζ.1).contDiffWithinAt)
      (fun ζ hζ => hζ.2), fun ζ hζ hnn => ?_⟩
  obtain ⟨h1, -, h3, -⟩ := h.bootG_facts hδ2 hr₀4 hr₁6 hr₁k hζ hnn
  exact ⟨by change 0 < _; linarith, h.closure_subset h1⟩

/-- **From the half-ball estimate back to `φ_τ`**: if `ψ = φ_τ ∘ G` has `C^{2,α}` constant `Cb`
on `B_R⁺`, then `‖D²φ_τ(x)‖ ≤ 5 Cb` for `x ∈ Ω`, `2|x| < R`, `|x| < 1`. -/
theorem norm_fderiv_fderiv_tangentPhi_le_of_pullback (h : HalfDomainSetting δ k e Ω V u)
    (hδ2 : δ ≤ 1 / 2) (τ : E) {R α Cb : ℝ}
    (hres : MongeAmpere.HasC2AlphaBound (ball (0 : E) R ∩ upperH chartE0)
      (fun ζ => tangentPhi δ e τ u (bootG δ e ζ)) α Cb)
    {x : E} (hx : x ∈ Ω) (hxR : 2 * ‖x‖ < R) (hx1 : ‖x‖ < 1) :
    ‖fderiv ℝ (fderiv ℝ (tangentPhi δ e τ u)) x‖ ≤ 5 * Cb := by
  have he := h.norm_e
  have hδ := h.delta_nonneg
  set ψ : E → ℝ := fun ζ => tangentPhi δ e τ u (bootG δ e ζ) with hψ
  set U₂ : Set E := ball (0 : E) R ∩ upperH chartE0 with hU₂
  have hU₂o : IsOpen U₂ := isOpen_ball.inter (isOpen_upperH _)
  have hPx : bootP δ e x ∈ U₂ := by
    refine ⟨mem_ball_zero_iff.2 ((norm_bootP_le he hδ hδ2 hx1.le).trans_lt hxR), ?_⟩
    change 0 < inner ℝ (bootP δ e x) chartE0
    rw [inner_bootP he]
    linarith [h.rhoDelta_neg x hx]
  have hV₂ : IsOpen (bootP δ e ⁻¹' U₂) :=
    hU₂o.preimage (contDiff_bootP (δ := δ) (e := e)).continuous
  have hev : tangentPhi δ e τ u =ᶠ[𝓝 x] fun y => ψ (bootP δ e y) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx1)] with y hy
    have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.1 hy
    have : δ * ⟪y, e⟫_ℝ ≤ 1 := by
      have h1 := abs_real_inner_le_norm y e
      rw [he, mul_one] at h1
      nlinarith [abs_le.1 h1]
    change _ = tangentPhi δ e τ u (bootG δ e (bootP δ e y))
    rw [bootG_bootP he this]
  have h1 : fderiv ℝ (tangentPhi δ e τ u) =ᶠ[𝓝 x] fderiv ℝ fun y => ψ (bootP δ e y) := by
    filter_upwards [hev.eventuallyEq_nhds] with y hy
    exact hy.fderiv_eq
  rw [h1.fderiv_eq]
  obtain ⟨-, hc0, hb⟩ := hres
  obtain ⟨-, hD1, hD2, -⟩ := hb _ hPx _ hPx
  have hCb : 0 ≤ Cb := (norm_nonneg _).trans hD1
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w => ?_
  rw [fderiv_fderiv_comp_apply hU₂o hV₂ hc0
    ((contDiff_bootP (δ := δ) (e := e)).of_le le_top).contDiffOn
    (fun y hy => hy) hPx v w, fderiv_bootP]
  have hv := norm_bootDP_apply_le he hδ hδ2 (by linarith : ‖x‖ ≤ 1) v
  have hw := norm_bootDP_apply_le he hδ hδ2 (by linarith : ‖x‖ ≤ 1) w
  have t1 : ‖fderiv ℝ (fderiv ℝ ψ) (bootP δ e x) (bootDP δ e x v) (bootDP δ e x w)‖ ≤
      Cb * (2 * ‖v‖) * (2 * ‖w‖) :=
    ((fderiv ℝ (fderiv ℝ ψ) (bootP δ e x)).le_opNorm₂ _ _).trans
      (mul_le_mul (mul_le_mul hD2 hv (norm_nonneg _) hCb) hw (norm_nonneg _) (by positivity))
  have hD2P : ‖fderiv ℝ (bootDP δ e) x‖ ≤ 1 := by
    rw [← fderiv_bootP]; exact norm_fderiv_fderiv_bootP_le he hδ hδ2 x
  have t2 : ‖fderiv ℝ ψ (bootP δ e x) (fderiv ℝ (bootDP δ e) x v w)‖ ≤
      Cb * (1 * ‖v‖ * ‖w‖) :=
    ((fderiv ℝ ψ (bootP δ e x)).le_opNorm _).trans (mul_le_mul hD1
      (((fderiv ℝ (bootDP δ e) x).le_opNorm₂ _ _).trans (by gcongr)) (norm_nonneg _) hCb)
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ Cb * (2 * ‖v‖) * (2 * ‖w‖) + Cb * (1 * ‖v‖ * ‖w‖) := add_le_add t1 t2
    _ = 5 * Cb * ‖v‖ * ‖w‖ := by ring

end HalfDomainSetting

namespace HalfDomainSetting

variable {δ k : ℝ} {e : EuclideanSpace ℝ (Fin n)} {Ω V : Set (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → ℝ}

/-- **`C^α` bounds of the pulled-back coefficients and right-hand side** on `B_{r₁}⁺`. -/
theorem holder2_pullback (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2)
    (hδs : δ ≤ deltaSmall n k) {τ : E} (hτ : ‖τ‖ ≤ 1) {α C₃ r₀ r₁ Kc : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hr₀P : r₀ ≤ pogRadius n k) (hr₀4 : r₀ ≤ 1 / 4) (hr₁6 : r₁ ≤ r₀ / 6)
    (hr₁k : r₁ ≤ k / 16)
    (hH : ∀ y ∈ closure Ω, ‖y‖ ≤ r₀ → ∀ z ∈ closure Ω, ‖z‖ ≤ r₀ →
      ‖hessian u y - hessian u z‖ ≤ C₃ * ‖y - z‖ ^ α)
    (hK1 : (ellipConst n k)⁻¹ ≤ Kc) (hK2 : (ellipConst n k)⁻¹ ^ 2 * C₃ ≤ Kc) (hK3 : 2 ≤ Kc) :
    (∀ a b, Holder2 (ball (0 : E) r₁ ∩ upperH chartE0)
      (fun ζ => chartA (invCoef u) (bootP δ e) (bootG δ e ζ) a b) α
      (n * n * (Kc * Kc * Kc)) (n * n * (3 * (Kc * Kc * Kc)) * (8 / 7))) ∧
    (∀ a, Holder2 (ball (0 : E) r₁ ∩ upperH chartE0)
      (fun ζ => chartB (invCoef u) 0 (bootP δ e) (bootG δ e ζ) a) α
      (n * n * Kc) (n * n * Kc * (8 / 7))) ∧
    Holder2 (ball (0 : E) r₁ ∩ upperH chartE0)
      (fun ζ => ∑ i, ∑ j, invCoef u (bootG δ e ζ) i j * tanQ δ e τ i j) α
      (n * n * Kc) (n * n * Kc * (8 / 7)) := by
  have he := h.norm_e
  have hδ := h.delta_nonneg
  have hKc0 : 0 ≤ Kc := by linarith
  have hU₁m : ∀ ζ ∈ ball (0 : E) r₁ ∩ upperH chartE0, ‖ζ‖ ≤ r₁ ∧ 0 ≤ ⟪ζ, chartE0⟫_ℝ :=
    fun ζ hζ =>
      ⟨(mem_ball_zero_iff.1 hζ.1).le, (show (0 : ℝ) < ⟪ζ, chartE0⟫_ℝ from hζ.2).le⟩
  have hF : ∀ ζ ∈ ball (0 : E) r₁ ∩ upperH chartE0, _ := fun ζ hζ =>
    h.bootG_facts hδ2 hr₀4 hr₁6 hr₁k (hU₁m ζ hζ).1 (hU₁m ζ hζ).2
  have hGS : ∀ ζ ∈ ball (0 : E) r₁ ∩ upperH chartE0,
      bootG δ e ζ ∈ closure Ω ∩ closedBall 0 r₀ := fun ζ hζ =>
    ⟨(hF ζ hζ).1, by rw [mem_closedBall, dist_zero_right]; exact (hF ζ hζ).2.1⟩
  have hGlip : ∀ ζ ∈ ball (0 : E) r₁ ∩ upperH chartE0, ∀ ζ' ∈ ball (0 : E) r₁ ∩ upperH chartE0,
      dist (bootG δ e ζ) (bootG δ e ζ') ≤ 8 / 7 * dist ζ ζ' :=
    fun ζ hζ ζ' hζ' => dist_bootG_le he hδ hδ2 (hF ζ hζ).2.2.2 (hF ζ' hζ').2.2.2
  have hS4 : ∀ y ∈ closure Ω ∩ closedBall 0 r₀, ‖y‖ ≤ 1 / 4 := fun y hy => by
    have := hy.2; rw [mem_closedBall, dist_zero_right] at this; linarith
  have hInv : ∀ i j, Holder2 (closure Ω ∩ closedBall 0 r₀) (fun y => invCoef u y i j) α Kc Kc :=
    fun i j => (h.holder2_invCoef hδ2 hδs hr₀P hH i j).mono hK1 hK2
  have hDP : ∀ i l, Holder2 (closure Ω ∩ closedBall 0 r₀)
      (fun y => bootDP δ e y (stdE i) l) α Kc Kc := fun i l =>
    (holder2_bootDP he hδ hδ2 hα0 hα1 hS4 i l).mono hK3 hK3
  have hcomp : ∀ {f : E → ℝ} {M₁ H₁ : ℝ}, 0 ≤ H₁ →
      Holder2 (closure Ω ∩ closedBall 0 r₀) f α M₁ H₁ →
      Holder2 (ball (0 : E) r₁ ∩ upperH chartE0) (fun ζ => f (bootG δ e ζ)) α M₁
        (H₁ * (8 / 7)) := fun hH₁ hf =>
    Holder2.comp hα0.le hα1 hH₁ (by norm_num) hf hGS hGlip
  have hN : (0 : ℝ) ≤ n * n := by positivity
  have hNK : 0 ≤ (n : ℝ) * n * Kc := mul_nonneg hN hKc0
  have hNK3 : 0 ≤ (n : ℝ) * n * (3 * (Kc * Kc * Kc)) :=
    mul_nonneg hN (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hKc0 hKc0) hKc0))
  refine ⟨fun a b => hcomp (f := fun y => chartA (invCoef u) (bootP δ e) y a b) hNK3 ?_,
    fun a => hcomp (f := fun y => chartB (invCoef u) 0 (bootP δ e) y a) hNK ?_,
    hcomp (f := fun y => ∑ i, ∑ j, invCoef u y i j * tanQ δ e τ i j) hNK ?_⟩
  · simp only [chartA_bootP]
    exact holder2_sum_sum_mul3 (a := fun i j y => invCoef u y i j)
      (p := fun i y => bootDP δ e y (stdE i) a) (q := fun j y => bootDP δ e y (stdE j) b) hInv
      (fun i => hDP i a) (fun j => hDP j b)
  · simp only [chartB_bootP]
    exact holder2_sum_sum_mul_const hKc0 (a := fun i j y => invCoef u y i j) hInv
      (fun i j => abs_chartB_const_le he hδ hδ2 i j a)
  · exact holder2_sum_sum_mul_const hKc0 (a := fun i j y => invCoef u y i j) hInv
      (abs_tanQ_le hδ hδ2 he hτ)

end HalfDomainSetting

/-- **Boundary Schauder for `φ_τ`: `‖D²φ_τ‖ ≤ C` on `Ω ∩ B_r`**, with `r, C` depending only
on `n, k`. -/
theorem exists_norm_fderiv_fderiv_tangentPhi_le {k : ℝ} (hk : 0 < k) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧ r ≤ pogRadius n k ∧ 0 ≤ C ∧
      ∀ (δ : ℝ) (e : E) (Ω V : Set E) (u : E → ℝ), HalfDomainSetting δ k e Ω V u →
        δ ≤ 1 / 2 → δ ≤ deltaSmall n k → ∀ τ : E, ⟪τ, e⟫_ℝ = 0 → ‖τ‖ ≤ 1 →
        ∀ x ∈ Ω, ‖x‖ < r → ‖fderiv ℝ (fderiv ℝ (tangentPhi δ e τ u)) x‖ ≤ C := by
  obtain ⟨α, C₃, r₃, hα0, hα1, hC₃, hr₃, hH⟩ := exists_hessian_holder_near_face (n := n) hk
  have hμ := ellipConst_pos n hk
  have hK3 := hessBound_pos n hk
  have hpr := pogRadius_pos n hk
  obtain ⟨r₀, hr₀0, hr₀P, hr₀3, hr₀4⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ pogRadius n k ∧ r₀ ≤ r₃ ∧
      r₀ ≤ 1 / 4 :=
    ⟨min (min (pogRadius n k) r₃) (1 / 4), lt_min (lt_min hpr hr₃) (by norm_num),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  obtain ⟨Kc, hKc1, hKc2, hKc3⟩ : ∃ Kc : ℝ, (ellipConst n k)⁻¹ ≤ Kc ∧
      (ellipConst n k)⁻¹ ^ 2 * C₃ ≤ Kc ∧ 2 ≤ Kc :=
    ⟨_, (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      le_max_right (max (ellipConst n k)⁻¹ ((ellipConst n k)⁻¹ ^ 2 * C₃)) 2⟩
  have hKc0 : 0 ≤ Kc := by linarith
  have hN : (0 : ℝ) ≤ n * n := by positivity
  have hNK : 0 ≤ (n : ℝ) * n * Kc := mul_nonneg hN hKc0
  have hNK3 : 0 ≤ (n : ℝ) * n * (Kc * Kc * Kc) :=
    mul_nonneg hN (mul_nonneg (mul_nonneg hKc0 hKc0) hKc0)
  obtain ⟨θ, hθ0, hθell, hθA, hθB⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ (hessBound n k)⁻¹ * (49 / 64) ∧
      4 * (n * n * (Kc * Kc * Kc)) ≤ θ⁻¹ ∧ 2 * (n * n * Kc) ≤ θ⁻¹ := by
    have hKθ0 : 0 < 4 * (n * n * (Kc * Kc * Kc)) + 2 * (n * n * Kc) + 1 := by linarith
    refine ⟨min ((hessBound n k)⁻¹ * (49 / 64)) (4 * (n * n * (Kc * Kc * Kc)) +
      2 * (n * n * Kc) + 1)⁻¹, lt_min (by positivity) (inv_pos.2 hKθ0), min_le_left _ _, ?_, ?_⟩
    all_goals
      refine le_trans ?_ ((le_inv_comm₀ (lt_min (by positivity) (inv_pos.2 hKθ0)) hKθ0).1
        (min_le_right _ _))
      linarith
  obtain ⟨Cs, ρ, hCs, hρ, hS⟩ :=
    exists_hasC2AlphaBound_halfBall_var_ball (n := n) (norm_chartE0 (n := n)) hα0 hα1 hθ0
  obtain ⟨r₁, hr₁0, hr₁6, hr₁k⟩ : ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ r₀ / 6 ∧ r₁ ≤ k / 16 :=
    ⟨min (r₀ / 6) (k / 16), lt_min (by positivity) (by positivity), min_le_left _ _,
      min_le_right _ _⟩
  have hr₁1 : r₁ ≤ 1 := by linarith
  have hTL : 0 ≤ tanLip n k := by unfold tanLip; have := lipConst_pos n hk; positivity
  have hCb0 : 0 ≤ Cs * (tanLip n k * r₀ + r₁ ^ 2 * (2 * (n * n * Kc))) / (r₁ ^ 2 * r₁ ^ α) := by
    have : 0 ≤ tanLip n k * r₀ + r₁ ^ 2 * (2 * (n * n * Kc)) := by positivity
    positivity
  refine ⟨min (ρ * r₁ / 2) r₀,
    5 * (Cs * (tanLip n k * r₀ + r₁ ^ 2 * (2 * (n * n * Kc))) / (r₁ ^ 2 * r₁ ^ α)),
    lt_min (by positivity) hr₀0, (min_le_right _ _).trans hr₀4, (min_le_right _ _).trans hr₀P,
    by positivity, ?_⟩
  intro δ e Ω V u h hδ2 hδs τ hτe hτ x hx hxr
  have he := h.norm_e
  have hk1 := h.k_le_one
  have hU₁m : ∀ ζ ∈ ball (0 : E) r₁ ∩ upperH chartE0, ‖ζ‖ ≤ r₁ ∧ 0 ≤ ⟪ζ, chartE0⟫_ℝ :=
    fun ζ hζ =>
      ⟨(mem_ball_zero_iff.1 hζ.1).le, (show (0 : ℝ) < ⟪ζ, chartE0⟫_ℝ from hζ.2).le⟩
  have hF : ∀ ζ ∈ ball (0 : E) r₁ ∩ upperH chartE0, _ := fun ζ hζ =>
    h.bootG_facts hδ2 hr₀4 hr₁6 hr₁k (hU₁m ζ hζ).1 (hU₁m ζ hζ).2
  obtain ⟨hA, hB, hf⟩ := h.holder2_pullback hδ2 hδs hτ hα0 hα1.le hr₀P hr₀4 hr₁6 hr₁k
    (fun y hy hyr z hz hzr => hH δ e Ω V u h hδ2 hδs y hy (hyr.trans hr₀3) z hz (hzr.trans hr₀3))
    hKc1 hKc2 hKc3
  have hAC : ∀ i j, CAlphaBound (ball (0 : E) r₁ ∩ upperH chartE0)
      (fun ζ => chartA (invCoef u) (bootP δ e) (bootG δ e ζ) i j) α θ⁻¹ := fun i j =>
    (hA i j).mono (by linarith) (by linarith)
  have hBC : ∀ i, CAlphaBound (ball (0 : E) r₁ ∩ upperH chartE0)
      (fun ζ => chartB (invCoef u) 0 (bootP δ e) (bootG δ e ζ) i) α θ⁻¹ := fun i =>
    (hB i).mono (by linarith) (by linarith)
  have hfC : CAlphaBound (ball (0 : E) r₁ ∩ upperH chartE0)
      (fun ζ => ∑ i, ∑ j, invCoef u (bootG δ e ζ) i j * tanQ δ e τ i j) α
      (2 * (n * n * Kc)) := hf.mono (by linarith) (by linarith)
  have hsym : ∀ ζ ∈ ball (0 : E) r₁ ∩ upperH chartE0,
      (chartA (invCoef u) (bootP δ e) (bootG δ e ζ)).IsSymm := fun ζ hζ =>
    chartA_isSymm (h.invCoef_isSymm (hF ζ hζ).1)
  have hell : ∀ ζ ∈ ball (0 : E) r₁ ∩ upperH chartE0, ∀ ξ : E, θ * ‖ξ‖ ^ 2 ≤
      ∑ i, ∑ j, chartA (invCoef u) (bootP δ e) (bootG δ e ζ) i j * ξ i * ξ j := fun ζ hζ ξ =>
    (mul_le_mul_of_nonneg_right hθell (by positivity)).trans
      (h.ellip_chartA_bootP hδ2 hδs (hF ζ hζ).1 ((hF ζ hζ).2.1.trans hr₀4)
        ((hF ζ hζ).2.1.trans hr₀P) ξ)
  -- regularity of `ψ`
  obtain ⟨O, hOo, hψ3, hTO⟩ := h.exists_open_contDiffOn_bootPullback hδ2 τ hr₀4 hr₁6 hr₁k
  have hclO : closure (ball (0 : E) r₁ ∩ upperH chartE0) ⊆ O := by
    have hT : closure (ball (0 : E) r₁ ∩ upperH chartE0) ⊆
        closedBall 0 r₁ ∩ {ζ : E | 0 ≤ ⟪ζ, chartE0⟫_ℝ} :=
      closure_minimal (fun ζ hζ =>
        ⟨ball_subset_closedBall hζ.1, (show (0 : ℝ) < ⟪ζ, chartE0⟫_ℝ from hζ.2).le⟩)
        (isClosed_closedBall.inter (isClosed_le continuous_const
          (continuous_id.inner continuous_const)))
    intro ζ hζ
    obtain ⟨h1, h2⟩ := hT hζ
    exact hTO ζ (by rwa [mem_closedBall, dist_zero_right] at h1) h2
  have hqual := exists_hasC2AlphaBound_open_of_contDiffOn
    (isOpen_ball.inter (isOpen_upperH chartE0)) (isBounded_ball.subset inter_subset_left)
    (convex_ball_zero_inter_upperH chartE0 r₁) hOo hclO hψ3 hα1.le
  have huc : ContinuousOn (fun ζ => tangentPhi δ e τ u (bootG δ e ζ))
      (ball (0 : E) r₁ ∩ {ζ | 0 ≤ inner ℝ ζ chartE0}) :=
    hψ3.continuousOn.mono fun ζ hζ => hTO ζ (mem_ball_zero_iff.1 hζ.1).le hζ.2
  have hr₀k : r₀ < k := by have := pogRadius_le (n := n) hk hk1; linarith
  have hu0 : ∀ ζ ∈ ball (0 : E) r₁, inner ℝ ζ chartE0 = (0 : ℝ) →
      tangentPhi δ e τ u (bootG δ e ζ) = 0 := by
    intro ζ hζ h0
    obtain ⟨-, h2, h3, -⟩ := h.bootG_facts hδ2 hr₀4 hr₁6 hr₁k (mem_ball_zero_iff.1 hζ).le h0.ge
    refine h.tangentPhi_eq_zero (by linarith) ?_ hτe
    rw [rhoDelta_bootG he (h3.trans (by norm_num))]
    rw [h0, neg_zero]
  have h00 : rhoDelta δ e 0 = 0 := by simp [rhoDelta_def]
  have hz : (0 : E) ∈ closure Ω :=
    frontier_subset_closure (h.mem_frontier_of_rhoDelta_eq_zero (by simpa using hk) h00)
  have hφ0 : tangentPhi δ e τ u 0 = 0 := h.tangentPhi_eq_zero (by simpa using hk) h00 hτe
  have hMb : ∀ ζ ∈ ball (0 : E) r₁ ∩ upperH chartE0,
      |tangentPhi δ e τ u (bootG δ e ζ)| ≤ tanLip n k * r₀ := by
    intro ζ hζ
    obtain ⟨h1, h2, -, -⟩ := hF ζ hζ
    have := h.abs_tangentPhi_sub_le hδ2 hδs hτ h1 (h2.trans hr₀P) hz (by simpa using hpr.le)
    rw [hφ0, sub_zero, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left h2 hTL)
  have heq : ∀ ζ ∈ ball (0 : E) r₁ ∩ upperH chartE0,
      linOp (fun ζ => chartA (invCoef u) (bootP δ e) (bootG δ e ζ))
        (fun ζ => chartB (invCoef u) 0 (bootP δ e) (bootG δ e ζ))
        (fun ζ => tangentPhi δ e τ u (bootG δ e ζ)) ζ =
      ∑ i, ∑ j, invCoef u (bootG δ e ζ) i j * tanQ δ e τ i j := by
    intro ζ hζ
    obtain ⟨-, h2, h3, -⟩ := hF ζ hζ
    exact h.linOp_bootPullback hδ2 hδs τ hOo (hψ3.of_le (by norm_num))
      (hTO ζ (hU₁m ζ hζ).1 (hU₁m ζ hζ).2) (h3.trans (by norm_num))
      (h.bootG_mem hδ2 (lt_of_le_of_lt (hU₁m ζ hζ).1 (by linarith)) hζ.2) (h2.trans hr₀P)
      (by linarith)
  have hres := hS 0 (inner_zero_left _) r₁ hr₁0 hr₁1 _ _ _ _ _ _ hsym hell hAC hBC hqual huc
    hu0 heq hfC hMb
  -- back to `φ_τ`
  have hxr' : ‖x‖ < ρ * r₁ / 2 := lt_of_lt_of_le hxr (min_le_left _ _)
  have hxr0 : ‖x‖ < r₀ := lt_of_lt_of_le hxr (min_le_right _ _)
  exact h.norm_fderiv_fderiv_tangentPhi_le_of_pullback hδ2 τ hres hx (by linarith)
    (by linarith)

end MongeAmpere.HalfDomainPogorelov

end
