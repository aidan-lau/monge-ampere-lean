/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.SavinSetting
public import MongeAmpere.Viscosity.ClassicalSolution
public import Mathlib.Analysis.Convex.Mul

/-!
# Quadratic barriers for Savin's Proposition 4.1

Source: O. Savin, JAMS 26 (2013), arXiv 1101.5436, proof of Proposition 4.1 (p. 10–12). All
barriers of that proof are quadratic polynomials `w x = κ/2 |L x|² + ⟪p, x⟫ + a` with `L` a linear
equivalence; their Monge–Ampère determinant is `κⁿ (det L)²` (`detHessianGE_quadBarrier`, from
the library's `lem:A`, `DetHessianGE.affine_image`). The comparison is Savin's Prop. 2.2
(`BoundaryViscosity.le_of_detHessianGE_of_detHessianLE`) with `u` continuous on `Ω̄`.

## Main results

* `quadBarrier`, `detHessianGE_quadBarrier`, `convexOn_quadBarrier`.
* `SavinSetting.le_of_barrier`: comparison on an open convex `U ⊆ Ω`.
* `SavinSetting.le_on_secOpen`: comparison on `S_h ∩ Ω`, boundary condition split into
  `w ≤ h` and `w ≤ u` on `∂Ω` ([S] p. 11, 12).
* `SavinSetting.norm_sq_le_add_mul_inner`: [S] (4.1), the lower barrier
  `v = μ/2 (|x|² + (t² - 1) x_n²) - C₁ x_n`, giving `μ/2 |x|² ≤ u x + C₁ x_n` on `Ω̄`
  (`C₁ = c41 n ρ μ Lam`). With the global lower separation the barrier works in all of `Ω`.
-/

public section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryLocalization

open MongeAmpere

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The quadratic barrier `x ↦ κ/2 |L x|² + ⟪p, x⟫ + a`. -/
@[expose] noncomputable def quadBarrier (L : E ≃L[ℝ] E) (κ : ℝ) (p : E) (a : ℝ) (x : E) : ℝ :=
  κ / 2 * ‖L x‖ ^ 2 + ⟪p, x⟫ + a

theorem quadBarrier_def (L : E ≃L[ℝ] E) (κ : ℝ) (p : E) (a : ℝ) (x : E) :
    quadBarrier L κ p a x = κ / 2 * ‖L x‖ ^ 2 + ⟪p, x⟫ + a := rfl

theorem continuous_quadBarrier (L : E ≃L[ℝ] E) (κ : ℝ) (p : E) (a : ℝ) :
    Continuous (quadBarrier L κ p a) := by
  unfold quadBarrier; fun_prop

/-- `½|y|²` has `det D² ≥ 1` on `ℝⁿ`. -/
theorem detHessianGE_half_sq :
    DetHessianGE (univ : Set E)
      (fun x : E => 1 / 2 * ‖x - 0‖ ^ 2 + ⟪(0 : E), x⟫ + 0) 1 := by
  refine MongeAmpere.detHessianGE_of_classical isOpen_univ
    (contDiff_quadratic 1 0 0 0).contDiffOn ?_ fun x _ => ?_
  · have h := convexOn_of_hessian_nonneg (n := n) (s := univ)
      (φ := fun x => 1 / 2 * ‖x - 0‖ ^ 2 + ⟪(0 : E), x⟫ + 0) isOpen_univ convex_univ
      (contDiff_quadratic 1 0 0 0).contDiffOn fun y _ v => by
        rw [hessian_quadratic]
        simp only [one_smul, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
        positivity
    exact h
  · rw [hessian_quadratic, one_smul]
    simp [ContinuousLinearMap.det, LinearMap.det_id]

/-- **Determinant of the quadratic barrier**: `det D²(κ/2 |L x|² + ⟪p, x⟫ + a) ≥ κⁿ (det L)²`
in the viscosity sense on every open set. -/
theorem detHessianGE_quadBarrier (L : E ≃L[ℝ] E) {κ : ℝ} (hκ : 0 < κ) (p : E) (a : ℝ)
    {U : Set E} (hU : IsOpen U) :
    DetHessianGE U (quadBarrier L κ p a) (κ ^ n * (L : E →L[ℝ] E).det ^ 2) := by
  have key := (detHessianGE_half_sq (n := n)).affine_image L.symm 0 p a hκ
  have himg : (fun x => L.symm x + 0) '' (univ : Set E) = univ := by
    simp
  rw [himg, ContinuousLinearEquiv.det_coe_symm] at key
  have hfun : (fun X => κ * (1 / 2 * ‖L.symm.symm (X - 0) - 0‖ ^ 2 + ⟪(0 : E), L.symm.symm
      (X - 0)⟫ + 0) + (⟪p, X⟫ + a)) = quadBarrier L κ p a := by
    funext X
    simp only [ContinuousLinearEquiv.symm_symm, sub_zero, inner_zero_left, add_zero,
      quadBarrier_def]
    ring
  rw [hfun] at key
  have hc : 1 * κ ^ n / (L : E →L[ℝ] E).det⁻¹ ^ 2 = κ ^ n * (L : E →L[ℝ] E).det ^ 2 := by
    rw [inv_pow, div_inv_eq_mul, one_mul]
  rw [hc] at key
  exact key.mono hU (subset_univ U)

/-- The quadratic barrier is convex (`κ ≥ 0`). -/
theorem convexOn_quadBarrier (L : E ≃L[ℝ] E) {κ : ℝ} (hκ : 0 ≤ κ) (p : E) (a : ℝ) :
    ConvexOn ℝ univ (quadBarrier L κ p a) := by
  have h1 : ConvexOn ℝ (univ : Set E) (fun x => ‖x‖ ^ 2) := by
    have := (convexOn_norm (convex_univ : Convex ℝ (univ : Set E))).pow
      (fun x _ => norm_nonneg x) 2
    simpa [Pi.pow_def] using this
  have h2 : ConvexOn ℝ (univ : Set E) (fun x => ‖L x‖ ^ 2) := by
    have := h1.comp_linearMap ((L : E →L[ℝ] E) : E →ₗ[ℝ] E)
    exact this
  have h3 : ConvexOn ℝ (univ : Set E) (fun x => κ / 2 * ‖L x‖ ^ 2) := by
    have := h2.smul (by positivity : (0 : ℝ) ≤ κ / 2)
    simpa [smul_eq_mul] using this
  have h4 : ConvexOn ℝ (univ : Set E) (fun x => ⟪p, x⟫) :=
    ((innerSL ℝ p : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ).convexOn convex_univ |>.congr fun x _ => by
      simp
  exact ((h3.add h4).add_const a).congr fun x _ => by simp [quadBarrier]

variable {ρ μ lam Lam : ℝ} {e : EuclideanSpace ℝ (Fin n)}
  {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → ℝ}

/-- **Comparison with a barrier** (Prop. 2.2) on an open convex `U ⊆ Ω`: a convex continuous `w`
with `det D²w ≥ a ≥ Λ`, `w ≤ u` on `∂U`, lies below `u` in `U`. -/
theorem SavinSetting.le_of_barrier [NeZero n] (hS : SavinSetting ρ μ lam Lam e Ω u) {U : Set E}
    (hUo : IsOpen U) (hUc : Convex ℝ U) (hUΩ : U ⊆ Ω) {w : E → ℝ} {a : ℝ}
    (hw : ConvexOn ℝ U w) (hwc : Continuous w) (hwGE : DetHessianGE U w a) (ha : Lam ≤ a)
    (ha0 : 0 < a) (hbd : ∀ z ∈ frontier U, w z ≤ u z) : ∀ x ∈ U, w x ≤ u x :=
  BoundaryViscosity.le_of_detHessianGE_of_detHessianLE hUo hUc (hS.isBounded.subset hUΩ) hw
    (hS.convexOn.subset (hUΩ.trans subset_closure) hUc) ha0 ha hwGE (hS.detLE.mono hUo hUΩ)
    (BoundaryViscosity.bdryLE_of_continuousOn_of_le hwc.continuousOn
      (hS.continuousOn.mono (closure_mono hUΩ)) hbd)

/-- **Comparison on `S_h ∩ Ω`** ([S] p. 11–12): it suffices that `w ≤ h` on the closure of
`S_h ∩ Ω` and `w ≤ u` on its part in `∂Ω`. -/
theorem SavinSetting.le_on_secOpen [NeZero n] (hS : SavinSetting ρ μ lam Lam e Ω u) {h : ℝ} {w : E → ℝ}
    {a : ℝ} (hw : ConvexOn ℝ univ w) (hwc : Continuous w)
    (hwGE : DetHessianGE (secOpen Ω u h) w a) (ha : Lam ≤ a) (ha0 : 0 < a)
    (htop : ∀ x ∈ closure (secOpen Ω u h), w x ≤ h)
    (hbot : ∀ x ∈ frontier Ω, x ∈ closure (secOpen Ω u h) → w x ≤ u x) :
    ∀ x ∈ secOpen Ω u h, w x ≤ u x := by
  refine hS.le_of_barrier (hS.isOpen_secOpen h) (hS.convex_secOpen h) (fun _ hx => hx.1)
    (hw.subset (subset_univ _) (hS.convex_secOpen h)) hwc hwGE ha ha0 fun z hz => ?_
  have hzcl : z ∈ closure (secOpen Ω u h) := frontier_subset_closure hz
  by_cases hzΩ : z ∈ Ω
  · have hzU : z ∉ secOpen Ω u h := by
      rw [(hS.isOpen_secOpen h).frontier_eq] at hz; exact hz.2
    have : h ≤ u z := by
      by_contra hlt
      exact hzU ⟨hzΩ, lt_of_not_ge hlt⟩
    exact (htop z hzcl).trans this
  · refine hbot z ?_ hzcl
    rw [hS.isOpen.frontier_eq]
    exact ⟨hS.closure_secOpen_subset hzcl, hzΩ⟩

/-! ### The barrier (4.1) -/

/-- The axial factor `t₁ = max 1 (Λ / μⁿ)` of the barrier (4.1). -/
@[expose] noncomputable def t41 (n : ℕ) (μ Lam : ℝ) : ℝ := max 1 (Lam / μ ^ n)

/-- The slope `C₁ = μ t₁² / (2ρ)` of the barrier (4.1). -/
@[expose] noncomputable def c41 (n : ℕ) (ρ μ Lam : ℝ) : ℝ := μ * t41 n μ Lam ^ 2 / (2 * ρ)

theorem one_le_t41 (n : ℕ) (μ Lam : ℝ) : 1 ≤ t41 n μ Lam := le_max_left _ _

theorem c41_pos {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (Lam : ℝ) : 0 < c41 n ρ μ Lam := by
  have := one_le_t41 n μ Lam
  unfold c41; positivity

/-- **[S] (4.1)**: the lower barrier `v = μ/2 (|x|² + (t₁² - 1) x_n²) - C₁ x_n` gives
`μ/2 |x|² ≤ u x + C₁ x_n` on `Ω̄`. -/
theorem SavinSetting.norm_sq_le_add_mul_inner [NeZero n] (hS : SavinSetting ρ μ lam Lam e Ω u)
    {x : E}
    (hx : x ∈ closure Ω) : μ / 2 * ‖x‖ ^ 2 ≤ u x + c41 n ρ μ Lam * ⟪x, e⟫ := by
  set t := t41 n μ Lam
  have ht1 : 1 ≤ t := one_le_t41 n μ Lam
  have ht0 : t ≠ 0 := by linarith
  set C₁ := c41 n ρ μ Lam
  have hμ := hS.mu_pos
  have hρ := hS.rho_pos
  set L := axialEquiv e hS.norm_e t ht0
  set v := quadBarrier L μ (-C₁ • e) 0
  have hv : ∀ y, v y = μ / 2 * (‖y‖ ^ 2 + (t ^ 2 - 1) * ⟪y, e⟫ ^ 2) - C₁ * ⟪y, e⟫ := by
    intro y
    simp only [v, quadBarrier_def, L, axialEquiv_apply, norm_sq_axial hS.norm_e,
      inner_smul_left, inner_neg_left, RCLike.conj_to_real, real_inner_comm y e]
    ring
  -- determinant `μⁿ t² ≥ Λ`
  have hdetL : (L : E →L[ℝ] E).det = t := det_axial hS.norm_e t
  have hLam : Lam ≤ μ ^ n * (L : E →L[ℝ] E).det ^ 2 := by
    rw [hdetL]
    have h1 : Lam / μ ^ n ≤ t := le_max_right _ _
    have h2 : t ≤ t ^ 2 := by nlinarith
    have hμn : 0 < μ ^ n := pow_pos hμ n
    rw [div_le_iff₀ hμn] at h1
    nlinarith
  have hpos : 0 < μ ^ n * (L : E →L[ℝ] E).det ^ 2 := by
    rw [hdetL]; have := pow_pos hμ n; positivity
  have hΩ : ∀ y ∈ Ω, v y ≤ u y := by
    refine hS.le_of_barrier hS.isOpen hS.convex subset_rfl
      ((convexOn_quadBarrier L hμ.le _ _).subset (subset_univ _) hS.convex)
      (continuous_quadBarrier L μ _ 0) (detHessianGE_quadBarrier L hμ _ 0 hS.isOpen) hLam hpos
      fun z hz => ?_
    have hzc := frontier_subset_closure hz
    have hzn := hS.inner_nonneg_of_mem_closure hzc
    have hzb : ⟪z, e⟫ ≤ 1 / ρ := (hS.inner_le_norm z).trans (hS.norm_le_of_mem_closure hzc)
    have hsep := hS.sep_lower z hz
    have hzb' : ⟪z, e⟫ * ρ ≤ 1 := by rwa [le_div_iff₀ hρ] at hzb
    have hsq : ⟪z, e⟫ ^ 2 * ρ ≤ ⟪z, e⟫ := by nlinarith
    have hC : C₁ * ρ = μ / 2 * t ^ 2 := by
      show c41 n ρ μ Lam * ρ = μ / 2 * t41 n μ Lam ^ 2
      unfold c41; field_simp
    have key : μ / 2 * t ^ 2 * ⟪z, e⟫ ^ 2 ≤ C₁ * ⟪z, e⟫ := by
      have h1 : μ / 2 * t ^ 2 * (⟪z, e⟫ ^ 2 * ρ) ≤ μ / 2 * t ^ 2 * ⟪z, e⟫ :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      have h2 : C₁ * ⟪z, e⟫ * ρ = μ / 2 * t ^ 2 * ⟪z, e⟫ := by
        rw [mul_right_comm, hC]
      have h3 : (μ / 2 * t ^ 2 * ⟪z, e⟫ ^ 2) * ρ ≤ (C₁ * ⟪z, e⟫) * ρ := by
        rw [h2]; linarith
      exact le_of_mul_le_mul_right h3 hρ
    have h4 : 0 ≤ μ * ‖z‖ ^ 2 := by positivity
    have h5 : 0 ≤ μ * ⟪z, e⟫ ^ 2 := by positivity
    rw [hv]
    nlinarith
  have hcl : v x ≤ u x :=
    ContinuousWithinAt.closure_le hx (continuous_quadBarrier L μ _ 0).continuousWithinAt
      (hS.continuousWithinAt subset_closure hx) hΩ
  rw [hv] at hcl
  have : 0 ≤ (t ^ 2 - 1) * ⟪x, e⟫ ^ 2 := by
    have : 1 ≤ t ^ 2 := by nlinarith
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have := mul_nonneg hμ.le this
  nlinarith

/-- (4.1) on `S_h`: `|x|² ≤ (2/μ)(h + C₁ x_n)` for `x ∈ Ω̄` with `u x ≤ h`. -/
theorem SavinSetting.norm_sq_le_of_le [NeZero n] (hS : SavinSetting ρ μ lam Lam e Ω u) {x : E}
    (hx : x ∈ closure Ω) {h : ℝ} (hux : u x ≤ h) :
    μ * ‖x‖ ^ 2 ≤ 2 * (h + c41 n ρ μ Lam * ⟪x, e⟫) := by
  have := hS.norm_sq_le_add_mul_inner hx
  linarith

end MongeAmpere.BoundaryLocalization

end
