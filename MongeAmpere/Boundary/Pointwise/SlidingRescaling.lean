/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.InnerEllipsoidInclusion
public import MongeAmpere.Viscosity.VariableDensity

/-!
# The rescaling of Savin's Lemma 7.4

Source: Savin, arXiv 1101.5436, Lemma 7.4 (pp. 29–30).

With `A_h x = x - x_n ν` (`slide e ν`, `⟪e, ν⟫ = 0`) the map `T_h = h^{1/2} A_h⁻¹` is
`x ↦ √h (x + x_n ν)`; the rescaled domain is `Ω_h = T_h⁻¹ Ω = h^{-1/2} A_h Ω` and the rescaled
function is `u_h(x) = h⁻¹ u(T_h x)`.

* `rescaleMap`, `rescaleEquiv`, `rescDom`, `rescFun`, `tp` (tangential part `x - x_n e`);
* algebra: `slide_rescaleMap`, `inner_rescaleMap`, `tp_rescaleMap`, `norm_rescaleMap_le`;
* topology and convexity of `Ω_h`, `u_h`;
* `detHessianGEFun_resc`, `detHessianLEFun_resc`: `det D²u_h = f ∘ T_h` (viscosity sense), from
  MA's affine invariance (Lemma A(b)), since `det A_h = 1`.
-/

public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryPointwise

open MongeAmpere MongeAmpere.BoundaryLocalization

variable {m : ℕ}

local notation "F" => EuclideanSpace ℝ (Fin (m + 1))

/-- The tangential part `x' = x - x_n e`. -/
@[expose] noncomputable def tp (e x : F) : F := x - ⟪x, e⟫ • e

theorem inner_tp {e : F} (he : ‖e‖ = 1) (x : F) : ⟪tp e x, e⟫ = 0 := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  rw [tp, inner_sub_left, real_inner_smul_left, hee]; ring

theorem norm_tp_le {e : F} (he : ‖e‖ = 1) (x : F) : ‖tp e x‖ ≤ ‖x‖ := by
  have h1 : x = tp e x + ⟪x, e⟫ • e := by rw [tp]; abel
  have h2 := norm_add_sq_real (tp e x) (⟪x, e⟫ • e)
  rw [real_inner_smul_right, inner_tp he, ← h1] at h2
  have h3 := sq_nonneg ‖⟪x, e⟫ • e‖
  have h4 : ‖tp e x‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h4

theorem abs_inner_le_norm {e : F} (he : ‖e‖ = 1) (x : F) : |⟪e, x⟫| ≤ ‖x‖ := by
  have := abs_real_inner_le_norm e x
  rwa [he, one_mul] at this

/-- Savin's `T_h = h^{1/2} A_h⁻¹`: `x ↦ √h (x + x_n ν)`. -/
@[expose] noncomputable def rescaleMap (e ν : F) (h : ℝ) : F →L[ℝ] F :=
  Real.sqrt h • slide e (-ν)

theorem rescaleMap_apply (e ν : F) (h : ℝ) (x : F) :
    rescaleMap e ν h x = Real.sqrt h • (x + ⟪e, x⟫ • ν) := by
  simp [rescaleMap, slide_apply, sub_eq_add_neg]

theorem slide_rescaleMap {e ν : F} (hν : ⟪e, ν⟫ = 0) (h : ℝ) (x : F) :
    slide e ν (rescaleMap e ν h x) = Real.sqrt h • x := by
  rw [rescaleMap, smul_apply, map_smul, slide_neg_slide hν]

theorem inner_rescaleMap {e ν : F} (hν : ⟪e, ν⟫ = 0) (h : ℝ) (x : F) :
    ⟪rescaleMap e ν h x, e⟫ = Real.sqrt h * ⟪x, e⟫ := by
  have hν' : ⟪e, -ν⟫ = 0 := by rw [inner_neg_right, hν, neg_zero]
  rw [rescaleMap, smul_apply, real_inner_smul_left, inner_slide hν']

theorem tp_rescaleMap {e ν : F} (hν : ⟪e, ν⟫ = 0) (h : ℝ) (x : F) :
    tp e (rescaleMap e ν h x) = Real.sqrt h • (tp e x + ⟪x, e⟫ • ν) := by
  rw [tp, inner_rescaleMap hν, rescaleMap_apply, tp, real_inner_comm e x]
  module

theorem norm_rescaleMap_le {e ν : F} (he : ‖e‖ = 1) {h : ℝ} (x : F) :
    ‖rescaleMap e ν h x‖ ≤ Real.sqrt h * (1 + ‖ν‖) * ‖x‖ := by
  rw [rescaleMap_apply, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg h)]
  have h1 : ‖x + ⟪e, x⟫ • ν‖ ≤ ‖x‖ + ‖x‖ * ‖ν‖ := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_inner_le_norm he x) (norm_nonneg _)
  have := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg h)
  linarith

/-- The inverse of `T_h`: `y ↦ h^{-1/2} A_h y`. -/
theorem rescaleMap_inv_left {e ν : F} (hν : ⟪e, ν⟫ = 0) {h : ℝ} (hh : 0 < h) (y : F) :
    rescaleMap e ν h (((Real.sqrt h)⁻¹ • slide e ν) y) = y := by
  have hs : Real.sqrt h ≠ 0 := (Real.sqrt_pos.2 hh).ne'
  rw [rescaleMap, smul_apply, smul_apply, map_smul,
    slide_slide_neg hν, smul_smul, mul_inv_cancel₀ hs, one_smul]

theorem rescaleMap_inv_right {e ν : F} (hν : ⟪e, ν⟫ = 0) {h : ℝ} (hh : 0 < h) (x : F) :
    ((Real.sqrt h)⁻¹ • slide e ν) (rescaleMap e ν h x) = x := by
  have hs : Real.sqrt h ≠ 0 := (Real.sqrt_pos.2 hh).ne'
  rw [smul_apply, slide_rescaleMap hν, smul_smul, inv_mul_cancel₀ hs,
    one_smul]

/-- `T_h` as a continuous linear equivalence. -/
@[expose] noncomputable def rescaleEquiv (e ν : F) (hν : ⟪e, ν⟫ = 0) {h : ℝ} (hh : 0 < h) :
    F ≃L[ℝ] F :=
  ContinuousLinearEquiv.ofContinuousLinearMap (rescaleMap e ν h)
    ((Real.sqrt h)⁻¹ • slide e ν)
    (ContinuousLinearMap.ext (rescaleMap_inv_left hν hh))
    (ContinuousLinearMap.ext (rescaleMap_inv_right hν hh))

theorem rescaleEquiv_apply {e ν : F} (hν : ⟪e, ν⟫ = 0) {h : ℝ} (hh : 0 < h) (x : F) :
    rescaleEquiv e ν hν hh x = rescaleMap e ν h x := rfl

theorem rescaleEquiv_symm_coe {e ν : F} (hν : ⟪e, ν⟫ = 0) {h : ℝ} (hh : 0 < h) :
    ((rescaleEquiv e ν hν hh).symm : F →L[ℝ] F) = (Real.sqrt h)⁻¹ • slide e ν := rfl

/-- The rescaled domain `Ω_h = T_h⁻¹ Ω`. -/
@[expose] noncomputable def rescDom (e ν : F) (h : ℝ) (Ω : Set F) : Set F := rescaleMap e ν h ⁻¹' Ω

/-- The rescaled function `u_h = h⁻¹ u ∘ T_h`. -/
@[expose] noncomputable def rescFun (e ν : F) (h : ℝ) (u : F → ℝ) : F → ℝ :=
  fun x => h⁻¹ * u (rescaleMap e ν h x)

theorem closure_rescDom {e ν : F} (hν : ⟪e, ν⟫ = 0) {h : ℝ} (hh : 0 < h) (Ω : Set F) :
    closure (rescDom e ν h Ω) = rescaleMap e ν h ⁻¹' closure Ω :=
  ((rescaleEquiv e ν hν hh).toHomeomorph.preimage_closure Ω).symm

theorem frontier_rescDom {e ν : F} (hν : ⟪e, ν⟫ = 0) {h : ℝ} (hh : 0 < h) (Ω : Set F) :
    frontier (rescDom e ν h Ω) = rescaleMap e ν h ⁻¹' frontier Ω :=
  ((rescaleEquiv e ν hν hh).toHomeomorph.preimage_frontier Ω).symm

theorem isOpen_rescDom {e ν : F} (h : ℝ) {Ω : Set F} (hΩ : IsOpen Ω) :
    IsOpen (rescDom e ν h Ω) :=
  hΩ.preimage (rescaleMap e ν h).continuous

theorem convex_rescDom {e ν : F} (h : ℝ) {Ω : Set F} (hΩ : Convex ℝ Ω) :
    Convex ℝ (rescDom e ν h Ω) :=
  hΩ.linear_preimage (rescaleMap e ν h : F →ₗ[ℝ] F)

theorem convexOn_rescFun {e ν : F} {h : ℝ} (hh : 0 < h) {s : Set F} {u : F → ℝ}
    (hu : ConvexOn ℝ s u) : ConvexOn ℝ (rescaleMap e ν h ⁻¹' s) (rescFun e ν h u) := by
  have h1 := (hu.comp_linearMap (rescaleMap e ν h : F →ₗ[ℝ] F)).smul (inv_nonneg.2 hh.le)
  exact h1

theorem continuousOn_rescFun {e ν : F} {h : ℝ} {s : Set F} {u : F → ℝ}
    (hu : ContinuousOn u s) : ContinuousOn (rescFun e ν h u) (rescaleMap e ν h ⁻¹' s) :=
  continuousOn_const.mul (hu.comp (rescaleMap e ν h).continuous.continuousOn
    (mapsTo_preimage _ _))

/-- `c^n (det A)^{-2} = 1` for `A = T_h⁻¹`, `c = h⁻¹`. -/
theorem resc_det_factor {e ν : F} (hν : ⟪e, ν⟫ = 0) {h : ℝ} (hh : 0 < h) :
    (h⁻¹) ^ (m + 1) *
      (((rescaleEquiv e ν hν hh).symm : F →L[ℝ] F).det ^ 2)⁻¹ = 1 := by
  rw [rescaleEquiv_symm_coe, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
    LinearMap.det_smul, finrank_euclideanSpace_fin, ← ContinuousLinearMap.det, det_slide hν,
    mul_one, ← pow_mul, mul_comm (m + 1) 2, pow_mul, inv_pow (Real.sqrt h) 2,
    Real.sq_sqrt hh.le]
  have : (h⁻¹) ^ (m + 1) ≠ 0 := pow_ne_zero _ (inv_ne_zero hh.ne')
  exact mul_inv_cancel₀ this

theorem image_rescaleEquiv_symm {e ν : F} (hν : ⟪e, ν⟫ = 0) {h : ℝ} (hh : 0 < h) (Ω : Set F) :
    (fun x => (rescaleEquiv e ν hν hh).symm x + 0) '' Ω = rescDom e ν h Ω := by
  simp only [add_zero]
  rw [ContinuousLinearEquiv.image_eq_preimage_symm]
  rfl

/-- **`det D²u_h ≥ f ∘ T_h`** in `Ω_h` (viscosity sense). -/
theorem detHessianGEFun_resc {e ν : F} (hν : ⟪e, ν⟫ = 0) {h : ℝ} (hh : 0 < h) {Ω : Set F}
    {u f : F → ℝ} (H : MongeAmpere.DetHessianGEFun Ω u f) :
    MongeAmpere.DetHessianGEFun (rescDom e ν h Ω) (rescFun e ν h u)
      (fun x => f (rescaleMap e ν h x)) := by
  have key := MongeAmpere.detHessianGEFun_affine_image H (rescaleEquiv e ν hν hh).symm 0 0 0
    (inv_pos.2 hh)
  rw [image_rescaleEquiv_symm hν hh] at key
  have e1 : (fun X => h⁻¹ * u ((rescaleEquiv e ν hν hh).symm.symm (X - 0)) + (⟪(0 : F), X⟫ + 0))
      = rescFun e ν h u := by
    funext X; simp [rescFun, rescaleEquiv_apply]
  have e2 : (fun X => (h⁻¹) ^ (m + 1) *
      (((rescaleEquiv e ν hν hh).symm : F →L[ℝ] F).det ^ 2)⁻¹ *
        f ((rescaleEquiv e ν hν hh).symm.symm (X - 0))) = fun x => f (rescaleMap e ν h x) := by
    funext X; rw [resc_det_factor hν hh]; simp [rescaleEquiv_apply]
  rw [e1, e2] at key
  exact key

/-- **`det D²u_h ≤ f ∘ T_h`** in `Ω_h` (viscosity sense). -/
theorem detHessianLEFun_resc {e ν : F} (hν : ⟪e, ν⟫ = 0) {h : ℝ} (hh : 0 < h) {Ω : Set F}
    {u f : F → ℝ} (H : MongeAmpere.DetHessianLEFun Ω u f) :
    MongeAmpere.DetHessianLEFun (rescDom e ν h Ω) (rescFun e ν h u)
      (fun x => f (rescaleMap e ν h x)) := by
  have key := MongeAmpere.detHessianLEFun_affine_image H (rescaleEquiv e ν hν hh).symm 0 0 0
    (inv_pos.2 hh)
  rw [image_rescaleEquiv_symm hν hh] at key
  have e1 : (fun X => h⁻¹ * u ((rescaleEquiv e ν hν hh).symm.symm (X - 0)) + (⟪(0 : F), X⟫ + 0))
      = rescFun e ν h u := by
    funext X; simp [rescFun, rescaleEquiv_apply]
  have e2 : (fun X => (h⁻¹) ^ (m + 1) *
      (((rescaleEquiv e ν hν hh).symm : F →L[ℝ] F).det ^ 2)⁻¹ *
        f ((rescaleEquiv e ν hν hh).symm.symm (X - 0))) = fun x => f (rescaleMap e ν h x) := by
    funext X; rw [resc_det_factor hν hh]; simp [rescaleEquiv_apply]
  rw [e1, e2] at key
  exact key

/-- Constant lower bound `det D²u_h ≥ λ`. -/
theorem detHessianGE_resc {e ν : F} (hν : ⟪e, ν⟫ = 0) {h : ℝ} (hh : 0 < h) {Ω : Set F}
    {u : F → ℝ} {lam : ℝ} (H : DetHessianGE Ω u lam) :
    DetHessianGE (rescDom e ν h Ω) (rescFun e ν h u) lam :=
  detHessianGEFun_resc (f := fun _ => lam) hν hh H

/-- Constant upper bound `det D²u_h ≤ Λ`. -/
theorem detHessianLE_resc {e ν : F} (hν : ⟪e, ν⟫ = 0) {h : ℝ} (hh : 0 < h) {Ω : Set F}
    {u : F → ℝ} {Lam : ℝ} (H : DetHessianLE Ω u Lam) :
    DetHessianLE (rescDom e ν h Ω) (rescFun e ν h u) Lam :=
  detHessianLEFun_resc (f := fun _ => Lam) hν hh H

end MongeAmpere.BoundaryPointwise

end
