/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Defs.IsMongeAmpereMeasure
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The Monge–Ampère measure under affine changes

* `isMongeAmpereMeasure_add_affine_iff`: adding an affine function `c + ⟪p, ·⟫` to `u` translates
  every subdifferential by `p`, so it does not change the Monge–Ampère measure.
* `IsMongeAmpereMeasure.const_mul`: `∂(c u)(x) = c • ∂u(x)`, so the measure of `c u` is `c^d μ`.
* `IsMongeAmpereMeasure.comp_affine`: for `T x = A x + b` with `A` invertible,
  `∂(u ∘ T⁻¹)(T x) = (A†)⁻¹' ∂u(x)`, so the measure of `u ∘ T⁻¹` on `T '' Ω` is
  `|det A|⁻¹ • T_* μ`.
* `IsMongeAmpereMeasure.dilate`: the dilation `u_R(y) = R² u(y / R)` on `R • Ω` has measure
  `R^d • (R • ·)_* μ`.
-/

public section

open MeasureTheory Set
open scoped InnerProductSpace Pointwise

namespace MongeAmpere

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-! ### Adding an affine function -/

theorem subdifferential_add_affine (Ω : Set (E d)) (u : (E d) → ℝ) (c : ℝ) (p x : E d) :
    subdifferential Ω (fun y => u y + (c + ⟪p, y⟫_ℝ)) x =
      (fun q => q - p) ⁻¹' subdifferential Ω u x := by
  ext q
  simp only [subdifferential, mem_preimage, mem_ofPred_eq, inner_sub_left, inner_sub_right]
  refine forall₂_congr fun y _ => ?_
  constructor <;> intro h <;> linarith

theorem subdifferentialImage_add_affine (Ω : Set (E d)) (u : (E d) → ℝ) (c : ℝ) (p : E d)
    (A : Set (E d)) :
    subdifferentialImage Ω (fun y => u y + (c + ⟪p, y⟫_ℝ)) A =
      (fun q => q - p) ⁻¹' subdifferentialImage Ω u A := by
  simp only [subdifferentialImage, subdifferential_add_affine, preimage_iUnion₂]

/-- Adding an affine function does not change the Monge–Ampère measure. -/
theorem isMongeAmpereMeasure_add_affine_iff {Ω : Set (E d)} {u : (E d) → ℝ}
    {μ : Measure (E d)} (c : ℝ) (p : E d) :
    IsMongeAmpereMeasure Ω (fun y => u y + (c + ⟪p, y⟫_ℝ)) μ ↔ IsMongeAmpereMeasure Ω u μ := by
  have htr : (fun q : E d => q - p) = (· + -p) := funext fun q => sub_eq_add_neg q p
  simp only [IsMongeAmpereMeasure, subdifferentialImage_add_affine, htr,
    measure_preimage_add_right]

/-! ### Multiplying by a positive constant -/

theorem subdifferential_const_mul (Ω : Set (E d)) (u : (E d) → ℝ) {c : ℝ} (hc : 0 < c)
    (x : E d) : subdifferential Ω (fun y => c * u y) x = c • subdifferential Ω u x := by
  ext q
  rw [mem_smul_set_iff_inv_smul_mem₀ hc.ne']
  simp only [subdifferential, mem_ofPred_eq, inner_smul_left, RCLike.conj_to_real]
  refine forall₂_congr fun y _ => ?_
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hc.le)
    rwa [mul_add, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul, ← mul_assoc,
      inv_mul_cancel₀ hc.ne', one_mul] at this
  · intro h
    have := mul_le_mul_of_nonneg_left h hc.le
    rwa [mul_add, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this

theorem subdifferentialImage_const_mul (Ω : Set (E d)) (u : (E d) → ℝ) {c : ℝ} (hc : 0 < c)
    (A : Set (E d)) :
    subdifferentialImage Ω (fun y => c * u y) A = c • subdifferentialImage Ω u A := by
  simp only [subdifferentialImage, subdifferential_const_mul Ω u hc, smul_set_iUnion₂]

/-- Multiplying `u` by `c > 0` multiplies its Monge–Ampère measure by `c ^ d`. -/
theorem IsMongeAmpereMeasure.const_mul {Ω : Set (E d)} {u : (E d) → ℝ} {μ : Measure (E d)}
    (h : IsMongeAmpereMeasure Ω u μ) {c : ℝ} (hc : 0 < c) :
    IsMongeAmpereMeasure Ω (fun y => c * u y) (ENNReal.ofReal (c ^ d) • μ) := by
  intro A hA hAm
  rw [subdifferentialImage_const_mul Ω u hc, Measure.addHaar_smul, h A hA hAm,
    finrank_euclideanSpace_fin, abs_of_pos (pow_pos hc d), smul_apply, smul_eq_mul]

/-! ### Invertible affine change of variables -/

/-- The adjoint of a linear endomorphism of `ℝ^d` has the same determinant. -/
theorem det_adjoint (A : (E d) →L[ℝ] (E d)) :
    LinearMap.det (A.adjoint : (E d) →ₗ[ℝ] (E d)) = LinearMap.det (A : (E d) →ₗ[ℝ] (E d)) := by
  let v := EuclideanSpace.basisFun (Fin d) ℝ
  rw [← LinearMap.det_toMatrix v.toBasis, ← LinearMap.det_toMatrix v.toBasis,
    ← ContinuousLinearMap.adjoint_toLinearMap, LinearMap.toMatrix_adjoint, Matrix.det_conjTranspose,
    star_trivial]

theorem subdifferential_comp_affine (Ω : Set (E d)) (u : (E d) → ℝ) (A : (E d) ≃L[ℝ] (E d))
    (b x : E d) :
    subdifferential ((fun x => A x + b) '' Ω) (fun y => u (A.symm (y - b))) (A x + b) =
      (A : (E d) →L[ℝ] (E d)).adjoint ⁻¹' subdifferential Ω u x := by
  ext q
  simp only [subdifferential, mem_ofPred_eq, mem_preimage, forall_mem_image,
    add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearEquiv.coe_coe]
  refine forall₂_congr fun y _ => ?_
  rw [add_sub_add_right_eq_sub, ← map_sub]

theorem subdifferentialImage_comp_affine (Ω : Set (E d)) (u : (E d) → ℝ)
    (A : (E d) ≃L[ℝ] (E d)) (b : E d) (S : Set (E d)) :
    subdifferentialImage ((fun x => A x + b) '' Ω) (fun y => u (A.symm (y - b)))
        ((fun x => A x + b) '' S) =
      (A : (E d) →L[ℝ] (E d)).adjoint ⁻¹' subdifferentialImage Ω u S := by
  simp only [subdifferentialImage, biUnion_image, subdifferential_comp_affine, preimage_iUnion₂]

/-- Invertible affine change of variables: if `μ` is the Monge–Ampère measure of `u` in `Ω` and
`T x = A x + b`, then `|det A|⁻¹ • T_* μ` is the Monge–Ampère measure of `u ∘ T⁻¹` in `T '' Ω`. -/
theorem IsMongeAmpereMeasure.comp_affine {Ω : Set (E d)} {u : (E d) → ℝ} {μ : Measure (E d)}
    (h : IsMongeAmpereMeasure Ω u μ) (A : (E d) ≃L[ℝ] (E d)) (b : E d) :
    IsMongeAmpereMeasure ((fun x => A x + b) '' Ω) (fun y => u (A.symm (y - b)))
      (ENNReal.ofReal |LinearMap.det (A : (E d) →ₗ[ℝ] (E d))|⁻¹ •
        μ.map fun x => A x + b) := by
  set T : (E d) → (E d) := fun x => A x + b with hT
  have hTc : Continuous T := by fun_prop
  have hTinj : Function.Injective T := fun x y hxy => A.injective (add_right_cancel hxy)
  intro S' hS' hS'm
  set S := T ⁻¹' S'
  have hS'eq : T '' S = S' := image_preimage_eq_of_subset fun y hy => by
    obtain ⟨x, -, rfl⟩ := hS' hy
    exact mem_range_self x
  have hSΩ : S ⊆ Ω := fun x hx => by
    obtain ⟨y, hy, hyx⟩ := hS' (show T x ∈ S' from hx)
    exact hTinj hyx ▸ hy
  have hSm : MeasurableSet S := hTc.measurable hS'm
  have hdet : LinearMap.det ((A : (E d) →L[ℝ] (E d)).adjoint : (E d) →ₗ[ℝ] (E d)) ≠ 0 := by
    rw [det_adjoint]
    exact (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero
  rw [← hS'eq, subdifferentialImage_comp_affine,
    Measure.addHaar_preimage_continuousLinearMap _ hdet, h S hSΩ hSm, det_adjoint, smul_apply,
    smul_eq_mul, hS'eq,
    Measure.map_apply hTc.measurable hS'm, abs_inv]
  rfl

/-- Dilation: if `μ` is the Monge–Ampère measure of `u` in `Ω` and `R > 0`, then
`R ^ d • (R • ·)_* μ` is the Monge–Ampère measure of `y ↦ R ^ 2 * u (R⁻¹ • y)` in `R • Ω`. -/
theorem IsMongeAmpereMeasure.dilate {Ω : Set (E d)} {u : (E d) → ℝ} {μ : Measure (E d)}
    (h : IsMongeAmpereMeasure Ω u μ) {R : ℝ} (hR : 0 < R) :
    IsMongeAmpereMeasure (R • Ω) (fun y => R ^ 2 * u (R⁻¹ • y))
      (ENNReal.ofReal (R ^ d) • μ.map fun x => R • x) := by
  let A : (E d) ≃L[ℝ] (E d) :=
    LinearEquiv.toContinuousLinearEquiv (LinearEquiv.smulOfNeZero ℝ (E d) R hR.ne')
  have hA : (A : (E d) →ₗ[ℝ] (E d)) = R • LinearMap.id := LinearMap.ext fun _ => rfl
  have hdet : LinearMap.det (A : (E d) →ₗ[ℝ] (E d)) = R ^ d := by
    rw [hA, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin, mul_one]
  have h1 := (h.comp_affine A 0).const_mul (pow_pos hR 2)
  have himg : ((fun x => A x + 0) '' Ω) = R • Ω := by
    simp only [add_zero]
    rfl
  have hfun : (fun y => R ^ 2 * u (A.symm (y - 0))) = fun y => R ^ 2 * u (R⁻¹ • y) := by
    funext y
    rw [sub_zero]
    rfl
  have hmap : (μ.map fun x => A x + 0) = μ.map fun x => R • x := by
    simp only [add_zero]
    rfl
  rw [himg, hfun, hmap, hdet, smul_smul, ← ENNReal.ofReal_mul (by positivity)] at h1
  convert h1 using 3
  rw [abs_of_pos (pow_pos hR d), ← pow_mul, mul_comm 2 d, pow_mul]
  field_simp

end MongeAmpere

end
