/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Section.JohnNormalization
public import MongeAmpere.Basic.AffineNormalization

/-!
# Covariance of `D²`, `det D²` and `L_u` under the John map

The covariance part of the section normalization; no premises. For `Φ z = c + A z` with `A`
symmetric and invertible (a John map, `IsJohnNormalization.isSymm`):

* `hessianMatrix_comp_johnMap`: `D²(v ∘ Φ)(z) = A D²v(Φ z) A`;
* `hessianMatrix_normalizedFn`, `det_hessianMatrix_normalizedFn`: for the normalized function
  `Ŵ = t⁻¹ (u - ℓ_{x,t}) ∘ Φ`, `D²Ŵ(z) = t⁻¹ A D²u(Φ z) A` and
  `det D²Ŵ(z) = t^{-d} (det A)² det D²u(Φ z)`;
* `contDiffOn_normalizedFn`, `contDiffOn_comp_johnMap`, `fderiv_comp_johnMap`: regularity;
* **`L_u` covariance** (`sum_adjugate_mul_hessianMatrix_comp_johnMap`,
  `sum_adjugate_hessianMatrix_normalizedFn`): with `L_u v = (cof D²u)ᵀ : D²v`,
  `L_Ŵ (v ∘ Φ)(z) = κ L_u v(Φ z)`, `κ = t^{-(d-1)} (det A)² > 0` (`covarianceFactor_pos`).

The matrix identity `cof(A X A) = (det A)² A⁻¹ cof(X) A⁻¹` and the Hessian change of variables
are reused from `Basic/AffineNormalization.lean` (`sum_adjugate_mul_hessianMatrix_comp_normMap`,
`hessianMatrix_comp_normMap`) with `ρ = 1`, `normMap c 1 A = Φ`.
-/

public section

open Set Matrix
open scoped InnerProductSpace

namespace MongeAmpere.SectionGeometry

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

set_option hygiene false in
local notation "toE" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)

/-- `normMap c 1 A` (of `Basic/AffineNormalization.lean`) is the John map. -/
theorem normMap_one_eq_johnMap (c : E) (A : Mat) : normMap c 1 A = johnMap c A :=
  funext fun z => by simp [normMap, johnMap_apply]

/-- **Hessian under the John map**: `D²(v ∘ Φ)(z) = A D²v(Φ z) A` for symmetric invertible `A`. -/
theorem hessianMatrix_comp_johnMap {A : Mat} (hAs : A.IsSymm) (hA : A.det ≠ 0) (c : E)
    (v : E → ℝ) (z : E) :
    hessianMatrix (fun w => v (johnMap c A w)) z = A * hessianMatrix v (johnMap c A z) * A := by
  have h := hessianMatrix_comp_normMap hAs hA one_ne_zero v c z
  rw [normMap_one_eq_johnMap, one_pow, one_smul] at h
  exact h

/-- The chain rule for the John map. -/
theorem fderiv_comp_johnMap (c : E) (A : Mat) {v : E → ℝ} {z : E}
    (hv : DifferentiableAt ℝ v (johnMap c A z)) :
    fderiv ℝ (fun w => v (johnMap c A w)) z = (fderiv ℝ v (johnMap c A z)).comp (toE A) :=
  (hv.hasFDerivAt.comp z (hasFDerivAt_johnMap c A z)).fderiv

/-- `v ∘ Φ` is `Cⁿ` on `Φ⁻¹(S)` when `v` is `Cⁿ` on `S`. -/
theorem contDiffOn_comp_johnMap {n : WithTop ℕ∞} {v : E → ℝ} {S : Set E}
    (hv : ContDiffOn ℝ n v S) (c : E) (A : Mat) :
    ContDiffOn ℝ n (fun w => v (johnMap c A w)) (johnMap c A ⁻¹' S) :=
  hv.comp (contDiff_johnMap c A).contDiffOn fun _ hz => hz

/-- `Ŵ` is `Cⁿ` on `Φ⁻¹(Ω)` when `u` is `Cⁿ` on `Ω`. -/
theorem contDiffOn_normalizedFn {n : WithTop ℕ∞} {Ω : Set E} {u : E → ℝ}
    (hu : ContDiffOn ℝ n u Ω) (x : E) (t : ℝ) (c : E) (A : Mat) :
    ContDiffOn ℝ n (normalizedFn u x t c A) (johnMap c A ⁻¹' Ω) := by
  rw [normalizedFn_eq_comp]
  refine ContDiffOn.comp (t := Ω) ?_ (contDiff_johnMap c A).contDiffOn fun _ hz => hz
  exact contDiffOn_const.mul (hu.sub (ContDiff.contDiffOn (by fun_prop)))

/-- The section affine function has zero Hessian. -/
theorem hessianMatrix_sectionAffine (u : E → ℝ) (x : E) (t : ℝ) (y : E) :
    hessianMatrix (fun y => u x + fderiv ℝ u x (y - x) + t) y = 0 := by
  have h : (fun y => u x + fderiv ℝ u x (y - x) + t) =
      fun y => fderiv ℝ u x y + (u x - fderiv ℝ u x x + t) := by
    funext y; rw [map_sub]; ring
  rw [h]
  exact hessianMatrix_affine _ _ _

/-- **Hessian of the normalized function**: `D²Ŵ(z) = t⁻¹ A D²u(Φ z) A`. -/
theorem hessianMatrix_normalizedFn {Ω : Set E} {u : E → ℝ} (hΩ : IsOpen Ω)
    (hu2 : ContDiffOn ℝ 2 u Ω) (x : E) (t : ℝ) (c : E) {A : Mat} (hAs : A.IsSymm)
    (hA : A.det ≠ 0) {z : E} (hz : johnMap c A z ∈ Ω) :
    hessianMatrix (normalizedFn u x t c A) z = t⁻¹ • (A * hessianMatrix u (johnMap c A z) * A) := by
  set F : E → ℝ := fun y => t⁻¹ * u y + (-t⁻¹) * (u x + fderiv ℝ u x (y - x) + t) with hFdef
  have hW : normalizedFn u x t c A = fun w => F (johnMap c A w) := by
    funext w; simp only [normalizedFn, F]; ring
  rw [hW, hessianMatrix_comp_johnMap hAs hA]
  have hu2' : ContDiffAt ℝ 2 u (johnMap c A z) := hu2.contDiffAt (hΩ.mem_nhds hz)
  have hℓ : ContDiffAt ℝ 2 (fun y => u x + fderiv ℝ u x (y - x) + t) (johnMap c A z) := by
    fun_prop
  have hF : hessianMatrix F (johnMap c A z) = t⁻¹ • hessianMatrix u (johnMap c A z) := by
    rw [hFdef, hessianMatrix_lineComb hu2' hℓ t⁻¹ (-t⁻¹), hessianMatrix_sectionAffine, smul_zero,
      add_zero]
  rw [hF, Matrix.mul_smul, Matrix.smul_mul]

/-- **Determinant of the normalized Hessian**: `det D²Ŵ(z) = t^{-d} (det A)² det D²u(Φ z)`. -/
theorem det_hessianMatrix_normalizedFn {Ω : Set E} {u : E → ℝ} (hΩ : IsOpen Ω)
    (hu2 : ContDiffOn ℝ 2 u Ω) (x : E) (t : ℝ) (c : E) {A : Mat} (hAs : A.IsSymm)
    (hA : A.det ≠ 0) {z : E} (hz : johnMap c A z ∈ Ω) :
    (hessianMatrix (normalizedFn u x t c A) z).det =
      t⁻¹ ^ d * A.det ^ 2 * (hessianMatrix u (johnMap c A z)).det := by
  rw [hessianMatrix_normalizedFn hΩ hu2 x t c hAs hA hz, Matrix.det_smul, Matrix.det_mul,
    Matrix.det_mul, Fintype.card_fin]
  ring

/-- **`L_u` covariance, matrix form**: for symmetric invertible `A` and any `X`,
`(cof(A X A))ᵀ : D²(v ∘ Φ)(z) = (det A)² (cof X)ᵀ : D²v(Φ z)`. -/
theorem sum_adjugate_mul_hessianMatrix_comp_johnMap {A : Mat} (hAs : A.IsSymm) (hA : A.det ≠ 0)
    (c : E) (X : Mat) (v : E → ℝ) (z : E) :
    ∑ i, ∑ j, (A * X * A).adjugateᵀ i j * hessianMatrix (fun w => v (johnMap c A w)) z i j =
      A.det ^ 2 * ∑ i, ∑ j, X.adjugateᵀ i j * hessianMatrix v (johnMap c A z) i j := by
  have h := sum_adjugate_mul_hessianMatrix_comp_normMap hAs hA one_ne_zero X v c z
  rw [normMap_one_eq_johnMap, one_pow, one_mul] at h
  exact h

/-- The covariance factor `κ = t^{-(d-1)} (det A)²` is positive. -/
theorem covarianceFactor_pos {t : ℝ} (ht : 0 < t) {A : Mat} (hA : A.det ≠ 0) :
    0 < t⁻¹ ^ (d - 1) * A.det ^ 2 :=
  mul_pos (pow_pos (inv_pos.2 ht) _) (pow_pos (abs_pos.2 hA) 2 |>.trans_eq (sq_abs _))

/-- **`L_u` covariance for the normalized function**: for `ṽ = v ∘ Φ`,
`L_Ŵ ṽ(z) = t^{-(d-1)} (det A)² L_u v(Φ z)`, where `L_u v = (cof D²u)ᵀ : D²v`. -/
theorem sum_adjugate_hessianMatrix_normalizedFn {Ω : Set E} {u : E → ℝ} (hΩ : IsOpen Ω)
    (hu2 : ContDiffOn ℝ 2 u Ω) (x : E) (t : ℝ) (c : E) {A : Mat} (hAs : A.IsSymm)
    (hA : A.det ≠ 0) {z : E} (hz : johnMap c A z ∈ Ω) (v : E → ℝ) :
    ∑ i, ∑ j, (hessianMatrix (normalizedFn u x t c A) z).adjugateᵀ i j *
        hessianMatrix (fun w => v (johnMap c A w)) z i j =
      t⁻¹ ^ (d - 1) * A.det ^ 2 *
        ∑ i, ∑ j, (hessianMatrix u (johnMap c A z)).adjugateᵀ i j *
          hessianMatrix v (johnMap c A z) i j := by
  rw [hessianMatrix_normalizedFn hΩ hu2 x t c hAs hA hz, Matrix.adjugate_smul,
    Matrix.transpose_smul, Fintype.card_fin, mul_assoc (t⁻¹ ^ (d - 1) : ℝ),
    ← sum_adjugate_mul_hessianMatrix_comp_johnMap hAs hA c _ v z, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  ring

end MongeAmpere.SectionGeometry

end
