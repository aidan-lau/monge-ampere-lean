/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Basic.HessianAlgebra
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Hessians under affine normalization

For `Φ(y) = x₀ + ρ T y` (`normMap`):

* `dist_normMap_le`, `normMap_mem_ball`: `|Φ(y) - Φ(z)| ≤ ρ|T| |y - z|`, `Φ(B₁) ⊆ B₁(x₀)`;
* `hessianMatrix_comp_add_toEuclideanCLM`: `D²[v(x₀ + B ·)] = Bᵀ (D²v) B`;
* `hessianMatrix_comp_normMap`: `D²(v ∘ Φ) = ρ² T (D²v ∘ Φ) T`;
* `adjugate_transpose_mul_mul`: `cof(TXT) = (det T)² T⁻¹ cof(X) T⁻¹`;
* `sum_adjugate_mul_hessianMatrix_comp_normMap`: the linearized operator under `Φ`.
-/

public section

open Matrix Metric
open scoped MatrixOrder RealInnerProductSpace

namespace MongeAmpere

variable {d : ℕ}

set_option hygiene false in
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `D²v(p)(u, w) = ∑_{kl} u_k w_l ∂_kl v(p)`. -/
theorem fderiv_fderiv_apply_eq_sum_hessianMatrix (v : E → ℝ) (p u w : E) :
    fderiv ℝ (fderiv ℝ v) p u w = ∑ k, ∑ l, u k * w l * hessianMatrix v p k l := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr u,
    ← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr w]
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, map_sum, map_smul,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    hessianMatrix, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- The continuous linear automorphism `x ↦ B x` of an invertible matrix `B`. -/
@[expose] noncomputable def matrixCLE (B : Mat) (hB : B.det ≠ 0) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofContinuousLinearMap (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B)
    (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B⁻¹)
    (by rw [← ContinuousLinearMap.mul_def, ← map_mul, mul_nonsing_inv B hB.isUnit, map_one]; rfl)
    (by rw [← ContinuousLinearMap.mul_def, ← map_mul, nonsing_inv_mul B hB.isUnit, map_one]; rfl)

/-- `matrixCLE B hB y = B y`. -/
theorem matrixCLE_apply (B : Mat) (hB : B.det ≠ 0) (y : E) :
    matrixCLE B hB y = toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B y := rfl

/-- **Hessian under a linear change of variables**: for invertible `B`,
`D²[v(x₀ + B ·)](y) = Bᵀ D²v(x₀ + B y) B`. -/
theorem hessianMatrix_comp_add_toEuclideanCLM (B : Mat) (hB : B.det ≠ 0) (v : E → ℝ)
    (x₀ y : E) :
    hessianMatrix (fun w => v (x₀ + toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B w)) y
      = Bᵀ * hessianMatrix v (x₀ + toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B y) * B := by
  ext i j
  have h := hessianMatrix_comp_affine (matrixCLE B hB) v x₀ y i j
  simp only [matrixCLE_apply] at h
  rw [h, fderiv_fderiv_apply_eq_sum_hessianMatrix]
  have hc : ∀ m : Fin d, toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B (EuclideanSpace.single m 1)
      = WithLp.toLp 2 (fun k => B k m) := fun m => by
    apply WithLp.ofLp_injective
    rw [ofLp_toEuclideanCLM]
    ext k
    simp [mulVec, dotProduct]
  simp only [hc, Matrix.mul_apply, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- The normalizing affine map `Φ(y) = x₀ + ρ T y`. -/
@[expose] noncomputable def normMap (x₀ : E) (ρ : ℝ) (T : Mat) (y : E) : E :=
  x₀ + toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (ρ • T) y

/-- `Φ(y) - Φ(z) = ρ T (y - z)`. -/
theorem normMap_sub_normMap (x₀ : E) (ρ : ℝ) (T : Mat) (y z : E) :
    normMap x₀ ρ T y - normMap x₀ ρ T z = ρ • toEuclideanCLM (n := Fin d) (𝕜 := ℝ) T (y - z) := by
  simp only [normMap, map_smul, map_sub, smul_apply, smul_sub]
  abel

/-- `|Φ(y) - Φ(z)| ≤ ρ |T| |y - z|`. -/
theorem dist_normMap_le (x₀ : E) {ρ : ℝ} (hρ : 0 ≤ ρ) (T : Mat) (y z : E) :
    dist (normMap x₀ ρ T y) (normMap x₀ ρ T z)
      ≤ ρ * ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) T‖ * dist y z := by
  rw [dist_eq_norm, dist_eq_norm, normMap_sub_normMap, norm_smul, Real.norm_of_nonneg hρ,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left ((toEuclideanCLM (n := Fin d) (𝕜 := ℝ) T).le_opNorm _) hρ

/-- `Φ(0) = x₀`. -/
theorem normMap_zero (x₀ : E) (ρ : ℝ) (T : Mat) : normMap x₀ ρ T 0 = x₀ := by
  simp [normMap]

/-- **`Φ(B₁) ⊆ B₁(x₀)`** when `ρ |T| ≤ 1`. -/
theorem normMap_mem_ball (x₀ : E) {ρ : ℝ} (hρ : 0 ≤ ρ) {T : Mat}
    (hρT : ρ * ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) T‖ ≤ 1) {y : E} (hy : y ∈ ball (0 : E) 1) :
    normMap x₀ ρ T y ∈ ball x₀ 1 := by
  rw [mem_ball] at hy ⊢
  calc dist (normMap x₀ ρ T y) x₀ = dist (normMap x₀ ρ T y) (normMap x₀ ρ T 0) := by
        rw [normMap_zero]
    _ ≤ ρ * ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) T‖ * dist y 0 := dist_normMap_le x₀ hρ T y 0
    _ < 1 := by
        rcases (mul_nonneg hρ (norm_nonneg (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) T))).eq_or_lt
          with h0 | h0
        · rw [← h0, zero_mul]; norm_num
        · calc ρ * ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) T‖ * dist y 0
              < ρ * ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) T‖ * 1 :=
                mul_lt_mul_of_pos_left hy h0
            _ ≤ 1 := by rw [mul_one]; exact hρT

/-- **`D²(v ∘ Φ)(y) = ρ² T D²v(Φ(y)) T`** for symmetric invertible `T` and `ρ ≠ 0`. -/
theorem hessianMatrix_comp_normMap {T : Mat} (hTs : T.IsSymm) (hT : T.det ≠ 0) {ρ : ℝ}
    (hρ : ρ ≠ 0) (v : E → ℝ) (x₀ y : E) :
    hessianMatrix (fun w => v (normMap x₀ ρ T w)) y
      = ρ ^ 2 • (T * hessianMatrix v (normMap x₀ ρ T y) * T) := by
  have hB : (ρ • T).det ≠ 0 := by
    rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ hρ) hT
  have h := hessianMatrix_comp_add_toEuclideanCLM (ρ • T) hB v x₀ y
  simp only [normMap]
  rw [h, transpose_smul, hTs.eq, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul,
    ← sq]

/-- `A : B = tr(A Bᵀ)`. -/
theorem sum_sum_mul_eq_trace (A B : Mat) : ∑ i, ∑ j, A i j * B i j = (A * Bᵀ).trace := by
  simp [Matrix.trace, Matrix.mul_apply]

/-- `(T⁻¹ A T⁻¹) : (T B T) = A : B` for symmetric invertible `T`. -/
theorem sum_sum_inv_mul_mul_eq {T : Mat} (hTs : T.IsSymm) (hT : T.det ≠ 0) (A B : Mat) :
    ∑ i, ∑ j, (T⁻¹ * A * T⁻¹) i j * (T * B * T) i j = ∑ i, ∑ j, A i j * B i j := by
  rw [sum_sum_mul_eq_trace, sum_sum_mul_eq_trace, transpose_mul, transpose_mul, hTs.eq]
  have hu : IsUnit T.det := hT.isUnit
  calc (T⁻¹ * A * T⁻¹ * (T * (Bᵀ * T))).trace = (T⁻¹ * (A * Bᵀ * T)).trace := by
        congr 1
        rw [show T⁻¹ * A * T⁻¹ * (T * (Bᵀ * T)) = T⁻¹ * A * (T⁻¹ * T) * (Bᵀ * T) by
          simp only [Matrix.mul_assoc], nonsing_inv_mul T hu]
        simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = (A * Bᵀ * T * T⁻¹).trace := Matrix.trace_mul_comm _ _
    _ = (A * Bᵀ).trace := by rw [Matrix.mul_assoc, mul_nonsing_inv T hu, Matrix.mul_one]

/-- `adj T = det T • T⁻¹` for invertible `T`. -/
theorem adjugate_eq_det_smul_inv {T : Mat} (hT : T.det ≠ 0) : T.adjugate = T.det • T⁻¹ := by
  have hu : IsUnit T.det := hT.isUnit
  rw [nonsing_inv_apply T hu, smul_smul, hu.mul_val_inv, one_smul]

/-- **`cof(TXT) = (det T)² T⁻¹ cof(X) T⁻¹`** for symmetric invertible `T` (`cof A = (adj A)ᵀ`). -/
theorem adjugate_transpose_mul_mul {T : Mat} (hTs : T.IsSymm) (hT : T.det ≠ 0) (X : Mat) :
    (T * X * T).adjugateᵀ = T.det ^ 2 • (T⁻¹ * X.adjugateᵀ * T⁻¹) := by
  have hadjT : T.adjugateᵀ = T.adjugate := by rw [adjugate_transpose, hTs.eq]
  rw [adjugate_mul_distrib, adjugate_mul_distrib, transpose_mul, transpose_mul, hadjT,
    adjugate_eq_det_smul_inv hT, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq]

/-- **Non-divergence form under normalization**: with `ã(y) = cof(T X(y) T)` and `ṽ = v ∘ Φ`,
`ã : D²ṽ (y) = ρ² (det T)² cof(X(y)) : D²v(Φ(y))` for symmetric invertible `T`; with
`X = W(Φ ·)`, `a : D²v = f` becomes `ã : D²ṽ = f♯ = ρ² (det T)² f ∘ Φ`. -/
theorem sum_adjugate_mul_hessianMatrix_comp_normMap {T : Mat} (hTs : T.IsSymm)
    (hT : T.det ≠ 0) {ρ : ℝ} (hρ : ρ ≠ 0) (X : Mat) (v : E → ℝ) (x₀ y : E) :
    ∑ i, ∑ j, (T * X * T).adjugateᵀ i j * hessianMatrix (fun w => v (normMap x₀ ρ T w)) y i j
      = ρ ^ 2 * T.det ^ 2 *
        ∑ i, ∑ j, X.adjugateᵀ i j * hessianMatrix v (normMap x₀ ρ T y) i j := by
  rw [adjugate_transpose_mul_mul hTs hT, hessianMatrix_comp_normMap hTs hT hρ]
  have h := sum_sum_inv_mul_mul_eq hTs hT X.adjugateᵀ (hessianMatrix v (normMap x₀ ρ T y))
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

end MongeAmpere
