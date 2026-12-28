/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Polar decomposition for images of balls

Part of the proof of John's theorem. For an invertible real matrix `S`, the symmetric
positive definite `A = (S Sᵀ)^{1/2}` satisfies `S = A U` with `U = A⁻¹ S` orthogonal, so
`S(B_r) = A(B_r)` for open and closed balls centred at `0` (`exists_posDef_image_ball_eq`).
-/

@[expose] public section

open Set Metric
open scoped RealInnerProductSpace MatrixOrder

namespace MongeAmpere

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

set_option hygiene false in
local notation "toE" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)

/-- A real matrix with `Uᵀ U = 1` acts isometrically on `ℝ^d`. -/
theorem norm_toEuclideanCLM_of_conjTranspose_mul_self {U : Mat} (hU : U.conjTranspose * U = 1)
    (z : E) : ‖toE U z‖ = ‖z‖ := by
  have e : toE U.conjTranspose (toE U z) = z := by
    change (toE U.conjTranspose * toE U) z = z
    rw [← map_mul, hU, map_one]
    rfl
  have h : ⟪toE U z, toE U z⟫ = ⟪z, z⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, Matrix.star_eq_conjTranspose, e]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- **Polar decomposition.** For `det S ≠ 0` there are `A` symmetric positive definite and `U`
with `Uᵀ U = U Uᵀ = 1` and `S = A U`. -/
theorem exists_posDef_mul_orthogonal {S : Mat} (hS : S.det ≠ 0) :
    ∃ A U : Mat, A.PosDef ∧ U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1 ∧ S = A * U := by
  set P : Mat := S * S.conjTranspose
  have hP : P.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose S
  set A : Mat := CFC.sqrt P
  have hAA : A * A = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  have hApsd : A.PosSemidef := by
    have h := CFC.sqrt_nonneg P
    rw [Matrix.le_iff, sub_zero] at h
    exact h
  have hAh : A.conjTranspose = A := hApsd.isHermitian
  have hSh : S.conjTranspose.det ≠ 0 := by
    rw [Matrix.det_conjTranspose, star_trivial]; exact hS
  have hAdet : A.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hAA
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_mul] at this
    exact mul_ne_zero hS hSh this.symm
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.2 hS
  have hShu : IsUnit S.conjTranspose.det := isUnit_iff_ne_zero.2 hSh
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.2 hAdet
  set U : Mat := A⁻¹ * S
  have hUh : U.conjTranspose = S.conjTranspose * A⁻¹ := by
    simp only [U, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, hAh]
  have hUU : U.conjTranspose * U = 1 := by
    calc U.conjTranspose * U = S.conjTranspose * (A⁻¹ * A⁻¹) * S := by
          rw [hUh]; simp only [U, Matrix.mul_assoc]
      _ = S.conjTranspose * (S.conjTranspose⁻¹ * S⁻¹) * S := by
          rw [← Matrix.mul_inv_rev, hAA, Matrix.mul_inv_rev]
      _ = (S.conjTranspose * S.conjTranspose⁻¹) * (S⁻¹ * S) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hShu, Matrix.nonsing_inv_mul _ hSu, one_mul]
  refine ⟨A, U, hApsd.posDef_iff_det_ne_zero.2 hAdet, hUU, mul_eq_one_comm.1 hUU, ?_⟩
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hAu, one_mul]

/-- **Images of balls under `S` and its positive part.** For `det S ≠ 0` there is `A`
symmetric positive definite with `S(T) = A(T)` for every set `T = {z : |z| ∈ R}` defined by the
norm, in particular for open and closed balls centred at `0`. -/
theorem exists_posDef_image_norm_preimage_eq {S : Mat} (hS : S.det ≠ 0) :
    ∃ A : Mat, A.PosDef ∧ ∀ R : Set ℝ,
      toE S '' ((‖·‖) ⁻¹' R) = toE A '' ((‖·‖) ⁻¹' R) := by
  obtain ⟨A, U, hA, hUU, hUU', hSAU⟩ := exists_posDef_mul_orthogonal hS
  have hUs : U.conjTranspose.conjTranspose * U.conjTranspose = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]; exact hUU'
  refine ⟨A, hA, fun R => ?_⟩
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨toE U z, ?_, ?_⟩
    · simpa only [mem_preimage, norm_toEuclideanCLM_of_conjTranspose_mul_self hUU] using hz
    · rw [hSAU, map_mul]; rfl
  · rintro ⟨w, hw, rfl⟩
    refine ⟨toE U.conjTranspose w, ?_, ?_⟩
    · simpa only [mem_preimage, norm_toEuclideanCLM_of_conjTranspose_mul_self hUs] using hw
    · have e : toE U (toE U.conjTranspose w) = w := by
        change (toE U * toE U.conjTranspose) w = w
        rw [← map_mul, hUU', map_one]
        rfl
      rw [hSAU, map_mul]
      change toE A (toE U (toE U.conjTranspose w)) = _
      rw [e]

end MongeAmpere

end
