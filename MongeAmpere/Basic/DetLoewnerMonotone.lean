/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Matrix.Order

/-!
# Monotonicity of the determinant in the Loewner order

For real symmetric matrices with `A ≥ B ≥ 0` in the
Loewner order, `det A ≥ det B ≥ 0`.

Proof: if `det B = 0` this is `det A ≥ 0`. Otherwise `S = B^{1/2}` is invertible,
`A = S C S` with `C = S⁻¹ A S⁻¹ = 1 + S⁻¹ (A - B) S⁻¹`, and every eigenvalue of `1 + Q`,
`Q ≥ 0`, is at least `1`.
-/

public section

open Matrix
open scoped MatrixOrder

namespace MongeAmpere

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `det (1 + Q) ≥ 1` for a positive semidefinite real matrix `Q`. -/
theorem one_le_det_one_add {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) : 1 ≤ (1 + Q).det := by
  have hH : (1 + Q).IsHermitian := isHermitian_one.add hQ.isHermitian
  rw [hH.det_eq_prod_eigenvalues]
  have key : ∀ i, (1 : ℝ) ≤ hH.eigenvalues i := by
    intro i
    rw [hH.eigenvalues_eq i, add_mulVec, one_mulVec, dotProduct_add]
    have h1 : star ⇑(hH.eigenvectorBasis i) ⬝ᵥ ⇑(hH.eigenvectorBasis i) = 1 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
      simp [hH.eigenvectorBasis.orthonormal.1 i]
    have h2 := hQ.re_dotProduct_nonneg ⇑(hH.eigenvectorBasis i)
    simp only [RCLike.re_to_real] at h2 ⊢
    rw [h1]; linarith
  exact Finset.one_le_prod₀ fun i _ => key i

/-- **Monotonicity of the determinant**: if `B ≥ 0` and
`A - B ≥ 0`, then `det B ≤ det A`. -/
theorem det_le_det_of_posSemidef {A B : Matrix n n ℝ} (hB : B.PosSemidef)
    (hAB : (A - B).PosSemidef) : B.det ≤ A.det := by
  have hA : A.PosSemidef := by simpa using hAB.add hB
  by_cases hdet : B.det = 0
  · rw [hdet]; exact hA.det_nonneg
  set S := CFC.sqrt B with hS
  have hB0 : 0 ≤ B := hB.nonneg
  have hSS : S * S = B := CFC.sqrt_mul_sqrt_self B hB0
  have hSpsd : S.PosSemidef := (CFC.sqrt_nonneg B).posSemidef
  have hSdet : S.det ≠ 0 := by
    intro h; apply hdet; rw [← hSS, det_mul, h, zero_mul]
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.mpr hSdet
  set T := S⁻¹
  have hTS : T * S = 1 := nonsing_inv_mul S hSu
  have hST : S * T = 1 := mul_nonsing_inv S hSu
  have hTh : Tᴴ = T := by
    rw [conjTranspose_nonsing_inv, hSpsd.isHermitian.eq]
  set C := T * A * T
  have hAeq : A = S * C * S := by
    simp only [C, ← mul_assoc, hST, one_mul]
    rw [mul_assoc, hTS, mul_one]
  have hC : C = 1 + T * (A - B) * T := by
    have : T * B * T = 1 := by
      rw [← hSS, ← mul_assoc, hTS, one_mul, hST]
    rw [mul_sub, sub_mul, this]; abel
  have hQ : (T * (A - B) * T).PosSemidef := by
    have := hAB.conjTranspose_mul_mul_same T
    rwa [hTh] at this
  have hCdet : 1 ≤ C.det := hC ▸ one_le_det_one_add hQ
  clear_value C
  have hBdet : 0 ≤ B.det := hB.det_nonneg
  calc B.det = B.det * 1 := (mul_one _).symm
    _ ≤ B.det * C.det := mul_le_mul_of_nonneg_left hCdet hBdet
    _ = A.det := by
      rw [hAeq, det_mul, det_mul, ← hSS, det_mul]; ring

/-- Both inequalities: `A ≥ B ≥ 0` gives `0 ≤ det B ≤ det A`. -/
theorem det_monotone_psd {A B : Matrix n n ℝ} (hB : B.PosSemidef) (hAB : (A - B).PosSemidef) :
    0 ≤ B.det ∧ B.det ≤ A.det :=
  ⟨hB.det_nonneg, det_le_det_of_posSemidef hB hAB⟩

end MongeAmpere
