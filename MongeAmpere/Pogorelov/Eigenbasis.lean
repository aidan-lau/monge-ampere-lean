/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Operator.Basic
import MongeAmpere.Basic.EllipticInverse

/-!
# Pogorelov's estimate: spectral bookkeeping

For a symmetric endomorphism `A` of `ℝⁿ` with an orthonormal eigenbasis `b` and eigenvalues `λ`
(sorted decreasingly), and its inverse `B`:

* `exists_eigenbasis`: such a basis exists, and `det A = ∏ λ_i`;
* `eigenvalues_pos`: if `A ≥ 0` and `det A = 1`, all `λ_i > 0`;
* `norm_eq_eigenvalue_zero`: if `A ≥ 0`, `‖A‖ = λ₀`;
* `trace_inv_mul_eq`: `tr (B X) = ∑ λ_i⁻¹ ⟪X b_i, b_i⟫`;
* `trace_inv_mul_inv_mul_eq`: `tr (B X B X) = ∑_{i,j} ⟪X b_i, b_j⟫² / (λ_i λ_j)` for symmetric
  `X`.
-/

public section

namespace MongeAmpere

open scoped InnerProductSpace
open Finset

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Spectral theorem: an orthonormal eigenbasis with decreasing eigenvalues, and the determinant
is the product of the eigenvalues. -/
theorem exists_eigenbasis [FiniteDimensional ℝ E] (hn : Module.finrank ℝ E = n)
    {A : E →L[ℝ] E} (hA : ∀ u w, ⟪A u, w⟫_ℝ = ⟪u, A w⟫_ℝ) :
    ∃ (b : OrthonormalBasis (Fin n) ℝ E) (lam : Fin n → ℝ), Antitone lam ∧
      (∀ i, A (b i) = lam i • b i) ∧ A.det = ∏ i, lam i := by
  have hT : (A : E →ₗ[ℝ] E).IsSymmetric := fun u w => hA u w
  refine ⟨hT.eigenvectorBasis hn, hT.eigenvalues hn, hT.eigenvalues_antitone hn,
    fun i => ?_, ?_⟩
  · have := hT.apply_eigenvectorBasis hn i
    simpa only [RCLike.ofReal_real_eq_id, id_eq, ContinuousLinearMap.coe_coe] using this
  · have := hT.det_eq_prod_eigenvalues hn
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using this

variable {A B : E →L[ℝ] E} {b : OrthonormalBasis (Fin n) ℝ E} {lam : Fin n → ℝ}

theorem inner_apply_eigen (hb : ∀ i, A (b i) = lam i • b i) (i : Fin n) :
    ⟪A (b i), b i⟫_ℝ = lam i := by
  rw [hb i, real_inner_smul_left, real_inner_self_eq_norm_sq, b.norm_eq_one]
  ring

/-- Positive semidefinite with determinant `1`: all eigenvalues are positive. -/
theorem eigenvalues_pos (hb : ∀ i, A (b i) = lam i • b i) (hpsd : ∀ v, 0 ≤ ⟪A v, v⟫_ℝ)
    (hdet : ∏ i, lam i = 1) (i : Fin n) : 0 < lam i := by
  have h0 : 0 ≤ lam i := by rw [← inner_apply_eigen hb i]; exact hpsd _
  have hne : lam i ≠ 0 := by
    intro h
    have : ∏ j, lam j = 0 := Finset.prod_eq_zero (mem_univ i) h
    rw [hdet] at this
    exact one_ne_zero this
  exact lt_of_le_of_ne h0 (Ne.symm hne)

/-- Coordinates of `A x` in the eigenbasis. -/
theorem inner_eigen_apply (hA : ∀ u w, ⟪A u, w⟫_ℝ = ⟪u, A w⟫_ℝ)
    (hb : ∀ i, A (b i) = lam i • b i) (i : Fin n) (x : E) :
    ⟪b i, A x⟫_ℝ = lam i * ⟪b i, x⟫_ℝ := by
  rw [← hA, hb i, real_inner_smul_left]

theorem norm_sq_eq_sum_inner_sq (x : E) : ‖x‖ ^ 2 = ∑ i, ⟪b i, x⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner x x]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_comm x (b i)]
  ring

/-- For positive semidefinite `A` with decreasing eigenvalues, `‖A‖ = λ₀`. -/
theorem norm_eq_eigenvalue_zero [NeZero n] (hA : ∀ u w, ⟪A u, w⟫_ℝ = ⟪u, A w⟫_ℝ)
    (hb : ∀ i, A (b i) = lam i • b i) (hlam : Antitone lam) (hnn : ∀ i, 0 ≤ lam i) :
    ‖A‖ = lam 0 := by
  have h0 : 0 ≤ lam 0 := hnn 0
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ h0 fun x => ?_
    have hsq : ‖A x‖ ^ 2 ≤ (lam 0 * ‖x‖) ^ 2 := by
      rw [norm_sq_eq_sum_inner_sq (b := b), mul_pow, norm_sq_eq_sum_inner_sq (b := b) x, mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [inner_eigen_apply hA hb, mul_pow]
      have hi : lam i ≤ lam 0 := hlam (Fin.zero_le i)
      have : lam i ^ 2 ≤ lam 0 ^ 2 := pow_le_pow_left₀ (hnn i) hi 2
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  · calc lam 0 = ⟪A (b 0), b 0⟫_ℝ := (inner_apply_eigen hb 0).symm
      _ ≤ ‖A (b 0)‖ * ‖b 0‖ := real_inner_le_norm _ _
      _ ≤ ‖A‖ * ‖b 0‖ * ‖b 0‖ := by gcongr; exact A.le_opNorm _
      _ = ‖A‖ := by rw [b.norm_eq_one]; ring

/-- The inverse acts diagonally on the eigenbasis. -/
theorem inv_apply_eigen (hb : ∀ i, A (b i) = lam i • b i) (hBA : B * A = 1) {i : Fin n}
    (hi : lam i ≠ 0) : B (b i) = (lam i)⁻¹ • b i := by
  have h : B (A (b i)) = b i := by
    change (B * A) (b i) = b i
    rw [hBA]; rfl
  rw [hb i, map_smul] at h
  calc B (b i) = (lam i)⁻¹ • (lam i • B (b i)) := by rw [smul_smul, inv_mul_cancel₀ hi, one_smul]
    _ = _ := by rw [h]

/-- `tr (B X) = ∑ λ_i⁻¹ ⟪X b_i, b_i⟫`. -/
theorem trace_inv_mul_eq (hA : ∀ u w, ⟪A u, w⟫_ℝ = ⟪u, A w⟫_ℝ)
    (hb : ∀ i, A (b i) = lam i • b i) (hlam : ∀ i, lam i ≠ 0) (hBA : B * A = 1)
    (hAB : A * B = 1) (X : E →L[ℝ] E) :
    LinearMap.trace ℝ E ((B * X : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      ∑ i, (lam i)⁻¹ * ⟪X (b i), b i⟫_ℝ := by
  have hB := inner_inv_symm hA hBA hAB
  rw [LinearMap.trace_eq_sum_inner _ b]
  refine sum_congr rfl fun i _ => ?_
  change ⟪b i, B (X (b i))⟫_ℝ = _
  rw [← hB, inv_apply_eigen hb hBA (hlam i), real_inner_smul_left, real_inner_comm]

/-- `⟪B y, y⟫ = ∑ λ_j⁻¹ ⟪y, b_j⟫²`. -/
theorem inner_inv_apply_self (hA : ∀ u w, ⟪A u, w⟫_ℝ = ⟪u, A w⟫_ℝ)
    (hb : ∀ i, A (b i) = lam i • b i) (hlam : ∀ i, lam i ≠ 0) (hBA : B * A = 1)
    (hAB : A * B = 1) (y : E) :
    ⟪B y, y⟫_ℝ = ∑ j, (lam j)⁻¹ * ⟪y, b j⟫_ℝ ^ 2 := by
  have hB := inner_inv_symm hA hBA hAB
  rw [real_inner_comm, ← b.sum_inner_mul_inner y (B y)]
  refine sum_congr rfl fun j _ => ?_
  rw [← hB, inv_apply_eigen hb hBA (hlam j), real_inner_smul_left, real_inner_comm (b j) y]
  ring

/-- `tr (B X B X) = ∑_{i,j} ⟪X b_i, b_j⟫² / (λ_i λ_j)` for symmetric `X`. -/
theorem trace_inv_mul_inv_mul_eq (hA : ∀ u w, ⟪A u, w⟫_ℝ = ⟪u, A w⟫_ℝ)
    (hb : ∀ i, A (b i) = lam i • b i) (hlam : ∀ i, lam i ≠ 0) (hBA : B * A = 1)
    (hAB : A * B = 1) {X : E →L[ℝ] E} (hX : ∀ u w, ⟪X u, w⟫_ℝ = ⟪u, X w⟫_ℝ) :
    LinearMap.trace ℝ E ((B * X * (B * X) : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      ∑ i, ∑ j, ⟪X (b i), b j⟫_ℝ ^ 2 / (lam i * lam j) := by
  rw [mul_assoc, trace_inv_mul_eq hA hb hlam hBA hAB]
  refine sum_congr rfl fun i _ => ?_
  change (lam i)⁻¹ * ⟪X (B (X (b i))), b i⟫_ℝ = _
  rw [hX, inner_inv_apply_self hA hb hlam hBA hAB, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have := hlam i
  have := hlam j
  field_simp

end MongeAmpere

end
