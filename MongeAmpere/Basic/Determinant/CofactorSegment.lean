/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Basic.Determinant.MixedDiscriminant
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Topology.Instances.Matrix

/-!
# Linear algebra behind the divergence form of the linearized equation

Cofactor identities:

* `(det A) I = Aᵀ cof A`, and for invertible `A`,
  `cof A = (det A) (Aᵀ)⁻¹`, `(cof A)ᵀ = (det A) A⁻¹`;
* `(∫_0^1 cof((1-t) X₀ + t X₁) dt) : (X₁ - X₀) = det X₁ - det X₀`
  (Jacobi's formula and the fundamental theorem of calculus);
* `cof` is monotone on positive semidefinite
  matrices in the Loewner order, `cof (c A) = c^{d-1} cof A`, and the integrated lower bound
  `∫_0^1 cof(H(t)) dt ≥ d⁻¹ cof H₀` whenever `H(t) ≥ (1-t) H₀ ≥ 0` on `[0,1]`.

Conventions: `cof A = (adj A)ᵀ` and `A : B = ∑ i j, A i j * B i j`.

Monotonicity is proved through the mixed cofactor: `cof X = 𝒞(X^{[d-1]})`
(`mixedCofactor_const`), and by multilinearity `𝒞((A + P)^{[d-1]}) - 𝒞(A^{[d-1]})` is a sum of
mixed cofactors of positive semidefinite arguments, each positive semidefinite
(`mixedCofactor_posSemidef`). This replaces the source's route through
`e · cof(H) e = det(H|e^⊥)`.
-/

public section

open Matrix Finset

namespace MongeAmpere

/-! ### Cofactor identity and cofactor of an inverse -/

section CofIdentity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Cofactor identity**: `(det A) I = Aᵀ cof A` with `cof A = (adj A)ᵀ`. -/
theorem det_smul_one_eq_transpose_mul_cof (A : Matrix ι ι ℝ) :
    A.det • (1 : Matrix ι ι ℝ) = Aᵀ * A.adjugateᵀ := by
  rw [← transpose_mul, adjugate_mul, transpose_smul, transpose_one]

/-- `cof A = (det A) (Aᵀ)⁻¹` for invertible `A`. -/
theorem cof_eq_det_smul_inv_transpose {A : Matrix ι ι ℝ} (hA : IsUnit A.det) :
    A.adjugateᵀ = A.det • (Aᵀ)⁻¹ := by
  rw [Matrix.inv_def, det_transpose, smul_smul, Ring.mul_inverse_cancel _ hA, one_smul,
    adjugate_transpose]

/-- `(cof A)ᵀ = (det A) A⁻¹` for invertible `A`. -/
theorem transpose_cof_eq_det_smul_inv {A : Matrix ι ι ℝ} (hA : IsUnit A.det) :
    (A.adjugateᵀ)ᵀ = A.det • A⁻¹ := by
  rw [transpose_transpose, Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ hA, one_smul]

end CofIdentity

/-! ### Jacobi's formula along a segment -/

section JacobiSegment

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The entries of `cof A(t)` are continuous when `A` is. -/
theorem continuous_cof_apply {A : ℝ → Matrix ι ι ℝ} (hA : Continuous A) (i j : ι) :
    Continuous fun t => (A t).adjugateᵀ i j :=
  (hA.matrix_adjugate.matrix_transpose).matrix_elem i j

/-- Along the segment `X(t) = (1-t) X₀ + t X₁`,
`(∫_0^1 cof X(t) dt) : (X₁ - X₀) = det X₁ - det X₀` (Jacobi's formula and the
fundamental theorem of calculus). -/
theorem sum_integral_cof_segment_mul_sub (X₀ X₁ : Matrix ι ι ℝ) :
    ∑ i, ∑ j, (∫ t in (0 : ℝ)..1, ((1 - t) • X₀ + t • X₁).adjugateᵀ i j) * (X₁ - X₀) i j
      = X₁.det - X₀.det := by
  have hc : Continuous fun t : ℝ => (1 - t) • X₀ + t • X₁ := by fun_prop
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ((1 - s) • X₀ + s • X₁).det)
      (∑ i, ∑ j, ((1 - t) • X₀ + t • X₁).adjugateᵀ i j * (X₁ - X₀) i j) t := by
    intro t
    refine hasDerivAt_det fun i j => ?_
    have h := ((hasDerivAt_id t).const_sub 1).mul_const (X₀ i j) |>.add
      ((hasDerivAt_id t).mul_const (X₁ i j))
    convert h using 1
    · funext s; simp
    · simp; ring
  have hcij : ∀ i j, Continuous
      (fun t : ℝ => ((1 - t) • X₀ + t • X₁).adjugateᵀ i j * (X₁ - X₀) i j) := fun i j =>
    (continuous_cof_apply hc i j).mul continuous_const
  have hci : ∀ i, Continuous
      (fun t : ℝ => ∑ j, ((1 - t) • X₀ + t • X₁).adjugateᵀ i j * (X₁ - X₀) i j) := fun i =>
    continuous_finsetSum _ fun j _ => hcij i j
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ => hderiv t)
    ((continuous_finsetSum _ fun i _ => hci i).intervalIntegrable 0 1)
  simp only [sub_zero, zero_smul, one_smul, zero_add, sub_self, add_zero] at hFTC
  rw [← hFTC, intervalIntegral.integral_finsetSum
    (f := fun i t => ∑ j, ((1 - t) • X₀ + t • X₁).adjugateᵀ i j * (X₁ - X₀) i j)
    fun i _ => (hci i).intervalIntegrable 0 1]
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum
    (f := fun j t => ((1 - t) • X₀ + t • X₁).adjugateᵀ i j * (X₁ - X₀) i j)
    fun j _ => (hcij i j).intervalIntegrable 0 1]
  refine sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_mul_const]

end JacobiSegment

/-! ### Monotonicity of the cofactor matrix -/

section Monotone

/-- The mixed cofactor `𝒞` as a multilinear map (a local copy of `mixedCofactorMultilinear`,
whose body is not exposed). -/
private noncomputable def cofMultilinear (n : ℕ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) where
  toFun := mixedCofactor
  map_update_add' := by
    intro inst Y m A B
    obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    simpa using mixedCofactor_update_smul_add Y m 1 A B
  map_update_smul' := by
    intro inst Y m c A
    obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    have h0 := mixedCofactor_update_smul_add Y m 1 0 0
    simp only [smul_zero, add_zero, one_smul, left_eq_add] at h0
    simpa [h0] using mixedCofactor_update_smul_add Y m c A 0

/-- Monotonicity of `cof` on `Fin (n + 1)`: by multilinearity of `𝒞`, `cof B - cof A` is a sum
of mixed cofactors of positive semidefinite matrices. -/
theorem posSemidef_cof_sub_cof_of_fin_succ {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.PosSemidef) (hBA : (B - A).PosSemidef) :
    (B.adjugateᵀ - A.adjugateᵀ).PosSemidef := by
  have hB : B = A + (B - A) := by abel
  rw [hB, ← mixedCofactor_const, ← mixedCofactor_const]
  have hsum : mixedCofactor (fun _ : Fin n => A + (B - A))
      = ∑ s : Finset (Fin n), mixedCofactor (s.piecewise (fun _ => A) (fun _ => B - A)) :=
    (cofMultilinear n).map_add_univ (fun _ => A) (fun _ => B - A)
  rw [hsum, ← Finset.add_sum_erase univ _ (mem_univ univ), Finset.piecewise_univ,
    add_sub_cancel_left]
  refine posSemidef_sum _ fun s _ => mixedCofactor_posSemidef fun m => ?_
  by_cases hm : m ∈ s
  · simpa [Finset.piecewise, hm] using hA
  · simpa [Finset.piecewise, hm] using hBA

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- Every matrix over an empty index type is positive semidefinite. -/
theorem posSemidef_of_isEmpty [IsEmpty ι] (M : Matrix ι ι ℝ) : M.PosSemidef :=
  have := Fintype.ofIsEmpty (α := ι)
  PosSemidef.of_dotProduct_mulVec_nonneg (by ext i; exact isEmptyElim i)
    fun x => by simp [dotProduct]

/-- The cofactor matrix is monotone on positive
semidefinite matrices in the Loewner order: `B ≥ A ≥ 0` implies `cof B ≥ cof A`. -/
theorem posSemidef_cof_sub_cof {A B : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hBA : (B - A).PosSemidef) : (B.adjugateᵀ - A.adjugateᵀ).PosSemidef := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι = k := ⟨_, rfl⟩
  let e : ι ≃ Fin k := Fintype.equivFinOfCardEq hk
  rw [← posSemidef_submatrix_equiv e.symm]
  have key : (B.adjugateᵀ - A.adjugateᵀ).submatrix e.symm e.symm
      = (B.submatrix e.symm e.symm).adjugateᵀ - (A.submatrix e.symm e.symm).adjugateᵀ := by
    simp only [adjugate_submatrix_equiv_self, transpose_submatrix]
    ext i j
    simp
  rw [key]
  rcases k with _ | k
  · exact posSemidef_of_isEmpty _
  · refine posSemidef_cof_sub_cof_of_fin_succ (hA.submatrix _) ?_
    convert hBA.submatrix e.symm using 1
    ext i j
    simp

/-- `cof (c A) = c ^ (d - 1) cof A`. -/
theorem cof_smul (c : ℝ) (A : Matrix ι ι ℝ) :
    (c • A).adjugateᵀ = c ^ (Fintype.card ι - 1) • A.adjugateᵀ := by
  rw [adjugate_smul, transpose_smul]

end Monotone

/-! ### The integrated lower bound -/

section Integral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- The entrywise integral over `[0,1]` of a family of matrices that is positive semidefinite
on `[0,1]` and entrywise integrable is positive semidefinite. -/
theorem posSemidef_intervalIntegral [Finite ι] {M : ℝ → Matrix ι ι ℝ}
    (hint : ∀ i j, IntervalIntegrable (fun t => M t i j) MeasureTheory.volume 0 1)
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, (M t).PosSemidef) :
    (Matrix.of fun i j => ∫ t in (0 : ℝ)..1, M t i j).PosSemidef := by
  cases nonempty_fintype ι
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simp only [conjTranspose_apply, of_apply, star_trivial]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    simpa using (hM t ht).isHermitian.apply i j
  · have hint' : ∀ i j, IntervalIntegrable (fun t => x i * (M t i j * x j))
        MeasureTheory.volume 0 1 := fun i j => ((hint i j).mul_const (x j)).const_mul (x i)
    have h : star x ⬝ᵥ (Matrix.of (fun i j => ∫ t in (0 : ℝ)..1, M t i j) *ᵥ x)
        = ∫ t in (0 : ℝ)..1, star x ⬝ᵥ (M t *ᵥ x) := by
      simp only [dotProduct, mulVec, star_trivial, of_apply]
      rw [intervalIntegral.integral_finsetSum
        (f := fun i t => x i * ∑ j, M t i j * x j)
        fun i _ => by
          have h := IntervalIntegrable.sum univ fun j _ => hint' i j
          rw [Finset.sum_fn] at h
          simpa [mul_sum] using h]
      refine sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
        (f := fun j t => M t i j * x j) fun j _ => (hint i j).mul_const (x j)]
      simp only [intervalIntegral.integral_mul_const]
    rw [h]
    exact intervalIntegral.integral_nonneg zero_le_one fun t ht =>
      (hM t ht).dotProduct_mulVec_nonneg x

/-- `∫_0^1 (1 - t)^m dt = 1 / (m + 1)`. -/
theorem integral_one_sub_pow (m : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ m = 1 / (m + 1 : ℝ) := by
  rw [intervalIntegral.integral_comp_sub_left (fun t => t ^ m)]
  simp [integral_pow]

/-- The integrated lower bound: if `H₀ ≥ 0`,
`t ↦ H(t)` is continuous on `[0,1]` and `H(t) ≥ (1-t) H₀` on `[0,1]`, then
`∫_0^1 cof H(t) dt ≥ d⁻¹ cof H₀`, where `d` is the dimension. -/
theorem posSemidef_integral_cof_sub {H₀ : Matrix ι ι ℝ} {H : ℝ → Matrix ι ι ℝ}
    (hH₀ : H₀.PosSemidef) (hH : ContinuousOn H (Set.Icc 0 1))
    (hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, (H t - (1 - t) • H₀).PosSemidef) :
    (Matrix.of (fun i j => ∫ t in (0 : ℝ)..1, (H t).adjugateᵀ i j)
      - (1 / (Fintype.card ι : ℝ)) • H₀.adjugateᵀ).PosSemidef := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact posSemidef_of_isEmpty _
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 1 :=
    ⟨Fintype.card ι - 1, (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩
  have hcont : ∀ i j, IntervalIntegrable (fun t => (H t).adjugateᵀ i j)
      MeasureTheory.volume 0 1 := fun i j => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact ((continuous_id.matrix_adjugate.matrix_transpose).matrix_elem i j).comp_continuousOn hH
  have hint : ∀ i j, IntervalIntegrable
      (fun t => ((H t).adjugateᵀ - (1 - t) ^ m • H₀.adjugateᵀ) i j)
      MeasureTheory.volume 0 1 := fun i j =>
    (hcont i j).sub ((by fun_prop : Continuous fun t : ℝ => (1 - t) ^ m * H₀.adjugateᵀ i j)
      |>.intervalIntegrable 0 1)
  have hpsd := posSemidef_intervalIntegral
      (M := fun t => (H t).adjugateᵀ - (1 - t) ^ m • H₀.adjugateᵀ) hint fun t ht => by
    have h1 : 0 ≤ 1 - t := by linarith [ht.2]
    have h := posSemidef_cof_sub_cof (hH₀.smul h1) (hle t ht)
    rwa [cof_smul, hm, Nat.add_sub_cancel] at h
  convert hpsd using 1
  ext i j
  simp only [of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [intervalIntegral.integral_sub (hcont i j) ((by fun_prop : Continuous
    fun t : ℝ => (1 - t) ^ m * H₀.adjugateᵀ i j).intervalIntegrable 0 1),
    intervalIntegral.integral_mul_const, integral_one_sub_pow, hm]
  push_cast
  ring

/-- The specialization to `H(t) = M + t D`: if `M ≥ 0` and
`M + t D ≥ (1 - t) M` for `t ∈ [0,1]`, then `∫_0^1 cof(M + t D) dt ≥ d⁻¹ cof M`. -/
theorem posSemidef_integral_cof_add_smul_sub {M D : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, (M + t • D - (1 - t) • M).PosSemidef) :
    (Matrix.of (fun i j => ∫ t in (0 : ℝ)..1, (M + t • D).adjugateᵀ i j)
      - (1 / (Fintype.card ι : ℝ)) • M.adjugateᵀ).PosSemidef :=
  posSemidef_integral_cof_sub hM (by fun_prop) hle

end Integral

end MongeAmpere
