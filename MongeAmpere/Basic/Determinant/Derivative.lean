/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Jacobi's formula

If `A : J ⊂ ℝ → ℝ^{n×n}` is
differentiable, then `d/ds det A(s) = cof(A(s)) : A'(s)`.

Conventions: `X : Y = tr(Xᵗ Y) = ∑ i j, X i j * Y i j`, and the cofactor matrix is
`cof A = (adj A)ᵗ`, so `cof(A) : A' = ∑ i j, adj(A) j i * A' i j = tr(adj(A) A')`. Differentiability
of a matrix-valued function of one real variable is entrywise differentiability (finite dimension),
which is how the hypothesis is stated here.

Proof: the Leibniz formula and the product rule give
`∑ⱼ det (A with column j replaced by A'_{·j})`, and Cramer's rule identifies each summand with
`(adj A · A'_{·j})_j`.
-/

public section

open Matrix Finset

namespace MongeAmpere

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Column-replacement form of the derivative of the determinant. -/
theorem hasDerivWithinAt_det_updateCol {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ}
    {s : Set ℝ} {x : ℝ} (hA : ∀ i j, HasDerivWithinAt (fun t => A t i j) (A' i j) s x) :
    HasDerivWithinAt (fun t => (A t).det)
      (∑ j, ((A x).updateCol j (fun i => A' i j)).det) s x := by
  simp_rw [det_apply']
  have hσ : ∀ σ : Equiv.Perm n, HasDerivWithinAt
      (fun t => (Equiv.Perm.sign σ : ℝ) * ∏ i, A t (σ i) i)
      ((Equiv.Perm.sign σ : ℝ) * ∑ j, (∏ i ∈ univ.erase j, A x (σ i) i) * A' (σ j) j) s x := by
    intro σ
    have := HasDerivWithinAt.fun_finsetProd (u := univ) (f := fun i t => A t (σ i) i)
      (f' := fun i => A' (σ i) i) (fun i _ => hA (σ i) i)
    simpa [smul_eq_mul] using this.const_mul (Equiv.Perm.sign σ : ℝ)
  convert HasDerivWithinAt.fun_sum (u := univ) (fun σ _ => hσ σ) using 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_prod_erase univ _ (mem_univ j)]
  simp only [updateCol_self]
  have : ∏ i ∈ univ.erase j, (A x).updateCol j (fun i => A' i j) (σ i) i
      = ∏ i ∈ univ.erase j, A x (σ i) i :=
    Finset.prod_congr rfl fun i hi => by
      rw [updateCol_ne (Finset.ne_of_mem_erase hi)]
  rw [this]; ring

/-- **Jacobi's formula**, within a set (e.g. an interval `J`):
`d/ds det A(s) = cof(A(s)) : A'(s) = ∑ i j, adj(A(s)) j i * A'(s) i j`. -/
theorem hasDerivWithinAt_det {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ}
    {s : Set ℝ} {x : ℝ} (hA : ∀ i j, HasDerivWithinAt (fun t => A t i j) (A' i j) s x) :
    HasDerivWithinAt (fun t => (A t).det)
      (∑ i, ∑ j, ((A x).adjugateᵀ) i j * A' i j) s x := by
  convert hasDerivWithinAt_det_updateCol hA using 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← cramer_apply, cramer_eq_adjugate_mulVec]
  simp [mulVec, dotProduct, transpose_apply]

/-- **Jacobi's formula** at a point. -/
theorem hasDerivAt_det {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ} {x : ℝ}
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) x) :
    HasDerivAt (fun t => (A t).det) (∑ i, ∑ j, ((A x).adjugateᵀ) i j * A' i j) x := by
  have := hasDerivWithinAt_det (s := Set.univ) fun i j => (hA i j).hasDerivWithinAt
  exact this.hasDerivAt Filter.univ_mem

/-- Jacobi's formula in trace form: `d/ds det A(s) = tr(adj(A(s)) A'(s))`. -/
theorem hasDerivAt_det_trace {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ} {x : ℝ}
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) x) :
    HasDerivAt (fun t => (A t).det) ((A x).adjugate * A').trace x := by
  convert hasDerivAt_det hA using 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, transpose_apply]
  rw [Finset.sum_comm]

end MongeAmpere
