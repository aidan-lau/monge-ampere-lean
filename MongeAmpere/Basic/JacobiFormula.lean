/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Jacobi's formula for the derivative of the determinant

For a finite-dimensional real normed space `E`, the determinant `A ↦ A.det` of continuous linear
endomorphisms is differentiable, and at an invertible `A` with inverse `B`
`D(det)(A)[M] = det A · tr(B M)` (Jacobi's formula). Consequence: if `det (L y) = 1` near `x` and
`L` is differentiable at `x`, then `tr ((L x)⁻¹ ∘ DL(x)[v]) = 0`. This is the identity behind
"differentiating `det D²w_j = 1` in the direction `e`" in Lemma M, Step 5 (`w2p:lemM:step5`).

## Main results

* `differentiable_det`: `A ↦ A.det` is differentiable.
* `hasDerivAt_det_add_smul`: `d/dt det (A + t M) |_{t=0} = det A · tr (B M)`.
* `fderiv_det_apply`: Jacobi's formula, `fderiv det A M = det A · tr (B M)`.
* `trace_mul_fderiv_eq_zero_of_det_eq_one`: `tr (B ∘ DL(x)[v]) = 0` if `det ∘ L = 1` near `x`.
-/

public section

namespace MongeAmpere

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The determinant of continuous linear endomorphisms of a finite-dimensional real normed space
is differentiable. -/
theorem differentiable_det : Differentiable ℝ fun A : E →L[ℝ] E => A.det := by
  classical
  let b := Module.finBasis ℝ E
  have h : (fun A : E →L[ℝ] E => A.det) =
      fun A : E →L[ℝ] E => (LinearMap.toMatrix b b (A : E →ₗ[ℝ] E)).det := by
    ext A
    exact (LinearMap.det_toMatrix b _).symm
  have hent : ∀ i j, Differentiable ℝ fun A : E →L[ℝ] E =>
      LinearMap.toMatrix b b (A : E →ₗ[ℝ] E) i j := by
    intro i j
    have : (fun A : E →L[ℝ] E => LinearMap.toMatrix b b (A : E →ₗ[ℝ] E) i j) =
        fun A => (LinearMap.toContinuousLinearMap (b.coord i)).comp
          (ContinuousLinearMap.apply ℝ E (b j)) A := by
      ext A
      simp [LinearMap.toMatrix_apply]
    rw [this]
    exact ContinuousLinearMap.differentiable _
  rw [h]
  simp_rw [Matrix.det_apply']
  refine Differentiable.fun_sum fun σ _ => ?_
  refine (differentiable_const _).mul ?_
  intro A
  exact (HasFDerivAt.finsetProd (u := Finset.univ) (g := fun i (A : E →L[ℝ] E) =>
    LinearMap.toMatrix b b (A : E →ₗ[ℝ] E) (σ i) i)
      fun i _ => (hent (σ i) i A).hasFDerivAt).differentiableAt

/-- The determinant of `1 + t N` is a polynomial in `t` with linear coefficient `tr N`. -/
private theorem hasDerivAt_det_one_add_smul (N : E →L[ℝ] E) :
    HasDerivAt (fun t : ℝ => (1 + t • N).det) (LinearMap.trace ℝ E (N : E →ₗ[ℝ] E)) 0 := by
  classical
  let b := Module.finBasis ℝ E
  set N' := LinearMap.toMatrix b b (N : E →ₗ[ℝ] E)
  set p := (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • N'.map Polynomial.C)).divX.divX
  have hfun : (fun t : ℝ => (1 + t • N).det) =
      fun t => 1 + N'.trace * t + p.eval t * t ^ 2 := by
    ext t
    rw [← Matrix.det_one_add_smul]
    change LinearMap.det ((1 + t • N : E →L[ℝ] E) : E →ₗ[ℝ] E) = _
    rw [← LinearMap.det_toMatrix b]
    congr 1
    rw [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add,
      map_smul, ContinuousLinearMap.toLinearMap_one, LinearMap.toMatrix_one]
  rw [hfun, LinearMap.trace_eq_matrix_trace ℝ b]
  have h1 : HasDerivAt (fun t : ℝ => 1 + N'.trace * t) N'.trace 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_mul N'.trace).const_add 1).congr_deriv (mul_one _)
  have h2 : HasDerivAt (fun t : ℝ => p.eval t * t ^ 2) 0 0 :=
    ((Polynomial.hasDerivAt p 0).mul ((hasDerivAt_id' (0 : ℝ)).pow 2)).congr_deriv (by simp)
  exact (h1.add h2).congr_deriv (add_zero _)

/-- Along the line `t ↦ A + t M` through an invertible `A` (inverse `B`), the derivative of the
determinant at `t = 0` is `det A · tr (B M)`. -/
theorem hasDerivAt_det_add_smul {A B : E →L[ℝ] E} (hBA : B * A = 1) (hAB : A * B = 1)
    (M : E →L[ℝ] E) :
    HasDerivAt (fun t : ℝ => (A + t • M).det)
      (A.det * LinearMap.trace ℝ E ((B * M : E →L[ℝ] E) : E →ₗ[ℝ] E)) 0 := by
  have _ := hBA
  have hfac : ∀ t : ℝ, A + t • M = A * (1 + t • (B * M)) := by
    intro t
    rw [mul_add, mul_one, mul_smul_comm, ← mul_assoc, hAB, one_mul]
  have hdet : ∀ C D : E →L[ℝ] E, (C * D).det = C.det * D.det := by
    intro C D
    exact LinearMap.det_comp (C : E →ₗ[ℝ] E) (D : E →ₗ[ℝ] E)
  have hfun : (fun t : ℝ => (A + t • M).det) = fun t => A.det * (1 + t • (B * M)).det := by
    ext t
    rw [hfac, hdet]
  rw [hfun]
  exact (hasDerivAt_det_one_add_smul (B * M)).const_mul A.det

/-- **Jacobi's formula.** At an invertible `A` with inverse `B`,
`D(det)(A)[M] = det A · tr (B M)`. -/
theorem fderiv_det_apply {A B : E →L[ℝ] E} (hBA : B * A = 1) (hAB : A * B = 1)
    (M : E →L[ℝ] E) :
    fderiv ℝ (fun A : E →L[ℝ] E => A.det) A M =
      A.det * LinearMap.trace ℝ E ((B * M : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
  have hline : HasDerivAt (fun t : ℝ => A + t • M) M 0 :=
    (((hasDerivAt_id' (0 : ℝ)).smul_const M).const_add A).congr_deriv (one_smul _ _)
  have h1 : HasDerivAt (fun t : ℝ => (A + t • M).det)
      (fderiv ℝ (fun A : E →L[ℝ] E => A.det) A M) 0 := by
    have hd := (differentiable_det (E := E) (A + (0 : ℝ) • M)).hasFDerivAt
    have := hd.comp_hasDerivAt (0 : ℝ) hline
    rw [zero_smul, add_zero] at this
    exact this
  exact h1.unique (hasDerivAt_det_add_smul hBA hAB M)

/-- **Differentiating `det L = 1`.** If `det (L y) = 1` for `y` near `x`, `L` is differentiable at
`x`, and `B` is the inverse of `L x`, then `tr (B ∘ DL(x)[v]) = 0` for every direction `v`. -/
theorem trace_mul_fderiv_eq_zero_of_det_eq_one {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {L : F → E →L[ℝ] E} {x : F} {B : E →L[ℝ] E}
    (hL : DifferentiableAt ℝ L x) (hdet : ∀ᶠ y in 𝓝 x, (L y).det = 1)
    (hBA : B * L x = 1) (hAB : L x * B = 1) (v : F) :
    LinearMap.trace ℝ E ((B * fderiv ℝ L x v : E →L[ℝ] E) : E →ₗ[ℝ] E) = 0 := by
  have hconst : (fun y => (L y).det) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := hdet
  have h0 : fderiv ℝ (fun y => (L y).det) x = 0 := by
    rw [hconst.fderiv_eq]
    exact fderiv_const_apply _
  have hcomp : fderiv ℝ (fun y => (L y).det) x =
      (fderiv ℝ (fun A : E →L[ℝ] E => A.det) (L x)).comp (fderiv ℝ L x) :=
    fderiv_comp (g := fun A : E →L[ℝ] E => A.det) x (differentiable_det _) hL
  have h1 := congrArg (fun T => T v) (hcomp.symm.trans h0)
  simp only [ContinuousLinearMap.comp_apply, zero_apply] at h1
  rw [fderiv_det_apply hBA hAB, hdet.self_of_nhds, one_mul] at h1
  exact h1

end MongeAmpere

end
