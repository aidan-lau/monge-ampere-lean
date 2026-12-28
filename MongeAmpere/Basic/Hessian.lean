/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Convex.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The Hessian of a function on Euclidean space

The Hessian of `φ : EuclideanSpace ℝ (Fin n) → ℝ` at `x` is the derivative of the gradient,
`hessian φ x = fderiv ℝ (gradient φ) x`, a continuous linear endomorphism. Its determinant is
definitionally the expression used in the public definitions `MongeAmpere.DetHessianGE` and
`MongeAmpere.DetHessianLE` (Definition 0.1, `def:viscosity`).

## Main results

* `hessian_inner`: `⟪hessian φ x v, w⟫ = fderiv ℝ (fderiv ℝ φ) x v w` (no hypotheses).
* `hessian_inner_symm`: symmetry for `C²` functions.
* `det_hessian_eq_det_matrix`: the determinant as a matrix determinant of second partials.
* `hessian_congr`: locality.
* `hessian_affine_comp`, `det_hessian_affine_comp`: affine change of variables
  `D²ψ = c⁻¹ Aᵀ D²φ A` used in Lemma A (`lem:A`).
* `hessian_quadratic`, `det_hessian_quadratic`, `hessian_affine`: model cases.
* `convexOn_of_hessian_nonneg`: a positive semidefinite Hessian implies convexity
  (`lem:B#psd-hessian-convex`).
-/

@[expose] public section

namespace MongeAmpere

open Topology Set Filter InnerProductSpace
open scoped RealInnerProductSpace

variable {n : ℕ}

/-- The Hessian of `φ` at `x`, as a continuous linear endomorphism: the derivative of the
gradient. `(hessian φ x).det` is definitionally the Hessian determinant of Definition 0.1
(`def:viscosity`). -/
noncomputable abbrev hessian (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (gradient φ) x

theorem hessian_def (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hessian φ x = fderiv ℝ (gradient φ) x := rfl

/-- The determinant of `hessian φ x` is the expression used in the public definitions. -/
theorem det_hessian_def (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (hessian φ x).det = (fderiv ℝ (gradient φ) x).det := rfl

/-- The Hessian is the second derivative, transported through the Riesz isomorphism. -/
theorem hessian_apply (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    hessian φ x v = (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ (fderiv ℝ φ) x v) := by
  let e : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
  have h := e.comp_fderiv (f := fderiv ℝ φ) (x := x)
  exact congrArg (fun L => L v) h

/-- The bilinear form of the Hessian is the second derivative. No regularity is needed. -/
theorem hessian_inner (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x v w : EuclideanSpace ℝ (Fin n)) :
    ⟪hessian φ x v, w⟫ = fderiv ℝ (fderiv ℝ φ) x v w := by
  rw [hessian_apply]
  exact toDual_symm_apply

/-- The bilinear form of the Hessian in terms of the iterated derivative. -/
theorem hessian_inner_eq_iteratedFDeriv (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v w : EuclideanSpace ℝ (Fin n)) :
    ⟪hessian φ x v, w⟫ = iteratedFDeriv ℝ 2 φ x ![v, w] := by
  rw [hessian_inner, iteratedFDeriv_two_apply]
  rfl

/-- The gradient of a function that is `C²` at `x` is `C¹` at `x`. -/
theorem contDiffAt_gradient {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : ContDiffAt ℝ 2 φ x) :
    ContDiffAt ℝ 1 (gradient φ) x :=
  let e : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
  e.contDiff.contDiffAt.comp x (h.fderiv_right (m := 1) le_rfl)

/-- The gradient of a function that is `C²` at `x` is differentiable at `x`. -/
theorem differentiableAt_gradient {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : ContDiffAt ℝ 2 φ x) :
    DifferentiableAt ℝ (gradient φ) x :=
  (contDiffAt_gradient h).differentiableAt one_ne_zero

/-- The derivative of a function that is `C²` at `x` is differentiable at `x`. -/
theorem differentiableAt_fderiv {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : ContDiffAt ℝ 2 φ x) :
    DifferentiableAt ℝ (fderiv ℝ φ) x :=
  (h.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero

/-- A function that is `C²` at `x` is differentiable near `x`. -/
theorem eventually_differentiableAt {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : ContDiffAt ℝ 2 φ x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ y :=
  (h.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by simp)

/-- The Hessian of a `C²` function is symmetric. -/
theorem hessian_inner_symm {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : ContDiffAt ℝ 2 φ x) (v w : EuclideanSpace ℝ (Fin n)) :
    ⟪hessian φ x v, w⟫ = ⟪v, hessian φ x w⟫ := by
  rw [real_inner_comm (hessian φ x w) v, hessian_inner, hessian_inner]
  exact (h.isSymmSndFDerivAt (by simp)).eq v w

/-- The Hessian of a `C²` function is self-adjoint. -/
theorem isSelfAdjoint_hessian {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : ContDiffAt ℝ 2 φ x) :
    IsSelfAdjoint (hessian φ x) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun v w => hessian_inner_symm h v w

/-- Locality: the Hessian at `x` depends only on the germ of the function at `x`. -/
theorem hessian_congr {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : φ =ᶠ[𝓝 x] ψ) : hessian φ x = hessian ψ x := by
  have h1 : gradient φ =ᶠ[𝓝 x] gradient ψ := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    simp only [gradient, hy.fderiv_eq]
  exact h1.fderiv_eq

/-- The entries of the Hessian in the standard basis are the second partial derivatives. -/
theorem hessian_inner_single {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : ContDiffAt ℝ 2 φ x) (i j : Fin n) :
    ⟪hessian φ x (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫ =
      fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1) := by
  rw [hessian_inner]
  have := (differentiableAt_fderiv h).hasFDerivAt.clm_apply
    (hasFDerivAt_const (EuclideanSpace.single i (1 : ℝ)) x)
  rw [this.fderiv]
  simp

/-- The Hessian determinant is the determinant of the matrix of the Hessian in the standard
basis. No regularity is needed. -/
theorem det_hessian_eq_det_matrix (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (hessian φ x).det = Matrix.det (Matrix.of fun i j : Fin n =>
      ⟪hessian φ x (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  congr 1
  ext i j
  simp [LinearMap.toMatrix_apply, EuclideanSpace.inner_single_right]

/-! ### Affine change of variables -/

/-- The determinant of the adjoint of a real endomorphism is the determinant. -/
theorem det_continuousLinearMap_adjoint (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ
    (Fin n)) :
    (ContinuousLinearMap.adjoint A).det = A.det := by
  have hc : ∀ (v : EuclideanSpace ℝ (Fin n)) (i : Fin n),
      v i = ⟪v, EuclideanSpace.single i (1 : ℝ)⟫ := fun v i => by
    simp [EuclideanSpace.inner_single_right]
  rw [ContinuousLinearMap.det, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)),
    ← Matrix.det_transpose]
  congr 1
  ext i j
  simp only [Matrix.transpose_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe]
  rw [hc, hc, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]

/-- The function `ψ x = (φ (A x + b) - (⟪p, A x + b⟫ + a)) / c` of Lemma A (`lem:A`) is `C²` at
`x` when `φ` is `C²` at `A x + b`. -/
theorem contDiffAt_affine_comp {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (b p : EuclideanSpace ℝ (Fin n))
    (a c : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (h : ContDiffAt ℝ 2 φ (A x + b)) :
    ContDiffAt ℝ 2 (fun x => (φ (A x + b) - (⟪p, A x + b⟫ + a)) / c) x := by
  have hT : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) => A x + b) x :=
    (A.contDiff.contDiffAt).add contDiffAt_const
  have h1 : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) => φ (A x + b)) x := h.comp x hT
  have h2 : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) => ⟪p, A x + b⟫ + a) x :=
    (contDiffAt_const.inner ℝ hT).add contDiffAt_const
  exact (h1.sub h2).div_const c

/-- The gradient of `ψ x = (φ (A x + b) - (⟪p, A x + b⟫ + a)) / c` at a point where `φ ∘ T` is
differentiable. -/
theorem gradient_affine_comp {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (b p : EuclideanSpace ℝ (Fin n))
    (a c : ℝ) {y : EuclideanSpace ℝ (Fin n)}
    (h : DifferentiableAt ℝ φ (A y + b)) :
    gradient (fun x => (φ (A x + b) - (⟪p, A x + b⟫ + a)) / c) y =
      c⁻¹ • ContinuousLinearMap.adjoint
          (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
          (gradient φ (A y + b) - p) := by
  have hT : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => A x + b)
      (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) y := A.hasFDerivAt.add_const b
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => φ (A x + b))
      ((fderiv ℝ φ (A y + b)).comp (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) y
      :=
    h.hasFDerivAt.comp y hT
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => ⟪p, A x + b⟫ + a)
      ((innerSL ℝ p).comp (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) y :=
    ((innerSL ℝ p).hasFDerivAt.comp y hT).add_const a
  have h3 := (h1.sub h2).mul_const c⁻¹
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_gradient_left]
  simp only [div_eq_mul_inv]
  have h4 : fderiv ℝ (fun x => (φ (A x + b) - (⟪p, A x + b⟫ + a)) * c⁻¹) y = _ := h3.fderiv
  rw [h4, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left, inner_sub_left,
    inner_gradient_left]
  simp

/-- The operator identity `D²ψ = c⁻¹ Aᵀ D²φ A` for `ψ x = (φ (A x + b) - ℓ (A x + b)) / c`
(proof of Lemma A, `lem:A`). -/
theorem hessian_affine_comp {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (b p : EuclideanSpace ℝ (Fin n))
    (a c : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (h : ContDiffAt ℝ 2 φ (A x + b)) :
    hessian (fun x => (φ (A x + b) - (⟪p, A x + b⟫ + a)) / c) x =
      c⁻¹ • (ContinuousLinearMap.adjoint
          (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))).comp
        ((hessian φ (A x + b)).comp
          (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) := by
  have hT : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => A x + b)
      (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x := A.hasFDerivAt.add_const b
  have hc : ContinuousAt (fun x : EuclideanSpace ℝ (Fin n) => A x + b) x := hT.continuousAt
  have hev : gradient (fun x => (φ (A x + b) - (⟪p, A x + b⟫ + a)) / c) =ᶠ[𝓝 x]
      fun y => c⁻¹ • ContinuousLinearMap.adjoint
          (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
          (gradient φ (A y + b) - p) := by
    filter_upwards [hc.eventually (eventually_differentiableAt h)] with y hy
    exact gradient_affine_comp A b p a c hy
  have hg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => gradient φ (A y + b))
      ((hessian φ (A x + b)).comp (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) x
          :=
    HasFDerivAt.comp (g := gradient φ) x (differentiableAt_gradient h).hasFDerivAt hT
  have h4 := (((ContinuousLinearMap.adjoint (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ
      (Fin n))).hasFDerivAt.comp x
    (hg.sub_const p)).const_smul c⁻¹)
  rw [hessian_def, hev.fderiv_eq]
  exact h4.fderiv

/-- The determinant identity `det D²ψ = (det A)² c⁻ⁿ det D²φ` for
`ψ x = (φ (A x + b) - ℓ (A x + b)) / c` (proof of Lemma A, `lem:A`). The hypothesis `c ≠ 0` is
not needed, because division by zero is zero in Lean (for `n = 0` both sides are `1`). -/
theorem det_hessian_affine_comp {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (b p : EuclideanSpace ℝ (Fin n))
    (a c : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (h : ContDiffAt ℝ 2 φ (A x + b)) :
    (hessian (fun x => (φ (A x + b) - (⟪p, A x + b⟫ + a)) / c) x).det =
      (hessian φ (A x + b)).det *
          (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det ^ 2 / c ^ n := by
  rw [hessian_affine_comp A b p a c h, ContinuousLinearMap.det,
      ContinuousLinearMap.toLinearMap_smul,
    LinearMap.det_smul, ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp, LinearMap.det_comp]
  have h1 := det_continuousLinearMap_adjoint (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ
      (Fin n))
  rw [ContinuousLinearMap.det] at h1
  rw [h1, finrank_euclideanSpace_fin, inv_pow]
  simp only [ContinuousLinearMap.det]
  ring

/-! ### Model cases -/

/-- The gradient of the model quadratic `k / 2 * ‖x - x₁‖ ^ 2 + ⟪p, x⟫ + a`. -/
theorem gradient_quadratic (k a : ℝ) (p x₁ : EuclideanSpace ℝ (Fin n)) :
    gradient (fun x : EuclideanSpace ℝ (Fin n) => k / 2 * ‖x - x₁‖ ^ 2 + ⟪p, x⟫ + a) =
      fun x => k • (x - x₁) + p := by
  funext y
  have h1 := ((((hasFDerivAt_id y).sub_const x₁).norm_sq.const_mul (k / 2)).add
    (innerSL ℝ p).hasFDerivAt).add_const a
  refine ext_inner_right ℝ fun w => ?_
  have h2 : fderiv ℝ
      (fun x : EuclideanSpace ℝ (Fin n) => k / 2 * ‖x - x₁‖ ^ 2 + ⟪p, x⟫ + a) y = _ :=
    h1.fderiv
  rw [inner_gradient_left, h2]
  simp [inner_add_left, inner_sub_left, real_inner_smul_left]
  ring

/-- The model quadratic `k / 2 * ‖x - x₁‖ ^ 2 + ⟪p, x⟫ + a` is smooth. -/
theorem contDiff_quadratic (k a : ℝ) (p x₁ : EuclideanSpace ℝ (Fin n)) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun x : EuclideanSpace ℝ (Fin n) => k / 2 * ‖x - x₁‖ ^ 2 + ⟪p, x⟫ + a) :=
  ((contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).add
    (contDiff_const.inner ℝ contDiff_id)).add contDiff_const

/-- The Hessian of the model quadratic `k / 2 * ‖x - x₁‖ ^ 2 + ⟪p, x⟫ + a` is `k • id`. -/
theorem hessian_quadratic (k a : ℝ) (p x₁ x : EuclideanSpace ℝ (Fin n)) :
    hessian (fun x : EuclideanSpace ℝ (Fin n) => k / 2 * ‖x - x₁‖ ^ 2 + ⟪p, x⟫ + a) x =
      k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  rw [hessian_def, gradient_quadratic]
  exact ((((hasFDerivAt_id x).sub_const x₁).const_smul k).add_const p).fderiv

/-- The Hessian determinant of the model quadratic `k / 2 * ‖x - x₁‖ ^ 2 + ⟪p, x⟫ + a` is
`k ^ n`. -/
theorem det_hessian_quadratic (k a : ℝ) (p x₁ x : EuclideanSpace ℝ (Fin n)) :
    (hessian (fun x : EuclideanSpace ℝ (Fin n) => k / 2 * ‖x - x₁‖ ^ 2 + ⟪p, x⟫ + a) x).det =
      k ^ n := by
  rw [hessian_quadratic, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
    LinearMap.det_smul, finrank_euclideanSpace_fin]
  simp

/-- An affine function has zero Hessian. -/
theorem hessian_affine (p : EuclideanSpace ℝ (Fin n)) (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hessian (fun x : EuclideanSpace ℝ (Fin n) => ⟪p, x⟫ + a) x = 0 := by
  have h : gradient (fun x : EuclideanSpace ℝ (Fin n) => ⟪p, x⟫ + a) = fun _ => p := by
    funext y
    have h1 := (innerSL ℝ p).hasFDerivAt.add_const (x := y) a
    refine ext_inner_right ℝ fun w => ?_
    rw [inner_gradient_left]
    exact congrArg (fun L => L w) h1.fderiv
  rw [hessian_def, h]
  exact (hasFDerivAt_const p x).fderiv

/-! ### Positive semidefinite Hessian implies convexity -/

/-- A `C²` function on an open convex set whose Hessian is positive semidefinite at every point
is convex (`lem:B#psd-hessian-convex`). -/
theorem convexOn_of_hessian_nonneg {s : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hs : IsOpen s) (hconv : Convex ℝ s)
    (hφ : ContDiffOn ℝ 2 φ s) (hpsd : ∀ x ∈ s, ∀ v, 0 ≤ ⟪hessian φ x v, v⟫) :
    ConvexOn ℝ s φ := by
  refine ⟨hconv, fun x hx y hy a b ha hb hab => ?_⟩
  set γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t => x + t • (y - x) with hγdef
  have hγ : ∀ t, HasDerivAt γ (y - x) t := fun t => by
    have h := ((hasDerivAt_id t).smul_const (y - x)).const_add x
    simp only [id, one_smul] at h
    exact h
  have hγc : Continuous γ := by fun_prop
  set I : Set ℝ := γ ⁻¹' s with hI
  have hIo : IsOpen I := hs.preimage hγc
  have hIc : Convex ℝ I := by
    have : γ = AffineMap.lineMap x y := by
      funext t; simp [hγdef, AffineMap.lineMap_apply, add_comm]
    rw [hI, this]
    exact hconv.affine_preimage _
  have hC : ∀ t ∈ I, ContDiffAt ℝ 2 φ (γ t) := fun t ht => hφ.contDiffAt (hs.mem_nhds ht)
  have hd1 : ∀ t ∈ I, HasDerivAt (φ ∘ γ) (fderiv ℝ φ (γ t) (y - x)) t := fun t ht =>
    ((hC t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hγ t)
  have hd2 : ∀ t ∈ I, HasDerivAt (fun t => fderiv ℝ φ (γ t) (y - x))
      (fderiv ℝ (fderiv ℝ φ) (γ t) (y - x) (y - x)) t := fun t ht => by
    have h1 := (differentiableAt_fderiv (hC t ht)).hasFDerivAt.comp_hasDerivAt t (hγ t)
    simpa using h1.clm_apply (hasDerivAt_const t (y - x))
  have hev : ∀ t ∈ I, deriv (φ ∘ γ) =ᶠ[𝓝 t] fun t => fderiv ℝ φ (γ t) (y - x) := fun t ht => by
    filter_upwards [hIo.mem_nhds ht] with r hr using (hd1 r hr).deriv
  have hg : ConvexOn ℝ I (φ ∘ γ) := by
    refine convexOn_of_deriv2_nonneg hIc
      (fun t ht => (hd1 t ht).continuousAt.continuousWithinAt) ?_ ?_ ?_
    · rw [hIo.interior_eq]
      exact fun t ht => (hd1 t ht).differentiableAt.differentiableWithinAt
    · rw [hIo.interior_eq]
      exact fun t ht =>
        ((hd2 t ht).congr_of_eventuallyEq (hev t ht)).differentiableAt.differentiableWithinAt
    · rw [hIo.interior_eq]
      intro t ht
      have : deriv^[2] (φ ∘ γ) t = fderiv ℝ (fderiv ℝ φ) (γ t) (y - x) (y - x) := by
        simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply]
        exact ((hd2 t ht).congr_of_eventuallyEq (hev t ht)).deriv
      rw [this, ← hessian_inner]
      exact hpsd _ ht _
  have h0 : (0 : ℝ) ∈ I := by simpa [hI, hγdef] using hx
  have h1 : (1 : ℝ) ∈ I := by simpa [hI, hγdef] using hy
  have key := hg.2 h0 h1 ha hb hab
  have e1 : γ (a • (0 : ℝ) + b • (1 : ℝ)) = a • x + b • y := by
    have ha' : a = 1 - b := by linarith
    simp only [hγdef, smul_eq_mul, mul_zero, zero_add, mul_one, ha']
    module
  rw [Function.comp_apply, e1] at key
  simpa [hγdef] using key

end MongeAmpere

end
