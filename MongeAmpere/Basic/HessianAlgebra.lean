/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Defs.HessianMatrix
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Calculus of the Hessian matrix

* `hessianMatrix_apply_comm`, `hessianMatrix_isSymm`: symmetry for functions of class `C²`;
* `continuousOn_hessianMatrix_apply`: its entries are continuous for `f ∈ C²(U)`;
* `hessianMatrix_lineComb`: `D²(a f + b g) = a D²f + b D²g`;
* `hessianMatrix_affine`: affine functions have zero Hessian;
* `hessianMatrix_comp_affine`: the Hessian of `y ↦ v(x + T y)` for an invertible linear `T`.
-/

public section

open MeasureTheory Set Filter Metric Finset Matrix
open scoped Topology ContDiff

namespace MongeAmpere

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The Hessian matrix of a function that is `C²` at `x` is symmetric. -/
theorem hessianMatrix_apply_comm {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) (i j : Fin d) :
    hessianMatrix u x i j = hessianMatrix u x j i :=
  (hu.isSymmSndFDerivAt (by simp)) _ _

theorem hessianMatrix_isSymm {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) : (hessianMatrix u x).IsSymm :=
  Matrix.IsSymm.ext fun i j => hessianMatrix_apply_comm hu j i

/-- The entries of a Hessian of a `C²(U)` function are continuous on `U`. -/
theorem continuousOn_hessianMatrix_apply {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 2 f U) (k l : Fin d) :
    ContinuousOn (fun x => hessianMatrix f x k l) U :=
  (((hf.fderiv_of_isOpen hU (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hU
    le_rfl).clm_apply continuousOn_const).clm_apply continuousOn_const

/-- **Hessian of a linear combination**: for `f, g` of class `C²` at `x`,
`D²(a f + b g)(x) = a D²f(x) + b D²g(x)`. -/
theorem hessianMatrix_lineComb {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) (a b : ℝ) :
    hessianMatrix (fun y => a * f y + b * g y) x
      = a • hessianMatrix f x + b • hessianMatrix g x := by
  have hev : fderiv ℝ (fun y => a * f y + b * g y) =ᶠ[𝓝 x]
      fun y => a • fderiv ℝ f y + b • fderiv ℝ g y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hfy hgy
    have hfd : DifferentiableAt ℝ f y := hfy.differentiableAt (by norm_num)
    have hgd : DifferentiableAt ℝ g y := hgy.differentiableAt (by norm_num)
    rw [fderiv_fun_add (hfd.const_mul a) (hgd.const_mul b), fderiv_const_mul hfd,
      fderiv_const_mul hgd]
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg2 : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 := ((hf2.hasFDerivAt.const_smul a).add (hg2.hasFDerivAt.const_smul b)).fderiv
  ext i j
  change fderiv ℝ (fderiv ℝ (fun y => a * f y + b * g y)) x _ _ = _
  rw [hev.fderiv_eq]
  erw [h2]
  simp [hessianMatrix]

/-- An affine function `ℓ + c` has zero Hessian. -/
theorem hessianMatrix_affine (ℓ : E →L[ℝ] ℝ) (c : ℝ) (x : E) :
    hessianMatrix (fun y => ℓ y + c) x = 0 := by
  have h : fderiv ℝ (fun y => ℓ y + c) = fun _ => ℓ :=
    funext fun y => (ℓ.hasFDerivAt.add_const c).fderiv
  ext i j
  simp [hessianMatrix, h]

/-- Iterated derivatives after an affine change of variables `w(y) = v(x + T y)`:
`Dⁿw(y) = Dⁿv(x + T y)(T ·, …, T ·)`. -/
theorem iteratedFDeriv_comp_affine (T : E ≃L[ℝ] E) (v : E → ℝ) (x y : E) (n : ℕ) :
    iteratedFDeriv ℝ n (fun w => v (x + T w)) y =
      (iteratedFDeriv ℝ n v (x + T y)).compContinuousLinearMap fun _ => (T : E →L[ℝ] E) := by
  have h := T.iteratedFDerivWithin_comp_right (fun z => v (x + z)) uniqueDiffOn_univ
    (mem_univ (T y)) n
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
  have h2 : iteratedFDeriv ℝ n (fun z => v (x + z)) (T y) = iteratedFDeriv ℝ n v (x + T y) :=
    iteratedFDeriv_comp_add_left n x (T y)
  rw [h2] at h
  exact h

/-- The Hessian after an affine change of variables: `D²w(y)(eᵢ, eⱼ) = D²v(x + T y)(T eᵢ, T eⱼ)`
for `w(y) = v(x + T y)`. -/
theorem hessianMatrix_comp_affine (T : E ≃L[ℝ] E) (v : E → ℝ) (x y : E) (i j : Fin d) :
    hessianMatrix (fun w => v (x + T w)) y i j = fderiv ℝ (fderiv ℝ v) (x + T y)
      (T (EuclideanSpace.single i 1)) (T (EuclideanSpace.single j 1)) := by
  have h := congrArg (fun A => A ![EuclideanSpace.single i 1, EuclideanSpace.single j 1])
    (iteratedFDeriv_comp_affine T v x y 2)
  simp only [iteratedFDeriv_two_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    at h
  simpa [hessianMatrix] using h

end MongeAmpere
