/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Basic.ConvexOnOfHessian
public import MongeAmpere.AlexandrovMeasure.MeasureOfContDiff
public import MongeAmpere.Statements.StrictConvexity.StrictConvexAt
public import MongeAmpere.Statements.StrictConvexity.IsSupportingAt
public import Mathlib.Algebra.Order.Star.Real

/-!
# Bridge B6 to the `MongeAmpere` library: strict convexity

* `strictConvexAt_of_strictConvexOn`: Mathlib's `StrictConvexOn ℝ U u` gives the library's
  pointwise `MongeAmpere.StrictConvexAt U u x₀` (every supporting affine function touches only at
  `x₀`) at every `x₀ ∈ U`;
* `strictConvexAt_of_posDef_hessianMatrix`,
  `convexOn_of_posDef_hessianMatrix`: a positive definite Hessian on an open convex set;
* `posSemidef_hessianMatrix_of_convexOn`, `posDef_hessianMatrix_of_convexOn_of_det_pos`: a convex
  `C²` function with `det D²u > 0` has a positive definite Hessian.
-/

public section

open Set
open scoped InnerProductSpace

namespace MongeAmpere.Compat

variable {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℝ}

/-- B6: a strictly convex function on `U` is strictly convex (in the library's sense,
`def:strict`) at every point of `U`. -/
theorem strictConvexAt_of_strictConvexOn (hu : StrictConvexOn ℝ U u)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ U) : MongeAmpere.StrictConvexAt U u x₀ := by
  intro p hp
  ext x
  simp only [mem_sep_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hxU, hxeq⟩
    by_contra hne
    have hm : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x₀ ∈ U :=
      hu.1 hxU hx₀ (by norm_num) (by norm_num) (by norm_num)
    have hlt := hu.2 hxU hx₀ hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
    have hsupp := hp _ hm
    have hmx : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x₀ - x₀ = (1 / 2 : ℝ) • (x - x₀) := by module
    rw [hmx, inner_smul_right] at hsupp
    simp only [smul_eq_mul] at hlt
    have : ⟪p, x - x₀⟫_ℝ = u x - u x₀ := by linarith
    rw [this] at hsupp
    linarith
  · rintro rfl
    exact ⟨hx₀, by simp⟩

/-- B6: a positive definite Hessian on an open convex set gives the library's `StrictConvexAt`
at every point. -/
theorem strictConvexAt_of_posDef_hessianMatrix (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hu2 : ContDiffOn ℝ 2 u U) (hpd : ∀ x ∈ U, (hessianMatrix u x).PosDef) :
    ∀ x₀ ∈ U, MongeAmpere.StrictConvexAt U u x₀ := fun _ hx₀ =>
  strictConvexAt_of_strictConvexOn (strictConvexOn_of_posDef_hessianMatrix hUo hUc hu2 hpd) hx₀

/-- B6: a positive definite Hessian on an open convex set gives convexity. -/
theorem convexOn_of_posDef_hessianMatrix (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hu2 : ContDiffOn ℝ 2 u U) (hpd : ∀ x ∈ U, (hessianMatrix u x).PosDef) : ConvexOn ℝ U u :=
  (strictConvexOn_of_posDef_hessianMatrix hUo hUc hu2 hpd).convexOn

/-- B6: the Hessian matrix of a convex `C²` function on an open set is positive semidefinite. -/
theorem posSemidef_hessianMatrix_of_convexOn (hUo : IsOpen U) (hu : ConvexOn ℝ U u)
    (hu2 : ContDiffOn ℝ 2 u U) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    (hessianMatrix u x).PosSemidef := by
  rw [← toMatrix_hessianCLM hUo hu2 hx]
  exact (LinearMap.posSemidef_toMatrix_iff _).2 (isPositive_hessianCLM hUo hu hu2 hx)

/-- B6: a convex `C²` function on an open set with `det D²u(x) > 0` has a positive definite
Hessian at `x`. -/
theorem posDef_hessianMatrix_of_convexOn_of_det_pos (hUo : IsOpen U) (hu : ConvexOn ℝ U u)
    (hu2 : ContDiffOn ℝ 2 u U) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U)
    (hdet : 0 < (hessianMatrix u x).det) : (hessianMatrix u x).PosDef := by
  rw [(posSemidef_hessianMatrix_of_convexOn hUo hu hu2 hx).posDef_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det]
  exact hdet.ne'.isUnit

end MongeAmpere.Compat

end
