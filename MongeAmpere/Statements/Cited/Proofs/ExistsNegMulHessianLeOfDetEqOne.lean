/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.WithDensity
public import MongeAmpere.Defs.HessianMatrix
public import MongeAmpere.Pogorelov.Sections.ZeroBoundaryPogorelov

/-!
# Proof of `MongeAmpere.exists_neg_mul_hessian_le_of_det_eq_one`

Exports `MongeAmpere.Proofs.exists_neg_mul_hessian_le_of_det_eq_one`, the proof of the public
theorem `MongeAmpere.exists_neg_mul_hessian_le_of_det_eq_one`.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Matrix

namespace MongeAmpere.Proofs

/-- Gutiérrez, Lemma 4.1.1 (interior Pogorelov estimate), proved from the `MongeAmpere` library
(`InteriorPogorelov.pogorelov_interior`, via `exists_abs_mul_norm_hessian_le`). -/
theorem exists_neg_mul_hessian_le_of_det_eq_one {d : ℕ} (M : ℝ) :
    ∃ C : ℝ, ∀ (S : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ),
      IsOpen S → Bornology.IsBounded S → Convex ℝ S →
      ConvexOn ℝ S u → ContDiffOn ℝ ∞ u (closure S) → (∀ x ∈ frontier S, u x = 0) →
      (∀ x ∈ S, (hessianMatrix u x).det = 1) → (∀ x ∈ S, ‖fderiv ℝ u x‖ ≤ M) →
      ∀ x ∈ S, ∀ v : EuclideanSpace ℝ (Fin d),
        -u x * fderiv ℝ (fderiv ℝ u) x v v ≤ C * ‖v‖ ^ 2 :=
  InteriorPogorelov.pogorelov_interior M

end MongeAmpere.Proofs

end
