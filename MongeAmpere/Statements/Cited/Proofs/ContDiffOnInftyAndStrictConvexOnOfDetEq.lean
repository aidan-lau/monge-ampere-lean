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
public import MongeAmpere.InteriorC2Alpha.Applications.SmoothRightHandSide

/-!
# Proof of `MongeAmpere.contDiffOn_infty_and_strictConvexOn_of_det_eq`

Exports `MongeAmpere.Proofs.contDiffOn_infty_and_strictConvexOn_of_det_eq`, the proof of the public
theorem `MongeAmpere.contDiffOn_infty_and_strictConvexOn_of_det_eq`.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Matrix

namespace MongeAmpere.Proofs

/-- Figalli, Theorem 3.10 (interior smoothness), proved from the `MongeAmpere` library
(`InteriorSmoothness.contDiffOn_and_strictConvexOn_of_det_hessianMatrix_eq`). -/
theorem contDiffOn_infty_and_strictConvexOn_of_det_eq {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω)
    (hΩ_convex : Convex ℝ Ω) {u f : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (hdet : ∀ x ∈ Ω, (hessianMatrix u x).det = f x)
    (hpos : ∀ x ∈ Ω, (hessianMatrix u x).PosDef) :
    ContDiffOn ℝ ∞ u Ω ∧ StrictConvexOn ℝ Ω u :=
  InteriorSmoothness.contDiffOn_and_strictConvexOn_of_det_hessianMatrix_eq hΩ_open hΩ_convex hu hf
    hdet hpos

end MongeAmpere.Proofs

end
