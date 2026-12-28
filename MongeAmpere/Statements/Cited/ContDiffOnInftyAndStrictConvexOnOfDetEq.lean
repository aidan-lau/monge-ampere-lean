/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.WithDensity
public import MongeAmpere.Defs.HessianMatrix
public import MongeAmpere.Statements.Cited.Proofs.ContDiffOnInftyAndStrictConvexOnOfDetEq

/-!
# Interior smoothness and strict convexity

A. Figalli, *The Monge–Ampère Equation and Its Applications*, Theorem 3.10. Proved in this library:
the proof is `MongeAmpere.Proofs.contDiffOn_infty_and_strictConvexOn_of_det_eq`, in
`Statements/Cited/Proofs/ContDiffOnInftyAndStrictConvexOnOfDetEq.lean`.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Matrix

namespace MongeAmpere

/-- Figalli, Theorem 3.10. Interior smoothness: a `C²` solution of `det D²u = f` in an open
convex `Ω` with `D²u > 0` and `f` smooth is smooth and strictly convex in `Ω`. -/
theorem contDiffOn_infty_and_strictConvexOn_of_det_eq {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω)
    (hΩ_convex : Convex ℝ Ω) {u f : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (hdet : ∀ x ∈ Ω, (hessianMatrix u x).det = f x)
    (hpos : ∀ x ∈ Ω, (hessianMatrix u x).PosDef) :
    ContDiffOn ℝ ∞ u Ω ∧ StrictConvexOn ℝ Ω u :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.contDiffOn_infty_and_strictConvexOn_of_det_eq hΩ_open hΩ_convex hu hf hdet hpos
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere

end
-- FROZEN_ANCHOR_SUFFIX_END
