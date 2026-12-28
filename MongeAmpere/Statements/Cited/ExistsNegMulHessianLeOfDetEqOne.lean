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
public import MongeAmpere.Statements.Cited.Proofs.ExistsNegMulHessianLeOfDetEqOne

/-!
# Interior Pogorelov estimate

C. E. Gutiérrez, *The Monge–Ampère Equation*, Lemma 4.1.1. Proved in this
library: the proof is `MongeAmpere.Proofs.exists_neg_mul_hessian_le_of_det_eq_one`, in
`Statements/Cited/Proofs/ExistsNegMulHessianLeOfDetEqOne.lean`.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Matrix

namespace MongeAmpere

/-- Gutiérrez, Lemma 4.1.1. Interior Pogorelov estimate: there is `C`, depending only on `d`
and the gradient bound `M`, such that for a bounded open convex `S` and a convex `u`, smooth on
`S̄`, with `u = 0` on `∂S`, `det D²u = 1` in `S` and `|∇u| ≤ M` in `S`,
`(-u(x)) D²u(x)[v, v] ≤ C|v|²` for `x ∈ S` and all `v`, i.e. `(-u)|D²u| ≤ C`. -/
theorem exists_neg_mul_hessian_le_of_det_eq_one {d : ℕ} (M : ℝ) :
    ∃ C : ℝ, ∀ (S : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ),
      IsOpen S → Bornology.IsBounded S → Convex ℝ S →
      ConvexOn ℝ S u → ContDiffOn ℝ ∞ u (closure S) → (∀ x ∈ frontier S, u x = 0) →
      (∀ x ∈ S, (hessianMatrix u x).det = 1) → (∀ x ∈ S, ‖fderiv ℝ u x‖ ≤ M) →
      ∀ x ∈ S, ∀ v : EuclideanSpace ℝ (Fin d),
        -u x * fderiv ℝ (fderiv ℝ u) x v v ≤ C * ‖v‖ ^ 2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.exists_neg_mul_hessian_le_of_det_eq_one M
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere

end
-- FROZEN_ANCHOR_SUFFIX_END
