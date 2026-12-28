/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Definition of `HolderNormLE`

Shared definition used in the public statements.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology ContDiff InnerProductSpace

namespace MongeAmpere

variable {d : ℕ}

/-- `‖u‖_{C^{k,α}(U)} ≤ K`: every derivative of order `j ≤ k` is bounded by `K` on `U`, and the
`k`-th derivative is `α`-Hölder on `U` with constant `K`; `u` is `C^k` on `U`, so the derivatives
are genuine (for open `U` the global derivative
`iteratedFDeriv ℝ j u` agrees on `U` with the derivative of `u|_U`). -/
def HolderNormLE {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (α : ℝ≥0)
    (U : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → F) (K : ℝ≥0) : Prop :=
  ContDiffOn ℝ k u U ∧ (∀ j ≤ k, ∀ x ∈ U, ‖iteratedFDeriv ℝ j u x‖ ≤ K) ∧
    HolderOnWith K α (iteratedFDeriv ℝ k u) U

end MongeAmpere

end
