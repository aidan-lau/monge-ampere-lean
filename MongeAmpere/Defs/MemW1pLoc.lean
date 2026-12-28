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
public import MongeAmpere.Defs.HasWeakGradientOn

/-!
# Definition of `MemW1pLoc`

Shared definition used in the public statements.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology ContDiff InnerProductSpace

namespace MongeAmpere

variable {d : ℕ}

/-- `u ∈ W^{1,p}_loc(U)` with weak gradient `G`: `G` is a weak gradient of `u` in `U`, and `u`, `G`
are in `L^p` on every compact subset of `U`. `H^1_loc` is the case `p = 2`. -/
def MemW1pLoc (p : ℝ≥0∞) (U : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  HasWeakGradientOn U u G ∧
    ∀ K ⊆ U, IsCompact K → MemLp u p (volume.restrict K) ∧ MemLp G p (volume.restrict K)

end MongeAmpere

end
