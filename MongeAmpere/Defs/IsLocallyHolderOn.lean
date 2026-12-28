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
# Definition of `IsLocallyHolderOn`

Shared definition used in the public statements.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology ContDiff InnerProductSpace

namespace MongeAmpere

variable {d : ℕ}

/-- `f` is `α`-Hölder continuous on every compact subset of `U` (the space `C^α(U)` of
Gilbarg–Trudinger, Section 4.1, is the case `f` = a function or its derivative of top order). -/
def IsLocallyHolderOn {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] (α : ℝ≥0)
    (U : Set X) (f : X → Y) : Prop :=
  ∀ K ⊆ U, IsCompact K → ∃ C : ℝ≥0, HolderOnWith C α f K

end MongeAmpere

end
