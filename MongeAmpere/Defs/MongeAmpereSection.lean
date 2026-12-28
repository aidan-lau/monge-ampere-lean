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
# Definition of `mongeAmpereSection`

Shared definition used in the public statements.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology ContDiff InnerProductSpace

namespace MongeAmpere

variable {d : ℕ}

/-- The section `S_h(u, x) = {y ∈ Ω : u(y) < u(x) + Du(x)(y - x) + h}` of `u` at `x` of height
`h`; `Ω` is the domain of `u` (`Ω = univ` for functions on `ℝ^d`). -/
noncomputable def mongeAmpereSection (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {y | y ∈ Ω ∧ u y < u x + fderiv ℝ u x (y - x) + h}

end MongeAmpere

end
