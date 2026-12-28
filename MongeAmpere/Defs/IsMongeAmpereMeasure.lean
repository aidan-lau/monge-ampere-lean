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
public import MongeAmpere.Defs.SubdifferentialImage

/-!
# Definition of `IsMongeAmpereMeasure`

Shared definition used in the public statements.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology ContDiff InnerProductSpace

namespace MongeAmpere

variable {d : ℕ}

/-- `μ` is the Monge–Ampère measure of `u` in `Ω`: `|∂u(A)| = μ(A)` for every Borel set `A ⊆ Ω`
(Figalli, Def. 2.4). A convex `u` with this property is an Aleksandrov solution of
`det D²u = μ` in `Ω`. -/
def IsMongeAmpereMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ A ⊆ Ω, MeasurableSet A → volume (subdifferentialImage Ω u A) = μ A

end MongeAmpere

end
