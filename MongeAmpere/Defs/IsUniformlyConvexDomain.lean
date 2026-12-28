/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Definition of `IsUniformlyConvexDomain`

Shared definition used in the public statements.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace MongeAmpere

/-- `Ω ⊆ ℝ^d` is a bounded, uniformly convex domain with `C^{k,α}` boundary: a nonempty bounded
open convex set `Ω = {ρ < 0}` for a defining function `ρ ∈ C^{k,α}_loc(ℝ^d)` whose gradient does
not vanish on `{ρ = 0} = ∂Ω` and whose Hessian is uniformly positive definite there. -/
structure IsUniformlyConvexDomain {d : ℕ} (k : ℕ) (α : ℝ≥0) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    Prop where
  isOpen : IsOpen Ω
  nonempty : Ω.Nonempty
  isBounded : Bornology.IsBounded Ω
  convex : Convex ℝ Ω
  exists_definingFunction : ∃ ρ : EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ k ρ ∧
    (∀ r : ℝ, ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDeriv ℝ k ρ) (Metric.closedBall 0 r)) ∧
    Ω = {x | ρ x < 0} ∧
    (∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) ∧
    ∃ c > (0 : ℝ), ∀ x, ρ x = 0 → ∀ v, c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ ρ) x v v

end MongeAmpere

end
