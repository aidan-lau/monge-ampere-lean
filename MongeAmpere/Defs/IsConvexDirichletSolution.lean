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
public import MongeAmpere.Defs.HessianMatrix

/-!
# Definition of `IsConvexDirichletSolution`

Shared definition used in the public statements.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace MongeAmpere

/-- `u` is a convex classical solution of `det D²u = f` in `Ω`, `u = 0` on `∂Ω`. -/
structure IsConvexDirichletSolution {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  convexOn : ConvexOn ℝ (closure Ω) u
  continuousOn : ContinuousOn u (closure Ω)
  contDiffOn : ContDiffOn ℝ 2 u Ω
  det_hessian : ∀ x ∈ Ω, (hessianMatrix u x).det = f x
  eq_zero_of_mem_frontier : ∀ x ∈ frontier Ω, u x = 0

end MongeAmpere

end
