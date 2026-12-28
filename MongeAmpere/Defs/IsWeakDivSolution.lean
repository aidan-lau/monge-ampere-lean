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
public import MongeAmpere.Defs.IsTestFunctionOn
public import MongeAmpere.Defs.MemW1pLoc

/-!
# Definition of `IsWeakDivSolution`

Shared definition used in the public statements.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology ContDiff InnerProductSpace

namespace MongeAmpere

variable {d : ℕ}

/-- `∇·(a∇u) = g + ∇·F` weakly in `U`: `u ∈ H^1_loc(U)` with weak gradient `Du`, and
`∫_U a∇u·∇η = ∫_U F·∇η - ∫_U g η` for every `η ∈ C_c^∞(U)`, where
`(a∇u)·∇η = ∑_i ∑_j a_{ij} ∂_j u ∂_i η`; the three integrands are integrable on `U`, so the
identity is between genuine integrals. -/
def IsWeakDivSolution (U : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (Du : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  MemW1pLoc 2 U u Du ∧
    ∀ η, IsTestFunctionOn U η →
      IntegrableOn
        (fun x => ∑ i, ∑ j, a x i j * Du x j * fderiv ℝ η x (EuclideanSpace.single i 1)) U ∧
      IntegrableOn (fun x => ∑ i, F x i * fderiv ℝ η x (EuclideanSpace.single i 1)) U ∧
      IntegrableOn (fun x => g x * η x) U ∧
      ∫ x in U, ∑ i, ∑ j, a x i j * Du x j * fderiv ℝ η x (EuclideanSpace.single i 1) =
        (∫ x in U, ∑ i, F x i * fderiv ℝ η x (EuclideanSpace.single i 1)) - ∫ x in U, g x * η x

end MongeAmpere

end
