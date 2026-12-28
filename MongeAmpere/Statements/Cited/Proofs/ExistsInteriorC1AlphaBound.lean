/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.WithDensity
public import MongeAmpere.Defs.HessianMatrix
public import MongeAmpere.C1Alpha.NormalizedC1AlphaEstimate

/-!
# Proof of `MongeAmpere.exists_interior_c1Alpha_bound`

Exports `MongeAmpere.Proofs.exists_interior_c1Alpha_bound`, the proof of the public theorem
`MongeAmpere.exists_interior_c1Alpha_bound`.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Matrix

namespace MongeAmpere.Proofs

/-- Figalli, Theorem 4.20 (interior `C^{1,β}` estimate on normalized domains), proved from
the `MongeAmpere` library (`InteriorC1Alpha.holder`:
`exists_holder_gradient_bound_of_hasSectionDoubling` with the doubling of
`exists_holderOnWith_gradient_of_density_bounds`, uniform strict convexity from Corollary 2(b)
(N2) and a Lipschitz bound from a paraboloid comparison). -/
theorem exists_interior_c1Alpha_bound {d : ℕ} {lam Λ D : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    ∃ β r₀ C : ℝ, β ∈ Ioo 0 1 ∧ r₀ ∈ Ioc 0 (1 / 4) ∧ 1 ≤ C ∧
      ∀ (G : Set (EuclideanSpace ℝ (Fin d))) (V : EuclideanSpace ℝ (Fin d) → ℝ),
        IsOpen G → Convex ℝ G → Metric.ball 0 1 ⊆ G → G ⊆ Metric.ball 0 D →
        ConvexOn ℝ G V → ContDiffOn ℝ 2 V G → ContinuousOn V (closure G) →
        (∀ y ∈ frontier G, V y = 0) →
        (∀ y ∈ G, lam ≤ (hessianMatrix V y).det ∧ (hessianMatrix V y).det ≤ Λ) →
        ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ∀ y ∈ Metric.ball x r₀,
          0 ≤ V y - (V x + fderiv ℝ V x (y - x)) ∧
            V y - (V x + fderiv ℝ V x (y - x)) ≤ C * ‖y - x‖ ^ (1 + β) :=
  InteriorC1Alpha.holder hlam hlamΛ

end MongeAmpere.Proofs

end
