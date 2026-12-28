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
public import MongeAmpere.Statements.Cited.Proofs.ExistsInteriorC1AlphaBound

/-!
# Interior `C^{1,β}` estimate

A. Figalli, *The Monge–Ampère Equation and Its Applications*, Theorem 4.20. Proved in this library:
the proof is `MongeAmpere.Proofs.exists_interior_c1Alpha_bound`, in
`Statements/Cited/Proofs/ExistsInteriorC1AlphaBound.lean`.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Matrix

namespace MongeAmpere

/-- Figalli, Theorem 4.20. Interior `C^{1,β}` estimate on normalized domains: there are
`β ∈ (0,1)`, `r₀ ∈ (0, 1/4]` and `C ≥ 1`, depending only on `d, λ, Λ, D`, such that for a
`D`-normalized open convex `G` and a convex `V ∈ C²(G) ∩ C(Ḡ)` with `V = 0` on `∂G` and
`λ ≤ det D²V ≤ Λ`, `0 ≤ V(y) - ℓ_x(y) ≤ C|y - x|^{1+β}` for `x ∈ B_{1/2}`, `y ∈ B_{r₀}(x)`. -/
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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.exists_interior_c1Alpha_bound hlam hlamΛ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere

end
-- FROZEN_ANCHOR_SUFFIX_END
