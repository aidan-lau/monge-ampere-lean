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
public import MongeAmpere.Defs.IsMongeAmpereMeasure
public import MongeAmpere.Statements.Cited.Proofs.ExistsUniqueDirichletIsMongeAmpereMeasure

/-!
# The Dirichlet problem in the Aleksandrov sense

A. Figalli, *The Monge–Ampère Equation and Its Applications*, Theorem 2.13. Proved in this library:
the proof is `MongeAmpere.Proofs.existsUnique_dirichlet_isMongeAmpereMeasure`, in
`Statements/Cited/Proofs/ExistsUniqueDirichletIsMongeAmpereMeasure.lean`.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Matrix

namespace MongeAmpere

/-- Figalli, Theorem 2.13. Existence and uniqueness for the Dirichlet problem in the
Aleksandrov sense on a bounded open convex `Ω`: for a Borel measure `μ` with `μ(Ω) < ∞` and an
affine function `ℓ`, there is a convex `u ∈ C(Ω̄)` with Monge–Ampère measure `μ` in `Ω` and
`u = ℓ` on `∂Ω`, and any two such functions agree on `Ω̄`. (Figalli states `ℓ = 0`; the affine
case follows by subtracting `ℓ`, which translates every subgradient.) -/
theorem existsUnique_dirichlet_isMongeAmpereMeasure {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_convex : Convex ℝ Ω)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (hμ : μ Ω < ⊤)
    (ℓ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    (∃ u : EuclideanSpace ℝ (Fin d) → ℝ, ConvexOn ℝ Ω u ∧ ContinuousOn u (closure Ω) ∧
      IsMongeAmpereMeasure Ω u μ ∧ ∀ x ∈ frontier Ω, u x = ℓ x) ∧
    ∀ u v : EuclideanSpace ℝ (Fin d) → ℝ,
      ConvexOn ℝ Ω u → ContinuousOn u (closure Ω) → IsMongeAmpereMeasure Ω u μ →
      (∀ x ∈ frontier Ω, u x = ℓ x) →
      ConvexOn ℝ Ω v → ContinuousOn v (closure Ω) → IsMongeAmpereMeasure Ω v μ →
      (∀ x ∈ frontier Ω, v x = ℓ x) →
      EqOn u v (closure Ω) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.existsUnique_dirichlet_isMongeAmpereMeasure hd hΩ_open hΩ_bdd hΩ_convex μ hμ ℓ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere

end
-- FROZEN_ANCHOR_SUFFIX_END
