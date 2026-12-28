/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import MongeAmpere.Statements.StrictConvexity.DetHessianGE
public import MongeAmpere.Statements.StrictConvexity.DetHessianLE
public import MongeAmpere.Statements.StrictConvexity.StrictConvexAt
public import MongeAmpere.StrictConvexity.DifferentiabilityOfStrictConvexity

/-!
# Uniqueness of the supporting plane (Corollary 1)

Proved in this library: Corollary 1 (`cor:1`).
-/

public section

namespace MongeAmpere

open Topology Set Filter
open scoped InnerProductSpace

/-- Corollary 1 (`cor:1`): let `Ω` be a convex domain and `u` a convex viscosity solution of
`lam₁ ≤ det D²u ≤ lam₂` in `Ω`. If `u` is strictly convex at `x₀ ∈ Ω`, then `u` has exactly one
supporting affine function at `x₀`. If `u` is strictly convex at every point of `Ω`, then `u` is
differentiable on `Ω` and `C¹` on `Ω`. -/
theorem existsUnique_isSupportingAt_of_strictConvexAt {n : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ} {lam₁ lam₂ : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_conv : Convex ℝ Ω)
    (hu_conv : ConvexOn ℝ Ω u) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam : lam₁ ≤ lam₂)
    (hu_ge : DetHessianGE Ω u lam₁) (hu_le : DetHessianLE Ω u lam₂) :
    (∀ x₀ ∈ Ω, StrictConvexAt Ω u x₀ → ∃! p, IsSupportingAt Ω u x₀ p) ∧
      ((∀ x₀ ∈ Ω, StrictConvexAt Ω u x₀) → DifferentiableOn ℝ u Ω ∧ ContDiffOn ℝ 1 u Ω) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.existsUnique_isSupportingAt_of_strictConvexAt hΩ_open hΩ_ne hΩ_conv hu_conv hlam₁ hlam₂ hlam hu_ge hu_le
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere

end
-- FROZEN_ANCHOR_SUFFIX_END
