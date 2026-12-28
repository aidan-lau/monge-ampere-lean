/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import MongeAmpere.Statements.StrictConvexity.HasGaussCurvatureBetween
public import MongeAmpere.StrictConvexity.GaussCurvature.StrictlyConvexSurface

/-!
# Strict convexity and `C¹` regularity of `∂Γ` (Corollary 3(a))

Proved in this library, and used in the W^{2,p} paper: Corollary 3(a) (`cor:3`).
-/

public section

namespace MongeAmpere

open Topology Set
open scoped InnerProductSpace

/-- Corollary 3(a) (`cor:3`): let `n ≥ 2` and `Γ` compact convex with `B̄₁ ⊆ Γ ⊆ B̄ₙ`, with Gauss
curvature `0 < lam₁ ≤ 𝒢 ≤ lam₂` in the viscosity sense (`def:gauss`). Then `∂Γ` is a strictly
convex `C¹` surface: every supporting hyperplane `{x | ⟪ν, x - p⟫ = 0}` (`p ∈ Γ`, `ν` a unit
vector with `⟪ν, x - p⟫ ≤ 0` on `Γ`) meets `Γ` only at `p`, and every boundary point has a unique
outward unit normal. -/
theorem supportingHyperplane_inter_eq_singleton_of_hasGaussCurvatureBetween {n : ℕ}
    (hn : 2 ≤ n) {Γ : Set (EuclideanSpace ℝ (Fin n))} {lam₁ lam₂ : ℝ}
    (hΓ_compact : IsCompact Γ) (hΓ_conv : Convex ℝ Γ) (hΓ_in : Metric.closedBall 0 1 ⊆ Γ)
    (hΓ_out : Γ ⊆ Metric.closedBall 0 n) (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam₂)
    (hΓ : HasGaussCurvatureBetween Γ lam₁ lam₂) :
    (∀ p ∈ Γ, ∀ ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 → (∀ x ∈ Γ, ⟪ν, x - p⟫_ℝ ≤ 0) →
      {x ∈ Γ | ⟪ν, x - p⟫_ℝ = 0} = {p}) ∧
    (∀ p ∈ frontier Γ, ∃! ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 ∧ ∀ x ∈ Γ, ⟪ν, x - p⟫_ℝ ≤ 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.supportingHyperplane_inter_eq_singleton_of_hasGaussCurvatureBetween hn hΓ_compact hΓ_conv hΓ_in hΓ_out hlam₁ hlam hΓ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere

end
-- FROZEN_ANCHOR_SUFFIX_END
