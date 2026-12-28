/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import MongeAmpere.Statements.StrictConvexity.HasGaussCurvatureBetween
public import MongeAmpere.StrictConvexity.GaussCurvature.UniformCapDiameter

/-!
# Uniform strict convexity and `C¹` modulus of `∂Γ` (Corollary 3(b))

Proved in this library, and used in the W^{2,p} paper: Corollary 3(b) (`cor:3`).
-/

public section

namespace MongeAmpere

open Topology Set
open scoped InnerProductSpace

/-- Corollary 3(b) (`cor:3`), uniformity: let `n ≥ 2`, `0 < lam₁ ≤ lam₂` and `η > 0`. Over the
class `𝒦(n, lam₁, lam₂)` of all `Γ` as in Corollary 3, (i) there is `ρ₀ > 0` such that every cap
`{x ∈ Γ | ⟪ν, x - p⟫ ≥ -ρ}`, `p ∈ ∂Γ`, `ν` the outward normal at `p`, `0 < ρ < ρ₀`, has diameter
at most `η` (this is `σ(0⁺) = 0`); and (ii) there is `r₀ > 0` such that outward normals at
boundary points at distance less than `r₀` differ by at most `η` (this is `τ(0⁺) = 0`). -/
theorem exists_forall_diam_cap_le_of_hasGaussCurvatureBetween {n : ℕ} (hn : 2 ≤ n)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam₂) {η : ℝ} (hη : 0 < η) :
    (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ Γ : Set (EuclideanSpace ℝ (Fin n)), IsCompact Γ → Convex ℝ Γ →
      Metric.closedBall 0 1 ⊆ Γ → Γ ⊆ Metric.closedBall 0 n →
      HasGaussCurvatureBetween Γ lam₁ lam₂ →
      ∀ p ∈ frontier Γ, ∀ ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 →
        (∀ x ∈ Γ, ⟪ν, x - p⟫_ℝ ≤ 0) →
        ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → Metric.diam {x ∈ Γ | -ρ ≤ ⟪ν, x - p⟫_ℝ} ≤ η) ∧
    (∃ r₀ : ℝ, 0 < r₀ ∧ ∀ Γ : Set (EuclideanSpace ℝ (Fin n)), IsCompact Γ → Convex ℝ Γ →
      Metric.closedBall 0 1 ⊆ Γ → Γ ⊆ Metric.closedBall 0 n →
      HasGaussCurvatureBetween Γ lam₁ lam₂ →
      ∀ p ∈ frontier Γ, ∀ q ∈ frontier Γ, dist p q < r₀ →
      ∀ ν μ : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 → (∀ x ∈ Γ, ⟪ν, x - p⟫_ℝ ≤ 0) →
        ‖μ‖ = 1 → (∀ x ∈ Γ, ⟪μ, x - q⟫_ℝ ≤ 0) → ‖ν - μ‖ ≤ η) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.exists_forall_diam_cap_le_of_hasGaussCurvatureBetween hn hlam₁ hlam hη
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere

end
-- FROZEN_ANCHOR_SUFFIX_END
