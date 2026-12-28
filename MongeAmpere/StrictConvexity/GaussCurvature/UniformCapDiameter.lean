/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.StrictConvexity.HasGaussCurvatureBetween
public import MongeAmpere.StrictConvexity.GaussCurvature.UniformModulus

/-!
# Uniform strict convexity and `C¹` modulus of `∂Γ` (Corollary 3 (b))

Proof of the public statement `MongeAmpere.exists_forall_diam_cap_le_of_hasGaussCurvatureBetween`
(Corollary 3 (b), `cor:3`; stated in
`MongeAmpere/Statements/StrictConvexity/ExistsForallDiamCapLeOfHasGaussCurvatureBetween.lean`). It
restates Step 5 of the proof (`MongeAmpere.exists_forall_diam_cap_le`,
`MongeAmpere.exists_forall_norm_sub_le`, in
`MongeAmpere/StrictConvexity/GaussCurvature/UniformModulus.lean`) in the exact form of the public statement,
in namespace `MongeAmpere`.
-/

public section

namespace MongeAmpere

open Topology Set
open scoped InnerProductSpace

/-- Corollary 3 (b) (`cor:3`), proved as publicly stated: over the class
`𝒦(n, lam₁, lam₂)`, caps of small depth have small diameter (`σ(0⁺) = 0`) and outward normals
at nearby boundary points are close (`τ(0⁺) = 0`). -/
theorem Proofs.exists_forall_diam_cap_le_of_hasGaussCurvatureBetween {n : ℕ} (hn : 2 ≤ n)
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
  ⟨MongeAmpere.exists_forall_diam_cap_le hn hlam₁ hlam hη,
      MongeAmpere.exists_forall_norm_sub_le hn hlam₁ hlam hη⟩

end MongeAmpere

end
