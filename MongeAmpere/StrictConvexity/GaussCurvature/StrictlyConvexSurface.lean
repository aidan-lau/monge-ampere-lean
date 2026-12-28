/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.StrictConvexity.HasGaussCurvatureBetween
public import MongeAmpere.StrictConvexity.GaussCurvature.Faces

/-!
# Strict convexity and `C¹` regularity of `∂Γ` (Corollary 3 (a))

Proof of the public statement
`MongeAmpere.supportingHyperplane_inter_eq_singleton_of_hasGaussCurvatureBetween` (Corollary 3 (a),
`cor:3`; stated in
`MongeAmpere/Statements/StrictConvexity/SupportingHyperplaneInterEqSingletonOfHasGaussCurvatureBetween.lean`).
It restates Steps 2 and 3 of the proof (`MongeAmpere.face_eq_singleton`,
`MongeAmpere.existsUnique_normal`, in
`MongeAmpere/StrictConvexity/GaussCurvature/Faces.lean`) in the exact form of the public statement,
in namespace `MongeAmpere`.
-/

public section

namespace MongeAmpere

open Topology Set
open scoped InnerProductSpace

/-- Corollary 3 (a) (`cor:3`), proved as publicly stated: every supporting
hyperplane of `Γ` meets `Γ` in a single point, and every boundary point of `Γ` has a unique
outward unit normal. -/
theorem Proofs.supportingHyperplane_inter_eq_singleton_of_hasGaussCurvatureBetween {n : ℕ}
    (hn : 2 ≤ n) {Γ : Set (EuclideanSpace ℝ (Fin n))} {lam₁ lam₂ : ℝ}
    (hΓ_compact : IsCompact Γ) (hΓ_conv : Convex ℝ Γ) (hΓ_in : Metric.closedBall 0 1 ⊆ Γ)
    (hΓ_out : Γ ⊆ Metric.closedBall 0 n) (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam₂)
    (hΓ : HasGaussCurvatureBetween Γ lam₁ lam₂) :
    (∀ p ∈ Γ, ∀ ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 → (∀ x ∈ Γ, ⟪ν, x - p⟫_ℝ ≤ 0) →
      {x ∈ Γ | ⟪ν, x - p⟫_ℝ = 0} = {p}) ∧
    (∀ p ∈ frontier Γ, ∃! ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 ∧ ∀ x ∈ Γ, ⟪ν, x - p⟫_ℝ ≤ 0) :=
  ⟨MongeAmpere.face_eq_singleton hn hΓ_compact hΓ_conv hΓ_in hΓ_out hlam₁ hlam hΓ,
    MongeAmpere.existsUnique_normal hn hΓ_compact hΓ_conv hΓ_in hΓ_out hlam₁ hlam hΓ⟩

end MongeAmpere

end
