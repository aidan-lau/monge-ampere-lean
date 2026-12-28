/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.StrictConvexity.UniqueSupportingPlane

/-!
# Uniqueness of the supporting plane (Corollary 1)

Proof of the public statement `MongeAmpere.existsUnique_isSupportingAt_of_strictConvexAt`
(stated in `MongeAmpere/Statements/StrictConvexity/ExistsUniqueIsSupportingAtOfStrictConvexAt.lean`).
It restates `MongeAmpere.existsUnique_isSupportingAt_and_contDiffOn_of_strictConvexAt`
(Corollary 1, `cor:1`, proved in `MongeAmpere/StrictConvexity/UniqueSupportingPlane.lean`) in the exact
form of the public statement, in namespace `MongeAmpere`.
-/

public section

namespace MongeAmpere

open Topology Set Filter
open scoped InnerProductSpace

/-- Corollary 1 (`cor:1`; Caffarelli 1990), proved as publicly stated: let `Ω` be a
convex domain and `u` a convex viscosity solution of `lam₁ ≤ det D²u ≤ lam₂` in `Ω`. If `u` is
strictly convex at `x₀ ∈ Ω`, then `u` has exactly one supporting affine function at `x₀`. If
`u` is strictly convex at every point of `Ω`, then `u` is differentiable on `Ω` and `C¹` on
`Ω`. -/
theorem Proofs.existsUnique_isSupportingAt_of_strictConvexAt {n : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ} {lam₁ lam₂ : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_conv : Convex ℝ Ω)
    (hu_conv : ConvexOn ℝ Ω u) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam : lam₁ ≤ lam₂)
    (hu_ge : DetHessianGE Ω u lam₁) (hu_le : DetHessianLE Ω u lam₂) :
    (∀ x₀ ∈ Ω, StrictConvexAt Ω u x₀ → ∃! p, IsSupportingAt Ω u x₀ p) ∧
      ((∀ x₀ ∈ Ω, StrictConvexAt Ω u x₀) → DifferentiableOn ℝ u Ω ∧ ContDiffOn ℝ 1 u Ω) :=
  existsUnique_isSupportingAt_and_contDiffOn_of_strictConvexAt hΩ_open hu_conv hlam₁ hlam₂
    hu_ge hu_le

end MongeAmpere

end
