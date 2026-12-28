/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.StrictConvexity.UniformSectionDiameter

/-!
# Uniform smallness of sections (Corollary 2(b))

Proof of the public statement `MongeAmpere.exists_forall_diam_section_le` (stated in
`MongeAmpere/Statements/StrictConvexity/ExistsForallDiamSectionLe.lean`). It restates
`MongeAmpere.exists_pos_forall_diam_section_le` (Corollary 2(b), `cor2:b`, proved in
`MongeAmpere/StrictConvexity/UniformSectionDiameter.lean`) in the exact form of the public statement, in
namespace `MongeAmpere`.
-/

public section

namespace MongeAmpere

open Topology Set Filter
open scoped InnerProductSpace

/-- Corollary 2(b) (`cor2:b`; Caffarelli 1990), proved as publicly stated: given `n`,
`R`, `lam₁ ≤ lam₂`, `δ`, a nondecreasing `ω : [0, ∞) → [0, ∞)` and `η > 0`, there is `ρ₀ > 0`
such that for every configuration `(Ω, f, u, X₀, p)` as in Corollary 2 with `Ω ⊆ B_R`,
`|f x - f z| ≤ ω (dist x z)` on `∂Ω`, `Γ(f)(X₀) - u X₀ ≥ δ` and `p` supporting `u` at `X₀`, the
sets `{x ∈ closure Ω | u x ≤ u X₀ + ⟪p, x - X₀⟫ + ρ}`, `0 < ρ < ρ₀`, have diameter at most
`η`. -/
theorem Proofs.exists_forall_diam_section_le {n : ℕ} [NeZero n] {R lam₁ lam₂ δ : ℝ}
    (hR : 0 < R) (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam₂) (hδ : 0 < δ)
    {ω : ℝ → ℝ} (hω_mono : MonotoneOn ω (Ici 0)) (hω_nonneg : ∀ t, 0 ≤ t → 0 ≤ ω t)
    {η : ℝ} (hη : 0 < η) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (Ω : Set (EuclideanSpace ℝ (Fin n)))
      (f u : EuclideanSpace ℝ (Fin n) → ℝ) (X₀ p : EuclideanSpace ℝ (Fin n)),
      IsOpen Ω → Ω.Nonempty → Convex ℝ Ω → Ω ⊆ Metric.ball 0 R →
      ContinuousOn f (frontier Ω) →
      (∀ x ∈ frontier Ω, ∀ z ∈ frontier Ω, |f x - f z| ≤ ω (dist x z)) →
      ContinuousOn u (closure Ω) → ConvexOn ℝ Ω u →
      DetHessianGE Ω u lam₁ → DetHessianLE Ω u lam₂ → (∀ x ∈ frontier Ω, u x = f x) →
      X₀ ∈ Ω → ((u X₀ + δ : ℝ) : EReal) ≤ convexEnvelope Ω f X₀ → IsSupportingAt Ω u X₀ p →
      ∀ ρ ∈ Ioo 0 ρ₀, Metric.diam {x ∈ closure Ω | u x ≤ u X₀ + ⟪p, x - X₀⟫_ℝ + ρ} ≤ η :=
  exists_pos_forall_diam_section_le hR hlam₁ hlam hδ hω_mono hω_nonneg hη

end MongeAmpere

end
