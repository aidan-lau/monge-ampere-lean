/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import MongeAmpere.C1Alpha.SectionDefs
public import MongeAmpere.Statements.InteriorC1Alpha.HasSectionDoubling
public import MongeAmpere.C1Alpha.HolderGradient

public section

namespace MongeAmpere

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

/-- Theorem 2 (`srp:thm:2`), proved in this library: the quantitative `C^{1,β}` estimate for
strictly convex functions with the section doubling property (P1). -/
theorem exists_holder_gradient_bound_of_hasSectionDoubling {n : ℕ} [NeZero n]
    {A : ℝ} (hA : 1 ≤ A) :
    ∃ γ : ℝ, (2 : ℝ) ^ (-(1 / 2 : ℝ)) < γ ∧ γ < 1 ∧
      let a := -Real.log γ / Real.log 2
      let β := a / (1 - a)
      0 < β ∧
      ∀ (r t₀ : ℝ) (L : ℝ≥0), 0 < r → 0 < t₀ → 1 ≤ L →
        let ρ := min (r / 2) (t₀ / (4 * (L : ℝ)))
        let R₀ := ρ / 2
        let C₀ := t₀ / ρ
        let Cnear := 4 * C₀ * ((2 : ℝ) ^ (2 - a) / R₀) ^ β
        let C := max Cnear (2 * (L : ℝ) * (2 / R₀) ^ β)
        ∀ (D K : Set (Space n)) (u : Space n → ℝ),
          IsOpen D → D.Nonempty → StrictConvexOn ℝ D u →
          HasSectionDoubling D u A → IsCompact K → K ⊆ D →
          (∀ x ∈ K, Metric.closedBall x (2 * r) ⊆ D) →
          (∀ x ∈ K, LipschitzOnWith L u (Metric.closedBall x r)) →
          (∀ x ∈ K, ∀ p : Space n,
            (∀ z ∈ D, u x + ⟪p, z - x⟫_ℝ ≤ u z) →
            ∀ y ∈ Metric.sphere x r, t₀ < u y - u x - ⟪p, y - x⟫_ℝ) →
          (∀ x ∈ K, DifferentiableAt ℝ u x) ∧
          (∀ x ∈ K, ∀ y ∈ K, ‖gradient u y - gradient u x‖ ≤ C * dist y x ^ β) ∧
          (∀ x ∈ K, ∀ y, dist y x ≤ R₀ / 2 →
            |u y - u x - ⟪gradient u x, y - x⟫_ℝ| ≤ Cnear * dist y x ^ (1 + β)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.exists_holder_gradient_bound_of_hasSectionDoubling hA
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere
-- FROZEN_ANCHOR_SUFFIX_END
