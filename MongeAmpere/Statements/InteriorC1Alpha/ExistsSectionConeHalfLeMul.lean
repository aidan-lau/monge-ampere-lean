/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import MongeAmpere.C1Alpha.SectionDefs
public import MongeAmpere.Statements.InteriorC1Alpha.HasSectionDoubling
public import MongeAmpere.C1Alpha.SectionConeImprovement

public section

namespace MongeAmpere

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

/-- Lemma 2 (`srp:lem:2`), proved in this library: comparison of the section cones at heights `1/2`
and `1`. -/
theorem exists_sectionCone_half_le_mul {n : ℕ} [NeZero n] {A : ℝ} (hA : 1 ≤ A) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
      ∀ (S : Set (Space n)) (u : Space n → ℝ) (x₀ : Space n),
        IsOpen S → Convex ℝ S → Metric.ball 0 1 ⊆ S → S ⊆ Metric.ball 0 (n : ℝ) →
        ConvexOn ℝ (closure S) u → ContinuousOn u (closure S) →
        Set.EqOn u (fun _ ↦ 1) (frontier S) →
        x₀ ∈ S → u x₀ = 0 → (∀ x ∈ closure S, 0 ≤ u x) →
        HasSectionDoubling S u A →
        ∀ w, sectionCone S u x₀ (1 / 2) w ≤ γ * sectionCone S u x₀ 1 w ∧
          (w ≠ 0 → sectionCone S u x₀ (1 / 2) w < γ * sectionCone S u x₀ 1 w) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.exists_sectionCone_half_le_mul hA
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere
-- FROZEN_ANCHOR_SUFFIX_END
