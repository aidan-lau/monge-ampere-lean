/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import MongeAmpere.C1Alpha.SectionDefs
public import MongeAmpere.Statements.InteriorC1Alpha.SubgradientImage
public import MongeAmpere.AlexandrovMeasure.BoundarySlopeEstimate

public section

namespace MongeAmpere

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

/-- Lemma 1 (`srp:lem:1`), the boundary estimate, proved in this library. -/
theorem exists_volume_subgradientImage_bounds_of_centroid_mass {n : ℕ} [NeZero n] {D₀ a δ : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (S : Set (Space n)) (v : Space n → ℝ) (M : ℝ),
        IsOpen S → Convex ℝ S → ConvexOn ℝ (closure S) v → ContinuousOn v (closure S) →
        (∃ z, Metric.ball z 1 ⊆ S) → (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D₀) →
        Set.EqOn v (fun _ ↦ 0) (frontier S) →
        0 < M → IsLeast (v '' closure S) (-M) →
        let mass := volume (subgradientImage S v S)
        ENNReal.ofReal δ * mass ≤ volume (subgradientImage S v (centroidContraction S a)) →
        ENNReal.ofReal (c * M ^ n) ≤ mass ∧ mass ≤ ENNReal.ofReal (C * M ^ n) ∧
          ∀ x ∈ S, |v x| ≤ C * M * (Metric.infDist x (frontier S)) ^ (1 / (n : ℝ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.exists_volume_subgradientImage_bounds_of_centroid_mass ha₀ ha₁ hδ₀ hδ₁
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere
-- FROZEN_ANCHOR_SUFFIX_END
