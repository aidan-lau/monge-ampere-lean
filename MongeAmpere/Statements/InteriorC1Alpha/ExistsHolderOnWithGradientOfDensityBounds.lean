/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import MongeAmpere.C1Alpha.SectionDefs
public import MongeAmpere.Statements.InteriorC1Alpha.IsAlexandrovMeasure
public import MongeAmpere.Statements.InteriorC1Alpha.HasSectionDoubling
public import MongeAmpere.C1Alpha.BoundedDensity

public section

namespace MongeAmpere

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

/-- Bounded densities (`srp:bounded-density`), proved in this library: a Monge–Ampère measure with
density between `lam₁ > 0` and `lam₂` has the section doubling property (P1), and strictly convex
`u` have a locally Hölder continuous gradient. -/
theorem exists_holderOnWith_gradient_of_density_bounds {n : ℕ} [NeZero n]
    {lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁) (h₂ : lam₁ ≤ lam₂) :
    ∃ β : ℝ≥0, 0 < β ∧
      ∀ (D : Set (Space n)) (u : Space n → ℝ) (f : Space n → ℝ≥0∞),
        IsOpen D → D.Nonempty → ConvexOn ℝ D u →
        AEMeasurable f (volume.restrict D) →
        (∀ᵐ x ∂volume.restrict D, ENNReal.ofReal lam₁ ≤ f x ∧ f x ≤ ENNReal.ofReal lam₂) →
        IsAlexandrovMeasure D u ((volume.restrict D).withDensity f) →
        HasSectionDoubling D u ((2 : ℝ) ^ n * lam₂ / lam₁) ∧
          (StrictConvexOn ℝ D u → DifferentiableOn ℝ u D ∧
            ∀ K ⊆ D, IsCompact K → ∃ C : ℝ≥0, HolderOnWith C β (gradient u) K) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.exists_holderOnWith_gradient_of_density_bounds h₁ h₂
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere
-- FROZEN_ANCHOR_SUFFIX_END
