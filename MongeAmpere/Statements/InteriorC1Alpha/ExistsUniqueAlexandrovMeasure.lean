/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import MongeAmpere.C1Alpha.SectionDefs
public import MongeAmpere.Statements.InteriorC1Alpha.IsAlexandrovMeasure
public import MongeAmpere.AlexandrovMeasure.ExistsUnique

public section

namespace MongeAmpere

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

/-- Existence and uniqueness of the Monge–Ampère measure of a convex function (`srp:setup`), proved
in this library. -/
theorem existsUnique_alexandrovMeasure {n : ℕ} [NeZero n]
    {D : Set (Space n)} {u : Space n → ℝ}
    (hD : IsOpen D) (hDne : D.Nonempty) (hu : ConvexOn ℝ D u) :
    ∃! μ : Measure (Space n), IsAlexandrovMeasure D u μ ∧
      ∀ K ⊆ D, IsCompact K → μ K < ∞ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.existsUnique_alexandrovMeasure hD hDne hu
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere
-- FROZEN_ANCHOR_SUFFIX_END
