/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import MongeAmpere.C1Alpha.SectionDefs
public import MongeAmpere.Statements.InteriorC1Alpha.HasSectionDoubling
public import MongeAmpere.Statements.InteriorC1Alpha.HasContactSetAlternative
public import MongeAmpere.C1Alpha.ContactSetAlternative

public section

namespace MongeAmpere

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

/-- Theorem 1 (`srp:thm:1`), proved in this library: the section doubling property (P1) implies the
contact-set alternative. -/
theorem hasContactSetAlternative_of_hasSectionDoubling {n : ℕ} [NeZero n]
    {D : Set (Space n)} {u : Space n → ℝ} {A : ℝ}
    (hD : IsOpen D) (hDne : D.Nonempty) (hu : ConvexOn ℝ D u)
    (hP1 : HasSectionDoubling D u A) :
    HasContactSetAlternative D u :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.hasContactSetAlternative_of_hasSectionDoubling hD hDne hu hP1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere
-- FROZEN_ANCHOR_SUFFIX_END
