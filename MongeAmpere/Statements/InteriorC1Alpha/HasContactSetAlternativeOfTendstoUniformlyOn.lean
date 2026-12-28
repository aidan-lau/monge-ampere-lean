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
public import MongeAmpere.C1Alpha.ContactSetAlternativeLimit

public section

namespace MongeAmpere

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

/-- Theorem 1′ (`srp:thm:1prime`), proved in this library: the contact-set alternative for locally
uniform limits of functions with one common (P1) constant. -/
theorem hasContactSetAlternative_of_tendstoUniformlyOn {n : ℕ} [NeZero n]
    {D : Set (Space n)} {u : Space n → ℝ} {A : ℝ}
    {Dseq : ℕ → Set (Space n)} {useq : ℕ → Space n → ℝ}
    (hD : IsOpen D) (hDne : D.Nonempty) (hDconv : Convex ℝ D)
    (hDseq : ∀ j, IsOpen (Dseq j) ∧ (Dseq j).Nonempty)
    (huseq : ∀ j, ConvexOn ℝ (Dseq j) (useq j) ∧ HasSectionDoubling (Dseq j) (useq j) A)
    (hdomains : ∀ K ⊆ D, IsCompact K → ∀ᶠ j in atTop, K ⊆ Dseq j)
    (hlimit : ∀ K ⊆ D, IsCompact K → TendstoUniformlyOn useq u atTop K) :
    ConvexOn ℝ D u ∧ HasContactSetAlternative D u :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.hasContactSetAlternative_of_tendstoUniformlyOn hD hDne hDconv hDseq huseq hdomains hlimit
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere
-- FROZEN_ANCHOR_SUFFIX_END
