/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorC1Alpha.HasContactSetAlternativeOfTendstoUniformlyOn

/-!
# The constant-domain contact-set alternative

Theorem 1 follows from Theorem 1′ by taking the constant approximating sequence.
-/

public section

namespace MongeAmpere

open Filter Set

theorem Proofs.hasContactSetAlternative_of_hasSectionDoubling {n : ℕ} [NeZero n]
    {D : Set (Space n)} {u : Space n → ℝ} {A : ℝ}
    (hD : IsOpen D) (hDne : D.Nonempty) (hu : ConvexOn ℝ D u)
    (hP1 : HasSectionDoubling D u A) :
    HasContactSetAlternative D u :=
  (MongeAmpere.hasContactSetAlternative_of_tendstoUniformlyOn
    (Dseq := fun _ ↦ D) (useq := fun _ ↦ u)
    hD hDne hu.1 (fun _ ↦ ⟨hD, hDne⟩) (fun _ ↦ ⟨hu, hP1⟩)
    (fun _ hKD _ ↦ Eventually.of_forall fun _ ↦ hKD)
    (fun _ _ _ ↦ Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦
      Eventually.of_forall fun _ x _ ↦ by simpa only [dist_self] using hε)).2

end MongeAmpere
