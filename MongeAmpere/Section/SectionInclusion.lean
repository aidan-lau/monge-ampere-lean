/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Section.SectionsAtDeepPoints
public import MongeAmpere.Section.InclusionOfSections
public import MongeAmpere.Section.OverlappingSections

/-!
# Size and inclusion of interior sections

Umbrella module for the size and inclusion of sections, on top of
`Section/SectionNormalization.lean` and `Section/SectionGeometry.lean`:

* `Section/SectionsAtDeepPoints.lean` (premise `exists_section_half_subset_homothety_image`): the
  proved input transported by rescaling to centres at depth `η` of a normalized domain `G ⊆ B_R`
  (closure and size);
* `Section/InclusionOfSections.lean` (premises `exists_abs_pow_le_volume_subdifferentialImage`,
  `exists_volume_section_bounds`, `exists_section_half_subset_homothety_image`): inclusion of
  sections ([Le] Thm 2.12, qualitative and power-law forms), shrinking of sections to their centre,
  the `τ`-fact of [Le] §6;
* `Section/OverlappingSections.lean` (same premises): [Le] Lemma 2.14(i) without the extra
  hypotheses of `Engulfs.subset_of_inter`.
-/
