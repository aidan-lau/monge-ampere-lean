/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Section.VitaliCovering
public import MongeAmpere.Section.GrowingInkSpots

/-!
# Covering lemmas for interior sections

Umbrella module for the Vitali covering and the growing ink spots, on top of
(`Section/SectionNormalization.lean`, `Section/SectionGeometry.lean`,
`Section/SectionInclusion.lean`). All conditional results take the proved inputs
`exists_abs_pow_le_volume_subdifferentialImage` (`h28`), `exists_volume_section_bounds` (`h46`),
`exists_section_half_subset_homothety_image` (`h338`) as verbatim premises:

* `Section/VitaliCovering.lean`: Vitali covering by sections ([Le] Lemma 2.15(i), (ii)), [Le] Lemma
  2.14(ii) (`K̂`), counting disjoint sections;
* `Section/GrowingInkSpots.lean`: right-continuity of `t ↦ |S(x, t) ∩ P|` and the growing ink-spots
  lemma for sections ([Le] Lemma 2.16, in the Caffarelli–Cabré / EK form; deviation documented
  there).
-/
