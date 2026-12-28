/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Section.SectionNormalization
public import MongeAmpere.Section.Engulfing

/-!
# Interior section geometry

Umbrella module for the interior section geometry:

* `Section/SectionNormalization.lean`: John normalization, covariance, gradient bound, determinant
  and depth bounds;
* `Section/Engulfing.lean`: the engulfing property (`Engulfs`, `exists_engulfing`, premises
  `exists_abs_pow_le_volume_subdifferentialImage`, `exists_volume_section_bounds`), quasi-symmetry,
  quasi-triangle inequality and [Le] Lemma 2.14(i).
-/
