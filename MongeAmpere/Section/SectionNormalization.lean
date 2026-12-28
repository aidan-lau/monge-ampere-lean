/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Section.JohnNormalization
public import MongeAmpere.Section.JohnMapCovariance
public import MongeAmpere.Section.ConvexGradientBound
public import MongeAmpere.Section.JohnDeterminantBounds
public import MongeAmpere.Section.SectionDepth

/-!
# Normalization of interior sections

Umbrella module for the normalization of sections, with the gradient, depth and volume bounds:

* `Section/JohnNormalization.lean` (no premises): John map `Φ`, normalized function `Ŵ`, section
  correspondence;
* `Section/JohnMapCovariance.lean` (no premises): `D²`, `det D²` and `L_u` under `Φ`;
* `Section/ConvexGradientBound.lean` (no premises): [Le] Lemma 2.6;
* `Section/JohnDeterminantBounds.lean` (premise `exists_volume_section_bounds`): `det A ≈ t^{d/2}`,
  `λ' ≤ det D²Ŵ ≤ Λ'`;
* `Section/SectionDepth.lean` (premises `exists_abs_pow_le_volume_subdifferentialImage`, and
  `exists_volume_section_bounds` for the section form): `c |Ŵ|^d ≤ dist(·, ∂)`.
-/
