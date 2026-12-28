/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorC1Alpha.ExistsVolumeSubgradientImageBoundsOfCentroidMass
public import MongeAmpere.Statements.InteriorC1Alpha.HasContactSetAlternativeOfHasSectionDoubling
public import MongeAmpere.Statements.InteriorC1Alpha.HasContactSetAlternativeOfTendstoUniformlyOn
public import MongeAmpere.Statements.InteriorC1Alpha.ExistsUniqueAlexandrovMeasure
public import MongeAmpere.Statements.InteriorC1Alpha.HasContactSetAlternative
public import MongeAmpere.Statements.InteriorC1Alpha.HasSectionDoubling
public import MongeAmpere.Statements.InteriorC1Alpha.IsAlexandrovMeasure
public import MongeAmpere.Statements.InteriorC1Alpha.IsAlexandrovMeasureWithDensityDetFderivGradient
public import MongeAmpere.Statements.InteriorC1Alpha.ExistsHolderGradientBoundOfHasSectionDoubling
public import MongeAmpere.Statements.InteriorC1Alpha.ExistsHolderOnWithGradientOfDensityBounds
public import MongeAmpere.Statements.InteriorC1Alpha.ExistsSectionConeHalfLeMul
public import MongeAmpere.Statements.InteriorC1Alpha.SubgradientImage

/-!
# Some regularity properties (Caffarelli, Comm. Pure Appl. Math. 44 (1991), 965–969)

Public entry point for the formalization of the 1991 paper (namespace `MongeAmpere`): the
subgradient image and the Monge–Ampère (Alexandrov) measure, property (P1) of sections, Lemma 1,
Theorems 1 and 1′ (the contact-set alternative), Lemma 2, Theorem 2 (quantitative Hölder
gradient) and the bounded-density consequences. Statements are under
`MongeAmpere/Statements/InteriorC1Alpha/`; proofs are under `MongeAmpere/C1Alpha/` and
`MongeAmpere/AlexandrovMeasure/`.
-/
