/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.Classical.ExistsAbsMulNormHessianLe
public import MongeAmpere.Statements.Classical.ExistsHasC2AlphaBoundOfNondivergence
public import MongeAmpere.Statements.Classical.ExistsHolderHessianOfConcaveElliptic
public import MongeAmpere.Statements.Classical.ExistsHolderWeakGradientOfW2pLoc
public import MongeAmpere.Statements.Classical.ExistsUniqueAlexandrovDirichlet
public import MongeAmpere.Statements.Classical.ExistsUniqueSmoothDirichlet
public import MongeAmpere.Statements.Classical.NullMeasurableSetImageAndVolumeImageLeOfLipschitzWith
public import MongeAmpere.Statements.InteriorC1Alpha.ExistsHolderGradientBoundOfHasSectionDoubling
public import MongeAmpere.Statements.InteriorC1Alpha.ExistsHolderOnWithGradientOfDensityBounds
public import MongeAmpere.Statements.InteriorC1Alpha.ExistsSectionConeHalfLeMul
public import MongeAmpere.Statements.InteriorC1Alpha.ExistsUniqueAlexandrovMeasure
public import MongeAmpere.Statements.InteriorC1Alpha.ExistsVolumeSubgradientImageBoundsOfCentroidMass
public import MongeAmpere.Statements.InteriorC1Alpha.HasContactSetAlternativeOfHasSectionDoubling
public import MongeAmpere.Statements.InteriorC1Alpha.HasContactSetAlternativeOfTendstoUniformlyOn
public import MongeAmpere.Statements.InteriorC1Alpha.IsAlexandrovMeasureWithDensityDetFderivGradient
public import MongeAmpere.Statements.InteriorW2p.ExistsHasC2AlphaBoundOfHolderDensity
public import MongeAmpere.Statements.InteriorW2p.ExistsHasW2qBoundAndHasC2AlphaBoundOfC1AlphaBoundaryData
public import MongeAmpere.Statements.InteriorW2p.ExistsHasW2qBoundAndHasC2AlphaBoundOfIsViscosityGaussCurvature
public import MongeAmpere.Statements.InteriorW2p.ExistsHasW2qBoundAndHasC2AlphaBoundOfStrictConvexAt
public import MongeAmpere.Statements.InteriorW2p.ExistsHasW2qBoundOfContinuousDensity
public import MongeAmpere.Statements.InteriorW2p.ExistsHasW2qBoundOfDetHessianNearOne

/-!
# Former names of the public theorems

Deprecated aliases for the names used before the library was reorganised on 2026-12-23. New code
should use the current names. Nothing in the library imports this file except the root
file `MongeAmpere.lean`.
-/

public section

@[deprecated (since := "2026-12-23")]
alias MongeAmpere.SRP.existsUnique_alexandrovMeasure :=
  MongeAmpere.existsUnique_alexandrovMeasure

@[deprecated (since := "2026-12-23")]
alias MongeAmpere.SRP.boundary_estimate :=
  MongeAmpere.exists_volume_subgradientImage_bounds_of_centroid_mass

@[deprecated (since := "2026-12-23")]
alias MongeAmpere.SRP.contactSetAlternative :=
  MongeAmpere.hasContactSetAlternative_of_hasSectionDoubling

@[deprecated (since := "2026-12-23")]
alias MongeAmpere.SRP.contactSetAlternative_of_locallyUniformLimit :=
  MongeAmpere.hasContactSetAlternative_of_tendstoUniformlyOn

@[deprecated (since := "2026-12-23")]
alias MongeAmpere.SRP.sectionCone_half_lt :=
  MongeAmpere.exists_sectionCone_half_le_mul

@[deprecated (since := "2026-12-23")]
alias MongeAmpere.SRP.quantitative_holder_gradient :=
  MongeAmpere.exists_holder_gradient_bound_of_hasSectionDoubling

@[deprecated (since := "2026-12-23")]
alias MongeAmpere.SRP.regularity_of_bounded_density :=
  MongeAmpere.exists_holderOnWith_gradient_of_density_bounds

@[deprecated (since := "2026-12-23")]
alias MongeAmpere.SRP.isAlexandrovMeasure_withDensity_det_fderiv_gradient :=
  MongeAmpere.isAlexandrovMeasure_withDensity_det_fderiv_gradient

@[deprecated (since := "2026-12-23")]
alias MongeAmpere.W2P.exists_hasW2qBound_of_detHessian_near_one :=
  MongeAmpere.exists_hasW2qBound_of_detHessian_near_one

@[deprecated (since := "2026-12-23")]
alias MongeAmpere.W2P.exists_hasW2qBound_of_continuous :=
  MongeAmpere.exists_hasW2qBound_of_continuous_density

@[deprecated (since := "2026-12-23")]
alias MongeAmpere.W2P.exists_hasC2AlphaBound :=
  MongeAmpere.exists_hasC2AlphaBound_of_holder_density

@[deprecated (since := "2026-12-23")]
alias MongeAmpere.W2P.regularity_of_strictConvexAt :=
  MongeAmpere.exists_hasW2qBound_and_hasC2AlphaBound_of_strictConvexAt

@[deprecated (since := "2026-12-23")]
alias MongeAmpere.W2P.regularity_of_isViscosityGaussCurvature :=
  MongeAmpere.exists_hasW2qBound_and_hasC2AlphaBound_of_isViscosityGaussCurvature

@[deprecated (since := "2026-12-23")]
alias MongeAmpere.W2P.regularity_of_c1Alpha_boundary_data :=
  MongeAmpere.exists_hasW2qBound_and_hasC2AlphaBound_of_c1Alpha_boundary_data

@[deprecated (since := "2026-12-23")]
alias MongeAmpere.W2P.nullMeasurableSet_image_and_volume_image_le_of_lipschitzWith :=
  MongeAmpere.nullMeasurableSet_image_and_volume_image_le_of_lipschitzWith

@[deprecated (since := "2026-12-23")]
alias MongeAmpere.W2P.existsUnique_smooth_dirichlet :=
  MongeAmpere.existsUnique_smooth_dirichlet

@[deprecated (since := "2026-12-23")]
alias MongeAmpere.W2P.exists_abs_mul_norm_hessian_le :=
  MongeAmpere.exists_abs_mul_norm_hessian_le

@[deprecated (since := "2026-12-23")]
alias MongeAmpere.W2P.exists_holder_hessian_of_concave_elliptic :=
  MongeAmpere.exists_holder_hessian_of_concave_elliptic

@[deprecated (since := "2026-12-23")]
alias MongeAmpere.W2P.existsUnique_alexandrov_dirichlet :=
  MongeAmpere.existsUnique_alexandrov_dirichlet

@[deprecated (since := "2026-12-23")]
alias MongeAmpere.W2P.exists_hasC2AlphaBound_of_nondivergence :=
  MongeAmpere.exists_hasC2AlphaBound_of_nondivergence

@[deprecated (since := "2026-12-23")]
alias MongeAmpere.W2P.exists_holder_weak_gradient_of_w2p_loc :=
  MongeAmpere.exists_holder_weak_gradient_of_w2p_loc

end
