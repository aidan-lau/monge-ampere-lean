/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.Cited.ContDiffOnInftyAndStrictConvexOnOfDetEq
public import MongeAmpere.Statements.Cited.ContDiffOnInftyOfDetHessianMatrixEqOne
public import MongeAmpere.Statements.Cited.ContactSetEqSingletonOrExposedPointsEqEmpty
public import MongeAmpere.Statements.Cited.ExistsAbsPowLeVolumeSubdifferentialImage
public import MongeAmpere.Statements.Cited.ExistsHarnackLinearizedMongeAmpere
public import MongeAmpere.Statements.Cited.ExistsHolderNormLETwoHalfBallOfElliptic
public import MongeAmpere.Statements.Cited.ExistsHolderNormLETwoInteriorOfElliptic
public import MongeAmpere.Statements.Cited.ExistsHolderNormLETwoOfContDiffOnBoundaryData
public import MongeAmpere.Statements.Cited.ExistsHolderNormLETwoOfIsConvexDirichletSolution
public import MongeAmpere.Statements.Cited.ExistsHolderOnWithHessianOfDetEqOne
public import MongeAmpere.Statements.Cited.ExistsInteriorC1AlphaBound
public import MongeAmpere.Statements.Cited.ExistsInteriorC2AlphaBoundOfIsMongeAmpereMeasure
public import MongeAmpere.Statements.Cited.ExistsNegMulHessianLeOfDetEqOne
public import MongeAmpere.Statements.Cited.ExistsSectionHalfSubsetHomothetyImage
public import MongeAmpere.Statements.Cited.ExistsUniqueDirichletIsMongeAmpereMeasure
public import MongeAmpere.Statements.Cited.ExistsUniqueDirichletOfElliptic
public import MongeAmpere.Statements.Cited.ExistsVolumeSectionBounds

/-!
# General regularity results from the literature

Entry point for 17 regularity theorems cited from the literature, each proved here:

* Alexandrov theory and interior regularity: maximum principle, Dirichlet problem, volume and
  shrinking of sections, contact sets, interior `C^{1,α}` and `C^{2,α}` estimates, smoothness,
  the Pogorelov and Evans–Krylov estimates, and the Harnack inequality for the linearized operator;
* boundary regularity: global `C^{2,α}` estimates of Savin and of Trudinger–Wang;
* linear elliptic equations: interior and boundary Schauder estimates and the Dirichlet problem.
-/
