/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.StrictConvexity.ConvexEnvelope
public import MongeAmpere.Statements.StrictConvexity.DetHessianGE
public import MongeAmpere.Statements.StrictConvexity.DetHessianLE
public import MongeAmpere.Statements.StrictConvexity.ExistsForallDiamCapLeOfHasGaussCurvatureBetween
public import MongeAmpere.Statements.StrictConvexity.ExistsForallDiamSectionLe
public import MongeAmpere.Statements.StrictConvexity.ExistsUniqueIsSupportingAtOfStrictConvexAt
public import MongeAmpere.Statements.StrictConvexity.ExtremePointsZeroSetEqEmpty
public import MongeAmpere.Statements.StrictConvexity.HasC1AlphaBoundary
public import MongeAmpere.Statements.StrictConvexity.HasGaussCurvatureBetween
public import MongeAmpere.Statements.StrictConvexity.IsC1Alpha
public import MongeAmpere.Statements.StrictConvexity.IsSupportingAt
public import MongeAmpere.Statements.StrictConvexity.StrictConvexAt
public import MongeAmpere.Statements.StrictConvexity.StrictConvexAtOfC1AlphaBoundaryData
public import MongeAmpere.Statements.StrictConvexity.StrictConvexAtOfLtConvexEnvelope
public import MongeAmpere.Statements.StrictConvexity.SupportingHyperplaneInterEqSingletonOfHasGaussCurvatureBetween

/-!
# Localization and strict convexity (Caffarelli, Ann. Math. 131 (1990), 129–134)

Public entry point for the formalization of the localization paper: the viscosity definitions
(`MongeAmpere.DetHessianGE`, `MongeAmpere.DetHessianLE`), strict convexity, the convex envelope,
`C^{1,α}` boundary data and Gauss-curvature bounds, with Theorem 1 and Corollaries 1, 2(a),
2(b), 3(a), 3(b) and 4. Each statement lives in its own file under
`MongeAmpere/Statements/StrictConvexity/`; proofs are under `MongeAmpere/StrictConvexity/`.
-/
