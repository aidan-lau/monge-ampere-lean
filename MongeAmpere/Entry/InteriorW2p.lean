/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorW2p.DetHessianGEFun
public import MongeAmpere.Statements.InteriorW2p.DetHessianLEFun
public import MongeAmpere.Statements.InteriorW2p.ExistsHasC2AlphaBoundOfHolderDensity
public import MongeAmpere.Statements.InteriorW2p.ExistsHasW2qBoundOfContinuousDensity
public import MongeAmpere.Statements.InteriorW2p.ExistsHasW2qBoundOfDetHessianNearOne
public import MongeAmpere.Statements.InteriorW2p.HasC2AlphaBound
public import MongeAmpere.Statements.InteriorW2p.HasW2qBound
public import MongeAmpere.Statements.InteriorW2p.HasWeakDerivOn
public import MongeAmpere.Statements.InteriorW2p.IsSmoothUniformlyConvexDomain
public import MongeAmpere.Statements.InteriorW2p.IsViscosityGaussCurvature
public import MongeAmpere.Statements.InteriorW2p.ExistsHasW2qBoundAndHasC2AlphaBoundOfC1AlphaBoundaryData
public import MongeAmpere.Statements.InteriorW2p.ExistsHasW2qBoundAndHasC2AlphaBoundOfIsViscosityGaussCurvature
public import MongeAmpere.Statements.InteriorW2p.ExistsHasW2qBoundAndHasC2AlphaBoundOfStrictConvexAt

/-!
# Interior `W^{2,p}` estimates (Caffarelli, Ann. Math. 131 (1990), 135–150)

Public entry point for the six main results of the `W^{2,p}` paper (namespace
`MongeAmpere`): Theorems 1(a), 1(b), 2, L, 4 and 5, with the definitions they use.
The classical results the paper takes as inputs are proved in this project too and are
exported separately by `MongeAmpere.Entry.ClassicalResults`. Statements are under
`MongeAmpere/Statements/InteriorW2p/`; proofs are under `MongeAmpere/W2p/`.
-/
