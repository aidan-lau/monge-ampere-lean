/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Entry.ClassicalResults
public import MongeAmpere.Entry.CitedResults
public import MongeAmpere.Entry.StrictConvexity
public import MongeAmpere.Entry.InteriorC1Alpha
public import MongeAmpere.Entry.InteriorW2p
public import MongeAmpere.Defs.HasWeakGradientOn
public import MongeAmpere.Defs.IsTestFunctionOn
public import MongeAmpere.Defs.IsWeakDivSolution
public import MongeAmpere.Defs.MemW1p
public import MongeAmpere.Defs.MemW1pLoc
public import MongeAmpere.Deprecated

/-!
# MongeAmpere

Library root for the formalization of regularity results for the Monge–Ampère equation.

| Module | Content |
| --- | --- |
| `MongeAmpere.Entry.StrictConvexity` | Caffarelli 1990, localization and strict convexity |
| `MongeAmpere.Entry.InteriorC1Alpha` | Caffarelli 1991, some regularity properties |
| `MongeAmpere.Entry.InteriorW2p` | Caffarelli 1990, interior `W^{2,p}` estimates |
| `MongeAmpere.Entry.ClassicalResults` | classical inputs of the `W^{2,p}` paper, one module each |
| `MongeAmpere.Entry.CitedResults` | further regularity theorems from the literature |

Shared definitions are under `MongeAmpere/Defs/` and public statements under
`MongeAmpere/Statements/`; their exact text is recorded in `frozen-manifest.json`. The other folders
hold the proofs, by topic.

Every public statement is proved: the library has no `sorry` and no custom axiom. Some lemmas in the
proof folders take an earlier theorem as an explicit hypothesis ("conditional on", "proved input").
Each such theorem is proved in the library, and the public statements do not carry these hypotheses.
-/
