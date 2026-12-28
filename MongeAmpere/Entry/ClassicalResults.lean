/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Entry.AlexandrovDirichlet
public import MongeAmpere.Entry.SmoothDirichlet
public import MongeAmpere.Entry.EvansKrylov
public import MongeAmpere.Entry.LipschitzImage
public import MongeAmpere.Entry.MorreyEmbedding
public import MongeAmpere.Entry.PogorelovEstimate
public import MongeAmpere.Entry.InteriorSchauder

/-!
# Classical inputs of the `W^{2,p}` paper, proved in Lean

The `W^{2,p}` paper cites the following classical results; this project proves each of them.
Every result has its own entry point `MongeAmpere.Entry.<Name>`, so it can be imported on its own,
independently of the papers:

* `LipschitzImage` (F3), `SmoothDirichlet` (F7), `PogorelovEstimate` (F8a), `EvansKrylov` (F8b),
  `AlexandrovDirichlet` (F8c), `InteriorSchauder` (F9), `MorreyEmbedding` (F11).
-/
