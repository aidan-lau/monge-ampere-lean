/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
/-
Release audit for the public statements of this project.

Run from the repository root after `lake build`:

    lake env lean --run scripts/Audit.lean

For every export listed in `frozen-manifest.json` it checks:

* **Axioms.** The declaration depends only on `propext`, `Classical.choice` and `Quot.sound`
  (in particular not on `sorryAx`).
* **Statement surface.** Starting from the type of the declaration (and, for a definition, its
  body), it follows every project definition it mentions. Each project definition reached must
  be one of the manifest's frozen definitions or one of the shared statement-level definitions in
  `surfaceAllowlist` below. Constants from Lean core
  and Mathlib are not followed.

The environment is loaded with `importModules`, so no code of the checked modules runs.
Exit code 0 when every check passes, 1 otherwise.
-/
module

import Lean

open Lean

/-- Project definitions that appear in public statements without being frozen files of their
own. They live in `MongeAmpere/C1Alpha/SectionDefs.lean` (see the errata and deviations
record). -/
def surfaceAllowlist : List Name :=
  [`MongeAmpere.Space, `MongeAmpere.centroidContraction, `MongeAmpere.sectionCone]

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def isProject (n : Name) : Bool := (`MongeAmpere).isPrefixOf n

/-- All project constants reachable from `roots` through types and definition bodies. -/
partial def surface (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | c :: rest =>
    if seen.contains c || !isProject c then surface env rest seen
    else
      let seen := seen.insert c
      match env.find? c with
      | none => surface env rest seen
      | some ci =>
        let refs := ci.type.getUsedConstants.toList ++
          (match ci with
           | .defnInfo d => d.value.getUsedConstants.toList
           | _ => [])
        surface env (refs ++ rest) seen

def exportsOf (manifest : Json) : Except String (List (Name × String)) := do
  let anchors ← manifest.getObjValAs? (Array Json) "anchors"
  anchors.toList.mapM fun a => do
    let e ← a.getObjValAs? String "export"
    let k ← a.getObjValAs? String "kind"
    return (e.toName, k)

public def main : IO UInt32 := do
  let manifest ← IO.ofExcept <| Json.parse (← IO.FS.readFile "frozen-manifest.json")
  let exports ← IO.ofExcept <| exportsOf manifest
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `MongeAmpere }] {}
  let frozenDefs := exports.filterMap fun (n, k) => if k == "definition" then some n else none
  let ctx : Core.Context := { fileName := "<audit>", fileMap := default, maxHeartbeats := 0 }
  let mut failures := 0
  for (n, _) in exports do
    if (env.find? n).isNone then
      IO.println s!"MISSING  {n}"
      failures := failures + 1
      continue
    let (axs, _) ← (collectAxioms n : CoreM _).toIO ctx { env }
    let bad := axs.toList.filter (· ∉ allowedAxioms)
    let reach := (surface env [n] {}).toList.filter (· != n)
    -- Auxiliary constants (`match_1`, `_proof_1`, ...) are named after their parent.
    let owners := n :: frozenDefs ++ surfaceAllowlist
    let stray := reach.filter fun c => !owners.any (·.isPrefixOf c)
    if bad.isEmpty && stray.isEmpty then
      IO.println s!"ok       {n}"
    else
      failures := failures + 1
      unless bad.isEmpty do IO.println s!"AXIOMS   {n}: {bad}"
      unless stray.isEmpty do IO.println s!"SURFACE  {n}: {stray}"
  if failures == 0 then
    IO.println s!"AUDIT: PASS ({exports.length} declarations; axioms ⊆ {allowedAxioms})"
    return 0
  else
    IO.println s!"AUDIT: FAIL ({failures} of {exports.length})"
    return 1
