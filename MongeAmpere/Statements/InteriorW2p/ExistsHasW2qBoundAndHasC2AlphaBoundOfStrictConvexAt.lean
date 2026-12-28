/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import MongeAmpere.Statements.StrictConvexity.StrictConvexAt
public import MongeAmpere.Statements.InteriorW2p.DetHessianGEFun
public import MongeAmpere.Statements.InteriorW2p.DetHessianLEFun
public import MongeAmpere.Statements.InteriorW2p.HasW2qBound
public import MongeAmpere.Statements.InteriorW2p.HasC2AlphaBound
public import MongeAmpere.W2p.StrictlyConvexSolution

/-!
# Local `W^{2,q}` and `C^{2,α}` regularity of strictly convex solutions (Theorem L)

Proved in this library: Theorem L (`w2p:thm:L`).
-/

public section

namespace MongeAmpere

open Topology Set

/-- Theorem L (`w2p:thm:L`): let `n ≥ 1`, `U` a convex domain, `f` continuous and positive on
`U`, and `u` convex and strictly convex at every point of `U` (`def:strict`), a viscosity
solution of `det D²u = f` in `U`. Then (a) `u ∈ W^{2,q}_loc(U)` for every `1 ≤ q < ∞`: for every
open `V` with `closure V` compact and contained in `U` there is `C` with
`‖u‖_{W^{2,q}(V)} ≤ C`; and (b) if `f ∈ C^α_loc(U)` (`α`-Hölder on each compact subset of `U`)
with `0 < α < 1`, then `u ∈ C^{2,α}_loc(U)` in the same sense. -/
theorem exists_hasW2qBound_and_hasC2AlphaBound_of_strictConvexAt {n : ℕ} [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_conv : Convex ℝ U) (hf_cont : ContinuousOn f U) (hf_pos : ∀ x ∈ U, 0 < f x)
    (hu_conv : ConvexOn ℝ U u) (hu_strict : ∀ x₀ ∈ U, StrictConvexAt U u x₀)
    (hu_ge : DetHessianGEFun U u f) (hu_le : DetHessianLEFun U u f) :
    (∀ q : ℝ, 1 ≤ q → ∀ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V →
      IsCompact (closure V) → closure V ⊆ U → ∃ C : ℝ, HasW2qBound V u q C) ∧
    (∀ α : ℝ, 0 < α → α < 1 →
      (∀ K ⊆ U, IsCompact K → ∃ F : ℝ, ∀ x ∈ K, ∀ y ∈ K, |f x - f y| ≤ F * dist x y ^ α) →
      ∀ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V → IsCompact (closure V) →
        closure V ⊆ U → ∃ C : ℝ, HasC2AlphaBound V u α C) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.exists_hasW2qBound_and_hasC2AlphaBound_of_strictConvexAt hU_open hU_ne hU_conv hf_cont hf_pos hu_conv hu_strict hu_ge hu_le
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere

end
-- FROZEN_ANCHOR_SUFFIX_END
