/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import MongeAmpere.Statements.StrictConvexity.HasC1AlphaBoundary
public import MongeAmpere.Statements.StrictConvexity.IsC1Alpha
public import MongeAmpere.Statements.InteriorW2p.DetHessianGEFun
public import MongeAmpere.Statements.InteriorW2p.DetHessianLEFun
public import MongeAmpere.Statements.InteriorW2p.HasW2qBound
public import MongeAmpere.Statements.InteriorW2p.HasC2AlphaBound
public import MongeAmpere.W2p.C1AlphaBoundaryData

/-!
# Interior regularity for `C^{1,α}` boundary data (Theorem 5)

Proved in this library: Theorem 5 (`w2p:thm:5`).
-/

public section

namespace MongeAmpere

open Topology Set

/-- Theorem 5 (`w2p:thm:5`): let `n ≥ 2` and `1 - 2/n < α ≤ 1`. Let `Ω` be a bounded convex
domain with `C^{1,α}` boundary and `g` of class `C^{1,α}` (in the sense of the 1990 restatement,
before `lem:M`). Let `f` be continuous and positive on `closure Ω`, and `u`, continuous on
`closure Ω` and convex on `Ω`, a viscosity solution of `det D²u = f` in `Ω` with `u = g` on `∂Ω`.
Then `u ∈ W^{2,q}_loc(Ω)` for every `1 ≤ q < ∞`, and if `f ∈ C^{α'}_loc(Ω)` with `0 < α' < 1`,
then `u ∈ C^{2,α'}_loc(Ω)`. -/
theorem exists_hasW2qBound_and_hasC2AlphaBound_of_c1Alpha_boundary_data {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : 1 - 2 / (n : ℝ) < α) (hα1 : α ≤ 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {g f u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_conv : Convex ℝ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_bdry : HasC1AlphaBoundary Ω α) (hg : IsC1Alpha g α)
    (hf_cont : ContinuousOn f (closure Ω)) (hf_pos : ∀ x ∈ closure Ω, 0 < f x)
    (hu_cont : ContinuousOn u (closure Ω)) (hu_conv : ConvexOn ℝ Ω u)
    (hu_ge : DetHessianGEFun Ω u f) (hu_le : DetHessianLEFun Ω u f)
    (hu_bd : ∀ x ∈ frontier Ω, u x = g x) :
    (∀ q : ℝ, 1 ≤ q → ∀ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V →
      IsCompact (closure V) → closure V ⊆ Ω → ∃ C : ℝ, HasW2qBound V u q C) ∧
    (∀ α' : ℝ, 0 < α' → α' < 1 →
      (∀ K ⊆ Ω, IsCompact K → ∃ F : ℝ, ∀ x ∈ K, ∀ y ∈ K, |f x - f y| ≤ F * dist x y ^ α') →
      ∀ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V → IsCompact (closure V) →
        closure V ⊆ Ω → ∃ C : ℝ, HasC2AlphaBound V u α' C) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.exists_hasW2qBound_and_hasC2AlphaBound_of_c1Alpha_boundary_data hn hα hα1 hΩ_open hΩ_ne hΩ_conv hΩ_bdd hΩ_bdry hg hf_cont hf_pos hu_cont hu_conv hu_ge hu_le hu_bd
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere

end
-- FROZEN_ANCHOR_SUFFIX_END
