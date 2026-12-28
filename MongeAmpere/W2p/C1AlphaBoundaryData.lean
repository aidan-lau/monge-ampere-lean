/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.StrictConvexity.HasC1AlphaBoundary
public import MongeAmpere.Statements.StrictConvexity.IsC1Alpha
public import MongeAmpere.Statements.InteriorW2p.DetHessianGEFun
public import MongeAmpere.Statements.InteriorW2p.DetHessianLEFun
public import MongeAmpere.Statements.InteriorW2p.HasW2qBound
public import MongeAmpere.Statements.InteriorW2p.HasC2AlphaBound
public import MongeAmpere.Statements.InteriorW2p.ExistsHasW2qBoundAndHasC2AlphaBoundOfStrictConvexAt
import MongeAmpere.W2p.C1AlphaBoundaryDataAssembly

/-!
# Proof of `MongeAmpere.exists_hasW2qBound_and_hasC2AlphaBound_of_c1Alpha_boundary_data`

Proof of the public statement
`MongeAmpere.exists_hasW2qBound_and_hasC2AlphaBound_of_c1Alpha_boundary_data` (stated in
`MongeAmpere/Statements/InteriorW2p/ExistsHasW2qBoundAndHasC2AlphaBoundOfC1AlphaBoundaryData.lean`), given here in namespace
`MongeAmpere`. The public module imports this one and re-exports the theorem.
-/

public section

namespace MongeAmpere


open Topology Set

theorem Proofs.exists_hasW2qBound_and_hasC2AlphaBound_of_c1Alpha_boundary_data {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ}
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
  regularity_of_c1Alpha_boundary_data_of_inputs
    (hn := hn)
    (hα := hα)
    (hα1 := hα1)
    (hΩ_open := hΩ_open)
    (hΩ_ne := hΩ_ne)
    (hΩ_conv := hΩ_conv)
    (hΩ_bdd := hΩ_bdd)
    (hΩ_bdry := hΩ_bdry)
    (hg := hg)
    (hf_cont := hf_cont)
    (hf_pos := hf_pos)
    (hu_cont := hu_cont)
    (hu_conv := hu_conv)
    (hu_ge := hu_ge)
    (hu_le := hu_le)
    (hu_bd := hu_bd)
    (hL := MongeAmpere.exists_hasW2qBound_and_hasC2AlphaBound_of_strictConvexAt)

end MongeAmpere
