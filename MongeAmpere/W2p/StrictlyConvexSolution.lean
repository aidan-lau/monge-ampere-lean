/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.StrictConvexity.StrictConvexAt
public import MongeAmpere.Statements.InteriorW2p.DetHessianGEFun
public import MongeAmpere.Statements.InteriorW2p.DetHessianLEFun
public import MongeAmpere.Statements.InteriorW2p.HasW2qBound
public import MongeAmpere.Statements.InteriorW2p.HasC2AlphaBound
public import MongeAmpere.Statements.InteriorW2p.ExistsHasW2qBoundOfDetHessianNearOne
public import MongeAmpere.Statements.InteriorW2p.ExistsHasC2AlphaBoundOfHolderDensity
import MongeAmpere.W2p.StrictlyConvexSolutionAssembly

/-!
# Proof of `MongeAmpere.exists_hasW2qBound_and_hasC2AlphaBound_of_strictConvexAt`

Proof of the public statement `MongeAmpere.exists_hasW2qBound_and_hasC2AlphaBound_of_strictConvexAt`
(stated in
`MongeAmpere/Statements/InteriorW2p/ExistsHasW2qBoundAndHasC2AlphaBoundOfStrictConvexAt.lean`), given here in namespace
`MongeAmpere`. The public module imports this one and re-exports the theorem.
-/

public section

namespace MongeAmpere


open Topology Set

theorem Proofs.exists_hasW2qBound_and_hasC2AlphaBound_of_strictConvexAt {n : ℕ} [NeZero n]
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
  regularity_of_strictConvexAt_of_inputs
    (hU_open := hU_open)
    (hU_ne := hU_ne)
    (hU_conv := hU_conv)
    (hf_cont := hf_cont)
    (hf_pos := hf_pos)
    (hu_conv := hu_conv)
    (hu_strict := hu_strict)
    (hu_ge := hu_ge)
    (hu_le := hu_le)
    (h1a := MongeAmpere.exists_hasW2qBound_of_detHessian_near_one)
    (h2 := MongeAmpere.exists_hasC2AlphaBound_of_holder_density)

end MongeAmpere
