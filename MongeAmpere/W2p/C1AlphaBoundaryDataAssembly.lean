/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.StrictConvexity.HasC1AlphaBoundary
public import MongeAmpere.Statements.StrictConvexity.IsC1Alpha
public import MongeAmpere.Statements.StrictConvexity.StrictConvexAt
public import MongeAmpere.Statements.InteriorW2p.DetHessianGEFun
public import MongeAmpere.Statements.InteriorW2p.DetHessianLEFun
public import MongeAmpere.Statements.InteriorW2p.HasW2qBound
public import MongeAmpere.Statements.InteriorW2p.HasC2AlphaBound
import MongeAmpere.Statements.StrictConvexity.StrictConvexAtOfC1AlphaBoundaryData
import MongeAmpere.Viscosity.ConstantBounds

/-!
# Theorem 5, conditional on Theorem L

The proof of Theorem 5 (`w2p:thm:5`): by Lemma A(d) (`w2p:lem:A`), `u` solves (V1)–(V2) with
`λ₁ = min f`, `λ₂ = max f`; by the 1990 Corollary 4 (`cor:4`,
`MongeAmpere.strictConvexAt_of_c1Alpha_boundary_data`) `u` is strictly convex at every point of `Ω`;
Theorem L (`w2p:thm:L`) then gives the conclusion.

Theorem L (the public statement
`MongeAmpere.exists_hasW2qBound_and_hasC2AlphaBound_of_strictConvexAt`) enters as an
explicit hypothesis `hL`: its statement verbatim, quantified over every dimension (only dimension
`n` is used). It is discharged in `MongeAmpere.W2p.C1AlphaBoundaryData`.

The names of the hypotheses of the input statements are dropped (arrow form); this does not
change their types.

## Main results

* `regularity_of_c1Alpha_boundary_data_of_inputs`: Theorem 5 from Theorem L.
-/

public section

namespace MongeAmpere

open Topology Set


/-- Theorem 5 (`w2p:thm:5`), conditional on Theorem L (`w2p:thm:L`): the hypotheses and the
conclusion are those of the public
`MongeAmpere.exists_hasW2qBound_and_hasC2AlphaBound_of_c1Alpha_boundary_data`; the extra hypothesis
`hL` is the public statement of Theorem L
(`MongeAmpere.exists_hasW2qBound_and_hasC2AlphaBound_of_strictConvexAt`) verbatim. The proof applies
Lemma A(d) (`w2p:lem:A`), the 1990 Corollary 4 (`cor:4`) and `hL` in dimension `n`. -/
theorem regularity_of_c1Alpha_boundary_data_of_inputs {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : 1 - 2 / (n : ℝ) < α) (hα1 : α ≤ 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {g f u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_conv : Convex ℝ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_bdry : HasC1AlphaBoundary Ω α) (hg : IsC1Alpha g α)
    (hf_cont : ContinuousOn f (closure Ω)) (hf_pos : ∀ x ∈ closure Ω, 0 < f x)
    (hu_cont : ContinuousOn u (closure Ω)) (hu_conv : ConvexOn ℝ Ω u)
    (hu_ge : DetHessianGEFun Ω u f) (hu_le : DetHessianLEFun Ω u f)
    (hu_bd : ∀ x ∈ frontier Ω, u x = g x)
    (hL : ∀ {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
      {f u : EuclideanSpace ℝ (Fin n) → ℝ}, IsOpen U → U.Nonempty →
      Convex ℝ U → ContinuousOn f U → (∀ x ∈ U, 0 < f x) →
      ConvexOn ℝ U u → (∀ x₀ ∈ U, StrictConvexAt U u x₀) →
      DetHessianGEFun U u f → DetHessianLEFun U u f →
      (∀ q : ℝ, 1 ≤ q → ∀ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V →
        IsCompact (closure V) → closure V ⊆ U → ∃ C : ℝ, HasW2qBound V u q C) ∧
      (∀ α : ℝ, 0 < α → α < 1 →
        (∀ K ⊆ U, IsCompact K → ∃ F : ℝ, ∀ x ∈ K, ∀ y ∈ K, |f x - f y| ≤ F * dist x y ^ α) →
        ∀ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V → IsCompact (closure V) →
          closure V ⊆ U → ∃ C : ℝ, HasC2AlphaBound V u α C)) :
    (∀ q : ℝ, 1 ≤ q → ∀ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V →
      IsCompact (closure V) → closure V ⊆ Ω → ∃ C : ℝ, HasW2qBound V u q C) ∧
    (∀ α' : ℝ, 0 < α' → α' < 1 →
      (∀ K ⊆ Ω, IsCompact K → ∃ F : ℝ, ∀ x ∈ K, ∀ y ∈ K, |f x - f y| ≤ F * dist x y ^ α') →
      ∀ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V → IsCompact (closure V) →
        closure V ⊆ Ω → ∃ C : ℝ, HasC2AlphaBound V u α' C) := by
  have : NeZero n := ⟨by omega⟩
  -- Lemma A(d): constant bounds `λ₁ = min f`, `λ₂ = max f`.
  obtain ⟨lam₁, lam₂, hlam₁, hlam₂, hlam, hge, hle⟩ :=
    exists_detHessianGE_detHessianLE_of_continuousOn hΩ_ne hΩ_bdd hf_cont hf_pos hu_ge hu_le
  -- `cor:4`: strict convexity at every point of `Ω`.
  have hstrict : ∀ x₀ ∈ Ω, StrictConvexAt Ω u x₀ :=
    (Proofs.strictConvexAt_of_c1Alpha_boundary_data hn hα hα1 hΩ_open hΩ_ne hΩ_conv hΩ_bdd hΩ_bdry hg
      hu_cont hu_conv hlam₁ hlam₂ hlam hge hle hu_bd).1
  -- Theorem L in dimension `n`.
  exact hL hΩ_open hΩ_ne hΩ_conv (hf_cont.mono subset_closure)
    (fun x hx => hf_pos x (subset_closure hx)) hu_conv hstrict hu_ge hu_le

end MongeAmpere

end
