/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.StrictConvexity.HasC1AlphaBoundary
public import MongeAmpere.Statements.StrictConvexity.IsC1Alpha
public import MongeAmpere.StrictConvexity.ChordOfContact
public import MongeAmpere.StrictConvexity.UniqueSupportingPlane
public import MongeAmpere.StrictConvexity.C1AlphaBoundaryNoChord

/-!
# Strict convexity for `C^{1,α}` boundary data (Corollary 4)

Proof of the public statement `MongeAmpere.strictConvexAt_of_c1Alpha_boundary_data` (stated in
`MongeAmpere/Statements/StrictConvexity/StrictConvexAtOfC1AlphaBoundaryData.lean`). It combines Lemma M
(`exists_affine_chord_of_not_strictConvexAt`), the contradiction argument of Steps 1-4
(`strictConvexAt_of_c1Alpha_boundary_data_of_chord`) and Corollary 1 for the `C¹` clause.
-/

public section

namespace MongeAmpere

open Topology Set Filter
open scoped InnerProductSpace

/-- Corollary 4 (`cor:4`; Caffarelli 1990), proved as publicly stated: for a bounded
convex domain with `C^{1,α}` boundary and `C^{1,α}` boundary data, `1 - 2/n < α ≤ 1`, a convex
viscosity solution of `lam₁ ≤ det D²u ≤ lam₂` is strictly convex at every point and `C¹`. -/
theorem Proofs.strictConvexAt_of_c1Alpha_boundary_data {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : 1 - 2 / (n : ℝ) < α) (hα1 : α ≤ 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {F u : EuclideanSpace ℝ (Fin n) → ℝ} {lam₁ lam₂ : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_conv : Convex ℝ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_bdry : HasC1AlphaBoundary Ω α) (hF : IsC1Alpha F α)
    (hu_cont : ContinuousOn u (closure Ω)) (hu_conv : ConvexOn ℝ Ω u)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam : lam₁ ≤ lam₂)
    (hu_ge : DetHessianGE Ω u lam₁) (hu_le : DetHessianLE Ω u lam₂)
    (hu_bd : ∀ x ∈ frontier Ω, u x = F x) :
    (∀ x₀ ∈ Ω, StrictConvexAt Ω u x₀) ∧ ContDiffOn ℝ 1 u Ω := by
  have : NeZero n := ⟨by omega⟩
  have hsc : ∀ x₀ ∈ Ω, StrictConvexAt Ω u x₀ :=
    strictConvexAt_of_c1Alpha_boundary_data_of_chord hn hα hα1 hΩ_open hΩ_ne hΩ_conv hΩ_bdd
      hΩ_bdry hF hu_cont hu_conv hlam₁ hlam₂ hlam hu_ge hu_le hu_bd
      (fun x₀ hx₀ hns => exists_affine_chord_of_not_strictConvexAt hΩ_open hΩ_conv hΩ_bdd
        hu_cont hu_conv hlam₁ hlam₂ hu_ge hu_le hx₀ hns)
  exact ⟨hsc, ((existsUnique_isSupportingAt_and_contDiffOn_of_strictConvexAt hΩ_open hu_conv
    hlam₁ hlam₂ hu_ge hu_le).2 hsc).2⟩

end MongeAmpere

end
