/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import MongeAmpere.Statements.StrictConvexity.DetHessianGE
public import MongeAmpere.Statements.StrictConvexity.DetHessianLE
public import MongeAmpere.Statements.StrictConvexity.StrictConvexAt
public import MongeAmpere.Statements.StrictConvexity.HasC1AlphaBoundary
public import MongeAmpere.Statements.StrictConvexity.IsC1Alpha
public import MongeAmpere.StrictConvexity.C1AlphaBoundaryData

/-!
# Strict convexity for `C^{1,α}` boundary data (Corollary 4)

Proved in this library: Corollary 4 (`cor:4`).
-/

public section

namespace MongeAmpere

open Topology Set Filter
open scoped InnerProductSpace

/-- Corollary 4 (`cor:4`): let `n ≥ 2` and `1 - 2/n < α ≤ 1`. Let `Ω` be a bounded convex domain
with `C^{1,α}` boundary, `F` of class `C^{1,α}`, and `u`, continuous on the closure of `Ω`, a
convex viscosity solution of `lam₁ ≤ det D²u ≤ lam₂` in `Ω` with `u = F` on `∂Ω`. Then `u` is
strictly convex at every point of `Ω` and `C¹` on `Ω`. -/
theorem strictConvexAt_of_c1Alpha_boundary_data {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : 1 - 2 / (n : ℝ) < α) (hα1 : α ≤ 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {F u : EuclideanSpace ℝ (Fin n) → ℝ} {lam₁ lam₂ : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_conv : Convex ℝ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_bdry : HasC1AlphaBoundary Ω α) (hF : IsC1Alpha F α)
    (hu_cont : ContinuousOn u (closure Ω)) (hu_conv : ConvexOn ℝ Ω u)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam : lam₁ ≤ lam₂)
    (hu_ge : DetHessianGE Ω u lam₁) (hu_le : DetHessianLE Ω u lam₂)
    (hu_bd : ∀ x ∈ frontier Ω, u x = F x) :
    (∀ x₀ ∈ Ω, StrictConvexAt Ω u x₀) ∧ ContDiffOn ℝ 1 u Ω :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.strictConvexAt_of_c1Alpha_boundary_data hn hα hα1 hΩ_open hΩ_ne hΩ_conv hΩ_bdd hΩ_bdry hF hu_cont hu_conv hlam₁ hlam₂ hlam hu_ge hu_le hu_bd
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere

end
-- FROZEN_ANCHOR_SUFFIX_END
