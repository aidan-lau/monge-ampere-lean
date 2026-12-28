/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Convex domains with `C^{1,α}` boundary

Definition used in the public statements: the `C^{1,α}` boundary condition of §1.6.
-/

@[expose] public section

namespace MongeAmpere

open scoped InnerProductSpace

/-- §1.6: a convex domain has `C^{1,α}` boundary: a unique outward unit normal at each
boundary point, and the normal map is `α`-Hölder. -/
def HasC1AlphaBoundary {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ) : Prop :=
  ∃ ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
    (∀ x ∈ frontier Ω, ∀ μ : EuclideanSpace ℝ (Fin n),
      (‖μ‖ = 1 ∧ ∀ y ∈ Ω, ⟪μ, y - x⟫_ℝ ≤ 0) ↔ μ = ν x) ∧
    ∃ C : ℝ, ∀ x ∈ frontier Ω, ∀ z ∈ frontier Ω, ‖ν x - ν z‖ ≤ C * dist x z ^ α

end MongeAmpere

end
