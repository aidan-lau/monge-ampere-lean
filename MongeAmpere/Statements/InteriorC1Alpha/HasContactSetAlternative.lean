/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.C1Alpha.SectionDefs

public section

namespace MongeAmpere

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

variable {n : ℕ}

/-- The conclusion of Theorem 1 (`srp:thm:1.alternative`): the contact set of `u` with a supporting
affine function is a single point or has no extreme points. -/
@[expose] def HasContactSetAlternative (D : Set (Space n)) (u : Space n → ℝ) : Prop :=
  ∀ (L : Space n →ᵃ[ℝ] ℝ) (x₀ : Space n), x₀ ∈ D →
    (∀ x ∈ D, L x ≤ u x) → u x₀ = L x₀ →
    let Z := {x ∈ D | u x = L x}
    Z = {x₀} ∨ Z.extremePoints ℝ = ∅

end MongeAmpere
