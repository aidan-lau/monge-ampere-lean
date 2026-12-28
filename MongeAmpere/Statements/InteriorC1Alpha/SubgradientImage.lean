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

/-- The subgradient image of `E` (`srp:setup.subgradientImage`): the slopes of the affine functions
that support `u` on `D` at a point of `E ∩ D`. -/
@[expose] def subgradientImage (D : Set (Space n)) (u : Space n → ℝ)
    (E : Set (Space n)) : Set (Space n) :=
  {p | ∃ x ∈ E ∩ D, ∀ z ∈ D, u x + ⟪p, z - x⟫_ℝ ≤ u z}

end MongeAmpere
