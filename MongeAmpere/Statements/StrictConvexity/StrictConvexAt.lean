/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MongeAmpere.Statements.StrictConvexity.IsSupportingAt

/-!
# Strict convexity at a point

Definition used in the public statements: Definition 0.2 (`def:strict`).
-/

@[expose] public section

namespace MongeAmpere

open scoped InnerProductSpace

/-- Definition 0.2 (`def:strict`): `u` is strictly convex at `x₀`: every supporting affine
function at `x₀` touches `u` on `Ω` only at `x₀`. -/
def StrictConvexAt {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ p, IsSupportingAt Ω u x₀ p → {x ∈ Ω | u x = u x₀ + ⟪p, x - x₀⟫_ℝ} = {x₀}

end MongeAmpere

end
