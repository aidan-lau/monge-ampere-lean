/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Supporting affine functions

Definition used in the public statements: the supporting affine functions of Definition 0.2
(`def:strict`).
-/

@[expose] public section

namespace MongeAmpere

open scoped InnerProductSpace

/-- Definition 0.2 (`def:strict`): the affine function `x ↦ u x₀ + ⟪p, x - x₀⟫` supports `u`
at `x₀` on `Ω`, i.e. it lies below `u` on `Ω` (it equals `u` at `x₀` by construction);
equivalently `p ∈ ∂u(x₀)`. The standing assumptions of Definition 0.2 (`Ω` a convex domain, `u`
convex on `Ω`, `x₀ ∈ Ω`) are supplied by each statement that uses this predicate. -/
def IsSupportingAt {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ p : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ x ∈ Ω, u x₀ + ⟪p, x - x₀⟫_ℝ ≤ u x

end MongeAmpere

end
