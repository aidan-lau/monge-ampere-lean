/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic

/-!
# The convex envelope of boundary data

Definition used in the public statements: the convex envelope `Γ(f)` of §1.4.
-/

@[expose] public section

namespace MongeAmpere

open scoped InnerProductSpace

/-- §1.4: the convex envelope `Γ(f)` of boundary data `f` on `∂Ω`, the supremum of the affine
functions lying below `f` on `∂Ω`, with values in the extended reals. It depends on `f` only
through its values on `frontier Ω`. -/
noncomputable def convexEnvelope {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ⨆ (L : EuclideanSpace ℝ (Fin n) × ℝ) (_ : ∀ z ∈ frontier Ω, ⟪L.1, z⟫_ℝ + L.2 ≤ f z),
    ((⟪L.1, x⟫_ℝ + L.2 : ℝ) : EReal)

end MongeAmpere

end
