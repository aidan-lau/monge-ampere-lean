/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Smooth uniformly convex domains

Definition used in the public statements: the domains of (F7) (`w2p:F:cns`) and (F8a)
(`w2p:F:pogorelov`): bounded convex domains whose boundary is a `C^∞` hypersurface with all
principal curvatures positive.
-/

@[expose] public section

namespace MongeAmpere

open scoped InnerProductSpace ContDiff

/-- (F7), (F8a) (`w2p:F:cns`, `w2p:F:pogorelov`): `U` is a bounded convex domain whose boundary
is a `C^∞` hypersurface with all principal curvatures positive. Encoded by a defining function:
`r` is `C^∞` on an open set `O ⊇ closure U`, `U = {r < 0} ∩ O`, `∇r ≠ 0` on `∂U` (so `∂U` is the
regular level set `{r = 0}` near each of its points), and `D²r` is positive definite on the
tangent space `∇r(x)^⊥` at each `x ∈ ∂U` (the second fundamental form is
`D²r / |∇r|` restricted to the tangent space). -/
def IsSmoothUniformlyConvexDomain {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen U ∧ U.Nonempty ∧ Bornology.IsBounded U ∧ Convex ℝ U ∧
    ∃ (O : Set (EuclideanSpace ℝ (Fin n))) (r : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen O ∧ closure U ⊆ O ∧ ContDiffOn ℝ ∞ r O ∧ U = {x ∈ O | r x < 0} ∧
        ∀ x ∈ frontier U, gradient r x ≠ 0 ∧
          ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → ⟪gradient r x, v⟫_ℝ = 0 →
            0 < ⟪fderiv ℝ (gradient r) x v, v⟫_ℝ

end MongeAmpere

end
