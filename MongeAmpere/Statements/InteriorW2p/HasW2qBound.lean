/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import MongeAmpere.Statements.InteriorW2p.HasWeakDerivOn

/-!
# Sobolev bounds in `W^{2,q}`

Definition used in the public statements: `u ∈ W^{2,q}(V)` with `‖u‖_{W^{2,q}(V)} ≤ C` (Theorem 1,
`w2p:thm:1`).
-/

@[expose] public section

namespace MongeAmpere

open MeasureTheory

/-- `u ∈ W^{2,q}(V)` with norm at most `C`: for every multi-index of order at most two, given as
an ordered list `α : Fin k → Fin n` of coordinate directions with `k ≤ 2`, the weak derivative
`D^α u` exists on `V`, lies in `L^q(V)`, and has `L^q(V)` norm at most `C`. The order-zero
derivative is `u` itself, so this includes `‖u‖_{L^q(V)} ≤ C`. (The norm used is the maximum of
the `L^q` norms of the derivatives of order `≤ 2`; it is equivalent to the usual Sobolev norms
up to factors depending on `n`.) The standing assumption `V` open is supplied by each statement
that uses this predicate. -/
def HasW2qBound {n : ℕ} (V : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (q C : ℝ) : Prop :=
  ∃ D : (k : Fin 3) → (Fin k → Fin n) → EuclideanSpace ℝ (Fin n) → ℝ,
    ∀ (k : Fin 3) (α : Fin k → Fin n),
      HasWeakDerivOn V u α (D k α) ∧ MemLp (D k α) (ENNReal.ofReal q) (volume.restrict V) ∧
        eLpNorm (D k α) (ENNReal.ofReal q) (volume.restrict V) ≤ ENNReal.ofReal C

end MongeAmpere

end
