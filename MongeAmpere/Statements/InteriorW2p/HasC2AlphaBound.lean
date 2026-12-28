/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Hölder bounds in `C^{2,α}`

Definition used in the public statements: `u ∈ C^{2,α}(V)` with `‖u‖_{C^{2,α}(V)} ≤ C` (Theorem 2,
`w2p:thm:2`).
-/

@[expose] public section

namespace MongeAmpere

/-- `u ∈ C^{2,α}(V)` with norm at most `C`: `u` is `C²` on `V`, `|u|`, `‖Du‖` and `‖D²u‖` are
at most `C` on `V`, and `D²u` is `α`-Hölder on `V` with constant `C`. (The norm used is the
maximum of these four quantities; it is equivalent to the sum used in [G-T, §4.1].) `V` is
required to be open, so that `fderiv` is the classical derivative of a `C²` function on `V`. -/
def HasC2AlphaBound {n : ℕ} (V : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (α C : ℝ) : Prop :=
  IsOpen V ∧ ContDiffOn ℝ 2 u V ∧ ∀ x ∈ V, ∀ y ∈ V,
    |u x| ≤ C ∧ ‖fderiv ℝ u x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ C * dist x y ^ α

end MongeAmpere

end
