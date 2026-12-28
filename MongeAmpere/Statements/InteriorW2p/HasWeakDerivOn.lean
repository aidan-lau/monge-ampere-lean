/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Weak derivatives

Definition used in the public statements: the distributional derivatives `D^α u` used in
`W^{2,q}(V)` (Theorem 1, `w2p:thm:1`; Lemma W, `w2p:lem:W`; (F11), `w2p:F:morrey`).
-/

@[expose] public section

namespace MongeAmpere

open MeasureTheory
open scoped ContDiff

/-- `g` is the weak (distributional) derivative `D^α u` of `u` on `V`, where the multi-index
`α` of order `k` is given as the ordered list `α 0, …, α (k-1)` of coordinate directions:
`u` and `g` are locally integrable on `V`, and for every smooth `φ` with compact support in `V`,
`∫_V u · ∂_{α 0} ⋯ ∂_{α (k-1)} φ = (-1)^k ∫_V g · φ`. The standing assumption `V` open is
supplied by each statement that uses this predicate. -/
def HasWeakDerivOn {n k : ℕ} (V : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (α : Fin k → Fin n)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  LocallyIntegrableOn u V ∧ LocallyIntegrableOn g V ∧
    ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ V →
        ∫ x in V, u x * iteratedFDeriv ℝ k φ x (fun l => EuclideanSpace.single (α l) (1 : ℝ)) =
          (-1) ^ k * ∫ x in V, g x * φ x

end MongeAmpere

end
