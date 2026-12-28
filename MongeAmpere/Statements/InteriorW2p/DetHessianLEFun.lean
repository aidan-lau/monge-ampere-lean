/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Topology.Order.LocalExtr

/-!
# Viscosity supersolutions with a variable right-hand side

Definition used in the public statements: (S2) of Definition 0.3 (`w2p:def:visc`).
-/

@[expose] public section

namespace MongeAmpere

open Topology Set

/-- (S2), Definition 0.3 (`w2p:def:visc`): `det D²u ≤ f` in `U` in the viscosity sense.
Whenever `φ` is `C²` and convex on a neighbourhood of `x₀ ∈ U` and `u - φ` has a local minimum
on `U` at `x₀`, then `det D²φ(x₀) ≤ f x₀`. With `f` constant this is literally (V2) of the 1990
restatement (`MongeAmpere.DetHessianLE`). The standing assumptions of Definition 0.3 are supplied
by each statement that uses this predicate. -/
def DetHessianLEFun {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (u f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x₀ ∈ U, ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffAt ℝ 2 φ x₀ →
    (∃ s ∈ 𝓝 x₀, ConvexOn ℝ s φ) → IsLocalMinOn (u - φ) U x₀ →
      (fderiv ℝ (gradient φ) x₀).det ≤ f x₀

end MongeAmpere

end
