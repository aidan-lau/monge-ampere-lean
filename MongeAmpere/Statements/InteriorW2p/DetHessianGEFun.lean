/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Topology.Order.LocalExtr

/-!
# Viscosity subsolutions with a variable right-hand side

Definition used in the public statements: (S1) of Definition 0.3 (`w2p:def:visc`).
-/

@[expose] public section

namespace MongeAmpere

open Topology Set

/-- (S1), Definition 0.3 (`w2p:def:visc`): `det D²u ≥ f` in `U` in the viscosity sense.
Whenever `φ` is `C²` near `x₀ ∈ U` and `u - φ` has a local maximum on `U` at `x₀`, then
`det D²φ(x₀) ≥ f x₀`. The Hessian determinant is the determinant of the derivative of the
gradient. With `f` constant this is literally (V1) of the 1990 restatement
(`MongeAmpere.DetHessianGE`). The standing assumptions of Definition 0.3 (`U` open and convex,
`u` convex, `f` continuous and nonnegative on `U`) are supplied by each statement that uses this
predicate. -/
def DetHessianGEFun {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (u f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x₀ ∈ U, ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffAt ℝ 2 φ x₀ →
    IsLocalMaxOn (u - φ) U x₀ → f x₀ ≤ (fderiv ℝ (gradient φ) x₀).det

end MongeAmpere

end
