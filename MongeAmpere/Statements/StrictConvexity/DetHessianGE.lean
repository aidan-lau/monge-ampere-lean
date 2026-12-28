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
# Viscosity lower bound for the Monge–Ampère operator

Definition used in the public statements: (V1) of Definition 0.1 (`def:viscosity`).
-/

@[expose] public section

namespace MongeAmpere

open Topology Set

/-- (V1), Definition 0.1 (`def:viscosity`): `det D²u ≥ lam` in `U` in the viscosity sense.
Whenever `φ` is `C²` near `x₀ ∈ U` and `u - φ` has a local maximum on `U` at `x₀`, then
`det D²φ(x₀) ≥ lam`. The Hessian determinant is the determinant of the derivative of the
gradient. The standing assumptions of Definition 0.1 (`U` open, `u` convex, `0 < lam`) are
supplied by each statement that uses this predicate. -/
def DetHessianGE {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ) : Prop :=
  ∀ x₀ ∈ U, ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffAt ℝ 2 φ x₀ →
    IsLocalMaxOn (u - φ) U x₀ → lam ≤ (fderiv ℝ (gradient φ) x₀).det

end MongeAmpere

end
