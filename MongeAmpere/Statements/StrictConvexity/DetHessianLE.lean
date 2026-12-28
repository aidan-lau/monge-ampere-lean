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
# Viscosity upper bound for the Monge–Ampère operator

Definition used in the public statements: (V2) of Definition 0.1 (`def:viscosity`).
-/

@[expose] public section

namespace MongeAmpere

open Topology Set

/-- (V2), Definition 0.1 (`def:viscosity`): `det D²u ≤ Lam` in `U` in the viscosity sense.
Whenever `φ` is `C²` and convex on a neighbourhood of `x₀ ∈ U` and `u - φ` has a local
minimum on `U` at `x₀`, then `det D²φ(x₀) ≤ Lam`. The Hessian determinant is the determinant
of the derivative of the gradient. The standing assumptions of Definition 0.1 (`U` open, `u`
convex, `0 < Lam`) are supplied by each statement that uses this predicate. -/
def DetHessianLE {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (Lam : ℝ) : Prop :=
  ∀ x₀ ∈ U, ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffAt ℝ 2 φ x₀ →
    (∃ s ∈ 𝓝 x₀, ConvexOn ℝ s φ) → IsLocalMinOn (u - φ) U x₀ →
      (fderiv ℝ (gradient φ) x₀).det ≤ Lam

end MongeAmpere

end
