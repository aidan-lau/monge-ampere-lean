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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Topology.Order.LocalExtr

/-!
# Gauss curvature bounds in the viscosity sense

Definition used in the public statements: Definition 1.1 (`def:gauss`).
-/

@[expose] public section

namespace MongeAmpere

open Topology Set
open scoped InnerProductSpace

/-- Definition 1.1 (`def:gauss`): `Γ` has Gauss curvature `𝒢` with `lam₁ ≤ 𝒢 ≤ lam₂` in the
viscosity sense. For every unit vector `e` and every orthonormal frame `J` of `e^⊥` (a linear
isometry `ℝⁿ⁻¹ → ℝⁿ` with range orthogonal to `e`), the function
`v_e(y) = -max {t | J y + t e ∈ Γ}` satisfies on the unit ball `D_e` of `ℝⁿ⁻¹` the conditions of
Lemma C (`lem:C`) with `m = n - 1`, `λ = lam₁`, `Λ = lam₂`, `g(ξ) = (1 + |ξ|²)^((n+1)/2)`:
for `φ` of class `C²` near `x₀ ∈ D_e`, if `v_e - φ` has a local maximum at `x₀` then
`det D²φ(x₀) ≥ lam₁ g(∇φ(x₀))`, and if `φ` is convex near `x₀` and `v_e - φ` has a local minimum
at `x₀` then `det D²φ(x₀) ≤ lam₂ g(∇φ(x₀))`. The standing assumptions (`n ≥ 2`, `Γ` compact convex
with `B̄₁ ⊆ Γ ⊆ B̄ₙ`, `0 < lam₁ ≤ lam₂`) are supplied by each statement that uses this
predicate; under them the supremum is a maximum for every `y ∈ D_e`. -/
def HasGaussCurvatureBetween {n : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin n)))
    (lam₁ lam₂ : ℝ) : Prop :=
  ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 →
    ∀ J : EuclideanSpace ℝ (Fin (n - 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ y, ⟪J y, e⟫_ℝ = 0) →
        ∀ x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
          ∀ φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ, ContDiffAt ℝ 2 φ x₀ →
            (IsLocalMaxOn ((fun y => -sSup {t : ℝ | J y + t • e ∈ Γ}) - φ)
                (Metric.ball 0 1) x₀ →
              lam₁ * (1 + ‖gradient φ x₀‖ ^ 2) ^ (((n : ℝ) + 1) / 2) ≤
                (fderiv ℝ (gradient φ) x₀).det) ∧
            ((∃ s ∈ 𝓝 x₀, ConvexOn ℝ s φ) →
              IsLocalMinOn ((fun y => -sSup {t : ℝ | J y + t • e ∈ Γ}) - φ)
                (Metric.ball 0 1) x₀ →
              (fderiv ℝ (gradient φ) x₀).det ≤
                lam₂ * (1 + ‖gradient φ x₀‖ ^ 2) ^ (((n : ℝ) + 1) / 2))

end MongeAmpere

end
