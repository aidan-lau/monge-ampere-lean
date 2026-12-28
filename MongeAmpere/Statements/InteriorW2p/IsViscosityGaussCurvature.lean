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
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Topology.Order.LocalExtr

/-!
# The prescribed Gauss curvature equation in the viscosity sense

Definition used in the public statements: Definition 4.3 (`w2p:def:gauss`).
-/

@[expose] public section

namespace MongeAmpere

open Topology Set
open scoped InnerProductSpace

/-- Definition 4.3 (`w2p:def:gauss`): `∂Γ` satisfies `𝒢(X) = f(X, ν)` in the viscosity sense.
For every unit vector `e`, every orthonormal frame `J` of `e^⊥` (a linear isometry `ℝⁿ⁻¹ → ℝⁿ`
with range orthogonal to `e`), every `x₀` in the unit ball `D_e` of `ℝⁿ⁻¹` and every `φ` of
class `C²` near `x₀`, with `ψ_e(y) = max {t | J y + t e ∈ Γ}`, `v_e = -ψ_e`,
`X₀ = J x₀ + ψ_e(x₀) e`, `ν_φ = (∇φ(x₀) + e) / (1 + |∇φ(x₀)|²)^(1/2)` (with `∇φ(x₀) ∈ e^⊥`
written `J (∇φ(x₀))`) and `g_φ = f(X₀, ν_φ) (1 + |∇φ(x₀)|²)^((n+1)/2)`: if `v_e - φ` has a
local maximum at `x₀` then `det D²φ(x₀) ≥ g_φ`, and if `φ` is convex near `x₀` and `v_e - φ` has
a local minimum at `x₀` then `det D²φ(x₀) ≤ g_φ`. The function `f` is only evaluated at unit
vectors `ν`. The standing assumptions (`n ≥ 2`, `Γ` compact convex with `B̄₁ ⊆ Γ ⊆ B̄ₙ`, `f`
continuous and positive on `ℝⁿ × Sⁿ⁻¹`) are supplied by each statement that uses this
predicate. -/
def IsViscosityGaussCurvature {n : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 →
    ∀ J : EuclideanSpace ℝ (Fin (n - 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ y, ⟪J y, e⟫_ℝ = 0) →
        ∀ x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
          ∀ φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ, ContDiffAt ℝ 2 φ x₀ →
            let X₀ := J x₀ + sSup {t : ℝ | J x₀ + t • e ∈ Γ} • e
            let ν := (Real.sqrt (1 + ‖gradient φ x₀‖ ^ 2))⁻¹ • (J (gradient φ x₀) + e)
            let g := f X₀ ν * (1 + ‖gradient φ x₀‖ ^ 2) ^ (((n : ℝ) + 1) / 2)
            (IsLocalMaxOn ((fun y => -sSup {t : ℝ | J y + t • e ∈ Γ}) - φ)
                (Metric.ball 0 1) x₀ → g ≤ (fderiv ℝ (gradient φ) x₀).det) ∧
            ((∃ s ∈ 𝓝 x₀, ConvexOn ℝ s φ) →
              IsLocalMinOn ((fun y => -sSup {t : ℝ | J y + t • e ∈ Γ}) - φ)
                (Metric.ball 0 1) x₀ → (fderiv ℝ (gradient φ) x₀).det ≤ g)

end MongeAmpere

end
