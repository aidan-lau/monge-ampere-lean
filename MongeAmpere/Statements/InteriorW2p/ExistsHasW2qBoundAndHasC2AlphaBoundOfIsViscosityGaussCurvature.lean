/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import MongeAmpere.Statements.InteriorW2p.IsViscosityGaussCurvature
public import MongeAmpere.Statements.InteriorW2p.HasW2qBound
public import MongeAmpere.Statements.InteriorW2p.HasC2AlphaBound
public import MongeAmpere.W2p.GaussCurvature.Regularity

/-!
# Regularity for the Minkowski problem (Theorem 4)

Proved in this library: Theorem 4 (`w2p:thm:4`), parts b) and b′).
-/

public section

namespace MongeAmpere

open Topology Set
open scoped InnerProductSpace

/-- Theorem 4 (`w2p:thm:4`): let `n ≥ 2`, `Γ` compact convex with `B̄₁ ⊆ Γ ⊆ B̄ₙ`, and let `∂Γ`
satisfy `𝒢(X) = f(X, ν)` in the viscosity sense (Definition 4.3), where a) `0 < lam₁ ≤ f ≤ lam₂`
and b) `f` is continuous on `ℝⁿ × Sⁿ⁻¹`. Then for every unit `e` and every orthonormal frame `J`
of `e^⊥`, `ψ_e(y) = max {t | J y + t e ∈ Γ}` lies in `W^{2,q}_loc(D_e^{1/2})` for every
`1 ≤ q < ∞`, and b′) if moreover `f` is locally `α`-Hölder on `ℝⁿ × Sⁿ⁻¹` (`0 < α < 1`), then
`ψ_e ∈ C^{2,α}_loc(D_e^{1/2})`; here `D_e^{1/2}` is the ball of radius `1/2` in `ℝⁿ⁻¹`. -/
theorem exists_hasW2qBound_and_hasC2AlphaBound_of_isViscosityGaussCurvature {n : ℕ} (hn : 2 ≤ n)
    {Γ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {lam₁ lam₂ : ℝ}
    (hΓ_compact : IsCompact Γ) (hΓ_conv : Convex ℝ Γ) (hΓ_in : Metric.closedBall 0 1 ⊆ Γ)
    (hΓ_out : Γ ⊆ Metric.closedBall 0 n) (hlam₁ : 0 < lam₁)
    (hf_bd : ∀ X ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 → lam₁ ≤ f X ν ∧ f X ν ≤ lam₂)
    (hf_cont : ContinuousOn (Function.uncurry f) (univ ×ˢ Metric.sphere 0 1))
    (hΓ : IsViscosityGaussCurvature Γ f) :
    ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 →
      ∀ J : EuclideanSpace ℝ (Fin (n - 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
        (∀ y, ⟪J y, e⟫_ℝ = 0) →
          (∀ q : ℝ, 1 ≤ q → ∀ V : Set (EuclideanSpace ℝ (Fin (n - 1))), IsOpen V →
            IsCompact (closure V) → closure V ⊆ Metric.ball 0 (1 / 2) →
              ∃ C : ℝ, HasW2qBound V (fun y => sSup {t : ℝ | J y + t • e ∈ Γ}) q C) ∧
          (∀ α : ℝ, 0 < α → α < 1 →
            (∀ R : ℝ, ∃ F : ℝ, ∀ X Y ν μ : EuclideanSpace ℝ (Fin n), ‖X‖ ≤ R → ‖Y‖ ≤ R →
              ‖ν‖ = 1 → ‖μ‖ = 1 → |f X ν - f Y μ| ≤ F * dist (X, ν) (Y, μ) ^ α) →
            ∀ V : Set (EuclideanSpace ℝ (Fin (n - 1))), IsOpen V →
              IsCompact (closure V) → closure V ⊆ Metric.ball 0 (1 / 2) →
                ∃ C : ℝ, HasC2AlphaBound V (fun y => sSup {t : ℝ | J y + t • e ∈ Γ}) α C) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.exists_hasW2qBound_and_hasC2AlphaBound_of_isViscosityGaussCurvature hn hΓ_compact hΓ_conv hΓ_in hΓ_out hlam₁ hf_bd hf_cont hΓ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere

end
-- FROZEN_ANCHOR_SUFFIX_END
