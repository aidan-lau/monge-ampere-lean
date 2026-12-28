/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorW2p.IsViscosityGaussCurvature
public import MongeAmpere.Statements.InteriorW2p.HasW2qBound
public import MongeAmpere.Statements.InteriorW2p.HasC2AlphaBound
public import MongeAmpere.Statements.InteriorW2p.ExistsHasW2qBoundAndHasC2AlphaBoundOfStrictConvexAt
public import MongeAmpere.Statements.StrictConvexity.SupportingHyperplaneInterEqSingletonOfHasGaussCurvatureBetween
public import MongeAmpere.Statements.Classical.ExistsHolderWeakGradientOfW2pLoc
import MongeAmpere.W2p.GaussCurvature.Assembly

/-!
# Proof of `MongeAmpere.exists_hasW2qBound_and_hasC2AlphaBound_of_isViscosityGaussCurvature`

Proof of the public statement
`MongeAmpere.exists_hasW2qBound_and_hasC2AlphaBound_of_isViscosityGaussCurvature` (stated in
`MongeAmpere/Statements/InteriorW2p/ExistsHasW2qBoundAndHasC2AlphaBoundOfIsViscosityGaussCurvature.lean`), given here in namespace
`MongeAmpere`. The public module imports this one and re-exports the theorem.
-/

public section

namespace MongeAmpere


open Topology Set
open scoped InnerProductSpace

theorem Proofs.exists_hasW2qBound_and_hasC2AlphaBound_of_isViscosityGaussCurvature {n : ℕ}
    (hn : 2 ≤ n)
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
  regularity_of_isViscosityGaussCurvature_of_inputs
    (hn := hn)
    (hΓ_compact := hΓ_compact)
    (hΓ_conv := hΓ_conv)
    (hΓ_in := hΓ_in)
    (hΓ_out := hΓ_out)
    (hlam₁ := hlam₁)
    (hf_bd := hf_bd)
    (hf_cont := hf_cont)
    (hΓ := hΓ)
    (hL := MongeAmpere.exists_hasW2qBound_and_hasC2AlphaBound_of_strictConvexAt)
    (hcor3a := MongeAmpere.supportingHyperplane_inter_eq_singleton_of_hasGaussCurvatureBetween)
    (hF11 := MongeAmpere.exists_holder_weak_gradient_of_w2p_loc)

end MongeAmpere
