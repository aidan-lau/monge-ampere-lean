/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import MongeAmpere.Statements.StrictConvexity.DetHessianGE
public import MongeAmpere.Statements.StrictConvexity.DetHessianLE
public import MongeAmpere.Statements.StrictConvexity.StrictConvexAt
public import MongeAmpere.Statements.StrictConvexity.ConvexEnvelope
public import MongeAmpere.StrictConvexity.BelowConvexEnvelope

/-!
# Strict convexity below the convex envelope (Corollary 2(a))

Proved in this library: Corollary 2(a) (`cor2:a`).
-/

public section

namespace MongeAmpere

open Topology Set Filter
open scoped InnerProductSpace

/-- Corollary 2(a) (`cor2:a`): let `Ω` be a bounded convex domain, `f` continuous on `∂Ω`, and
`u`, continuous on the closure of `Ω`, a convex viscosity solution of `lam₁ ≤ det D²u ≤ lam₂` in
`Ω` with `u = f` on `∂Ω`. If `X₀ ∈ Ω` and `u X₀ < Γ(f)(X₀)`, then `u` is strictly convex at `X₀`,
and for every affine function supporting `u` at `X₀`, with gradient `p`, the diameter of
`{x ∈ closure Ω | u x ≤ u X₀ + ⟪p, x - X₀⟫ + ρ}` tends to `0` as `ρ ↓ 0`. -/
theorem strictConvexAt_of_lt_convexEnvelope {n : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {f u : EuclideanSpace ℝ (Fin n) → ℝ} {lam₁ lam₂ : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_conv : Convex ℝ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hf : ContinuousOn f (frontier Ω))
    (hu_cont : ContinuousOn u (closure Ω)) (hu_conv : ConvexOn ℝ Ω u)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam : lam₁ ≤ lam₂)
    (hu_ge : DetHessianGE Ω u lam₁) (hu_le : DetHessianLE Ω u lam₂)
    (hu_bd : ∀ x ∈ frontier Ω, u x = f x)
    {X₀ : EuclideanSpace ℝ (Fin n)} (hX₀ : X₀ ∈ Ω) (hlt : (u X₀ : EReal) < convexEnvelope Ω f X₀) :
    StrictConvexAt Ω u X₀ ∧
      ∀ p, IsSupportingAt Ω u X₀ p →
        Tendsto (fun ρ : ℝ => Metric.diam {x ∈ closure Ω | u x ≤ u X₀ + ⟪p, x - X₀⟫_ℝ + ρ})
          (𝓝[>] 0) (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.strictConvexAt_of_lt_convexEnvelope hΩ_open hΩ_ne hΩ_conv hΩ_bdd hf hu_cont hu_conv hlam₁ hlam₂ hlam hu_ge hu_le hu_bd hX₀ hlt
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere

end
-- FROZEN_ANCHOR_SUFFIX_END
