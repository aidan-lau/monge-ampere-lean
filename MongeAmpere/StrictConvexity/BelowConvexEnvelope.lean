/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.StrictConvexity.DetHessianGE
public import MongeAmpere.Statements.StrictConvexity.DetHessianLE
public import MongeAmpere.Statements.StrictConvexity.StrictConvexAt
public import MongeAmpere.Statements.StrictConvexity.ConvexEnvelope
public import MongeAmpere.StrictConvexity.TouchingSetBelowEnvelope

/-!
# Strict convexity below the convex envelope (Corollary 2(a))

Proof of the public statement `MongeAmpere.strictConvexAt_of_lt_convexEnvelope` (stated in
`MongeAmpere/Statements/StrictConvexity/StrictConvexAtOfLtConvexEnvelope.lean`). It combines the two
paragraphs of the proof of Corollary 2(a) (`cor2:a`) from
`MongeAmpere.StrictConvexity.TouchingSetBelowEnvelope`:
`touchingSet_closure_eq_singleton_of_lt_convexEnvelope` (Theorem 1 and Minkowski–Carathéodory)
and `tendsto_diam_section_of_touchingSet_eq_singleton` (compactness).
-/

public section

namespace MongeAmpere

open Topology Set Filter
open scoped InnerProductSpace

/-- Corollary 2(a) (`cor2:a`), proved as publicly stated: let `Ω` be a bounded convex
domain, `f` continuous on `∂Ω`, and `u`, continuous on the closure of `Ω`, a convex viscosity
solution of `lam₁ ≤ det D²u ≤ lam₂` in `Ω` with `u = f` on `∂Ω`. If `X₀ ∈ Ω` and
`u X₀ < Γ(f)(X₀)`, then `u` is strictly convex at `X₀`, and for every affine function supporting
`u` at `X₀`, with gradient `p`, the diameter of
`{x ∈ closure Ω | u x ≤ u X₀ + ⟪p, x - X₀⟫ + ρ}` tends to `0` as `ρ ↓ 0`. -/
theorem Proofs.strictConvexAt_of_lt_convexEnvelope {n : ℕ} [NeZero n]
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
          (𝓝[>] 0) (𝓝 0) := by
  -- `hf` and `hlam` are part of the public statement; the proof does not need them
  have _ := hf
  have _ := hlam
  have key : ∀ p, IsSupportingAt Ω u X₀ p →
      {x ∈ closure Ω | u x = u X₀ + ⟪p, x - X₀⟫_ℝ} = {X₀} := fun p hp =>
    touchingSet_closure_eq_singleton_of_lt_convexEnvelope hΩ_open hΩ_ne hΩ_conv hΩ_bdd hu_cont
      hu_conv hlam₁ hlam₂ hu_ge hu_le hu_bd hX₀ hlt hp
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · refine Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)
    · exact (key p hp).subset ⟨subset_closure hx.1, hx.2⟩
    · rw [mem_singleton_iff.1 hx]
      exact ⟨hX₀, by simp⟩
  · exact tendsto_diam_section_of_touchingSet_eq_singleton hΩ_bdd hu_cont
      (fun x hx => hp.le_of_mem_closure hu_cont hx) (key p hp)

end MongeAmpere

end
