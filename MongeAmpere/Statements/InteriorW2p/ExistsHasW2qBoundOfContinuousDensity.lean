/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Order.Filter.Basic
public import MongeAmpere.Statements.InteriorW2p.DetHessianGEFun
public import MongeAmpere.Statements.InteriorW2p.DetHessianLEFun
public import MongeAmpere.Statements.InteriorW2p.HasW2qBound
public import MongeAmpere.W2p.ContinuousDensity

/-!
# Interior `W^{2,q}` estimate for continuous right-hand sides (Theorem 1(b))

Proved in this library: Theorem 1(b) (`w2p:thm:1b`).
-/

public section

namespace MongeAmpere

open Topology Set Filter

/-- Theorem 1(b) (`w2p:thm:1b`): let `n ≥ 2`, `0 < lam₁`, `lam₂`, and let `ω` be a modulus of
continuity (nondecreasing on `[0, ∞)`, `ω(0⁺) = 0`). For `1 < q < ∞` and `ρ ∈ (0, 1/2]` there
is `C = C(n, q, ρ, lam₁, lam₂, ω)` such that: if `Ω` is a normalized domain, `f` is continuous on
`closure Ω` with `lam₁ ≤ f ≤ lam₂` and `|f x - f y| ≤ ω |x - y|` there, and `u`, continuous on
`closure Ω` and convex on `Ω`, is a viscosity solution of `det D²u = f` in `Ω` with `u = 0` on
`∂Ω`, then `‖u‖_{W^{2,q}(Ω_ρ)} ≤ C`. -/
theorem exists_hasW2qBound_of_continuous_density {n : ℕ} (hn : 2 ≤ n) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) {ω : ℝ → ℝ} (hω_mono : MonotoneOn ω (Ici 0))
    (hω_lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) {q ρ : ℝ} (hq : 1 < q) (hρ₀ : 0 < ρ)
    (hρ₁ : ρ ≤ 1 / 2) :
    ∃ C : ℝ, ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) (f u : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen Ω → Convex ℝ Ω → Metric.ball 0 1 ⊆ Ω → Ω ⊆ Metric.ball 0 n →
      ContinuousOn f (closure Ω) → (∀ x ∈ closure Ω, lam₁ ≤ f x ∧ f x ≤ lam₂) →
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |f x - f y| ≤ ω (dist x y)) →
      ContinuousOn u (closure Ω) → ConvexOn ℝ Ω u →
      DetHessianGEFun Ω u f → DetHessianLEFun Ω u f → (∀ x ∈ frontier Ω, u x = 0) →
      HasW2qBound {x ∈ Ω | ρ < Metric.infDist x (frontier Ω)} u q C :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.exists_hasW2qBound_of_continuous_density hn hlam₁ hω_mono hω_lim hq hρ₀ hρ₁
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere

end
-- FROZEN_ANCHOR_SUFFIX_END
