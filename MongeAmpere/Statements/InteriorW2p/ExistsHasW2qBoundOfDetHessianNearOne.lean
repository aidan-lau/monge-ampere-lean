/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import MongeAmpere.Statements.StrictConvexity.DetHessianGE
public import MongeAmpere.Statements.StrictConvexity.DetHessianLE
public import MongeAmpere.Statements.InteriorW2p.HasW2qBound
public import MongeAmpere.W2p.DensityNearOne

/-!
# Interior `W^{2,q}` estimate near `det D²u = 1` (Theorem 1(a))

Proved in this library: Theorem 1(a) (`w2p:thm:1a`).
-/

public section

namespace MongeAmpere

open Topology Set

/-- Theorem 1(a) (`w2p:thm:1a`): let `n ≥ 2` and `1 < q < ∞`. There is `ε₀ = ε(n, q) > 0`
such that for every `ρ ∈ (0, 1/2]` there is `C = C(n, q, ρ)` with the following property. If `Ω`
is a normalized domain (`Ω` open convex, `B₁ ⊆ Ω ⊆ Bₙ`), `u` is continuous on `closure Ω`,
convex on `Ω`, `u = 0` on `∂Ω`, and `1 - ε ≤ det D²u ≤ 1 + ε` in `Ω` in the viscosity sense with
`ε ≤ ε₀`, then `u ∈ W^{2,q}(Ω_ρ)` with `‖u‖_{W^{2,q}(Ω_ρ)} ≤ C`, where
`Ω_ρ = {x ∈ Ω | dist(x, ∂Ω) > ρ}`. -/
theorem exists_hasW2qBound_of_detHessian_near_one {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : 1 < q) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → ∃ C : ℝ,
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ),
        IsOpen Ω → Convex ℝ Ω → Metric.ball 0 1 ⊆ Ω → Ω ⊆ Metric.ball 0 n →
        ContinuousOn u (closure Ω) → ConvexOn ℝ Ω u → (∀ x ∈ frontier Ω, u x = 0) →
        ε ≤ ε₀ → DetHessianGE Ω u (1 - ε) → DetHessianLE Ω u (1 + ε) →
        HasW2qBound {x ∈ Ω | ρ < Metric.infDist x (frontier Ω)} u q C :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.exists_hasW2qBound_of_detHessian_near_one hn hq
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere

end
-- FROZEN_ANCHOR_SUFFIX_END
