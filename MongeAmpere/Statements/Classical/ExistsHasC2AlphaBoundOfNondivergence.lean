/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import MongeAmpere.Statements.InteriorW2p.HasC2AlphaBound
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import MongeAmpere.Elliptic.Schauder.Interior.NondivergenceEstimate

/-!
# Interior Schauder estimate ((F9))

Proved in this library: the classical result (F9) (`w2p:F:schauder`) ([G-T, Corollary 6.3]).
-/

public section

namespace MongeAmpere

open Set

/-- (F9) (`w2p:F:schauder`): let `n ≥ 1`, `0 < β < 1` and `θ > 0`. There is
`C = C(n, β, θ)` such that: if `a = (a_ij)` is symmetric on `B_{3/4}` with
`θ |ξ|² ≤ a_ij ξ_i ξ_j ≤ θ⁻¹ |ξ|²` and `‖a_ij‖_{C^β(B_{3/4})} ≤ θ⁻¹` (the sum of the supremum and
the `β`-Hölder seminorm, written with three points), and `g ∈ C^{2,β}(B_{3/4})` (`C^{2,β}` on
each smaller concentric ball) satisfies `a_ij D_ij g = 0` in `B_{3/4}` and `|g| ≤ M` there, then
`‖g‖_{C^{2,β}(B_{1/2})} ≤ C M`. (`M` bounds `sup_{B_{3/4}} |g|`; the norm on `B_{1/2}` equals the
norm on its closure by continuity.) -/
theorem exists_hasC2AlphaBound_of_nondivergence {n : ℕ} [NeZero n] {β θ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hθ : 0 < θ) :
    ∃ C : ℝ, ∀ (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
      (g : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ),
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4), (a x).IsSymm) →
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
        ∀ ξ : EuclideanSpace ℝ (Fin n),
          θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j ∧
            ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ θ⁻¹ * ‖ξ‖ ^ 2) →
      (∀ i j, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
        ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
          ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
            |a x i j| + |a y i j - a z i j| / dist y z ^ β ≤ θ⁻¹) →
      (∀ r : ℝ, r < 3 / 4 → ∃ C' : ℝ, HasC2AlphaBound (Metric.ball 0 r) g β C') →
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
        ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) = 0) →
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4), |g x| ≤ M) →
      HasC2AlphaBound (Metric.ball 0 (1 / 2)) g β (C * M) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.exists_hasC2AlphaBound_of_nondivergence hβ₀ hβ₁ hθ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere

end
-- FROZEN_ANCHOR_SUFFIX_END
