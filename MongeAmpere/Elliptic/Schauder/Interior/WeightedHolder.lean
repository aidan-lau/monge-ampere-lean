/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.Schauder.Interior.Interpolation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The weighted Hölder seminorm for the Schauder estimate

Infrastructure for the interior Schauder estimate (F9) (`w2p:F:schauder`). With
`d_x = 5/8 - |x|` the distance to `∂B_{5/8}`, `WeightedHolder g β Φ` is the bound
`d_x^{2+β} ‖D²g(y) - D²g(x)‖ ≤ Φ |y - x|^β` for `x ∈ B_{5/8}`, `|y - x| < d_x / 2`.
Such a bound controls the weighted Hessian through the interpolation inequality
(`hess_weighted_le`: `d_x² ‖D²g(x)‖ ≤ 32 M / τ² + 4 τ^β Φ`).
-/

@[expose] public section

namespace MongeAmpere

open Set Metric

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- Distance to the boundary of `B_{5/8}`. -/
noncomputable def schDist (x : E n) : ℝ := 5 / 8 - ‖x‖

/-- The weighted Hölder bound `d_x^{2+β} ‖D²g(y) - D²g(x)‖ ≤ Φ |y - x|^β` for near pairs
(`|y - x| < d_x / 2`) in `B_{5/8}`. -/
def WeightedHolder (g : (E n) → ℝ) (β Φ : ℝ) : Prop :=
  ∀ x ∈ ball (0 : E n) (5 / 8), ∀ y : E n, ‖y - x‖ < schDist x / 2 →
    schDist x ^ 2 * schDist x ^ β * ‖fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ g) x‖ ≤
      Φ * ‖y - x‖ ^ β

theorem schDist_pos {x : E n} (hx : x ∈ ball (0 : E n) (5 / 8)) : 0 < schDist x := by
  rw [mem_ball, dist_zero_right] at hx; unfold schDist; linarith

theorem schDist_le {x : E n} : schDist x ≤ 5 / 8 := by
  unfold schDist; linarith [norm_nonneg x]

theorem closedBall_subset_of_lt {x : E n} {t : ℝ} (ht : t < schDist x) :
    closedBall x t ⊆ ball (0 : E n) (5 / 8) := by
  intro q hq
  rw [mem_closedBall, dist_eq_norm] at hq
  rw [mem_ball, dist_zero_right]
  unfold schDist at ht
  have := norm_le_norm_add_norm_sub' q x
  rw [norm_sub_rev] at this
  linarith [norm_sub_rev q x]

theorem schDist_ge {x y : E n} : schDist x - ‖y - x‖ ≤ schDist y := by
  unfold schDist
  have := norm_le_norm_add_norm_sub' y x
  linarith

/-- **Weighted interpolation.** -/
theorem hess_weighted_le {g : (E n) → ℝ} {β Φ M τ : ℝ} (hβ0 : 0 < β)
    (hg : ContDiffOn ℝ 2 g (ball (0 : E n) (5 / 8)))
    (hM : ∀ x ∈ ball (0 : E n) (5 / 8), |g x| ≤ M) (hΦ : 0 ≤ Φ) (hP : WeightedHolder g β Φ)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 2) {x : E n} (hx : x ∈ ball (0 : E n) (5 / 8)) :
    schDist x ^ 2 * ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ 32 * M / τ ^ 2 + 4 * τ ^ β * Φ := by
  set d := schDist x with hd
  have hd0 : 0 < d := schDist_pos hx
  set t := τ * d / 2 with ht
  have ht0 : 0 < t := by positivity
  have htd : t < d / 2 := by rw [ht]; nlinarith
  have hB : closedBall x t ⊆ ball (0 : E n) (5 / 8) := closedBall_subset_of_lt (by linarith)
  have hdb : 0 < d ^ 2 * d ^ β := by positivity
  have hK : ∀ q ∈ closedBall x t, ‖fderiv ℝ (fderiv ℝ g) q - fderiv ℝ (fderiv ℝ g) x‖ ≤
      Φ / (d ^ 2 * d ^ β) * ‖q - x‖ ^ β := by
    intro q hq
    rw [mem_closedBall, dist_eq_norm] at hq
    have := hP x hx q (by linarith)
    rw [div_mul_eq_mul_div, le_div_iff₀ hdb, mul_comm]
    exact this
  have hI := norm_hess_le_interp isOpen_ball hg ht0 hβ0.le (by positivity) hB
    (fun p hp => hM p (hB hp)) hK
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x hx)
  have htb : t ^ β = τ ^ β * d ^ β * (1 / 2) ^ β := by
    rw [ht, div_eq_mul_one_div, Real.mul_rpow (by positivity) (by norm_num),
      Real.mul_rpow hτ0.le hd0.le]
  have hhalf : (1 / 2 : ℝ) ^ β ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hβ0.le
  have hτb : 0 ≤ τ ^ β := by positivity
  calc d ^ 2 * ‖fderiv ℝ (fderiv ℝ g) x‖ ≤
        d ^ 2 * (2 * (4 * M / t ^ 2 + 2 * (Φ / (d ^ 2 * d ^ β)) * t ^ β)) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ = 32 * M / τ ^ 2 + 4 * τ ^ β * Φ * (1 / 2) ^ β := by
        rw [htb, ht]; field_simp; ring
    _ ≤ 32 * M / τ ^ 2 + 4 * τ ^ β * Φ := by
        have : 0 ≤ 4 * τ ^ β * Φ := by positivity
        nlinarith

end MongeAmpere

end
