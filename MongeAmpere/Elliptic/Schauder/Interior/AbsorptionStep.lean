/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.Schauder.Interior.NearPairs
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The absorption step of the weighted Schauder iteration

Infrastructure for the interior Schauder estimate (F9) (`w2p:F:schauder`). Choosing first `κ`,
then `μ`, then `τ` small (`exists_step_params`), the near-pair estimate (`near_pair_le`), the
far-pair estimate (`far_pair_le`) and weighted interpolation (`hess_weighted_le`) combine to

`WeightedHolder g β Φ → WeightedHolder g β (Φ / 2 + C₅ M)` (`weightedHolder_half_add`),

with `C₅` depending only on `n, β, θ`.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric MeasureTheory Filter Topology

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

theorem tendsto_rpow_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ => t ^ p) (𝓝[>] 0) (𝓝 0) := by
  have := Real.continuousAt_rpow_const 0 p (Or.inr hp.le)
  rw [ContinuousAt, Real.zero_rpow hp.ne'] at this
  exact this.mono_left nhdsWithin_le_nhds

theorem exists_small {f : ℝ → ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝 0)) {ε b : ℝ} (hε : 0 < ε)
    (hb : 0 < b) : ∃ t, 0 < t ∧ t ≤ b ∧ f t ≤ ε := by
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < ε := hf (Iio_mem_nhds hε)
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 b := Ioc_mem_nhdsGT hb
  obtain ⟨t, ht1, ht2⟩ := (h1.and h2).exists
  exact ⟨t, ht2.1, ht2.2, ht1.le⟩

/-- Choice of the parameters `κ, μ, τ` of the iteration. -/
theorem exists_step_params {θ β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ κ μ τ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ 0 < μ ∧ μ ≤ 1 / 8 ∧ 0 < τ ∧ τ ≤ 1 / 2 ∧
      16 * (schK2 n θ * (κ / κ ^ β) + 4 * κ ^ β) ≤ 1 / 8 ∧
      16 * schK1 n θ * (κ ^ β / κ ^ 4) * (n * n * θ⁻¹) * μ ^ β ≤ 1 / 8 ∧
      (8 * schK1 n θ * (κ ^ β / κ ^ 4) * (n * n * θ⁻¹) + 5 / (κ * μ * θ / 8) ^ β) *
        (4 * τ ^ β) ≤ 1 / 4 := by
  -- `κ`
  have hf1 : Tendsto (fun κ : ℝ => 16 * (schK2 n θ * κ ^ (1 - β) + 4 * κ ^ β)) (𝓝[>] 0)
      (𝓝 0) := by
    have := ((tendsto_rpow_nhdsGT_zero (p := 1 - β) (by linarith)).const_mul (schK2 n θ)).add
      ((tendsto_rpow_nhdsGT_zero hβ0).const_mul 4)
    simpa using this.const_mul 16
  obtain ⟨κ, hκ0, hκ1, hκ⟩ := exists_small hf1 (by norm_num : (0 : ℝ) < 1 / 8) one_pos
  have hκe : κ / κ ^ β = κ ^ (1 - β) := by
    rw [Real.rpow_sub hκ0, Real.rpow_one]
  -- `μ`
  set A := 16 * schK1 n θ * (κ ^ β / κ ^ 4) * (n * n * θ⁻¹)
  have hf2 : Tendsto (fun μ : ℝ => A * μ ^ β) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_rpow_nhdsGT_zero hβ0).const_mul A
  obtain ⟨μ, hμ0, hμ1, hμ⟩ := exists_small hf2 (by norm_num : (0 : ℝ) < 1 / 8)
    (by norm_num : (0 : ℝ) < 1 / 8)
  -- `τ`
  set B := 8 * schK1 n θ * (κ ^ β / κ ^ 4) * (n * n * θ⁻¹) + 5 / (κ * μ * θ / 8) ^ β
  have hf3 : Tendsto (fun τ : ℝ => B * (4 * τ ^ β)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_rpow_nhdsGT_zero hβ0).const_mul 4).const_mul B
  obtain ⟨τ, hτ0, hτ1, hτ⟩ := exists_small hf3 (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨κ, μ, τ, hκ0, hκ1, hμ0, hμ1, hτ0, hτ1, ?_, hμ, hτ⟩
  rw [hκe]; exact hκ

/-- **Far pairs.** -/
theorem far_pair_le {g : (E n) → ℝ} {β K₂ l : ℝ} (hβ0 : 0 < β) (hK₂0 : 0 ≤ K₂) (hl : 0 < l)
    (hK₂ : ∀ p ∈ ball (0 : E n) (5 / 8), schDist p ^ 2 * ‖fderiv ℝ (fderiv ℝ g) p‖ ≤ K₂)
    {x y : E n} (hx : x ∈ ball (0 : E n) (5 / 8)) (hy : ‖y - x‖ < schDist x / 2)
    (hfar : l * schDist x < ‖y - x‖) :
    schDist x ^ 2 * schDist x ^ β * ‖fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ g) x‖ ≤
      5 * K₂ / l ^ β * ‖y - x‖ ^ β := by
  set d := schDist x with hd
  have hd0 : 0 < d := schDist_pos hx
  have hy5 : y ∈ ball (0 : E n) (5 / 8) := closedBall_subset_of_lt (x := x) (t := ‖y - x‖)
    (by linarith) (by rw [mem_closedBall, dist_eq_norm])
  have hdy : d / 2 ≤ schDist y := by have := schDist_ge (x := x) (y := y); linarith
  have hy1 : ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ 4 * K₂ / d ^ 2 := by
    have key := hK₂ y hy5
    have e1 : d ^ 2 / 4 ≤ schDist y ^ 2 := by nlinarith
    rw [le_div_iff₀ (by positivity)]
    have hn := norm_nonneg (fderiv ℝ (fderiv ℝ g) y)
    nlinarith
  have hx1 : ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ K₂ / d ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]; exact hK₂ x hx
  have hsum : ‖fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ g) x‖ ≤ 5 * K₂ / d ^ 2 :=
    (norm_sub_le (fderiv ℝ (fderiv ℝ g) y) (fderiv ℝ (fderiv ℝ g) x)).trans (by
      have : 4 * K₂ / d ^ 2 + K₂ / d ^ 2 = 5 * K₂ / d ^ 2 := by ring
      linarith)
  have hdβ : d ^ β ≤ ‖y - x‖ ^ β / l ^ β := by
    rw [← Real.div_rpow (norm_nonneg _) hl.le]
    exact Real.rpow_le_rpow hd0.le (by rw [le_div_iff₀ hl]; linarith) hβ0.le
  calc d ^ 2 * d ^ β * ‖fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ g) x‖
      ≤ d ^ 2 * d ^ β * (5 * K₂ / d ^ 2) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 5 * K₂ * d ^ β := by field_simp
    _ ≤ 5 * K₂ * (‖y - x‖ ^ β / l ^ β) := mul_le_mul_of_nonneg_left hdβ (by positivity)
    _ = _ := by ring

/-- **The iteration step**: `P(Φ) ⇒ P(Φ/2 + C₅ M)`. -/
theorem weightedHolder_half_add {θ β : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C₅ : ℝ, 0 ≤ C₅ ∧ ∀ (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (g : (E n) → ℝ) (M Φ : ℝ),
      (∀ x ∈ ball (0 : E n) (3 / 4), (a x).IsSymm) →
      (∀ x ∈ ball (0 : E n) (3 / 4), ∀ ξ : E n,
        θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j ∧
          ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ θ⁻¹ * ‖ξ‖ ^ 2) →
      (∀ i j, ∀ x ∈ ball (0 : E n) (3 / 4), ∀ y ∈ ball (0 : E n) (3 / 4),
        ∀ z ∈ ball (0 : E n) (3 / 4), |a x i j| + |a y i j - a z i j| / dist y z ^ β ≤ θ⁻¹) →
      ContDiffOn ℝ 2 g (ball (0 : E n) (5 / 8)) →
      (∀ x ∈ ball (0 : E n) (3 / 4),
        ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ g) x (stdE i) (stdE j) = 0) →
      (∀ x ∈ ball (0 : E n) (5 / 8), |g x| ≤ M) → 0 ≤ Φ →
      WeightedHolder g β Φ → WeightedHolder g β (Φ / 2 + C₅ * M) := by
  obtain ⟨κ, μ, τ, hκ0, hκ1, hμ0, hμ1, hτ0, hτ1, hc, hA, hB⟩ :=
    exists_step_params (n := n) (θ := θ) hβ0 hβ1
  set l := κ * μ * θ / 8 with hl
  have hl0 : 0 < l := by positivity
  have hK1 := schK1_nonneg (n := n) θ
  have ha4 : 0 ≤ κ ^ β / κ ^ 4 := by positivity
  set B := 8 * schK1 n θ * (κ ^ β / κ ^ 4) * (n * n * θ⁻¹) + 5 / l ^ β with hBdef
  have hB0 : 0 ≤ B := by positivity
  refine ⟨B * 32 / τ ^ 2, by positivity, ?_⟩
  intro a g M Φ hsym hell h3 hg heq hM hΦ hP
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (mem_ball_self (by norm_num)))
  set K₂ := 32 * M / τ ^ 2 + 4 * τ ^ β * Φ with hK₂def
  have hK₂0 : 0 ≤ K₂ := by positivity
  have hK₂ : ∀ p ∈ ball (0 : E n) (5 / 8), schDist p ^ 2 * ‖fderiv ℝ (fderiv ℝ g) p‖ ≤ K₂ :=
    fun p hp => hess_weighted_le hβ0 hg hM hΦ hP hτ0 hτ1 hp
  intro x hx y hy
  set d := schDist x with hd
  have hd0 : 0 < d := schDist_pos hx
  have hd1 : d ≤ 1 := schDist_le.trans (by norm_num)
  have hδ0 : 0 ≤ ‖y - x‖ ^ β := Real.rpow_nonneg (norm_nonneg _) _
  have key : d ^ 2 * d ^ β * ‖fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ g) x‖ ≤
      (Φ / 4 + B * K₂) * ‖y - x‖ ^ β := by
    by_cases hxy : y = x
    · have h0 : fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ g) x = 0 := by rw [hxy, sub_self]
      have h00 : ‖fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ g) x‖ = 0 := by
        rw [h0]; exact ContinuousLinearMap.opNorm_zero
      rw [h00, mul_zero]
      exact mul_nonneg (by positivity) hδ0
    by_cases hn : ‖x - y‖ ≤ κ * μ * θ * d / 8
    · have h1 := near_pair_hess hθ hθ1 hβ0 hβ1.le hsym hell h3 hg heq hΦ hP hK₂0 hK₂ hκ0 hκ1
        hμ0 hμ1 hx (Ne.symm hxy) hn
      have h2 := near_pair_le hθ hβ0 hΦ hK₂0 hκ0 hμ0 hd0 hd1
        (Real.rpow_nonneg (norm_nonneg (x - y)) β) h1
      rw [norm_sub_rev (fderiv ℝ (fderiv ℝ g) x), norm_sub_rev x y] at h2
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ hδ0)
      have e1 := mul_le_mul_of_nonneg_right hA hΦ
      have e2 := mul_le_mul_of_nonneg_right hc hΦ
      have e3 : 8 * schK1 n θ * (κ ^ β / κ ^ 4) * (n * n * θ⁻¹) * K₂ ≤ B * K₂ := by
        apply mul_le_mul_of_nonneg_right _ hK₂0
        rw [hBdef]
        have : 0 ≤ 5 / l ^ β := by positivity
        linarith
      linarith
    · have hfar : l * d < ‖y - x‖ := by
        rw [norm_sub_rev] at hn
        have : l * d = κ * μ * θ * d / 8 := by rw [hl]; ring
        rw [this]; exact lt_of_not_ge hn
      refine (far_pair_le hβ0 hK₂0 hl0 hK₂ hx hy hfar).trans
        (mul_le_mul_of_nonneg_right ?_ hδ0)
      have : 5 * K₂ / l ^ β ≤ B * K₂ := by
        have e1 : 5 * K₂ / l ^ β = 5 / l ^ β * K₂ := by ring
        rw [e1]
        apply mul_le_mul_of_nonneg_right _ hK₂0
        rw [hBdef]
        have : 0 ≤ 8 * schK1 n θ * (κ ^ β / κ ^ 4) * (n * n * θ⁻¹) := by positivity
        linarith
      linarith
  refine key.trans (mul_le_mul_of_nonneg_right ?_ hδ0)
  have : B * K₂ ≤ B * 32 / τ ^ 2 * M + Φ / 4 := by
    rw [hK₂def]
    have e1 : B * (32 * M / τ ^ 2 + 4 * τ ^ β * Φ) =
        B * 32 / τ ^ 2 * M + B * (4 * τ ^ β) * Φ := by ring
    rw [e1]
    have : B * (4 * τ ^ β) * Φ ≤ 1 / 4 * Φ := mul_le_mul_of_nonneg_right hB hΦ
    linarith
  linarith

end MongeAmpere

end
