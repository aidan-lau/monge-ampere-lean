/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Scalar inequalities for John's theorem

Part of the proof of John's theorem with constant `d`. In normalized
coordinates the maximal ellipsoid is `B̄₁`, and `x = t e` (`|e| = 1`, `t > d`) is a point of the
body. The competitor is `γe + M(B̄₁)` with `M = b I + (a - b) e ⊗ e`, `a = 1 + γ`, `b² = 1 - δ`,
`γ = δ(t-1)/2`. Its support function in direction `v` (`σ = ⟨v, e⟩`, `ρ = |v|`) is
`γσ + √(b²ρ² + (a² - b²)σ²)`, and it is at most `max(ρ, tσ)`, the support function of
`conv(B̄₁ ∪ {x})`:

* `john_support_le`: the support-function inequality (exact, no asymptotics);
* `john_exists_delta`: for `t > d ≥ 1` some `0 < δ ≤ 1/2` makes `a² (1-δ)^{d-1} > 1`, i.e.
  `det M = a b^{d-1} > 1` (Bernoulli's inequality).
-/

@[expose] public section

namespace MongeAmpere

/-- **Support-function inequality of the competitor ellipsoid.** For `1 < t`, `0 ≤ δ ≤ 1`,
`γ = δ(t-1)/2` and `|σ| ≤ ρ`:
`γσ + √((1-δ)ρ² + ((1+γ)² - (1-δ))σ²) ≤ max(ρ, tσ)`. -/
theorem john_support_le {t δ σ ρ : ℝ} (ht : 1 < t) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hσ : |σ| ≤ ρ) :
    δ * (t - 1) / 2 * σ +
        √((1 - δ) * ρ ^ 2 + ((1 + δ * (t - 1) / 2) ^ 2 - (1 - δ)) * σ ^ 2) ≤
      max ρ (t * σ) := by
  set γ := δ * (t - 1) / 2 with hγ
  set R := (1 - δ) * ρ ^ 2 + ((1 + γ) ^ 2 - (1 - δ)) * σ ^ 2
  have hγ0 : 0 ≤ γ := by positivity
  have hγt : γ ≤ t := by nlinarith
  obtain ⟨h1, h2⟩ := abs_le.1 hσ
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans hσ
  rcases le_total (t * σ) ρ with h | h
  · rw [max_eq_left h]
    have hnn : 0 ≤ ρ - γ * σ := by
      rcases le_total σ 0 with hs | hs
      · nlinarith
      · nlinarith
    have hid : (ρ - γ * σ) ^ 2 - R = δ * (ρ - t * σ) * (ρ + σ) := by
      simp only [R, hγ]; ring
    have hR : R ≤ (ρ - γ * σ) ^ 2 := by
      have : 0 ≤ δ * (ρ - t * σ) * (ρ + σ) :=
        mul_nonneg (mul_nonneg hδ0 (by linarith)) (by linarith)
      linarith
    have := (Real.sqrt_le_sqrt hR).trans_eq (Real.sqrt_sq hnn)
    linarith
  · rw [max_eq_right h]
    have hs : 0 ≤ σ := by
      by_contra hs
      have hs' : σ < 0 := not_le.1 hs
      nlinarith
    have hnn : 0 ≤ (t - γ) * σ := mul_nonneg (by linarith) hs
    have hid : ((t - γ) * σ) ^ 2 - R = (1 - δ) * ((t * σ - ρ) * (t * σ + ρ)) := by
      simp only [R, hγ]; ring
    have hR : R ≤ ((t - γ) * σ) ^ 2 := by
      have : 0 ≤ (1 - δ) * ((t * σ - ρ) * (t * σ + ρ)) :=
        mul_nonneg (by linarith) (mul_nonneg (by linarith) (by nlinarith))
      linarith
    have := (Real.sqrt_le_sqrt hR).trans_eq (Real.sqrt_sq hnn)
    nlinarith

/-- **Volume gain of the competitor.** For `1 ≤ d` and `d < t` there is `0 < δ ≤ 1/2` with
`(1 + δ(t-1)/2)² (1-δ)^{d-1} > 1`. -/
theorem john_exists_delta {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : (d : ℝ) < t) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 1 < (1 + δ * (t - 1) / 2) ^ 2 * (1 - δ) ^ (d - 1) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ht1 : 1 < t := by linarith
  set δ := min (1 / 2) ((t - d) / (2 * (t - 1) * d)) with hδ
  have hpos : 0 < (t - d) / (2 * (t - 1) * d) := by
    apply div_pos (by linarith); positivity
  have hδ0 : 0 < δ := lt_min (by norm_num) hpos
  have hδ12 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : δ * (2 * (t - 1) * d) ≤ t - d := by
    have := min_le_right (1 / 2 : ℝ) ((t - d) / (2 * (t - 1) * d))
    rw [← hδ] at this
    rwa [le_div_iff₀ (by positivity)] at this
  refine ⟨δ, hδ0, hδ12, ?_⟩
  set n := d - 1 with hn
  have hnd : (n : ℝ) = d - 1 := by rw [hn, Nat.cast_sub hd, Nat.cast_one]
  have hdδ : δ * d ≤ 1 / 2 := by
    have : δ * d * (2 * (t - 1)) ≤ t - 1 := by nlinarith
    by_contra hc
    have hc' : 1 / 2 < δ * d := not_le.1 hc
    nlinarith
  have hB : 1 + (n : ℝ) * (-δ) ≤ (1 + -δ) ^ n := one_add_mul_le_pow (by linarith) n
  have hnn : 0 ≤ 1 + (n : ℝ) * (-δ) := by rw [hnd]; nlinarith
  have hA : 1 + δ * (t - 1) ≤ (1 + δ * (t - 1) / 2) ^ 2 := by nlinarith [sq_nonneg (δ * (t - 1))]
  have hprod : (1 + δ * (t - 1)) * (1 + (n : ℝ) * (-δ)) ≤
      (1 + δ * (t - 1) / 2) ^ 2 * (1 - δ) ^ n := by
    rw [show (1 : ℝ) - δ = 1 + -δ by ring]
    exact mul_le_mul hA hB hnn (by positivity)
  have hgain : 1 < (1 + δ * (t - 1)) * (1 + (n : ℝ) * (-δ)) := by
    rw [hnd]
    have h3 : δ * (t - 1) * (d - 1) ≤ (t - d) / 2 := by nlinarith
    nlinarith
  linarith

end MongeAmpere

end
