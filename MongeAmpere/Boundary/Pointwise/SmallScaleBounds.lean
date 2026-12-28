/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Smallness facts for Savin's Lemma 7.4

Source: Savin, arXiv 1101.5436, Lemma 7.4 (pp. 29–30): the error terms of the rescaled function
are `≲ h^{α/2} (1 + |ν_h|)³` with `|ν_h| ≤ C (1 + |log h|)`, which tends to `0` with `h`.

* `exists_small_scale`: `h^{α/2} ℓ³ ≤ η` for `h ≤ h₀(α, C, η)` and `ℓ ≤ 1 + C(1 + |log h|)`;
* `rpow_scale_bounds`: with `s = √h ℓ`, `s^{2+α} ≤ h · h^{α/2} ℓ³`, `s^α ≤ h^{α/2} ℓ³`,
  `√h ℓ³ ≤ h^{α/2} ℓ³`, `s ≤ h^{α/2} ℓ³`;
* `pow_le_mul_rpow`: `x^j ≤ R^j x^{2+α}` for `0 ≤ x ≤ R`, `1 ≤ R`, `2 + α ≤ j`.
-/

public section

namespace MongeAmpere.BoundaryPointwise

/-- `h^{α/2} (1 + C (1 + |log h|))³ → 0`, in the form used by Lemma 7.4. -/
theorem exists_small_scale {α Cν η : ℝ} (hα : 0 < α) (hCν : 0 ≤ Cν) (hη : 0 < η) :
    ∃ h₀ > 0, h₀ ≤ 1 ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ L : ℝ, 0 ≤ L →
      L ≤ 1 + Cν * (1 + |Real.log h|) → h ^ (α / 2) * L ^ 3 ≤ η := by
  set ε := α / 8 with hε_def
  have hε : 0 < ε := by positivity
  set K := 1 + Cν + Cν / ε with hK_def
  have hK : 1 ≤ K := by
    have : 0 ≤ Cν / ε := div_nonneg hCν hε.le
    linarith
  have hK3 : 0 < K ^ 3 := by positivity
  set x := η / K ^ 3
  have hx : 0 < x := div_pos hη hK3
  refine ⟨min 1 (x ^ (8 / α)), lt_min one_pos (Real.rpow_pos_of_pos hx _), min_le_left _ _,
    fun h hh hh₀ L hL hLν => ?_⟩
  have hh1 : h ≤ 1 := hh₀.trans (min_le_left _ _)
  set t := h ^ ε with ht_def
  have ht : 0 < t := Real.rpow_pos_of_pos hh _
  have ht1 : t ≤ 1 := Real.rpow_le_one hh.le hh1 hε.le
  -- `|log h| ≤ t⁻¹ / ε`
  have hlog : |Real.log h| ≤ t⁻¹ / ε := by
    rw [abs_of_nonpos (Real.log_nonpos hh.le hh1), ← Real.log_inv]
    have := Real.log_le_rpow_div (inv_nonneg.2 hh.le) hε
    rwa [Real.inv_rpow hh.le] at this
  have htL : t * L ≤ K := by
    have h1 : t * L ≤ t * (1 + Cν * (1 + t⁻¹ / ε)) := by
      refine mul_le_mul_of_nonneg_left (hLν.trans ?_) ht.le
      have := mul_le_mul_of_nonneg_left (add_le_add_left hlog 1) hCν
      linarith
    have h2 : t * (1 + Cν * (1 + t⁻¹ / ε)) = t + Cν * t + Cν / ε := by
      field_simp; ring
    have h3 : Cν * t ≤ Cν := by nlinarith
    rw [hK_def]; linarith
  have hpow : h ^ (α / 2) = t ^ 4 := by
    rw [ht_def, ← Real.rpow_mul_natCast hh.le]; congr 1; rw [hε_def]; push_cast; ring
  have htx : t ≤ x := by
    have h1 : t ≤ (min 1 (x ^ (8 / α))) ^ ε := Real.rpow_le_rpow hh.le hh₀ hε.le
    have h2 : (min 1 (x ^ (8 / α))) ^ ε ≤ (x ^ (8 / α)) ^ ε :=
      Real.rpow_le_rpow (le_min zero_le_one (Real.rpow_pos_of_pos hx _).le) (min_le_right _ _)
        hε.le
    have h3 : (x ^ (8 / α)) ^ ε = x := by
      rw [← Real.rpow_mul hx.le, hε_def]
      rw [show 8 / α * (α / 8) = 1 by field_simp, Real.rpow_one]
    linarith
  have hk3 : (t * L) ^ 3 ≤ K ^ 3 := pow_le_pow_left₀ (by positivity) htL 3
  rw [hpow]
  calc t ^ 4 * L ^ 3 = t * (t * L) ^ 3 := by ring
    _ ≤ t * K ^ 3 := mul_le_mul_of_nonneg_left hk3 ht.le
    _ ≤ x * K ^ 3 := mul_le_mul_of_nonneg_right htx hK3.le
    _ = η := by simp only [x]; field_simp

/-- `(√h)^α = h^{α/2}`. -/
theorem sqrt_rpow {h : ℝ} (hh : 0 ≤ h) (α : ℝ) : Real.sqrt h ^ α = h ^ (α / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh]; congr 1; ring

/-- The scale bounds of Lemma 7.4, with `s = √h ℓ`. -/
theorem rpow_scale_bounds {h ℓ α : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hℓ : 1 ≤ ℓ) (hα : 0 < α)
    (hα1 : α ≤ 1) :
    (Real.sqrt h * ℓ) ^ (2 + α) ≤ h * (h ^ (α / 2) * ℓ ^ 3) ∧
      (Real.sqrt h * ℓ) ^ α ≤ h ^ (α / 2) * ℓ ^ 3 ∧
        Real.sqrt h * ℓ ^ 3 ≤ h ^ (α / 2) * ℓ ^ 3 ∧
          Real.sqrt h * ℓ ≤ h ^ (α / 2) * ℓ ^ 3 := by
  have hq := Real.sqrt_nonneg h
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hℓα : ℓ ^ α ≤ ℓ := by
    have := Real.rpow_le_rpow_of_exponent_le hℓ hα1
    rwa [Real.rpow_one] at this
  have hℓ3 : ℓ ≤ ℓ ^ 3 := by nlinarith [mul_le_mul hℓ hℓ zero_le_one hℓ0]
  have hpa : 0 ≤ h ^ (α / 2) := (Real.rpow_pos_of_pos hh _).le
  have hsα : (Real.sqrt h * ℓ) ^ α ≤ h ^ (α / 2) * ℓ := by
    rw [Real.mul_rpow hq hℓ0, sqrt_rpow hh.le]
    exact mul_le_mul_of_nonneg_left hℓα hpa
  have hsq : Real.sqrt h ≤ h ^ (α / 2) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith)
  have hc : Real.sqrt h * ℓ ^ 3 ≤ h ^ (α / 2) * ℓ ^ 3 :=
    mul_le_mul_of_nonneg_right hsq (by positivity)
  refine ⟨?_, hsα.trans (mul_le_mul_of_nonneg_left hℓ3 hpa), hc,
    (mul_le_mul_of_nonneg_left hℓ3 hq).trans hc⟩
  have hs0 : 0 ≤ Real.sqrt h * ℓ := mul_nonneg hq hℓ0
  rw [Real.rpow_add' hs0 (by linarith), Real.rpow_two, mul_pow, Real.sq_sqrt hh.le]
  calc h * ℓ ^ 2 * (Real.sqrt h * ℓ) ^ α ≤ h * ℓ ^ 2 * (h ^ (α / 2) * ℓ) :=
        mul_le_mul_of_nonneg_left hsα (by positivity)
    _ = h * (h ^ (α / 2) * ℓ ^ 3) := by ring

/-- `x^j ≤ R^j x^{2+α}` for `0 ≤ x ≤ R`, `1 ≤ R`, `0 < α`, `2 + α ≤ j`. -/
theorem pow_le_mul_rpow {x R α : ℝ} (hx : 0 ≤ x) (hxR : x ≤ R) (hR : 1 ≤ R) (hα : 0 < α)
    {j : ℕ} (hj : 2 + α ≤ j) : x ^ j ≤ R ^ j * x ^ (2 + α) := by
  rcases hx.eq_or_lt with h0 | hpos
  · subst h0
    rw [Real.zero_rpow (by linarith), mul_zero]
    have hj0 : j ≠ 0 := by
      rintro rfl; norm_num at hj; linarith
    rw [zero_pow hj0]
  · have e1 : x ^ j = x ^ (2 + α) * x ^ ((j : ℝ) - (2 + α)) := by
      rw [← Real.rpow_add hpos, ← Real.rpow_natCast]; congr 1; ring
    have h1 : x ^ ((j : ℝ) - (2 + α)) ≤ R ^ ((j : ℝ) - (2 + α)) :=
      Real.rpow_le_rpow hx hxR (by linarith)
    have h2 : R ^ ((j : ℝ) - (2 + α)) ≤ R ^ (j : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hR (by linarith)
    rw [Real.rpow_natCast] at h2
    rw [e1, mul_comm (R ^ j)]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (Real.rpow_pos_of_pos hpos _).le

end MongeAmpere.BoundaryPointwise

end
