/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.LinearizedHarnack.SectionDoubling

/-!
# Facts for the sup bound

No premises. Helpers for [Le] (N. Q. Le, arXiv:1603.04763) Thm 6.1 (the Claim):

* `sum_adjugate_mul_hessianMatrix_affine`: `L(e + b v) = b L v` for `L = cof D²u : D²`;
* `mul_toReal_le_toReal_sdiff`: `|Q| ≤ (1 - δ)|S|` (as `¬ (1 - δ)|S| < |Q|`), `Q ⊆ S` gives
  `δ |S| ≤ |S \ Q|`;
* `mul_pow_le_rpow_inv_of_le`: the final comparison `A r^q ≤ B H^{-ε}`, `q ≤ βε`, `0 < r ≤ 1`
  gives `H r^β ≤ (B/A)^{1/ε}`.
-/

public section

open Matrix Set MeasureTheory
open scoped ENNReal

namespace MongeAmpere.LinearizedHarnack

open MongeAmpere.Compat

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `cof D²u : D²(e + b v) = b (cof D²u : D²v)` at a point where `v` is `C²`. -/
theorem sum_adjugate_mul_hessianMatrix_affine {v : E → ℝ} {y : E} (hv : ContDiffAt ℝ 2 v y)
    (B : Matrix (Fin d) (Fin d) ℝ) (e b : ℝ) :
    ∑ i, ∑ j, Bᵀ i j * hessianMatrix (fun z => e + b * v z) y i j =
      b * ∑ i, ∑ j, Bᵀ i j * hessianMatrix v y i j := by
  have hfun : (fun z => e + b * v z) = (fun z => (fun w => b * v w) z + e) :=
    funext fun z => add_comm _ _
  rw [hfun, hessianMatrix_add_const, hessianMatrix_const_mul' hv b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  ring

/-- `|Q| ≤ (1 - δ) |S|` (given as `¬ (1 - δ) |S| < |Q|`) with `Q ⊆ S` measurable, `|S| < ∞`
and `δ ≤ 1` gives `δ |S| ≤ |S \ Q|`. -/
theorem mul_toReal_le_toReal_sdiff {S Q : Set E} (hQ : MeasurableSet Q) (hQS : Q ⊆ S)
    (hS : volume S ≠ ∞) {δ : ℝ} (hδ1 : δ ≤ 1)
    (h : ¬ ENNReal.ofReal (1 - δ) * volume S < volume Q) :
    δ * (volume S).toReal ≤ (volume (S \ Q)).toReal := by
  have hle : volume Q ≤ ENNReal.ofReal (1 - δ) * volume S := not_lt.1 h
  have hreal : (volume Q).toReal ≤ (1 - δ) * (volume S).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS) hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at this
  have hsum := measure_inter_add_sdiff (μ := volume) S hQ
  rw [inter_eq_right.2 hQS] at hsum
  have h1 : volume Q ≠ ∞ := ne_top_of_le_ne_top hS (measure_mono hQS)
  have h2 : volume (S \ Q) ≠ ∞ := ne_top_of_le_ne_top hS (measure_mono sdiff_subset)
  have hsumr : (volume Q).toReal + (volume (S \ Q)).toReal = (volume S).toReal := by
    rw [← ENNReal.toReal_add h1 h2, hsum]
  linarith

/-- The final comparison of [Le] Thm 6.1: `A r^q ≤ B H^{-ε}` with `A, H > 0`, `ε > 0`,
`0 ≤ q ≤ βε` and `0 < r ≤ 1` gives `H r^β ≤ (B/A)^{1/ε}`. -/
theorem mul_pow_le_rpow_inv_of_le {A B ε q H r : ℝ} {β : ℕ} (hA : 0 < A) (hε : 0 < ε)
    (hqβ : q ≤ β * ε) (hr0 : 0 < r) (hr1 : r ≤ 1) (hH : 0 < H)
    (h : A * r ^ q ≤ B * H ^ (-ε)) : H * r ^ β ≤ (B / A) ^ ε⁻¹ := by
  have hHε : 0 < H ^ ε := Real.rpow_pos_of_pos hH ε
  have hrq : 0 < r ^ q := Real.rpow_pos_of_pos hr0 q
  have h1 : H ^ ε * r ^ q ≤ B / A := by
    rw [Real.rpow_neg hH.le] at h
    rw [le_div_iff₀ hA]
    have := mul_le_mul_of_nonneg_left h hHε.le
    calc H ^ ε * r ^ q * A = H ^ ε * (A * r ^ q) := by ring
      _ ≤ H ^ ε * (B * (H ^ ε)⁻¹) := this
      _ = B := by field_simp
  have hrβ : (r ^ β) ^ ε ≤ r ^ q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hqβ
  have h2 : (H * r ^ β) ^ ε ≤ B / A := by
    rw [Real.mul_rpow hH.le (pow_nonneg hr0.le β)]
    calc H ^ ε * (r ^ β) ^ ε ≤ H ^ ε * r ^ q := by gcongr
      _ ≤ B / A := h1
  have h0 : 0 ≤ H * r ^ β := by positivity
  calc H * r ^ β = ((H * r ^ β) ^ ε) ^ ε⁻¹ := (Real.rpow_rpow_inv h0 hε.ne').symm
    _ ≤ (B / A) ^ ε⁻¹ := Real.rpow_le_rpow (Real.rpow_nonneg h0 ε) h2 (inv_nonneg.2 hε.le)

/-- The volume comparison of [Le] Thm 6.1 (p. 26), solved for `t = H r^β`: from
`δ c σ^p ≤ C₁ (H/2)^{-ε} C T^p` with `σ = c₀ ((1 - ν) r / 2)^{p₁} T / 2` and `p₁ p ≤ βε`. -/
theorem mul_pow_le_of_volume_chain {δ c C C₁ ε p p₁ c₀ ν r T H : ℝ} {β : ℕ} (hδ : 0 < δ)
    (hc : 0 < c) (hc₀ : 0 < c₀) (hν1 : ν < 1) (hε : 0 < ε) (hqβ : p₁ * p ≤ β * ε)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hT : 0 < T) (hH : 0 < H)
    (h : δ * (c * (c₀ * ((1 - ν) * r / 2) ^ p₁ * T / 2) ^ p) ≤
      C₁ * (H / 2) ^ (-ε) * (C * T ^ p)) :
    H * r ^ β ≤ (C₁ * 2 ^ ε * C / (δ * c * (c₀ / 2 * ((1 - ν) / 2) ^ p₁) ^ p)) ^ ε⁻¹ := by
  have hν : 0 < (1 - ν) / 2 := by linarith
  set κ : ℝ := c₀ / 2 * ((1 - ν) / 2) ^ p₁ with hκ
  have hκ0 : 0 < κ := by positivity
  have hσeq : (c₀ * ((1 - ν) * r / 2) ^ p₁ * T / 2) ^ p = κ ^ p * r ^ (p₁ * p) * T ^ p := by
    have h1 : c₀ * ((1 - ν) * r / 2) ^ p₁ * T / 2 = κ * r ^ p₁ * T := by
      rw [hκ, show (1 - ν) * r / 2 = (1 - ν) / 2 * r by ring, Real.mul_rpow hν.le hr0.le]
      ring
    rw [h1, Real.mul_rpow (by positivity) hT.le, Real.mul_rpow hκ0.le (by positivity),
      ← Real.rpow_mul hr0.le]
  have hH2 : (H / 2) ^ (-ε) = 2 ^ ε * H ^ (-ε) := by
    rw [div_eq_mul_inv, Real.mul_rpow hH.le (by norm_num), Real.inv_rpow (by norm_num),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
    ring
  have hTp : 0 < T ^ p := Real.rpow_pos_of_pos hT p
  rw [hσeq, hH2] at h
  have hcomp : δ * c * κ ^ p * r ^ (p₁ * p) ≤ C₁ * 2 ^ ε * C * H ^ (-ε) := by
    have h' : δ * c * κ ^ p * r ^ (p₁ * p) * T ^ p ≤ C₁ * 2 ^ ε * C * H ^ (-ε) * T ^ p := by
      calc δ * c * κ ^ p * r ^ (p₁ * p) * T ^ p = δ * (c * (κ ^ p * r ^ (p₁ * p) * T ^ p)) := by
            ring
        _ ≤ C₁ * (2 ^ ε * H ^ (-ε)) * (C * T ^ p) := h
        _ = C₁ * 2 ^ ε * C * H ^ (-ε) * T ^ p := by ring
    exact le_of_mul_le_mul_right h' hTp
  exact mul_pow_le_rpow_inv_of_le (by positivity) hε hqβ hr0 hr1 hH hcomp

end MongeAmpere.LinearizedHarnack

end
