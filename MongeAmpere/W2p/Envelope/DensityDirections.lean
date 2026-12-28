/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Density points and directions (Lemma 5, Step 5 (ii))

(F5) (`ext:w2p:F:density`) in the form used in Step 5 (ii) of the proof of Lemma 5
(`w2p:lem5:step5`): at almost every point `q` of a measurable set `F`, every unit direction `h` is a
limit of directions `(q' - q) / |q' - q|` with `q' ∈ F`, `q' → q` ("otherwise a cone of directions
around `h` with vertex `q` would miss `F` near `q`, contradicting density").
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped ENNReal

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- (F5) at density points (`ext:w2p:F:density`, used in `w2p:lem5:step5` (ii)): for almost
every `q ∈ F`, every unit vector `h`, and all `ε, δ > 0`, there is `q' ∈ F` with
`0 < |q' - q| < δ` and `|(q' - q) / |q' - q| - h| < ε`. -/
theorem ae_exists_mem_dir_near [NeZero n] {F : Set (E n)} (hF : NullMeasurableSet F volume) :
    ∀ᵐ q ∂(volume : Measure (E n)), q ∈ F → ∀ h : E n, ‖h‖ = 1 → ∀ ε > 0, ∀ δ > 0,
      ∃ q' ∈ F, 0 < ‖q' - q‖ ∧ ‖q' - q‖ < δ ∧ ‖‖q' - q‖⁻¹ • (q' - q) - h‖ < ε := by
  filter_upwards [(ae_restrict_iff'₀ hF).1 (Besicovitch.ae_tendsto_measure_inter_div volume F)]
    with q hq hqF h hh ε hε δ hδ
  by_contra hcon
  push Not at hcon
  set ε' := min ε 1
  have hε' : 0 < ε' := lt_min hε one_pos
  set κ := ε' / 8
  have hκ : 0 < κ := by positivity
  have hκ8 : κ ≤ 1 / 8 := by
    simp only [κ]; linarith [min_le_right ε 1]
  set N := Module.finrank ℝ (E n)
  set c : ℝ≥0∞ := ENNReal.ofReal (κ ^ N)
  have hc : 0 < c := ENNReal.ofReal_pos.2 (pow_pos hκ N)
  have hev := (tendsto_order.1 (hq hqF)).1 (1 - c)
    (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hc.ne')
  obtain ⟨r, hr1, hr0, hrδ⟩ := (hev.and (Ioo_mem_nhdsGT hδ)).exists
  set B' := ball (q + (r / 2) • h) (κ * r)
  -- `B'` misses `F` and lies in `closedBall q r`
  have hB'cB : B' ⊆ closedBall q r := by
    intro y hy
    rw [mem_ball, dist_eq_norm] at hy
    rw [mem_closedBall, dist_eq_norm]
    calc ‖y - q‖ = ‖(y - (q + (r / 2) • h)) + (r / 2) • h‖ := by congr 1; abel
      _ ≤ ‖y - (q + (r / 2) • h)‖ + ‖(r / 2) • h‖ := norm_add_le _ _
      _ ≤ κ * r + r / 2 := by
        rw [norm_smul, hh, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
        linarith
      _ ≤ r := by nlinarith
  have hsub : F ∩ closedBall q r ⊆ closedBall q r \ B' := by
    rintro y ⟨hyF, hyB⟩
    refine ⟨hyB, fun hy => ?_⟩
    rw [mem_ball, dist_eq_norm] at hy
    rw [mem_closedBall, dist_eq_norm] at hyB
    set e := y - (q + (r / 2) • h)
    have hw : y - q = e + (r / 2) • h := by simp only [e]; abel
    have hnh : ‖(r / 2) • h‖ = r / 2 := by
      rw [norm_smul, hh, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hd1 : |‖y - q‖ - r / 2| ≤ ‖e‖ := by
      rw [← hnh, hw]
      calc |‖e + (r / 2) • h‖ - ‖(r / 2) • h‖| ≤ ‖e + (r / 2) • h - (r / 2) • h‖ :=
            abs_norm_sub_norm_le _ _
        _ = ‖e‖ := by rw [add_sub_cancel_right]
    have hdlo : 3 * r / 8 < ‖y - q‖ := by
      have := (abs_le.1 hd1).1
      nlinarith
    have hdpos : 0 < ‖y - q‖ := lt_trans (by positivity) hdlo
    have := hcon y hyF hdpos (hyB.trans_lt hrδ)
    -- the direction estimate
    have hdir : ‖‖y - q‖⁻¹ • (y - q) - h‖ ≤ ‖y - q‖⁻¹ * (2 * ‖e‖) := by
      have : ‖y - q‖⁻¹ • (y - q) - h = ‖y - q‖⁻¹ • (e + (r / 2 - ‖y - q‖) • h) := by
        set d := ‖y - q‖ with hd
        have hdinv : d⁻¹ * d = 1 := inv_mul_cancel₀ hdpos.ne'
        rw [hw]
        calc d⁻¹ • (e + (r / 2) • h) - h = d⁻¹ • e + (d⁻¹ * (r / 2)) • h - (d⁻¹ * d) • h := by
              rw [hdinv, one_smul, smul_add, smul_smul]
          _ = d⁻¹ • (e + (r / 2 - d) • h) := by
              rw [smul_add, smul_smul, mul_sub, sub_smul]; abel
      rw [this, norm_smul, norm_inv, norm_norm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ‖e + (r / 2 - ‖y - q‖) • h‖ ≤ ‖e‖ + ‖(r / 2 - ‖y - q‖) • h‖ := norm_add_le _ _
        _ ≤ ‖e‖ + ‖e‖ := by
          rw [norm_smul, hh, mul_one, Real.norm_eq_abs, abs_sub_comm]
          linarith
        _ = 2 * ‖e‖ := by ring
    have hlt : ‖y - q‖⁻¹ * (2 * ‖e‖) < ε := by
      rw [inv_mul_lt_iff₀ hdpos]
      have hε'ε : ε' ≤ ε := min_le_left _ _
      have hκr : κ * r = ε' * r / 8 := by simp only [κ]; ring
      have h1 : 2 * ‖e‖ < ε' * r / 4 := by linarith
      have h2 : ε' * r ≤ ε * r := mul_le_mul_of_nonneg_right hε'ε hr0.le
      have h3 : 3 * r / 8 * ε < ‖y - q‖ * ε := mul_lt_mul_of_pos_right hdlo hε
      have h4 : 0 ≤ ε * r := by positivity
      linarith
    linarith
  -- the measure estimate
  have hcB : volume (closedBall q r) ≠ ∞ := measure_closedBall_lt_top.ne
  have hB' : volume B' = c * volume (closedBall q r) := by
    rw [Measure.addHaar_ball _ _ (by positivity), Measure.addHaar_closedBall _ _ hr0.le,
      mul_pow, ENNReal.ofReal_mul (by positivity), mul_assoc]
  have hle : volume (F ∩ closedBall q r) ≤ (1 - c) * volume (closedBall q r) := by
    calc volume (F ∩ closedBall q r) ≤ volume (closedBall q r \ B') := measure_mono hsub
      _ = volume (closedBall q r) - volume B' :=
          measure_sdiff hB'cB measurableSet_ball.nullMeasurableSet
            (ne_top_of_le_ne_top hcB (measure_mono hB'cB))
      _ = (1 - c) * volume (closedBall q r) := by
          rw [ENNReal.sub_mul (fun _ _ => hcB), one_mul, hB']
  have := ENNReal.div_le_of_le_mul hle
  exact absurd hr1 (not_lt.2 this)

end MongeAmpere

end
