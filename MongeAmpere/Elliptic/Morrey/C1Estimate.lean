/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Morrey's estimate for `C¹` functions

The classical Morrey estimate, used for the external input (F11) (`w2p:F:morrey`): for a `C¹`
function `f` on `ℝᵐ` and `p > m`,
`∫_{B(x,r)} |f z - f x| dz ≤ C r^{m + 1 - m/p} ‖Df‖_{L^p(B(x,r))}`, and hence
`|f x - f y| ≤ C |x - y|^{1 - m/p} ‖Df‖_{L^p}` on the balls of radius `|x - y|` around `x`, `y`.

## Main results

* `lintegral_ball_enorm_sub_le`: the ball estimate.
* `enorm_sub_le_morrey`: the two-point estimate, with constant `morreyConst m p`.
-/

public section

open Set Metric Filter Topology MeasureTheory
open scoped ENNReal

namespace MongeAmpere


variable {m : ℕ}

/-- The fundamental theorem of calculus along the segment `[x, z]`, in `ℝ≥0∞` form. -/
theorem enorm_sub_le_lintegral_segment {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 1 f)
    (x z : EuclideanSpace ℝ (Fin m)) :
    ‖f z - f x‖ₑ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (x + t • (z - x))‖ₑ * ‖z - x‖ₑ := by
  set γ' : ℝ → ℝ := fun t => fderiv ℝ f (x + t • (z - x)) (z - x) with hγ'
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (x + t • (z - x))) (γ' t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => x + t • (z - x)) (z - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (z - x)).const_add x
    exact ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t h1
  have hcont : Continuous γ' := by
    have : Continuous fun t : ℝ => x + t • (z - x) := by fun_prop
    exact ((hf.continuous_fderiv one_ne_zero).comp this).clm_apply continuous_const
  have hint : ∫ t in (0 : ℝ)..1, γ' t = f z - f x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (hcont.intervalIntegrable _ _)]
    simp
  rw [← hint, intervalIntegral.integral_of_le zero_le_one]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t => ?_)
  exact ContinuousLinearMap.le_opENorm _ _

/-- Change of variables for the homothety `z ↦ x + t (z - x)`, `t > 0`. -/
theorem lintegral_comp_homothety {F : EuclideanSpace ℝ (Fin m) → ℝ≥0∞} (hF : Measurable F)
    (x : EuclideanSpace ℝ (Fin m)) {t : ℝ} (ht : 0 < t) :
    ∫⁻ z, F (x + t • (z - x)) = ENNReal.ofReal ((t ^ m)⁻¹) * ∫⁻ z, F z := by
  have h1 : ∫⁻ z, F (x + t • (z - x)) = ∫⁻ u, F (x + t • u) := by
    have := lintegral_add_left_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin m))))
      (fun u => F (x + t • u)) (-x)
    simpa [neg_add_eq_sub] using this
  have h2 : ∫⁻ u, F (x + t • u) = ENNReal.ofReal ((t ^ m)⁻¹) * ∫⁻ u, F (x + u) := by
    have hG : Measurable fun u => F (x + u) := hF.comp (measurable_const_add x)
    rw [← lintegral_map hG (measurable_const_smul t), Measure.map_addHaar_smul volume ht.ne',
      lintegral_smul_measure, finrank_euclideanSpace_fin, abs_of_pos (by positivity)]
    rfl
  rw [h1, h2, lintegral_add_left_eq_self F x]

/-- Hölder's inequality `∫ h ≤ (∫ h^p)^{1/p} μ(univ)^{1 - 1/p}`. -/
theorem lintegral_le_lintegral_rpow_mul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {h : α → ℝ≥0∞} (hh : AEMeasurable h μ) {p : ℝ} (hp : 1 < p) :
    ∫⁻ a, h a ∂μ ≤ (∫⁻ a, h a ^ p ∂μ) ^ (1 / p) * μ univ ^ (1 - 1 / p) := by
  have hpq := Real.HolderConjugate.conjExponent hp
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hh (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at this
  have e : 1 / p.conjExponent = 1 - 1 / p := by
    rw [Real.conjExponent]; field_simp
  rwa [e] at this

/-- `∫_0^1 t^{-a} dt = 1/(1 - a)` for `a < 1`. -/
theorem lintegral_Ioc_rpow_neg {a : ℝ} (ha : a < 1) :
    ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (-a)) = ENNReal.ofReal (1 / (1 - a)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith))]
    congr 1
    rw [Real.one_rpow, Real.zero_rpow (by linarith)]
    ring
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using Real.rpow_nonneg ht.1.le _

/-- The power bookkeeping `t^{-m} (t r)^{m(1 - 1/p)} = t^{-m/p} r^{m - m/p}`. -/
theorem real_homothety_identity {t r a : ℝ} (ht : 0 < t) (hr : 0 < r) (p : ℝ)
    (ha : a = m / p) :
    (t ^ m)⁻¹ * ((t * r) ^ m) ^ (1 - 1 / p) = t ^ (-a) * r ^ ((m : ℝ) - a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg ht.le,
    ← Real.rpow_mul (by positivity), Real.mul_rpow ht.le hr.le, ← mul_assoc,
    ← Real.rpow_add ht]
  have e1 : -(m : ℝ) + m * (1 - 1 / p) = -a := by rw [ha]; ring
  have e2 : (m : ℝ) * (1 - 1 / p) = m - a := by rw [ha]; ring
  rw [e1, e2]


/-- Morrey's estimate on a ball for a `C¹` function. -/
theorem lintegral_ball_enorm_sub_le [NeZero m] {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ContDiff ℝ 1 f) (x : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r) {p : ℝ}
    (hp : (m : ℝ) < p) :
    ∫⁻ z in ball x r, ‖f z - f x‖ₑ ≤
      ENNReal.ofReal (p / (p - m) * r ^ ((m : ℝ) + (1 - m / p))) *
        volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1) ^ (1 - 1 / p) *
        (∫⁻ z in ball x r, ‖fderiv ℝ f z‖ₑ ^ p) ^ (1 / p) := by
  set H : EuclideanSpace ℝ (Fin m) → ℝ≥0∞ := fun z => ‖fderiv ℝ f z‖ₑ with hH
  have hHc : Continuous H := (hf.continuous_fderiv one_ne_zero).eNorm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  set ω := volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1) with hω
  set Φ := ∫⁻ z in ball x r, H z ^ p with hΦ
  set a : ℝ := m / p with ha
  have ha1 : a < 1 := by rw [ha, div_lt_one hp0]; exact hp
  have hseg : ∀ t : ℝ, Measurable fun z : EuclideanSpace ℝ (Fin m) => H (x + t • (z - x)) :=
    fun t => hHc.measurable.comp (by fun_prop)
  have stepA : ∫⁻ z in ball x r, ‖f z - f x‖ₑ ≤
      ∫⁻ z in ball x r, ∫⁻ t in Ioc (0 : ℝ) 1, H (x + t • (z - x)) * ENNReal.ofReal r := by
    refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
    refine (enorm_sub_le_lintegral_segment hf x z).trans (lintegral_mono fun t => ?_)
    gcongr
    rw [← ofReal_norm, ← dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (mem_ball.1 hz).le
  have hmeas : Measurable (Function.uncurry fun (z : EuclideanSpace ℝ (Fin m)) (t : ℝ) =>
      H (x + t • (z - x)) * ENNReal.ofReal r) :=
    (hHc.measurable.comp (by fun_prop)).mul_const _
  rw [lintegral_lintegral_swap hmeas.aemeasurable] at stepA
  set K : ℝ≥0∞ := ENNReal.ofReal (r * r ^ ((m : ℝ) - a)) * ω ^ (1 - 1 / p) * Φ ^ (1 / p)
  have stepC : ∀ t ∈ Ioc (0 : ℝ) 1,
      ∫⁻ z in ball x r, H (x + t • (z - x)) * ENNReal.ofReal r ≤
        ENNReal.ofReal (t ^ (-a)) * K := by
    intro t ht
    have ht0 : 0 < t := ht.1
    rw [lintegral_mul_const _ (hseg t)]
    have e1 : ∫⁻ z in ball x r, H (x + t • (z - x)) =
        ENNReal.ofReal ((t ^ m)⁻¹) * ∫⁻ z in ball x (t * r), H z := by
      rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
        ← lintegral_comp_homothety (hHc.measurable.indicator measurableSet_ball) x ht0]
      congr 1
      ext z
      have hiff : x + t • (z - x) ∈ ball x (t * r) ↔ z ∈ ball x r := by
        simp only [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos ht0]
        exact mul_lt_mul_iff_right₀ ht0
      by_cases hz : z ∈ ball x r
      · simp [indicator_of_mem hz, indicator_of_mem (hiff.2 hz)]
      · simp [indicator_of_notMem hz, indicator_of_notMem (mt hiff.1 hz)]
    have e2 : ∫⁻ z in ball x (t * r), H z ≤
        (∫⁻ z in ball x (t * r), H z ^ p) ^ (1 / p) * volume (ball x (t * r)) ^ (1 - 1 / p) := by
      have := lintegral_le_lintegral_rpow_mul (volume.restrict (ball x (t * r)))
        hHc.measurable.aemeasurable hp1
      rwa [Measure.restrict_apply_univ] at this
    have e3 : (∫⁻ z in ball x (t * r), H z ^ p) ≤ Φ :=
      lintegral_mono_set (ball_subset_ball (by nlinarith [ht.2]))
    have e4 : volume (ball x (t * r)) = ENNReal.ofReal ((t * r) ^ m) * ω := by
      rw [Measure.addHaar_ball_of_pos _ _ (by positivity), finrank_euclideanSpace_fin]
    have hq : (0 : ℝ) ≤ 1 - 1 / p := by
      rw [sub_nonneg, div_le_one hp0]; exact hp1.le
    rw [e4] at e2
    rw [e1]
    calc ENNReal.ofReal ((t ^ m)⁻¹) * (∫⁻ z in ball x (t * r), H z) * ENNReal.ofReal r
        ≤ ENNReal.ofReal ((t ^ m)⁻¹) * ((∫⁻ z in ball x (t * r), H z ^ p) ^ (1 / p) *
            (ENNReal.ofReal ((t * r) ^ m) * ω) ^ (1 - 1 / p)) * ENNReal.ofReal r := by
          gcongr
      _ ≤ ENNReal.ofReal ((t ^ m)⁻¹) * (Φ ^ (1 / p) *
            (ENNReal.ofReal ((t * r) ^ m) * ω) ^ (1 - 1 / p)) * ENNReal.ofReal r := by
          gcongr
      _ = ENNReal.ofReal ((t ^ m)⁻¹ * ((t * r) ^ m) ^ (1 - 1 / p) * r) *
            ω ^ (1 - 1 / p) * Φ ^ (1 / p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
          ring
      _ = ENNReal.ofReal (t ^ (-a)) * K := by
          rw [real_homothety_identity ht0 hr p ha]
          simp only [K]
          rw [show t ^ (-a) * r ^ ((m : ℝ) - a) * r = t ^ (-a) * (r * r ^ ((m : ℝ) - a)) by ring,
            ENNReal.ofReal_mul (by positivity)]
          ring
  calc ∫⁻ z in ball x r, ‖f z - f x‖ₑ
      ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (-a)) * K :=
        stepA.trans (setLIntegral_mono' measurableSet_Ioc stepC)
    _ = ENNReal.ofReal (1 / (1 - a)) * K := by
        rw [lintegral_mul_const _ (by fun_prop), lintegral_Ioc_rpow_neg ha1]
    _ = _ := by
        simp only [K]
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by rw [one_div_nonneg]; linarith)]
        congr 3
        rw [show (m : ℝ) + (1 - a) = ((m : ℝ) - a) + 1 by ring, Real.rpow_add hr, Real.rpow_one,
          ha]
        have : p - m ≠ 0 := by linarith
        field_simp


/-- The constant in Morrey's two-point estimate. -/
noncomputable def morreyConst (m : ℕ) (p : ℝ) : ℝ≥0∞ :=
  2 * ENNReal.ofReal (2 ^ m * (p / (p - m))) *
    volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1) ^ (1 - 1 / p) *
    (volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1))⁻¹

/-- The Morrey constant is finite. -/
theorem morreyConst_ne_top [NeZero m] {p : ℝ} (hp : (m : ℝ) < p) : morreyConst m p ≠ ⊤ := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  have hp0 : 0 < p := by linarith
  have hq : (0 : ℝ) ≤ 1 - 1 / p := by
    rw [sub_nonneg, div_le_one hp0]; linarith
  have h0 : volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1) ≠ 0 :=
    (measure_ball_pos volume _ one_pos).ne'
  have ht : volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1) ≠ ⊤ := measure_ball_lt_top.ne
  unfold morreyConst
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp)
    ENNReal.ofReal_ne_top) (ENNReal.rpow_ne_top_of_nonneg hq ht)) (ENNReal.inv_ne_top.2 h0)

/-- Morrey's two-point estimate for a `C¹` function. -/
theorem enorm_sub_le_morrey [NeZero m] {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ContDiff ℝ 1 f) {p : ℝ} (hp : (m : ℝ) < p) {x y : EuclideanSpace ℝ (Fin m)}
    {Λ : ℝ≥0∞} (hx : ∫⁻ z in ball x (dist x y), ‖fderiv ℝ f z‖ₑ ^ p ≤ Λ)
    (hy : ∫⁻ z in ball y (dist x y), ‖fderiv ℝ f z‖ₑ ^ p ≤ Λ) :
    ‖f x - f y‖ₑ ≤ morreyConst m p * ENNReal.ofReal (dist x y ^ (1 - m / p)) * Λ ^ (1 / p) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  set r := dist x y with hr_def
  have hr : 0 < r := dist_pos.2 hxy
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  have hp0 : 0 < p := by linarith
  set ω := volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1) with hω
  have hω0 : ω ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  have hωt : ω ≠ ⊤ := measure_ball_lt_top.ne
  set c := midpoint ℝ x y
  set W := ball c (r / 2)
  have hcx : dist c x = r / 2 := by
    rw [dist_comm, dist_left_midpoint (𝕜 := ℝ)]; simp; ring
  have hcy : dist c y = r / 2 := by
    rw [dist_comm, dist_right_midpoint (𝕜 := ℝ)]; simp; ring
  have hWx : W ⊆ ball x r := fun z hz => by
    rw [mem_ball] at hz ⊢; linarith [dist_triangle z c x]
  have hWy : W ⊆ ball y r := fun z hz => by
    rw [mem_ball] at hz ⊢; linarith [dist_triangle z c y]
  have hvolW : volume W = ENNReal.ofReal ((r / 2) ^ m) * ω := by
    rw [Measure.addHaar_ball_of_pos _ _ (by positivity), finrank_euclideanSpace_fin]
  have hW0 : volume W ≠ 0 := (measure_ball_pos volume _ (by positivity)).ne'
  have hWt : volume W ≠ ⊤ := measure_ball_lt_top.ne
  set C1 := ENNReal.ofReal (p / (p - m) * r ^ ((m : ℝ) + (1 - m / p))) * ω ^ (1 - 1 / p)
  have hI : ∀ x' : EuclideanSpace ℝ (Fin m),
      ∫⁻ z in ball x' r, ‖fderiv ℝ f z‖ₑ ^ p ≤ Λ →
        ∫⁻ z in ball x' r, ‖f z - f x'‖ₑ ≤ C1 * Λ ^ (1 / p) := fun x' h =>
    (lintegral_ball_enorm_sub_le hf x' hr hp).trans
      (mul_le_mul_right (ENNReal.rpow_le_rpow h (by positivity)) _)
  have hfc : Continuous f := hf.continuous
  have step : volume W * ‖f x - f y‖ₑ ≤ 2 * C1 * Λ ^ (1 / p) := by
    calc volume W * ‖f x - f y‖ₑ = ∫⁻ z in W, ‖f x - f y‖ₑ := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ z in W, (‖f z - f x‖ₑ + ‖f z - f y‖ₑ) := by
          refine lintegral_mono fun z => ?_
          rw [← eDist_eq_eNorm_sub, ← eDist_eq_eNorm_sub, ← eDist_eq_eNorm_sub, edist_comm (f z)]
          exact edist_triangle _ _ _
      _ = (∫⁻ z in W, ‖f z - f x‖ₑ) + ∫⁻ z in W, ‖f z - f y‖ₑ :=
          lintegral_add_left (by fun_prop) _
      _ ≤ (∫⁻ z in ball x r, ‖f z - f x‖ₑ) + ∫⁻ z in ball y r, ‖f z - f y‖ₑ :=
          add_le_add (lintegral_mono_set hWx) (lintegral_mono_set hWy)
      _ ≤ C1 * Λ ^ (1 / p) + C1 * Λ ^ (1 / p) := add_le_add (hI x hx) (hI y hy)
      _ = 2 * C1 * Λ ^ (1 / p) := by ring
  have key : 2 * C1 * Λ ^ (1 / p) =
      volume W * (morreyConst m p * ENNReal.ofReal (r ^ (1 - m / p)) * Λ ^ (1 / p)) := by
    rw [hvolW, morreyConst, ← hω]
    have e : ENNReal.ofReal (p / (p - m) * r ^ ((m : ℝ) + (1 - m / p))) =
        ENNReal.ofReal ((r / 2) ^ m) * ENNReal.ofReal (2 ^ m * (p / (p - m))) *
          ENNReal.ofReal (r ^ (1 - m / p)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.rpow_add hr, Real.rpow_natCast, div_pow]
      field_simp
    calc 2 * C1 * Λ ^ (1 / p)
        = 2 * (ENNReal.ofReal ((r / 2) ^ m) * ENNReal.ofReal (2 ^ m * (p / (p - m))) *
          ENNReal.ofReal (r ^ (1 - m / p))) * ω ^ (1 - 1 / p) * Λ ^ (1 / p) := by
          simp only [C1]; rw [e]; ring
      _ = ENNReal.ofReal ((r / 2) ^ m) * ω * (2 * ENNReal.ofReal (2 ^ m * (p / (p - m))) *
          ω ^ (1 - 1 / p) * ω⁻¹ * ENNReal.ofReal (r ^ (1 - m / p)) * Λ ^ (1 / p)) := by
          rw [show ENNReal.ofReal ((r / 2) ^ m) * ω * (2 * ENNReal.ofReal (2 ^ m * (p / (p - m))) *
            ω ^ (1 - 1 / p) * ω⁻¹ * ENNReal.ofReal (r ^ (1 - m / p)) * Λ ^ (1 / p)) =
            (ω * ω⁻¹) * (2 * (ENNReal.ofReal ((r / 2) ^ m) *
            ENNReal.ofReal (2 ^ m * (p / (p - m))) * ENNReal.ofReal (r ^ (1 - m / p))) *
            ω ^ (1 - 1 / p) * Λ ^ (1 / p)) by ring,
            ENNReal.mul_inv_cancel hω0 hωt, one_mul]
  rw [key] at step
  exact (ENNReal.mul_le_mul_iff_right hW0 hWt).1 step

end MongeAmpere

end
