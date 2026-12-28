/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Iterated derivatives of kernel integrals

Part of step L5b of the linear Schauder theory used in the continuity method for (F7). For a jointly
`C^∞` kernel `K : E n × E n → ℝ` whose `y`-support is contained in a fixed ball `closedBall c R`
while `w` ranges over an open set `U`, and a continuous `h`, the function `w ↦ ∫ h y K (w, y) dy`
has, on `U`, the iterated derivatives `∫ h y D_wᵏ K (w, y) dy` (differentiation under the integral
sign, `hasFDerivAt_integral_of_dominated_of_fderiv_le`, by induction on `k`), bounded by
`sup |h| · sup |Dᵏ K| · |closedBall c R|`. Partial derivatives in `w` are bounded by the full
iterated derivatives of `K`.

## Main results

* `iteratedFDeriv_fst_eq`, `norm_iteratedFDeriv_fst_le`: partial iterated derivatives.
* `iteratedFDeriv_integral_kernel`: the differentiation formula on `U`.
* `norm_iteratedFDeriv_integral_kernel_le`: the resulting sup bound.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- The partial iterated derivative of a jointly smooth kernel in its first variable. -/
theorem iteratedFDeriv_fst_eq {K : (E n) × (E n) → ℝ} (hK : ContDiff ℝ ∞ K) (k : ℕ)
    (w y : E n) :
    iteratedFDeriv ℝ k (fun w => K (w, y)) w =
      (iteratedFDeriv ℝ k K (w, y)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ (E n) (E n)) := by
  have h1 : (fun w => K (w, y)) =
      (fun p => K (p + ((0 : E n), y))) ∘ ContinuousLinearMap.inl ℝ (E n) (E n) := by
    funext w; simp
  have hc : ContDiff ℝ ∞ (fun p => K (p + ((0 : E n), y))) :=
    hK.comp (contDiff_id.add contDiff_const)
  rw [h1, ContinuousLinearMap.iteratedFDeriv_comp_right _ hc w (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_right]
  simp

theorem norm_iteratedFDeriv_fst_le {K : (E n) × (E n) → ℝ} (hK : ContDiff ℝ ∞ K) (k : ℕ)
    (w y : E n) :
    ‖iteratedFDeriv ℝ k (fun w => K (w, y)) w‖ ≤ ‖iteratedFDeriv ℝ k K (w, y)‖ := by
  rw [iteratedFDeriv_fst_eq hK]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun _ _ => ContinuousLinearMap.norm_inl_le_one ℝ (E n) (E n))

theorem continuous_iteratedFDeriv_fst {K : (E n) × (E n) → ℝ} (hK : ContDiff ℝ ∞ K) (k : ℕ)
    (w : E n) : Continuous fun y => iteratedFDeriv ℝ k (fun w => K (w, y)) w := by
  simp_rw [iteratedFDeriv_fst_eq hK]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL _).continuous.comp
    ((hK.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
      (continuous_const.prodMk continuous_id))

/-- Partial derivatives vanish where the kernel vanishes on an open set. -/
theorem iteratedFDeriv_fst_eq_zero {K : (E n) × (E n) → ℝ} {U : Set (E n)} (hU : IsOpen U)
    {y w : E n} (hw : w ∈ U) (h0 : ∀ w ∈ U, K (w, y) = 0) (k : ℕ) :
    iteratedFDeriv ℝ k (fun w => K (w, y)) w = 0 := by
  have h : (fun w => K (w, y)) =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
    filter_upwards [hU.mem_nhds hw] with z hz
    exact h0 z hz
  rw [(h.iteratedFDeriv ℝ k).eq_of_nhds]
  simp

theorem continuous_iteratedFDeriv_fst_apply {K : (E n) × (E n) → ℝ} (hK : ContDiff ℝ ∞ K)
    (k : ℕ) (w : E n) (m : Fin k → E n) :
    Continuous fun y => iteratedFDeriv ℝ k (fun w => K (w, y)) w m :=
  (continuous_eval_const m).comp (continuous_iteratedFDeriv_fst hK k w)

/-- **Differentiation under the integral sign**, all orders, applied to vectors: if
`F = ∫ h y K (·, y) dy` is smooth, then on `U`, `Dᵏ F w m = ∫ h y D_wᵏ K (w, y) m dy`. -/
theorem iteratedFDeriv_integral_kernel_apply {K : (E n) × (E n) → ℝ} (hK : ContDiff ℝ ∞ K)
    {h : (E n) → ℝ} (hh : Continuous h)
    (hF : ContDiff ℝ ∞ (fun w => ∫ y, h y * K (w, y))) {U : Set (E n)} (hU : IsOpen U)
    {c : E n} {R : ℝ} (hsupp : ∀ w ∈ U, ∀ y, R < dist y c → K (w, y) = 0) (k : ℕ) :
    ∀ w ∈ U, ∀ m : Fin k → E n, iteratedFDeriv ℝ k (fun w => ∫ y, h y * K (w, y)) w m =
      ∫ y, h y * iteratedFDeriv ℝ k (fun w => K (w, y)) w m := by
  have hKy : ∀ y, ContDiff ℝ ∞ (fun w => K (w, y)) := fun y =>
    hK.comp (contDiff_id.prodMk contDiff_const)
  have hzero : ∀ j, ∀ w ∈ U, ∀ y, R < dist y c →
      iteratedFDeriv ℝ j (fun w => K (w, y)) w = 0 := fun j w hw y hy =>
    iteratedFDeriv_fst_eq_zero hU hw (fun w hw => hsupp w hw y hy) j
  obtain ⟨Mh, hMh⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn hh.continuousOn
  induction k with
  | zero =>
    intro w _ m
    simp
  | succ k ih =>
    intro w hw m
    set v := m 0
    set m' : Fin k → E n := Fin.tail m
    have hdiffF : DifferentiableAt ℝ
        (iteratedFDeriv ℝ k (fun w => ∫ y, h y * K (w, y))) w :=
      (hF.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)) w
    rw [hdiffF.iteratedFDeriv_succ_apply_left']
    -- the line through `w` in direction `v`
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU w hw
    set δ := ε / (2 * (‖v‖ + 1)) with hδ
    have hδ0 : 0 < δ := by positivity
    have hline : ∀ s : ℝ, s ∈ ball (0 : ℝ) δ → w + s • v ∈ closedBall w (ε / 2) := by
      intro s hs
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      calc |s| * ‖v‖ ≤ δ * (‖v‖ + 1) := by
            apply mul_le_mul hs.le (by linarith) (norm_nonneg _) hδ0.le
        _ = ε / 2 := by rw [hδ]; field_simp
    have hlineU : ∀ s : ℝ, s ∈ ball (0 : ℝ) δ → w + s • v ∈ U := fun s hs =>
      hεU (closedBall_subset_ball (by linarith) (hline s hs))
    -- bounds on the compact set
    have hcpt : IsCompact (closedBall w (ε / 2) ×ˢ closedBall c R) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn
      ((hK.continuous_iteratedFDeriv (m := k + 1) (by exact_mod_cast le_top)).continuousOn)
    -- derivative of the kernel along the line
    have hkd : ∀ y, ∀ s : ℝ, HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ k (fun w => K (w, y))
        (w + s • v) m') (iteratedFDeriv ℝ (k + 1) (fun w => K (w, y)) (w + s • v) m) s := by
      intro y s
      have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k (fun w => K (w, y))) (w + s • v) :=
        ((hKy y).differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)) _
      have h1 : HasFDerivAt (fun z => iteratedFDeriv ℝ k (fun w => K (w, y)) z m')
          (fderiv ℝ (fun z => iteratedFDeriv ℝ k (fun w => K (w, y)) z m') (w + s • v))
          (w + s • v) := by
        refine DifferentiableAt.hasFDerivAt ?_
        exact (ContinuousMultilinearMap.apply ℝ (fun _ => E n) ℝ m').differentiableAt.comp _ hd
      have h2 : HasDerivAt (fun s : ℝ => w + s • v) v s := by
        simpa using ((hasDerivAt_id s).smul_const v).const_add w
      have h3 := h1.comp_hasDerivAt s h2
      rw [hd.iteratedFDeriv_succ_apply_left']
      exact h3
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (x₀ := 0) (μ := volume)
      (F := fun s y => h y * iteratedFDeriv ℝ k (fun w => K (w, y)) (w + s • v) m')
      (F' := fun s y => h y * iteratedFDeriv ℝ (k + 1) (fun w => K (w, y)) (w + s • v) m)
      (bound := (closedBall c R).indicator fun _ => Mh * (B * ∏ i, ‖m i‖))
      (ball_mem_nhds 0 hδ0)
      (Eventually.of_forall fun s =>
        (hh.mul (continuous_iteratedFDeriv_fst_apply hK k _ m')).aestronglyMeasurable)
      ?_ ((hh.mul (continuous_iteratedFDeriv_fst_apply hK (k + 1) _ m)).aestronglyMeasurable)
      ?_ ?_ ?_
    rotate_left
    · refine Continuous.integrable_of_hasCompactSupport
        (hh.mul (continuous_iteratedFDeriv_fst_apply hK k _ m')) ?_
      refine HasCompactSupport.intro (isCompact_closedBall c R) fun y hy => ?_
      rw [mem_closedBall, not_le] at hy
      rw [hzero k _ (hlineU 0 (mem_ball_self hδ0)) y hy]
      simp
    · refine Eventually.of_forall fun y s hs => ?_
      by_cases hy : y ∈ closedBall c R
      · rw [indicator_of_mem hy, norm_mul]
        have h1 : ‖h y‖ ≤ Mh := hMh y hy
        have h2 : ‖iteratedFDeriv ℝ (k + 1) (fun w => K (w, y)) (w + s • v) m‖ ≤
            B * ∏ i, ‖m i‖ := by
          refine ((iteratedFDeriv ℝ (k + 1) (fun w => K (w, y)) (w + s • v)).le_opNorm m).trans ?_
          gcongr
          exact (norm_iteratedFDeriv_fst_le hK _ _ y).trans (hB _ ⟨hline s hs, hy⟩)
        exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      · rw [indicator_of_notMem hy]
        rw [mem_closedBall, not_le] at hy
        rw [hzero (k + 1) _ (hlineU s hs) y hy]
        simp
    · exact (integrableOn_const (measure_closedBall_lt_top (μ := volume)).ne).integrable_indicator
        measurableSet_closedBall
    · exact Eventually.of_forall fun y s _ => (hkd y s).const_mul (h y)
    -- conclude
    have hφ : HasFDerivAt (fun z => iteratedFDeriv ℝ k (fun w => ∫ y, h y * K (w, y)) z m')
        (fderiv ℝ (fun z => iteratedFDeriv ℝ k (fun w => ∫ y, h y * K (w, y)) z m') w) w :=
      ((ContinuousMultilinearMap.apply ℝ (fun _ => E n) ℝ m').differentiableAt.comp _
        hdiffF).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => w + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
    have hφ0 : HasFDerivAt (fun z => iteratedFDeriv ℝ k (fun w => ∫ y, h y * K (w, y)) z m')
        (fderiv ℝ (fun z => iteratedFDeriv ℝ k (fun w => ∫ y, h y * K (w, y)) z m') w)
        (w + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]; exact hφ
    have hφ' := hφ0.comp_hasDerivAt (0 : ℝ) h2
    have heq : (fun s : ℝ => iteratedFDeriv ℝ k (fun w => ∫ y, h y * K (w, y)) (w + s • v) m')
        =ᶠ[𝓝 0] fun s => ∫ y, h y * iteratedFDeriv ℝ k (fun w => K (w, y)) (w + s • v) m' := by
      filter_upwards [ball_mem_nhds (0 : ℝ) hδ0] with s hs
      exact ih _ (hlineU s hs) m'
    have := (hφ'.congr_of_eventuallyEq heq.symm).unique key.2
    simp only [zero_smul, add_zero] at this
    exact this

/-- Sup bound for the iterated derivatives of a kernel integral. -/
theorem norm_iteratedFDeriv_integral_kernel_le {K : (E n) × (E n) → ℝ} (hK : ContDiff ℝ ∞ K)
    {h : (E n) → ℝ} (hh : Continuous h)
    (hF : ContDiff ℝ ∞ (fun w => ∫ y, h y * K (w, y))) {U : Set (E n)} (hU : IsOpen U)
    {c : E n} {R : ℝ} (hsupp : ∀ w ∈ U, ∀ y, R < dist y c → K (w, y) = 0) (k : ℕ)
    {M B : ℝ} (hM0 : 0 ≤ M) (hB0 : 0 ≤ B) (hM : ∀ y ∈ closedBall c R, |h y| ≤ M)
    (hB : ∀ w ∈ U, ∀ y ∈ closedBall c R, ‖iteratedFDeriv ℝ k K (w, y)‖ ≤ B) {w : E n}
    (hw : w ∈ U) :
    ‖iteratedFDeriv ℝ k (fun w => ∫ y, h y * K (w, y)) w‖ ≤
      M * B * volume.real (closedBall c R) := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  rw [iteratedFDeriv_integral_kernel_apply hK hh hF hU hsupp k w hw m]
  have hbd : ∀ y, ‖h y * iteratedFDeriv ℝ k (fun w => K (w, y)) w m‖ ≤
      (closedBall c R).indicator (fun _ => M * B * ∏ i, ‖m i‖) y := by
    intro y
    by_cases hy : y ∈ closedBall c R
    · rw [indicator_of_mem hy, norm_mul, Real.norm_eq_abs, mul_assoc]
      refine mul_le_mul (hM y hy) ?_ (norm_nonneg _) hM0
      refine ((iteratedFDeriv ℝ k (fun w => K (w, y)) w).le_opNorm m).trans ?_
      gcongr
      exact (norm_iteratedFDeriv_fst_le hK _ _ y).trans (hB w hw y hy)
    · rw [indicator_of_notMem hy]
      rw [mem_closedBall, not_le] at hy
      rw [iteratedFDeriv_fst_eq_zero hU hw (fun w hw => hsupp w hw y hy) k]
      simp
  refine (norm_integral_le_of_norm_le
    ((integrableOn_const (measure_closedBall_lt_top (μ := volume)).ne).integrable_indicator
      measurableSet_closedBall) (Eventually.of_forall hbd)).trans ?_
  rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
  apply le_of_eq
  ring

end MongeAmpere

end
