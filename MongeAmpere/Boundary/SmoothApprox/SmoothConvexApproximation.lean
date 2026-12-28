/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Smooth.Domain.SmoothRamp
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Smooth convex functions for the approximating domains

Tools for the smooth uniformly convex approximants of
`Boundary/SmoothApprox/UniformlyConvexApproximants.lean`:

* `exists_smooth_convex_near`: a convex `L`-Lipschitz function on `ℝⁿ` is within `η` of a `C^∞`
  convex function (mollification; the argument of the `MongeAmpere` library's private
  `ModelDomain.exists_smooth_convex_near_gauge`, for a general Lipschitz function).
* `convexOn_smoothRamp`: the `MongeAmpere` library's `smoothRamp = ∫₀ᵗ smoothTransition` is
  convex on `ℝ`; `convexOn_ramp_comp`: `M · smoothRamp ((f - c) / λ)` is convex for convex `f`.
* `centredGauge`: the gauge `γ(x) = gauge (Ω - p) (x - p)` of an open convex `Ω ⊇ B_r(p)`;
  convex, `r⁻¹`-Lipschitz, `γ < 1` exactly on `Ω`, and `γ(p + t(x - p)) = t γ(x)` (`t ≥ 0`).
-/

public section

open Set Metric MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff Convolution NNReal

namespace MongeAmpere.SmoothApproximation

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-! ### Mollification of convex Lipschitz functions -/

/-- The convolution of a convex continuous function with a nonnegative continuous compactly
supported kernel is convex. -/
private theorem convexOn_convolution {φ g : E → ℝ}
    (hφc : Continuous φ) (hφs : HasCompactSupport φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hgc : Continuous g) (hg : ConvexOn ℝ univ g) :
    ConvexOn ℝ univ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) := by
  have hint : ∀ x : E, Integrable (fun t => φ t * g (x - t)) := by
    intro x
    exact (hφc.mul (hgc.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hφs.mul_right)
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hpt : ∀ t, φ t * g (a • x + b • y - t) ≤ a * (φ t * g (x - t)) + b * (φ t * g (y - t)) := by
    intro t
    have e : a • x + b • y - t = a • (x - t) + b • (y - t) := by
      have ht : t = (a + b) • t := by rw [hab, one_smul]
      conv_lhs => rw [ht]
      module
    have := hg.2 (mem_univ (x - t)) (mem_univ (y - t)) ha hb hab
    rw [e]
    simp only [smul_eq_mul] at this
    nlinarith [hφ0 t]
  refine (integral_mono (hint _) (((hint x).const_mul a).add ((hint y).const_mul b)) hpt).trans
    (le_of_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_add ((hint x).const_mul a) ((hint y).const_mul b), integral_const_mul,
    integral_const_mul]

/-- **Mollification.** A convex `L`-Lipschitz function on `ℝⁿ` is uniformly within `η > 0` of a
`C^∞` convex function. -/
theorem exists_smooth_convex_near {f : E → ℝ} {L : ℝ≥0} (hL : LipschitzWith L f)
    (hf : ConvexOn ℝ univ f) {η : ℝ} (hη : 0 < η) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ ConvexOn ℝ univ g ∧ ∀ x, |g x - f x| ≤ η := by
  have hL1 : (0 : ℝ) < L + 1 := by positivity
  set ρ : ℝ := η / (L + 1) with hρ
  have hρ0 : 0 < ρ := div_pos hη hL1
  let φ : ContDiffBump (0 : E) := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  have hgc : Continuous f := hL.continuous
  refine ⟨φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f, ?_, ?_, ?_⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hgc.locallyIntegrable
  · exact convexOn_convolution φ.continuous_normed φ.hasCompactSupport_normed
      φ.nonneg_normed hgc hf
  · intro x
    rw [← Real.dist_eq]
    refine φ.dist_normed_convolution_le hgc.aestronglyMeasurable fun y hy => ?_
    have h1 := hL.dist_le_mul y x
    have hy' : dist y x < ρ := mem_ball.1 hy
    have hLρ : (L : ℝ) * ρ ≤ η := by
      rw [hρ, mul_div_assoc']
      rw [div_le_iff₀ hL1]
      nlinarith [hη.le, L.coe_nonneg]
    calc dist (f y) (f x) ≤ L * dist y x := h1
      _ ≤ L * ρ := mul_le_mul_of_nonneg_left hy'.le L.coe_nonneg
      _ ≤ η := hLρ

/-! ### The smooth convex ramp -/

/-- `smoothRamp` is convex on `ℝ`. -/
theorem convexOn_smoothRamp : ConvexOn ℝ univ smoothRamp :=
  Monotone.convexOn_univ_of_deriv differentiable_smoothRamp
    (by rw [deriv_smoothRamp]; exact Real.smoothTransition.monotone)

/-- For convex `f` on `ℝⁿ`, `M ≥ 0` and `λ > 0`, `x ↦ M · smoothRamp ((f x - c) / λ)` is convex. -/
theorem convexOn_ramp_comp {f : E → ℝ} (hf : ConvexOn ℝ univ f) {M c lam : ℝ} (hM : 0 ≤ M)
    (hlam : 0 < lam) : ConvexOn ℝ univ fun x => M * smoothRamp ((f x - c) / lam) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have h1 : f (a • x + b • y) ≤ a * f x + b * f y := by
    simpa using hf.2 (mem_univ x) (mem_univ y) ha hb hab
  have h2 : (f (a • x + b • y) - c) / lam ≤ a * ((f x - c) / lam) + b * ((f y - c) / lam) := by
    have e : a * ((f x - c) / lam) + b * ((f y - c) / lam) =
        (a * f x + b * f y - (a + b) * c) / lam := by ring
    rw [e, hab, one_mul]
    exact div_le_div_of_nonneg_right (by linarith) hlam.le
  have h3 := convexOn_smoothRamp.2 (mem_univ ((f x - c) / lam)) (mem_univ ((f y - c) / lam))
    ha hb hab
  simp only [smul_eq_mul] at h3
  have h4 := monotone_smoothRamp h2
  calc M * smoothRamp ((f (a • x + b • y) - c) / lam)
      ≤ M * (a * smoothRamp ((f x - c) / lam) + b * smoothRamp ((f y - c) / lam)) :=
        mul_le_mul_of_nonneg_left (h4.trans h3) hM
    _ = a * (M * smoothRamp ((f x - c) / lam)) + b * (M * smoothRamp ((f y - c) / lam)) := by
        ring

/-- `smoothRamp t ≥ t - 1`. -/
theorem sub_one_le_smoothRamp (t : ℝ) : t - 1 ≤ smoothRamp t := by
  have h1 := sub_le_smoothRamp t
  have h2 : 0 ≤ smoothRamp 1 := smoothRamp_nonneg 1
  linarith

/-! ### The gauge of `Ω` centred at an interior point -/

section Gauge

variable {Ω : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n)} {r : ℝ}

/-- The gauge of `Ω` centred at `p`: `γ(x) = gauge {y | p + y ∈ Ω} (x - p)`. -/
@[expose] noncomputable def centredGauge (Ω : Set E) (p x : E) : ℝ :=
  gauge ((fun y => p + y) ⁻¹' Ω) (x - p)

theorem centredGauge_def (Ω : Set E) (p x : E) :
    centredGauge Ω p x = gauge ((fun y => p + y) ⁻¹' Ω) (x - p) := rfl

private theorem ball_subset_translate (hball : ball p r ⊆ Ω) :
    ball (0 : E) r ⊆ (fun y => p + y) ⁻¹' Ω := by
  intro y hy
  refine hball ?_
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
  simpa using hy

private theorem translate_mem_nhds (hr : 0 < r) (hball : ball p r ⊆ Ω) :
    (fun y => p + y) ⁻¹' Ω ∈ 𝓝 (0 : E) :=
  Filter.mem_of_superset (ball_mem_nhds 0 hr) (ball_subset_translate hball)

theorem convexOn_centredGauge (hΩc : Convex ℝ Ω) (hr : 0 < r) (hball : ball p r ⊆ Ω) :
    ConvexOn ℝ univ (centredGauge Ω p) := by
  have hc : Convex ℝ ((fun y => p + y) ⁻¹' Ω) := hΩc.translate_preimage_right p
  have hab : Absorbent ℝ ((fun y => p + y) ⁻¹' Ω) :=
    absorbent_nhds_zero (translate_mem_nhds hr hball)
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab' => ?_⟩
  simp only [centredGauge_def, smul_eq_mul]
  have e : a • x + b • y - p = a • (x - p) + b • (y - p) := by
    have hp : p = (a + b) • p := by rw [hab', one_smul]
    conv_lhs => rw [hp]
    module
  rw [e]
  calc gauge _ (a • (x - p) + b • (y - p))
      ≤ gauge _ (a • (x - p)) + gauge _ (b • (y - p)) := gauge_add_le hc hab _ _
    _ = a * gauge _ (x - p) + b * gauge _ (y - p) := by
      rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb, smul_eq_mul, smul_eq_mul]

theorem lipschitzWith_centredGauge (hΩc : Convex ℝ Ω) {r : ℝ≥0} (hr : 0 < r)
    (hball : ball p r ⊆ Ω) : LipschitzWith r⁻¹ (centredGauge Ω p) := by
  have hg := (hΩc.translate_preimage_right p).lipschitzWith_gauge hr
    (ball_subset_translate hball)
  have hs : LipschitzWith 1 fun x : E => x - p :=
    LipschitzWith.of_dist_le_mul fun x y => by simp
  have := hg.comp hs
  rw [mul_one] at this
  exact this

theorem centredGauge_lt_one_iff (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hr : 0 < r)
    (hball : ball p r ⊆ Ω) {x : E} : centredGauge Ω p x < 1 ↔ x ∈ Ω := by
  rw [centredGauge_def, gauge_lt_one_iff_mem_interior (hΩc.translate_preimage_right p)
    (translate_mem_nhds hr hball)]
  have ho : IsOpen ((fun y : E => p + y) ⁻¹' Ω) := hΩo.preimage (by fun_prop)
  rw [ho.interior_eq]
  simp

theorem centredGauge_nonneg (Ω : Set E) (p x : E) : 0 ≤ centredGauge Ω p x := gauge_nonneg _

/-- Homogeneity about the centre: `γ(p + t(x - p)) = t γ(x)` for `t ≥ 0`. -/
theorem centredGauge_homothety (Ω : Set E) (p x : E) {t : ℝ} (ht : 0 ≤ t) :
    centredGauge Ω p (p + t • (x - p)) = t * centredGauge Ω p x := by
  rw [centredGauge_def, centredGauge_def, add_sub_cancel_left, gauge_smul_of_nonneg ht,
    smul_eq_mul]

end Gauge

end MongeAmpere.SmoothApproximation

end
