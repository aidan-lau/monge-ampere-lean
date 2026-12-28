/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Alexandrov.SharedSlopes
import MongeAmpere.AlexandrovMeasure.BoundarySlopeEstimate
import MongeAmpere.AlexandrovMeasure.SupportingSlope
import MongeAmpere.Convex.ConvexGeometry
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Uniform estimates for convex functions with zero boundary values and bounded mass

For convex `u` on a bounded convex domain, continuous up to the boundary, zero on `∂U` and with
total Alexandrov mass `≤ |U|`, the Alexandrov estimate (`stretched_slope_ball_volume_le`) gives
`(-u x)ⁿ ≤ K · dist(x, ∂U)`. Hence the family is uniformly bounded and equicontinuous on
`closure U`.
-/

@[expose] public section

namespace MongeAmpere

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

variable {n : ℕ} {U : Set (Space n)}

/-- The class of approximate solutions. -/
def AlexClass (U : Set (Space n)) (u : Space n → ℝ) : Prop :=
  ContinuousOn u (closure U) ∧ ConvexOn ℝ U u ∧ (∀ y ∈ frontier U, u y = 0) ∧
    (∀ z ∈ closure U, u z ≤ 0) ∧ volume (subgradientImage U u U) ≤ volume U

section Estimates

variable [NeZero n] (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U)
  (hU_ne : U.Nonempty)

include hU_open hU_conv hU_bdd hU_ne

omit [NeZero n] hU_open hU_conv hU_ne in
theorem exists_diam_bound_pos : ∃ D : ℝ, 0 < D ∧ ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hU_bdd
  exact ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    fun x hx y hy ↦ (hC hx hy).trans (le_max_left _ _)⟩

omit hU_ne in
/-- The Alexandrov boundary estimate, uniformly over the class. -/
theorem exists_alexClass_pow_le :
    ∃ K : ℝ, 0 < K ∧ ∀ u, AlexClass U u → ∀ x ∈ U,
      (-u x) ^ n ≤ K * infDist x (frontier U) := by
  obtain ⟨D, hD, hdiam⟩ : ∃ D : ℝ, 0 < D ∧ ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D := by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hU_bdd
    exact ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _),
      fun x hx y hy ↦ (hC hx hy).trans (le_max_left _ _)⟩
  set V := (volume U).toReal
  set ω := (volume (ball (0 : Space n) 1)).toReal
  have hω : 0 < ω := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne'
    measure_ball_lt_top.ne
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hVfin : volume U ≠ ∞ := hU_bdd.measure_lt_top.ne
  refine ⟨(8 * D) ^ n * V / (D * ω) + 1, by positivity, fun u hu x hx ↦ ?_⟩
  obtain ⟨hcont, _, hfr, hnp, hmass⟩ := hu
  have hne : U ≠ univ := MongeAmpere.ne_univ_of_isBounded hU_bdd
  set d := infDist x (frontier U)
  have hd : 0 < d := MongeAmpere.infDist_frontier_pos hU_open hne hx
  rcases (hnp x (subset_closure hx)).lt_or_eq with hlt | heq
  swap
  · rw [heq, neg_zero, zero_pow (NeZero.ne n)]
    positivity
  have hest := MongeAmpere.stretched_slope_ball_volume_le hU_open hU_conv
    hU_bdd.isCompact_closure hcont (fun y hy ↦ hfr y hy) hD hdiam hx hlt
  set r := -u x / (8 * D)
  have hr : 0 ≤ r := div_nonneg (by linarith only [hlt]) (by positivity)
  rw [Measure.addHaar_ball _ _ hr, finrank_euclideanSpace, Fintype.card_fin] at hest
  have hle := hest.trans (hmass.trans le_rfl)
  have hreal := ENNReal.toReal_mono hVfin hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at hreal
  have hux : -u x = 8 * D * r := by
    simp only [r]
    field_simp
  have hrn : r ^ n * (D * ω) ≤ V * d := by
    have h1 : D / d * (r ^ n * ω) * d = D * (r ^ n * ω) := by field_simp
    have h2 := mul_le_mul_of_nonneg_right hreal hd.le
    nlinarith only [h1, h2]
  have hrn' : r ^ n ≤ V * d / (D * ω) := by
    rw [le_div_iff₀ (by positivity)]
    exact hrn
  rw [hux, mul_pow]
  calc (8 * D) ^ n * r ^ n ≤ (8 * D) ^ n * (V * d / (D * ω)) :=
        mul_le_mul_of_nonneg_left hrn' (by positivity)
    _ = (8 * D) ^ n * V / (D * ω) * d := by ring
    _ ≤ ((8 * D) ^ n * V / (D * ω) + 1) * d := by nlinarith only [hd]

/-- A uniform bound and a uniform boundary modulus for the class. -/
theorem exists_alexClass_bounds :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ u, AlexClass U u → ∀ z ∈ closure U, |u z| ≤ M) ∧
      ∀ η > 0, ∃ τ > 0, ∀ u, AlexClass U u → ∀ z ∈ closure U,
        infDist z (frontier U) < τ → |u z| < η := by
  obtain ⟨K, hK, hpow⟩ := exists_alexClass_pow_le hU_open hU_conv hU_bdd
  obtain ⟨D, hD, hdiam⟩ := exists_diam_bound_pos hU_bdd
  have hne : U ≠ univ := MongeAmpere.ne_univ_of_isBounded hU_bdd
  obtain ⟨x₀, hx₀⟩ := hU_ne
  obtain ⟨y₀, hy₀⟩ := MongeAmpere.frontier_nonempty_of_ne_univ hne hx₀
  have hdist (x : Space n) (hx : x ∈ U) : infDist x (frontier U) ≤ D :=
    (infDist_le_dist_of_mem hy₀).trans
      (MongeAmpere.dist_le_of_mem_closure hdiam (subset_closure hx)
        (frontier_subset_closure hy₀))
  have habs (u : Space n → ℝ) (hu : AlexClass U u) (z : Space n) (hz : z ∈ closure U) :
      |u z| = -u z := abs_of_nonpos (hu.2.2.2.1 z hz)
  have hfrU (z : Space n) (hz : z ∈ closure U) (hzU : z ∉ U) : z ∈ frontier U := by
    rw [hU_open.frontier_eq]
    exact ⟨hz, hzU⟩
  refine ⟨max 1 (K * D), le_trans zero_le_one (le_max_left _ _), fun u hu z hz ↦ ?_,
    fun η hη ↦ ⟨η ^ n / K, by positivity, fun u hu z hz hdz ↦ ?_⟩⟩
  · rw [habs u hu z hz]
    by_cases hzU : z ∈ U
    · by_contra hcon
      push Not at hcon
      have h1 : 1 ≤ -u z := (le_max_left _ _).trans hcon.le
      have h2 : -u z ≤ (-u z) ^ n := le_self_pow₀ h1 (NeZero.ne n)
      have h3 := hpow u hu z hzU
      have h4 : K * infDist z (frontier U) ≤ K * D := mul_le_mul_of_nonneg_left (hdist z hzU) hK.le
      have h5 : K * D ≤ max 1 (K * D) := le_max_right _ _
      linarith only [h2, h3, h4, h5, hcon]
    · rw [hu.2.2.1 z (hfrU z hz hzU), neg_zero]
      exact le_trans zero_le_one (le_max_left _ _)
  · rw [habs u hu z hz]
    by_cases hzU : z ∈ U
    · have h3 := hpow u hu z hzU
      have h4 : K * infDist z (frontier U) < η ^ n := by
        rw [lt_div_iff₀ hK] at hdz
        linarith only [hdz]
      have h5 : (-u z) ^ n < η ^ n := h3.trans_lt h4
      exact (pow_lt_pow_iff_left₀ (by linarith only [hu.2.2.2.1 z hz]) hη.le
        (NeZero.ne n)).mp h5
    · rw [hu.2.2.1 z (hfrU z hz hzU), neg_zero]
      exact hη

omit hU_conv hU_bdd hU_ne [NeZero n] in
/-- Interior Lipschitz bound from a uniform bound. -/
theorem abs_sub_le_of_closedBall {u : Space n → ℝ} (hu : ConvexOn ℝ U u) {M r : ℝ} (hr : 0 < r)
    (hM : ∀ z ∈ U, |u z| ≤ M) {x y : Space n} (hx : closedBall x r ⊆ U)
    (hy : closedBall y r ⊆ U) : |u x - u y| ≤ (M + M) / r * dist x y := by
  have hxU : x ∈ U := hx (mem_closedBall_self hr.le)
  have hyU : y ∈ U := hy (mem_closedBall_self hr.le)
  have hM0 : 0 ≤ M + M := by
    have := (abs_nonneg (u x)).trans (hM x hxU)
    linarith only [this]
  have key (a b : Space n) (ha : closedBall a r ⊆ U) (hb : b ∈ U) :
      u a - u b ≤ (M + M) / r * dist a b := by
    have haU : a ∈ U := ha (mem_closedBall_self hr.le)
    obtain ⟨p, hp⟩ := MongeAmpere.exists_supportingSlope hU_open hu haU
    have hnorm : ‖p‖ ≤ (M + M) / r := by
      refine MongeAmpere.norm_support_le_div_of_closedBall hr hM0 ha (fun z hz ↦ ?_) hp
      have h1 := abs_le.mp (hM z (ha hz))
      have h2 := abs_le.mp (hM a haU)
      linarith only [h1.2, h2.1]
    have h1 := hp b hb
    have h2 : -⟪p, b - a⟫_ℝ ≤ ‖p‖ * ‖b - a‖ := by
      have := abs_real_inner_le_norm p (b - a)
      linarith only [this, neg_abs_le ⟪p, b - a⟫_ℝ]
    have h3 : ‖p‖ * ‖b - a‖ ≤ (M + M) / r * dist a b := by
      rw [dist_comm, dist_eq_norm]
      exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    linarith only [h1, h2, h3]
  rw [abs_le]
  constructor
  · have := key y x hy hxU
    rw [dist_comm] at this
    linarith only [this]
  · exact key x y hx hyU

/-- Uniform equicontinuity on the closure. -/
theorem alexClass_equicontinuous :
    ∀ x ∈ closure U, ∀ ε > 0, ∃ δ > 0, ∀ u, AlexClass U u → ∀ y ∈ closure U,
      dist y x < δ → |u y - u x| < ε := by
  obtain ⟨M, hM, hbd, hmod⟩ := exists_alexClass_bounds hU_open hU_conv hU_bdd hU_ne
  have hne : U ≠ univ := MongeAmpere.ne_univ_of_isBounded hU_bdd
  intro x hx ε hε
  obtain ⟨τ, hτ, hτmod⟩ := hmod (ε / 2) (half_pos hε)
  have hdLip (a b : Space n) : infDist a (frontier U) ≤ infDist b (frontier U) + dist a b :=
    infDist_le_infDist_add_dist
  have hfrU (z : Space n) (hz : z ∈ closure U) (hzU : z ∉ U) : z ∈ frontier U := by
    rw [hU_open.frontier_eq]
    exact ⟨hz, hzU⟩
  have hmemU (z : Space n) (hz : z ∈ closure U) (hpos : 0 < infDist z (frontier U)) : z ∈ U := by
    by_contra hzU
    have := infDist_zero_of_mem (hfrU z hz hzU)
    linarith only [this, hpos]
  have hballU (z : Space n) (hz : z ∈ closure U) {s : ℝ} (hs : 0 < s)
      (hsz : s < infDist z (frontier U)) : closedBall z s ⊆ U :=
    (closedBall_subset_ball hsz).trans
      (MongeAmpere.ball_infDist_frontier_subset hU_open hne (hmemU z hz (hs.trans hsz)))
  by_cases hnear : infDist x (frontier U) < τ / 2
  · refine ⟨τ / 2, half_pos hτ, fun u hu y hy hxy ↦ ?_⟩
    have h1 := hτmod u hu x hx (by linarith only [hnear, hτ])
    have h2 := hτmod u hu y hy (by linarith only [hdLip y x, hnear, hxy])
    calc |u y - u x| ≤ |u y| + |u x| := abs_sub _ _
      _ < ε / 2 + ε / 2 := add_lt_add h2 h1
      _ = ε := add_halves ε
  · push Not at hnear
    set r := τ / 8
    have hr : 0 < r := by positivity
    set L := (M + M) / r
    have hL : 0 ≤ L := by positivity
    refine ⟨min r (ε / (L + 1)), lt_min hr (by positivity), fun u hu y hy hxy ↦ ?_⟩
    have hxy1 : dist y x < r := lt_of_lt_of_le hxy (min_le_left _ _)
    have hxy2 : dist y x < ε / (L + 1) := lt_of_lt_of_le hxy (min_le_right _ _)
    have hxball := hballU x hx hr (by simp only [r]; linarith only [hnear, hτ])
    have hyball := hballU y hy hr (by
      have := hdLip x y
      rw [dist_comm] at this
      simp only [r]
      linarith only [this, hnear, hxy1, hτ, show r = τ / 8 from rfl])
    have hMU : ∀ z ∈ U, |u z| ≤ M := fun z hz ↦ hbd u hu z (subset_closure hz)
    have hlip := abs_sub_le_of_closedBall hU_open hu.2.1 hr hMU hyball hxball
    have hLd : L * dist y x < ε := by
      have hpos : 0 < L + 1 := by linarith only [hL]
      rw [lt_div_iff₀ hpos] at hxy2
      nlinarith only [hxy2, hL, dist_nonneg (x := y) (y := x)]
    exact hlip.trans_lt hLd

end Estimates

end MongeAmpere
