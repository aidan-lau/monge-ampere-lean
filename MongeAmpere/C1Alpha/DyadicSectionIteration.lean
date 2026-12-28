/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.AlexandrovMeasure.SubgradientImage
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# From dyadic section bounds to Hölder estimates

The geometric step controls supporting slopes on concentric balls at dyadic
levels. This module converts the level estimate to a spatial estimate and
extracts differentiability from the first-order remainder.
-/

public section

namespace MongeAmpere

open Filter Set
open scoped InnerProductSpace NNReal Topology

private theorem exists_dyadic_scale {θ R d : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hd : 0 < d) (hdR : d ≤ R / 2) :
    ∃ k : ℕ, d ≤ R * θ ^ k / 2 ∧ R * θ ^ (k + 1) / 2 < d := by
  classical
  have hlim : Tendsto (fun k : ℕ ↦ R * θ ^ k / 2) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ₁).const_mul R).div_const 2
  have hex : ∃ j : ℕ, R * θ ^ j / 2 < d := (hlim.eventually_lt_const hd).exists
  have hj := Nat.find_spec hex
  cases hfind : Nat.find hex with
  | zero =>
    rw [hfind, pow_zero, mul_one] at hj
    exact False.elim ((not_lt_of_ge hdR) hj)
  | succ k =>
    refine ⟨k, le_of_not_gt (Nat.find_min hex ?_), ?_⟩
    · rw [hfind]
      exact Nat.lt_succ_self k
    · simpa only [hfind, Nat.succ_eq_add_one] using hj

private theorem dyadic_value_le_spatial_rpow {a R d : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (hR : 0 < R) (hd : 0 < d) (hdR : d ≤ R / 2) :
    ∃ k : ℕ, d ≤ R * ((2 : ℝ) ^ (-(1 - a))) ^ k / 2 ∧
      ((2 : ℝ) ^ (-a)) ^ k ≤
        ((2 : ℝ) ^ (2 - a) / R) ^ (a / (1 - a)) * d ^ (a / (1 - a)) := by
  let θ := (2 : ℝ) ^ (-(1 - a))
  let β := a / (1 - a)
  have hθ : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hθ₁ : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hβ : 0 < β := div_pos ha (sub_pos.mpr ha₁)
  obtain ⟨k, hkd, hk⟩ := exists_dyadic_scale hθ hθ₁ hd hdR
  refine ⟨k, hkd, ?_⟩
  have hbase : θ ^ β = (2 : ℝ) ^ (-a) := by
    dsimp [θ, β]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    field_simp
  have hfactor : 2 / θ = (2 : ℝ) ^ (2 - a) := by
    dsimp [θ]
    calc
      (2 : ℝ) / (2 : ℝ) ^ (-(1 - a)) =
          (2 : ℝ) ^ (1 : ℝ) / (2 : ℝ) ^ (-(1 - a)) := by rw [Real.rpow_one]
      _ = (2 : ℝ) ^ (2 - a) := by
        rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
  have hspatial : θ ^ k < ((2 : ℝ) ^ (2 - a) / R) * d := by
    rw [← hfactor, show (2 / θ) / R * d = (2 * d) / (θ * R) by ring,
      lt_div_iff₀ (mul_pos hθ hR)]
    rw [pow_succ] at hk
    nlinarith only [hk]
  change ((2 : ℝ) ^ (-a)) ^ k ≤ ((2 : ℝ) ^ (2 - a) / R) ^ β * d ^ β
  rw [← hbase, Real.rpow_pow_comm hθ.le,
    ← Real.mul_rpow (by positivity) hd.le]
  exact Real.rpow_le_rpow (by positivity) hspatial.le hβ.le

variable {n : ℕ} {D K : Set (Space n)} {u : Space n → ℝ}

private theorem hasGradientAt_of_power_remainder {x p : Space n} {R C β : ℝ}
    (hR : 0 < R) (hβ : 0 < β)
    (hrem : ∀ y, dist y x ≤ R →
      |u y - u x - ⟪p, y - x⟫_ℝ| ≤ C * dist y x ^ (1 + β)) :
    HasGradientAt u p x := by
  change HasFDerivAt u ((InnerProductSpace.toDual ℝ (Space n)) p) x
  rw [hasFDerivAt_iff_isLittleO]
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  have hdcont : Continuous (fun y : Space n ↦ dist y x) := continuous_id.dist continuous_const
  have hdlim : Tendsto (fun y : Space n ↦ dist y x) (𝓝 x) (𝓝 0) := by
    simpa only [dist_self] using (hdcont.continuousAt (x := x)).tendsto
  have hlim : Tendsto (fun y : Space n ↦ C * dist y x ^ β) (𝓝 x) (𝓝 0) := by
    simpa only [mul_zero] using (hdlim.rpow_const_nhds_zero hβ).const_mul C
  have hsmall : ∀ᶠ y in 𝓝 x, C * dist y x ^ β < c := hlim.eventually_lt_const hc
  filter_upwards [Metric.ball_mem_nhds x hR, hsmall] with y hy hc'
  change |u y - u x - ⟪p, y - x⟫_ℝ| ≤ c * ‖y - x‖
  have hdy := Metric.mem_ball.mp hy
  calc
    _ ≤ C * dist y x ^ (1 + β) := hrem y hdy.le
    _ = (C * dist y x ^ β) * dist y x := by
      rw [Real.rpow_add_of_nonneg dist_nonneg zero_le_one hβ.le, Real.rpow_one]
      ring
    _ ≤ c * dist y x := mul_le_mul_of_nonneg_right hc'.le dist_nonneg
    _ = _ := by rw [dist_eq_norm]

/-- Convert dyadic bounds on supporting slopes into the differentiability,
Hölder, and first-order remainder conclusions of the quantitative theorem. -/
theorem holder_gradient_of_dyadic_support_bounds {a R₀ C₀ L : ℝ}
    (ha : 0 < a) (ha₁ : a < 1) (hR₀ : 0 < R₀) (hC₀ : 0 ≤ C₀)
    (hKD : K ⊆ D)
    (hsupport : ∀ x ∈ D, ∃ p : Space n, ∀ z ∈ D, u x + ⟪p, z - x⟫_ℝ ≤ u z)
    (hball : ∀ x ∈ K, Metric.closedBall x (R₀ / 2) ⊆ D)
    (hL : ∀ x ∈ K, ∀ p : Space n,
      (∀ z ∈ D, u x + ⟪p, z - x⟫_ℝ ≤ u z) → ‖p‖ ≤ L)
    (hdyadic : ∀ x ∈ K, ∀ (p : Space n),
      (∀ z ∈ D, u x + ⟪p, z - x⟫_ℝ ≤ u z) →
      ∀ (k : ℕ) (y q : Space n), dist y x ≤ R₀ * ((2 : ℝ) ^ (-(1 - a))) ^ k / 2 →
      (∀ z ∈ D, u y + ⟪q, z - y⟫_ℝ ≤ u z) →
      ‖q - p‖ ≤ 4 * C₀ * ((2 : ℝ) ^ (-a)) ^ k) :
    let β := a / (1 - a)
    let Cnear := 4 * C₀ * ((2 : ℝ) ^ (2 - a) / R₀) ^ β
    let C := max Cnear (2 * L * (2 / R₀) ^ β)
    (∀ x ∈ K, DifferentiableAt ℝ u x) ∧
    (∀ x ∈ K, ∀ y ∈ K, ‖gradient u y - gradient u x‖ ≤ C * dist y x ^ β) ∧
    (∀ x ∈ K, ∀ y, dist y x ≤ R₀ / 2 →
      |u y - u x - ⟪gradient u x, y - x⟫_ℝ| ≤ Cnear * dist y x ^ (1 + β)) := by
  let β := a / (1 - a)
  let Cnear := 4 * C₀ * ((2 : ℝ) ^ (2 - a) / R₀) ^ β
  let C := max Cnear (2 * L * (2 / R₀) ^ β)
  have hβ : 0 < β := div_pos ha (sub_pos.mpr ha₁)
  have hnear {x y p q : Space n} (hx : x ∈ K) (hxy : dist y x ≤ R₀ / 2)
      (hp : ∀ z ∈ D, u x + ⟪p, z - x⟫_ℝ ≤ u z)
      (hq : ∀ z ∈ D, u y + ⟪q, z - y⟫_ℝ ≤ u z) :
      ‖q - p‖ ≤ Cnear * dist y x ^ β := by
    by_cases heq : y = x
    · subst y
      have hκ₀ : 0 < (2 : ℝ) ^ (-a) := Real.rpow_pos_of_pos (by norm_num) _
      have hκ₁ : (2 : ℝ) ^ (-a) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos ha)
      have hlim : Tendsto (fun k : ℕ ↦ 4 * C₀ * ((2 : ℝ) ^ (-a)) ^ k) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hκ₀.le hκ₁).const_mul (4 * C₀)
      have hnorm : ‖q - p‖ ≤ 0 := ge_of_tendsto' hlim fun k ↦
        hdyadic x hx p hp k x q (by rw [dist_self]; positivity) hq
      simpa [Real.zero_rpow hβ.ne'] using hnorm
    · have hd := dist_pos.mpr heq
      obtain ⟨k, hk, hbound⟩ := dyadic_value_le_spatial_rpow ha ha₁ hR₀ hd hxy
      calc
        _ ≤ 4 * C₀ * ((2 : ℝ) ^ (-a)) ^ k := hdyadic x hx p hp k y q hk hq
        _ ≤ Cnear * dist y x ^ β := by
          rw [show Cnear * dist y x ^ β =
            (4 * C₀) * (((2 : ℝ) ^ (2 - a) / R₀) ^ β * dist y x ^ β) by
              dsimp [Cnear]; ring]
          exact mul_le_mul_of_nonneg_left hbound (by positivity)
  have hrem {x p : Space n} (hx : x ∈ K)
      (hp : ∀ z ∈ D, u x + ⟪p, z - x⟫_ℝ ≤ u z) (y : Space n)
      (hxy : dist y x ≤ R₀ / 2) :
      |u y - u x - ⟪p, y - x⟫_ℝ| ≤ Cnear * dist y x ^ (1 + β) := by
    have hy := hball x hx (Metric.mem_closedBall.mpr hxy)
    obtain ⟨q, hq⟩ := hsupport y hy
    have hlo : 0 ≤ u y - u x - ⟪p, y - x⟫_ℝ := by linarith [hp y hy]
    have hhi : u y - u x - ⟪p, y - x⟫_ℝ ≤ ⟪q - p, y - x⟫_ℝ := by
      have h := hq x (hKD hx)
      rw [inner_sub_left, inner_sub_right q, inner_sub_right p]
      rw [inner_sub_right] at h
      linarith
    rw [abs_of_nonneg hlo]
    calc
      _ ≤ ⟪q - p, y - x⟫_ℝ := hhi
      _ ≤ ‖q - p‖ * ‖y - x‖ := real_inner_le_norm _ _
      _ ≤ (Cnear * dist y x ^ β) * ‖y - x‖ :=
        mul_le_mul_of_nonneg_right (hnear hx hxy hp hq) (norm_nonneg _)
      _ = _ := by
        rw [← dist_eq_norm, Real.rpow_add_of_nonneg dist_nonneg zero_le_one hβ.le,
          Real.rpow_one]
        ring
  have hgrad {x p : Space n} (hx : x ∈ K)
      (hp : ∀ z ∈ D, u x + ⟪p, z - x⟫_ℝ ≤ u z) :
      HasGradientAt u p x := hasGradientAt_of_power_remainder (half_pos hR₀) hβ (hrem hx hp)
  have hgs (x : Space n) (hx : x ∈ K) :
      ∀ z ∈ D, u x + ⟪gradient u x, z - x⟫_ℝ ≤ u z := by
    obtain ⟨p, hp⟩ := hsupport x (hKD hx)
    simpa only [(hgrad hx hp).gradient] using hp
  change (∀ x ∈ K, DifferentiableAt ℝ u x) ∧
    (∀ x ∈ K, ∀ y ∈ K, ‖gradient u y - gradient u x‖ ≤ C * dist y x ^ β) ∧
    (∀ x ∈ K, ∀ y, dist y x ≤ R₀ / 2 →
      |u y - u x - ⟪gradient u x, y - x⟫_ℝ| ≤ Cnear * dist y x ^ (1 + β))
  refine ⟨fun x hx ↦ (hgrad hx (hgs x hx)).differentiableAt, ?_, fun x hx ↦ hrem hx (hgs x hx)⟩
  intro x hx y hy
  by_cases hxy : dist y x ≤ R₀ / 2
  · exact (hnear hx hxy (hgs x hx) (hgs y hy)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))
  · have hL₀ : 0 ≤ L := (norm_nonneg _).trans (hL x hx _ (hgs x hx))
    have hunit : 1 ≤ (2 / R₀) * dist y x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hR₀, one_mul]
      linarith
    have hsc : 1 ≤ (2 / R₀) ^ β * dist y x ^ β := by
      rw [← Real.mul_rpow (by positivity) dist_nonneg, ← Real.one_rpow β]
      exact Real.rpow_le_rpow zero_le_one hunit hβ.le
    calc
      _ ≤ ‖gradient u y‖ + ‖gradient u x‖ := norm_sub_le _ _
      _ ≤ 2 * L := by linarith [hL x hx _ (hgs x hx), hL y hy _ (hgs y hy)]
      _ ≤ (2 * L * (2 / R₀) ^ β) * dist y x ^ β := by
        rw [mul_assoc]
        exact le_mul_of_one_le_right (by positivity) hsc
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)

private theorem dyadic_decay_product (a : ℝ) (k : ℕ) :
    ((2 : ℝ) ^ (-a)) ^ k * ((2 : ℝ) ^ (-(1 - a))) ^ k = 1 / (2 : ℝ) ^ k := by
  rw [← mul_pow, ← Real.rpow_add (by norm_num : 0 < (2 : ℝ)),
    show -a + -(1 - a) = -1 by ring, Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)),
    Real.rpow_one, inv_pow, one_div]

/-- The ratio in the concentric half-ball slope test at a dyadic height. -/
theorem dyadic_height_div_radius (a t : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) :
    2 * (t / (2 : ℝ) ^ k) / (ρ / 2 * ((2 : ℝ) ^ (-(1 - a))) ^ k) =
      4 * (t / ρ) * ((2 : ℝ) ^ (-a)) ^ k := by
  apply (div_eq_iff (by positivity)).2
  calc
    2 * (t / (2 : ℝ) ^ k) =
        (2 * t) * (((2 : ℝ) ^ (-a)) ^ k * ((2 : ℝ) ^ (-(1 - a))) ^ k) := by
      rw [dyadic_decay_product]
      ring
    _ = _ := by field_simp; ring

/-- An initial ball and the cone improvement at each successive dyadic level
give the section balls used in the gradient estimate. -/
theorem closedBall_subset_dyadicSection_of_cone_decrease
    {x : Space n} {a t ρ : ℝ} (hD : IsOpen D) (hu : ConvexOn ℝ D u)
    (hcont : ContinuousOn u D) (hx : x ∈ D) (hux : u x = 0)
    (ht : 0 < t) (hρ : 0 < ρ)
    (hball : Metric.ball x ρ ⊆ {z ∈ D | u z < t})
    (hdec : ∀ (k : ℕ) (v : Space n),
      sectionCone D u x (t / (2 : ℝ) ^ (k + 1)) v ≤
        (2 : ℝ) ^ (-a) * sectionCone D u x (t / (2 : ℝ) ^ k) v) (k : ℕ) :
    Metric.closedBall x (ρ / 2 * ((2 : ℝ) ^ (-(1 - a))) ^ k) ⊆
      {z ∈ D | u z < t / (2 : ℝ) ^ k} := by
  let θ : ℝ := (2 : ℝ) ^ (-(1 - a))
  let κ : ℝ := (2 : ℝ) ^ (-a)
  let S (h : ℝ) := {z ∈ D | u z < h}
  let T (h : ℝ) := (fun z ↦ z - x) '' S h
  have hκ : 0 < κ := Real.rpow_pos_of_pos (by norm_num) _
  have hθ : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hball₀ : Metric.ball (0 : Space n) ρ ⊆ T t := by
    intro v hv
    have hvx : v + x ∈ Metric.ball x ρ := by
      rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, ← dist_zero_right,
        ← Metric.mem_ball]
    exact ⟨v + x, hball hvx, add_sub_cancel_right v x⟩
  have hinit (v : Space n) : sectionCone D u x t v ≤ t / ρ * ‖v‖ := by
    have hg := mul_gauge_le_norm (x := v) hball₀
    have hgnorm : gauge (T t) v ≤ ‖v‖ / ρ :=
      (le_div_iff₀ hρ).2 (by rwa [mul_comm])
    change t * gauge (T t) v ≤ t / ρ * ‖v‖
    exact (mul_le_mul_of_nonneg_left hgnorm ht.le).trans_eq (by ring)
  have hlevels (j : ℕ) (v : Space n) :
      sectionCone D u x (t / (2 : ℝ) ^ j) v ≤ t / ρ * κ ^ j * ‖v‖ := by
    induction j with
    | zero => simpa only [pow_zero, div_one, mul_one] using hinit v
    | succ j ih =>
      have hstep := (hdec j v).trans (mul_le_mul_of_nonneg_left ih hκ.le)
      exact hstep.trans_eq (by rw [pow_succ]; ring)
  intro z hz
  have hzR : ‖z - x‖ ≤ ρ / 2 * θ ^ k := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
  let h : ℝ := t / (2 : ℝ) ^ k
  have hpos : 0 < h := by dsimp [h]; positivity
  have hsmall : sectionCone D u x h (z - x) < h :=
    calc
      _ ≤ t / ρ * κ ^ k * ‖z - x‖ := hlevels k (z - x)
      _ ≤ t / ρ * κ ^ k * (ρ / 2 * θ ^ k) :=
        mul_le_mul_of_nonneg_left hzR (by positivity)
      _ = h / 2 := by
        calc
          t / ρ * κ ^ k * (ρ / 2 * θ ^ k) = (t / 2) * (κ ^ k * θ ^ k) := by
            field_simp
          _ = h / 2 := by rw [dyadic_decay_product]; dsimp [h]; ring
      _ < h := half_lt_self hpos
  change h * gauge (T h) (z - x) < h at hsmall
  have hgauge : gauge (T h) (z - x) < 1 := by
    apply (mul_lt_mul_iff_right₀ hpos).mp
    simpa only [mul_one] using hsmall
  have hSopen : IsOpen (S h) := hcont.isOpen_inter_preimage hD isOpen_Iio
  have hTopen : IsOpen (T h) := (Homeomorph.subRight x).isOpenMap (S h) hSopen
  have hTconv : Convex ℝ (T h) := by
    simpa only [T, S, sub_eq_neg_add] using (hu.convex_lt h).translate (-x)
  have hTzero : (0 : Space n) ∈ T h := ⟨x, ⟨hx, hux ▸ hpos⟩, sub_self x⟩
  have hmem : z - x ∈ T h := by
    rw [← setOfPred_gauge_lt_one_eq_self_of_isOpen hTconv hTzero hTopen]
    exact hgauge
  obtain ⟨y, hy, heq⟩ := hmem
  exact (sub_left_inj.mp heq : y = z) ▸ hy

/-- Recoding the cone improvement factor as the dyadic exponent. -/
theorem cone_factor_eq_dyadic_decay {γ : ℝ}
    (hγ₀ : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < γ) (hγ₁ : γ < 1) :
    let a := -Real.log γ / Real.log 2
    0 < a ∧ a < 1 ∧ (2 : ℝ) ^ (-a) = γ := by
  have htwo : 0 < (2 : ℝ) := by norm_num
  have hlogtwo : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hbase : 0 < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos htwo _
  have hγ : 0 < γ := hbase.trans hγ₀
  have hlower := Real.strictMonoOn_log (show (2 : ℝ) ^ (-(1 / 2 : ℝ)) ∈ Ioi 0 from hbase)
    (show γ ∈ Ioi 0 from hγ) hγ₀
  rw [Real.log_rpow htwo] at hlower
  have hlogγ : Real.log γ < 0 := Real.log_neg hγ hγ₁
  dsimp
  refine ⟨div_pos (neg_pos.mpr hlogγ) hlogtwo, (div_lt_iff₀ hlogtwo).mpr ?_, ?_⟩
  · linarith
  · rw [Real.rpow_def_of_pos htwo, show Real.log 2 * -(-Real.log γ / Real.log 2) =
        Real.log γ by field_simp, Real.exp_log hγ]

/-- A Lipschitz bound on a ball bounds the norms of its center's supporting slopes. -/
theorem norm_support_le_of_lipschitzOn_closedBall {x p : Space n} {r : ℝ} {L : ℝ≥0}
    (hr : 0 < r) (hball : Metric.closedBall x r ⊆ D)
    (hlip : LipschitzOnWith L u (Metric.closedBall x r))
    (hp : ∀ z ∈ D, u x + ⟪p, z - x⟫_ℝ ≤ u z) : ‖p‖ ≤ L := by
  have hx : x ∈ Metric.closedBall x r := Metric.mem_closedBall_self hr.le
  have hupper : ∀ z ∈ Metric.closedBall x r, u z - u x ≤ (L : ℝ) * r := by
    intro z hz
    calc
      _ ≤ |u z - u x| := le_abs_self _
      _ ≤ (L : ℝ) * dist z x := by
        rw [← Real.dist_eq]
        exact hlip.dist_le_mul z hz x hx
      _ ≤ (L : ℝ) * r := mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hz) L.coe_nonneg
  have h := norm_support_le_div_of_closedBall hr (by positivity) hball hupper hp
  exact h.trans_eq (mul_div_cancel_right₀ _ hr.ne')

/-- The explicit starting ball in the iteration fits in the section of the
affine tilt at the supporting point. -/
theorem ball_subset_initial_tiltSection {x p : Space n} {r t : ℝ} {L : ℝ≥0}
    (hr : 0 < r) (ht : 0 < t) (hL : 0 < L)
    (hball : Metric.closedBall x r ⊆ D)
    (hlip : LipschitzOnWith L u (Metric.closedBall x r))
    (hp : ∀ z ∈ D, u x + ⟪p, z - x⟫_ℝ ≤ u z) :
    Metric.ball x (min (r / 2) (t / (4 * (L : ℝ)))) ⊆
      {z ∈ D | u z - u x - ⟪p, z - x⟫_ℝ < t} := by
  have hx : x ∈ Metric.closedBall x r := Metric.mem_closedBall_self hr.le
  have hpnorm := norm_support_le_of_lipschitzOn_closedBall hr hball hlip hp
  intro z hz
  have hdz := Metric.mem_ball.mp hz
  have hzr : z ∈ Metric.closedBall x r := by
    apply Metric.mem_closedBall.mpr
    linarith [hdz.trans_le (min_le_left _ _)]
  have hdiff : u z - u x ≤ (L : ℝ) * dist z x :=
    (le_abs_self _).trans (by rw [← Real.dist_eq]; exact hlip.dist_le_mul z hzr x hx)
  have hinner : -⟪p, z - x⟫_ℝ ≤ (L : ℝ) * dist z x :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      (by rw [← dist_eq_norm]; exact mul_le_mul_of_nonneg_right hpnorm dist_nonneg))
  have hdz₀ := hdz.trans_le (min_le_right _ _)
  have hscale : dist z x * (4 * (L : ℝ)) < t :=
    (lt_div_iff₀ (by positivity)).mp hdz₀
  exact ⟨hball hzr, by linarith⟩

end MongeAmpere
