/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.AlexandrovMeasure.SubgradientImage
import MongeAmpere.Convex.ConvexGeometry
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Boundary slope estimates

Slope tests for Lemma 1 of the 1991 restatement.
-/

public section

namespace MongeAmpere

open MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

variable {n : ℕ} {S : Set (Space n)} {v : Space n → ℝ}

/-- A tilt which is strictly larger on the frontier than at one interior point
attains its minimum in the open section. Its slope is therefore a subgradient. -/
theorem mem_subgradientImage_of_lt_frontier (hS : IsOpen S)
    (hcompact : IsCompact (closure S)) (hv : ContinuousOn v (closure S))
    {x p : Space n} (hx : x ∈ S)
    (hfrontier : ∀ z ∈ frontier S, v x < v z - ⟪p, z - x⟫_ℝ) :
    p ∈ subgradientImage S v S := by
  let f : Space n → ℝ := fun z ↦ v z - ⟪p, z - x⟫_ℝ
  have htilt : Continuous fun z : Space n ↦ ⟪p, z - x⟫_ℝ :=
    continuous_const.inner (continuous_id.sub continuous_const)
  obtain ⟨y, hy, hmin⟩ := hcompact.exists_isMinOn ⟨x, subset_closure hx⟩
    (hv.sub htilt.continuousOn)
  have hfmin : IsMinOn f (closure S) y := hmin
  have hxcompare' : f y ≤ f x := hfmin (subset_closure hx)
  have hxcompare : f y ≤ v x := by
    simpa only [f, sub_self, inner_zero_right, sub_zero] using hxcompare'
  have hyS : y ∈ S := by
    by_contra hyS
    have hyf : y ∈ frontier S := by
      rw [hS.frontier_eq]
      exact ⟨hy, hyS⟩
    exact (not_lt_of_ge hxcompare) (hfrontier y hyf)
  refine ⟨y, ⟨hyS, hyS⟩, fun z hz ↦ ?_⟩
  have hcompare : v y - ⟪p, y - x⟫_ℝ ≤ v z - ⟪p, z - x⟫_ℝ :=
    hfmin (subset_closure hz)
  rw [inner_sub_right, inner_sub_right] at hcompare
  rw [inner_sub_right]
  linarith only [hcompare]

/-- A diameter bound on an open section extends to its closure. -/
theorem dist_le_of_mem_closure {X : Type*} [PseudoMetricSpace X] {A : Set X} {D₀ : ℝ}
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D₀)
    {x y : X} (hx : x ∈ closure A) (hy : y ∈ closure A) : dist x y ≤ D₀ := by
  have hleft (z : X) (hz : z ∈ A) : ∀ w ∈ closure A, dist z w ≤ D₀ :=
    (isClosed_le (continuous_const.dist continuous_id) continuous_const).closure_subset_iff.mpr
      (hdiam z hz)
  exact (isClosed_le (continuous_id.dist continuous_const) continuous_const).closure_subset_iff.mpr
    (fun z hz ↦ hleft z hz y hy) hx

theorem isCompact_closure_of_section_diameter {D₀ : ℝ} (hne : S.Nonempty)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D₀) : IsCompact (closure S) := by
  obtain ⟨x, hx⟩ := hne
  exact (isBounded_closedBall.subset (fun y hy ↦ hdiam y hy x hx)).isCompact_closure

/-- A ball of small slopes comes from interior contacts above any
point of positive depth. -/
theorem ball_subset_subgradientImage_of_depth (hS : IsOpen S)
    (hcompact : IsCompact (closure S)) (hv : ContinuousOn v (closure S))
    (hbd : EqOn v (fun _ ↦ 0) (frontier S)) {D₀ : ℝ} (hD₀ : 0 < D₀)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D₀)
    {x : Space n} (hx : x ∈ S) :
    ball (0 : Space n) (-v x / D₀) ⊆ subgradientImage S v S := by
  intro p hp
  apply mem_subgradientImage_of_lt_frontier hS hcompact hv hx
  intro z hz
  have hnorm : ‖z - x‖ ≤ D₀ := by
    rw [← dist_eq_norm]
    exact dist_le_of_mem_closure hdiam (frontier_subset_closure hz) (subset_closure hx)
  have hp' : ‖p‖ * D₀ < -v x := by
    apply (lt_div_iff₀ hD₀).mp
    exact mem_ball_zero_iff.mp hp
  have hinner : ⟪p, z - x⟫_ℝ < -v x :=
    (real_inner_le_norm p (z - x)).trans_lt
      ((mul_le_mul_of_nonneg_left hnorm (norm_nonneg p)).trans_lt hp')
  have hz0 : v z = 0 := hbd hz
  linarith only [hz0, hinner]

/-- At an interior point whose closed radius ball stays in the section,
the oscillation bound controls every supporting slope. -/
theorem subgradientImage_subset_closedBall_of_interior_radius {E : Set (Space n)}
    {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hball : ∀ x ∈ E ∩ S, closedBall x r ⊆ S)
    (hlower : ∀ x ∈ S, -M ≤ v x) (hupper : ∀ x ∈ S, v x ≤ 0) :
    subgradientImage S v E ⊆ closedBall (0 : Space n) (M / r) := by
  rintro p ⟨x, hx, hp⟩
  have hxS : x ∈ S := hx.2
  have hballx := hball x hx
  rw [mem_closedBall, dist_zero_right]
  apply norm_support_le_div_of_closedBall hr hM hballx (fun z hz ↦ ?_) hp
  linarith only [hupper z (hballx hz), hlower x hxS]

/-- At the depth minimum, the slope ball yields a lower mass bound
using only the diameter bound. -/
theorem lower_mass_of_depth_minimum [NeZero n] {D₀ : ℝ} (hD₀ : 0 < D₀)
    (hS : IsOpen S) (hcompact : IsCompact (closure S)) (hv : ContinuousOn v (closure S))
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D₀)
    (hbd : EqOn v (fun _ ↦ 0) (frontier S)) {M : ℝ}
    (hM : 0 < M) (hmin : IsLeast (v '' closure S) (-M)) :
    ENNReal.ofReal (((volume (ball (0 : Space n) 1)).toReal / D₀ ^ n) * M ^ n) ≤
      volume (subgradientImage S v S) := by
  obtain ⟨x, hx, hval⟩ := hmin.1
  have hxS : x ∈ S := by
    by_contra hxS
    have hxfr : x ∈ frontier S := by
      rw [hS.frontier_eq]
      exact ⟨hx, hxS⟩
    have hzero : v x = 0 := hbd hxfr
    linarith only [hM, hval, hzero]
  have hslope := ball_subset_subgradientImage_of_depth hS hcompact hv hbd hD₀ hdiam hxS
  rw [hval, neg_neg] at hslope
  have hb := (volume : Measure (Space n)).addHaar_ball (0 : Space n) (div_nonneg hM.le hD₀.le)
  rw [finrank_euclideanSpace, Fintype.card_fin] at hb
  have hunit : volume (ball (0 : Space n) 1) ≠ ∞ := measure_ball_lt_top.ne
  rw [← ENNReal.ofReal_toReal hunit, ← ENNReal.ofReal_mul (by positivity), div_pow] at hb
  have hreal : M ^ n / D₀ ^ n * (volume (ball (0 : Space n) 1)).toReal =
      (volume (ball (0 : Space n) 1)).toReal / D₀ ^ n * M ^ n := by ring
  rw [hreal] at hb
  rw [← hb]
  exact measure_mono hslope

private theorem det_id_add_smulRight (f : Space n →ₗ[ℝ] ℝ) (x : Space n) :
    LinearMap.det (LinearMap.id + f.smulRight x) = 1 + f x := by
  classical
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_id, LinearMap.toMatrix_smulRight,
    Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow]
  congr 1
  calc
    _ = ∑ i, f (b.repr x i • b i) := by
      simp only [dotProduct, Function.comp_apply, map_smul, smul_eq_mul, mul_comm]
    _ = f x := by rw [← map_sum, b.sum_repr]

/-- The support plane at a nearest frontier point gives a unit direction
with supporting slack bounded by the distance to the frontier. -/
theorem exists_unit_support_of_nearest_frontier [NeZero n] (hS : IsOpen S)
    (hconv : Convex ℝ S) (hcompact : IsCompact (closure S))
    {x : Space n} (hx : x ∈ S) :
    ∃ e : Space n, ‖e‖ = 1 ∧ ∀ z ∈ closure S,
      ⟪e, z - x⟫_ℝ ≤ infDist x (frontier S) := by
  have hne : S ≠ univ := MongeAmpere.ne_univ_of_isBounded (hcompact.isBounded.subset subset_closure)
  let d := infDist x (frontier S)
  have hd : 0 < d := MongeAmpere.infDist_frontier_pos hS hne hx
  obtain ⟨y, hy, hdist⟩ := MongeAmpere.exists_mem_frontier_dist_eq_infDist hne hx
  have hnorm : ‖y - x‖ = d := by rw [← dist_eq_norm, dist_comm, hdist]
  let e := d⁻¹ • (y - x)
  refine ⟨e, ?_, ?_⟩
  · dsimp only [e]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), hnorm, inv_mul_cancel₀ hd.ne']
  · have hcont : Continuous fun z : Space n ↦ ⟪e, z - x⟫_ℝ :=
      continuous_const.inner (continuous_id.sub continuous_const)
    apply (isClosed_le hcont continuous_const).closure_subset_iff.mpr
    intro z hz
    have hneg := MongeAmpere.inner_sub_sub_neg_of_dist_eq_infDist_frontier hS hconv hx hy hdist z hz
    have h0 : ⟪y - x, z - y⟫_ℝ ≤ 0 := by
      rw [real_inner_comm]
      exact hneg.le
    have heq : z - x = (z - y) + (y - x) := by abel
    change ⟪e, z - x⟫_ℝ ≤ d
    dsimp only [e]
    rw [heq, real_inner_smul_left, inner_add_right, real_inner_self_eq_norm_sq, hnorm]
    calc
      d⁻¹ * (⟪y - x, z - y⟫_ℝ + d ^ 2) ≤ d⁻¹ * d ^ 2 := by gcongr; linarith only [h0]
      _ = d := by field_simp

/-- An ellipsoid of supporting slopes is obtained by stretching a small
slope ball in the direction of a nearest boundary point. -/
theorem stretched_slope_ball_volume_le [NeZero n] (hS : IsOpen S)
    (hconv : Convex ℝ S) (hcompact : IsCompact (closure S)) (hv : ContinuousOn v (closure S))
    (hbd : EqOn v (fun _ ↦ 0) (frontier S)) {D₀ : ℝ} (hD₀ : 0 < D₀)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D₀)
    {x : Space n} (hx : x ∈ S) (hdepth : v x < 0) :
    ENNReal.ofReal (D₀ / infDist x (frontier S)) *
      volume (ball (0 : Space n) (-v x / (8 * D₀))) ≤ volume (subgradientImage S v S) := by
  have hne : S ≠ univ := MongeAmpere.ne_univ_of_isBounded (hcompact.isBounded.subset subset_closure)
  let d := infDist x (frontier S)
  have hd : 0 < d := MongeAmpere.infDist_frontier_pos hS hne hx
  obtain ⟨y, hy, hdist⟩ := MongeAmpere.exists_mem_frontier_dist_eq_infDist hne hx
  have hdD : d ≤ D₀ := by
    change infDist x (frontier S) ≤ D₀
    rw [← hdist]
    exact dist_le_of_mem_closure hdiam (subset_closure hx) (frontier_subset_closure hy)
  obtain ⟨e, he, hplane⟩ := exists_unit_support_of_nearest_frontier hS hconv hcompact hx
  let r := -v x / (8 * D₀)
  have hr : 0 < r := div_pos (neg_pos.mpr hdepth) (mul_pos (by norm_num) hD₀)
  let k := D₀ / d - 1
  have hk : 0 ≤ k := sub_nonneg.mpr ((le_div_iff₀ hd).mpr (by simpa only [one_mul] using hdD))
  let f : Space n →ₗ[ℝ] ℝ := (InnerProductSpace.toDual ℝ (Space n) e).toLinearMap
  let T : Space n →ₗ[ℝ] Space n := LinearMap.id + f.smulRight (k • e)
  have hdet : LinearMap.det T = D₀ / d := by
    dsimp only [T]
    rw [det_id_add_smulRight]
    change 1 + ⟪e, k • e⟫_ℝ = D₀ / d
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    dsimp only [k]
    ring
  have hsub : T '' ball ((2 * r) • e) r ⊆ subgradientImage S v S := by
    rintro _ ⟨q, hq, rfl⟩
    have hclose : ‖q - (2 * r) • e‖ < r := by
      rw [← dist_eq_norm]
      exact hq
    have hcenter : ‖(2 * r) • e‖ = 2 * r := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), he, mul_one]
    have hqnorm : ‖q‖ < 3 * r := by
      have htri := norm_add_le (q - (2 * r) • e) ((2 * r) • e)
      rw [sub_add_cancel] at htri
      linarith only [htri, hclose, hcenter]
    have heq : ⟪e, (2 * r) • e⟫_ℝ = 2 * r := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    have hl : 0 ≤ ⟪e, q⟫_ℝ := by
      have hh := abs_real_inner_le_norm e (q - (2 * r) • e)
      rw [inner_sub_right, heq, he, one_mul] at hh
      linarith only [(abs_le.mp hh).1, hclose, hr]
    have hu : ⟪e, q⟫_ℝ ≤ 3 * r := by
      have hh := real_inner_le_norm e q
      rw [he, one_mul] at hh
      exact hh.trans hqnorm.le
    apply mem_subgradientImage_of_lt_frontier hS hcompact hv hx
    intro z hz
    have hz0 : v z = 0 := hbd hz
    have hzn : ‖z - x‖ ≤ D₀ := by
      rw [← dist_eq_norm]
      exact dist_le_of_mem_closure hdiam (frontier_subset_closure hz) (subset_closure hx)
    have h1 : ⟪q, z - x⟫_ℝ ≤ (3 * r) * D₀ :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul hqnorm.le hzn (norm_nonneg _) (by positivity))
    have h2 : ⟪e, q⟫_ℝ * k * ⟪e, z - x⟫_ℝ ≤ (3 * r) * D₀ := by
      calc
        _ ≤ ⟪e, q⟫_ℝ * k * d :=
          mul_le_mul_of_nonneg_left (hplane z (frontier_subset_closure hz)) (mul_nonneg hl hk)
        _ = ⟪e, q⟫_ℝ * (D₀ - d) := by
          have hkd : k * d = D₀ - d := by dsimp only [k]; field_simp
          rw [mul_assoc, hkd]
        _ ≤ (3 * r) * D₀ := mul_le_mul hu (sub_le_self _ hd.le)
          (sub_nonneg.mpr hdD) (by positivity)
    have hinner : ⟪T q, z - x⟫_ℝ ≤ 6 * r * D₀ := by
      change ⟪q + ⟪e, q⟫_ℝ • (k • e), z - x⟫_ℝ ≤ _
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      linarith only [h1, h2]
    have hscale : 8 * r * D₀ = -v x := by dsimp only [r]; field_simp
    have hpos : 0 < r * D₀ := mul_pos hr hD₀
    linarith only [hz0, hinner, hscale, hpos]
  have hvol := (volume : Measure (Space n)).addHaar_image_linearMap T (ball ((2 * r) • e) r)
  rw [hdet, abs_of_pos (div_pos hD₀ hd),
    (volume : Measure (Space n)).addHaar_ball_center] at hvol
  change ENNReal.ofReal (D₀ / d) * volume (ball (0 : Space n) r) ≤ _
  rw [← hvol]
  exact measure_mono hsub

/-- The centroid has an interior ball controlled by the volume fraction
of a concentric half-ball in a given interior unit ball. -/
theorem ball_centroid_subset_of_unitBall [NeZero n] (hS : IsOpen S)
    (hconv : Convex ℝ S) (hcompact : IsCompact (closure S))
    {z : Space n} (hz : ball z 1 ⊆ S)
    {ρ : ℝ}
    (hsize : 2 * ρ * (volume S).toReal ≤ (volume (ball z (1 / 2 : ℝ))).toReal) :
    ball (((volume S).toReal)⁻¹ • (∫ x in S, x ∂volume)) ρ ⊆ S := by
  let B := ball z (1 / 2 : ℝ)
  let m := (volume S).toReal
  let mB := (volume B).toReal
  let b : Space n := m⁻¹ • (∫ x in S, x ∂volume)
  have hBS : B ⊆ S := (ball_subset_ball (by norm_num)).trans hz
  have hBpos : 0 < volume B := measure_ball_pos volume z (by norm_num)
  have hBfin : volume B ≠ ∞ := measure_ball_lt_top.ne
  have hMB : 0 < mB := ENNReal.toReal_pos hBpos.ne' hBfin
  have hSpos : 0 < volume S := hBpos.trans_le (measure_mono hBS)
  have hSfin : volume S ≠ ∞ := ((measure_mono subset_closure).trans_lt
    (hcompact.measure_lt_top (μ := (volume : Measure (Space n))))).ne
  have hm : 0 < m := ENNReal.toReal_pos hSpos.ne' hSfin
  have hball : ball b ρ ⊆ closure S := by
    intro y hy
    let w : Space n := (m / mB) • (y - b)
    have hw : ‖w‖ ≤ 1 / 2 := by
      have hy' : ‖y - b‖ < ρ := by rw [← dist_eq_norm]; exact hy
      dsimp only [w]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hm.le hMB.le), div_mul_eq_mul_div,
        div_le_iff₀ hMB]
      have hyy := mul_le_mul_of_nonneg_left hy'.le hm.le
      change 2 * ρ * m ≤ mB at hsize
      linarith only [hsize, hyy]
    let f : Space n → Space n := fun x ↦ x + B.indicator (fun _ ↦ w) x
    have hmap : ∀ᵐ x ∂(volume : Measure (Space n)).restrict S, f x ∈ S := by
      have hae := ae_restrict_mem hS.measurableSet (μ := (volume : Measure (Space n)))
      filter_upwards [hae] with x hx
      by_cases hxB : x ∈ B
      · dsimp only [f]
        rw [indicator_of_mem hxB]
        apply hz
        have hxB' : ‖x - z‖ < 1 / 2 := by rw [← dist_eq_norm]; exact hxB
        rw [mem_ball, dist_eq_norm, show x + w - z = x - z + w by abel]
        exact (norm_add_le _ _).trans_lt (by linarith only [hxB', hw])
      · simpa only [f, indicator_of_notMem hxB, add_zero] using hx
    have hid : IntegrableOn (fun x : Space n ↦ x) S volume :=
      (continuous_id.continuousOn.integrableOn_compact hcompact).mono_set subset_closure
    have hind : IntegrableOn (B.indicator (fun _ ↦ w)) S volume :=
      (integrableOn_const hSfin).indicator measurableSet_ball
    have havg := hconv.set_average_mem_closure hSpos.ne' hSfin hmap (hid.add hind)
    have hind_eval : ∫ x in S, B.indicator (fun _ ↦ w) x ∂volume = mB • w := by
      rw [integral_indicator_const _ measurableSet_ball,
        measureReal_restrict_apply measurableSet_ball, inter_eq_left.mpr hBS]
      rfl
    rw [setAverage_eq] at havg
    change m⁻¹ • (∫ x in S, x + B.indicator (fun _ ↦ w) x ∂volume) ∈ closure S at havg
    rw [integral_add hid hind, hind_eval, smul_add] at havg
    have hwscale : m⁻¹ • (mB • w) = y - b := by
      dsimp only [w]
      rw [smul_smul, smul_smul]
      have hcoef : m⁻¹ * mB * (m / mB) = 1 := by field_simp
      rw [hcoef, one_smul]
    rw [hwscale] at havg
    change b + (y - b) ∈ closure S at havg
    rwa [add_sub_cancel] at havg
  have hin : (interior S).Nonempty := by
    rw [hS.interior_eq]
    exact ⟨z, hz (mem_ball_self zero_lt_one)⟩
  exact (interior_maximal hball isOpen_ball).trans (by
    rw [hconv.interior_closure_eq_interior_of_nonempty_interior hin, hS.interior_eq])

/-- The contracted section has a uniform closed interior ball at each
one of its points, provided the centroid has an interior ball. -/
theorem closedBall_subset_of_mem_centroidContraction (hconv : Convex ℝ S)
    {a ρ : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hρ : 0 < ρ)
    (hball : ball (((volume S).toReal)⁻¹ • (∫ x in S, x ∂volume)) ρ ⊆ S)
    {x : Space n} (hx : x ∈ centroidContraction S a) :
    closedBall x ((1 - a) * ρ / 2) ⊆ S := by
  let b : Space n := ((volume S).toReal)⁻¹ • (∫ x in S, x ∂volume)
  change x ∈ (fun z ↦ b + a • (z - b)) '' S at hx
  obtain ⟨z, hz, hzx⟩ := hx
  intro y hy
  let w := b + (1 - a)⁻¹ • (y - x)
  have hw : w ∈ S := by
    apply hball
    change w ∈ ball b ρ
    rw [mem_ball, dist_eq_norm]
    dsimp only [w]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sub_pos.mpr ha₁).le),
      ← div_eq_inv_mul, div_lt_iff₀ (sub_pos.mpr ha₁)]
    have hh : ‖y - x‖ ≤ (1 - a) * ρ / 2 := by rwa [← dist_eq_norm]
    have hp : 0 < (1 - a) * ρ := mul_pos (sub_pos.mpr ha₁) hρ
    linarith only [hh, hp]
  have hy_eq : (1 - a) • w + a • z = y := by
    have hscale : (1 - a) • (1 - a)⁻¹ • (y - x) = y - x := by
      rw [smul_smul, mul_inv_cancel₀ (sub_pos.mpr ha₁).ne', one_smul]
    change b + a • (z - b) = x at hzx
    dsimp only [w]
    rw [smul_add, hscale, ← hzx]
    module
  rw [← hy_eq]
  exact hconv hw hz (sub_nonneg.mpr ha₁.le) ha₀.le (by ring)

/-- Mass on the contracted section is bounded using the interior slope test;
the doubling premise then bounds the total mass. -/
theorem upper_mass_of_centroid_radius [NeZero n] {a δ ρ M : ℝ}
    (hconv : Convex ℝ S) (ha₀ : 0 < a) (ha₁ : a < 1) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hM : 0 < M)
    (hball : ball (((volume S).toReal)⁻¹ • (∫ x in S, x ∂volume)) ρ ⊆ S)
    (hlower : ∀ x ∈ S, -M ≤ v x) (hupper : ∀ x ∈ S, v x ≤ 0)
    (hmass : ENNReal.ofReal δ * volume (subgradientImage S v S) ≤
      volume (subgradientImage S v (centroidContraction S a))) :
    volume (subgradientImage S v S) ≤
      ENNReal.ofReal ((((volume (ball (0 : Space n) 1)).toReal /
        (((1 - a) * ρ / 2) ^ n * δ))) * M ^ n) := by
  let r := (1 - a) * ρ / 2
  let U := (volume (ball (0 : Space n) 1)).toReal
  have hr : 0 < r := div_pos (mul_pos (sub_pos.mpr ha₁) hρ) (by norm_num)
  have hsub := subgradientImage_subset_closedBall_of_interior_radius hr hM.le
    (fun x hx ↦ closedBall_subset_of_mem_centroidContraction hconv ha₀ ha₁ hρ hball hx.1)
    hlower hupper
  have hvol : volume (closedBall (0 : Space n) (M / r)) =
      ENNReal.ofReal ((M / r) ^ n * U) := by
    rw [Measure.addHaar_closedBall _ _ (div_nonneg hM.le hr.le),
      finrank_euclideanSpace, Fintype.card_fin, ENNReal.ofReal_mul (by positivity)]
    rw [ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have htotal := (hmass.trans (measure_mono hsub))
  rw [hvol] at htotal
  have hfin : volume (subgradientImage S v S) ≠ ∞ := by
    intro htop
    have hfactor : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.mpr hδ).ne'
    rw [htop, ENNReal.mul_top hfactor] at htotal
    exact ENNReal.ofReal_ne_top (top_le_iff.mp htotal)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htotal
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le,
    ENNReal.toReal_ofReal (by positivity)] at hreal
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  change (volume (subgradientImage S v S)).toReal ≤ U / (r ^ n * δ) * M ^ n
  have heq : U / (r ^ n * δ) * M ^ n = ((M / r) ^ n * U) / δ := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [heq, le_div_iff₀ hδ, mul_comm]
  exact hreal

/-- Boundary and mass estimates for an open convex section with zero
boundary values and the mass fraction from Lemma 1. -/
theorem Proofs.exists_volume_subgradientImage_bounds_of_centroid_mass {n : ℕ} [NeZero n]
    {D₀ a δ : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < 1) (hδ₀ : 0 < δ) (_hδ₁ : δ < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (S : Set (Space n)) (v : Space n → ℝ) (M : ℝ),
        IsOpen S → Convex ℝ S → ConvexOn ℝ (closure S) v → ContinuousOn v (closure S) →
        (∃ z, Metric.ball z 1 ⊆ S) → (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D₀) →
        Set.EqOn v (fun _ ↦ 0) (frontier S) →
        0 < M → IsLeast (v '' closure S) (-M) →
        let mass := volume (subgradientImage S v S)
        ENNReal.ofReal δ * mass ≤ volume (subgradientImage S v (centroidContraction S a)) →
        ENNReal.ofReal (c * M ^ n) ≤ mass ∧ mass ≤ ENNReal.ofReal (C * M ^ n) ∧
          ∀ x ∈ S, |v x| ≤ C * M * (Metric.infDist x (frontier S)) ^ (1 / (n : ℝ)) := by
  let D := max 1 D₀
  let U := (volume (ball (0 : Space n) 1)).toReal
  let V := (volume (closedBall (0 : Space n) D)).toReal
  let H := (volume (ball (0 : Space n) (1 / 2 : ℝ))).toReal
  let ρ := H / (2 * V)
  let r := (1 - a) * ρ / 2
  let Cmass := U / (r ^ n * δ)
  let B := (8 * D) ^ n * Cmass / (D * U)
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have hU : 0 < U := ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne'
    measure_ball_lt_top.ne
  have hV : 0 < V := ENNReal.toReal_pos (measure_closedBall_pos volume _ hD).ne'
    measure_closedBall_lt_top.ne
  have hH : 0 < H := ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num)).ne'
    measure_ball_lt_top.ne
  have hρ : 0 < ρ := div_pos hH (mul_pos (by norm_num) hV)
  have hr : 0 < r := div_pos (mul_pos (sub_pos.mpr ha₁) hρ) (by norm_num)
  have hCm : 0 < Cmass := div_pos hU (mul_pos (pow_pos hr _) hδ₀)
  have hB : 0 < B := div_pos (mul_pos (pow_pos (mul_pos (by norm_num) hD) _) hCm) (mul_pos hD hU)
  let C := max Cmass (B ^ (1 / (n : ℝ)))
  refine ⟨U / D ^ n, C, div_pos hU (pow_pos hD _), hCm.trans_le (le_max_left _ _), ?_⟩
  intro S v M hS hconv hv hcont hin hdiam hbd hM hmin mass hmass
  obtain ⟨z, hz⟩ := hin
  have hzS : z ∈ S := hz (mem_ball_self zero_lt_one)
  have hdiamD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D :=
    fun x hx y hy ↦ (hdiam x hx y hy).trans (le_max_right _ _)
  have hcompact := isCompact_closure_of_section_diameter ⟨z, hzS⟩ hdiamD
  have hclosure : frontier (closure S) = frontier S := by
    have hint : (interior S).Nonempty := by rw [hS.interior_eq]; exact ⟨z, hzS⟩
    rw [isClosed_closure.frontier_eq, hconv.interior_closure_eq_interior_of_nonempty_interior hint,
      hS.interior_eq, hS.frontier_eq]
  have hnonpos := MongeAmpere.convexOn_nonpos_of_frontier_nonpos hcompact hv
    (fun x hx ↦ (show v x = 0 from hbd (hclosure ▸ hx)).le)
  have hlower : ∀ x ∈ S, -M ≤ v x := fun x hx ↦ hmin.2 (mem_image_of_mem _ (subset_closure hx))
  have hmeasure : (volume S).toReal ≤ V := by
    have hvol := measure_mono (μ := (volume : Measure (Space n)))
      (show S ⊆ closedBall z D from fun x hx ↦ hdiamD x hx z hzS)
    rw [Measure.addHaar_closedBall_center] at hvol
    exact ENNReal.toReal_mono measure_closedBall_lt_top.ne hvol
  have hcentroid : ball (((volume S).toReal)⁻¹ • (∫ x in S, x ∂volume)) ρ ⊆ S := by
    apply ball_centroid_subset_of_unitBall hS hconv hcompact hz
    rw [Measure.addHaar_ball_center]
    calc
      _ ≤ 2 * ρ * V := mul_le_mul_of_nonneg_left hmeasure (by positivity)
      _ = H := by dsimp only [ρ]; field_simp
  have hupperMass : mass ≤ ENNReal.ofReal (Cmass * M ^ n) :=
    upper_mass_of_centroid_radius hconv ha₀ ha₁ hρ hδ₀ hM hcentroid hlower
      (fun x hx ↦ hnonpos x (subset_closure hx)) hmass
  refine ⟨lower_mass_of_depth_minimum hD hS hcompact hcont hdiamD hbd hM hmin,
    hupperMass.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (pow_nonneg hM.le _))), ?_⟩
  intro x hx
  let d := infDist x (frontier S)
  have hne : S ≠ univ := MongeAmpere.ne_univ_of_isBounded (hcompact.isBounded.subset subset_closure)
  have hd : 0 < d := MongeAmpere.infDist_frontier_pos hS hne hx
  have hnonposx := hnonpos x (subset_closure hx)
  rcases hnonposx.lt_or_eq with hdepth | heq
  · let h := -v x
    have hh : 0 < h := neg_pos.mpr hdepth
    have hell := stretched_slope_ball_volume_le hS hconv hcompact hcont hbd hD hdiamD hx hdepth
    have hbell : volume (ball (0 : Space n) (h / (8 * D))) =
        ENNReal.ofReal ((h / (8 * D)) ^ n * U) := by
      rw [Measure.addHaar_ball _ _ (by positivity), finrank_euclideanSpace, Fintype.card_fin,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    change ENNReal.ofReal (D / d) * volume (ball (0 : Space n) (h / (8 * D))) ≤ mass at hell
    rw [hbell, ← ENNReal.ofReal_mul (by positivity)] at hell
    have hraw : D / d * ((h / (8 * D)) ^ n * U) ≤ Cmass * M ^ n :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hell.trans hupperMass)
    have hcalc : D / d * ((h / (8 * D)) ^ n * U) =
        h ^ n * (D * U) / (d * (8 * D) ^ n) := by
      rw [div_pow]
      have hneD : (8 * D) ^ n ≠ 0 := (pow_pos (mul_pos (by norm_num) hD) _).ne'
      generalize (8 * D) ^ n = A at hneD ⊢
      field_simp
    rw [hcalc, div_le_iff₀ (mul_pos hd (by positivity))] at hraw
    have hpower : h ^ n ≤ B * M ^ n * d := calc
      h ^ n ≤ Cmass * M ^ n * (d * (8 * D) ^ n) / (D * U) :=
        (le_div_iff₀ (mul_pos hD hU)).mpr hraw
      _ = B * M ^ n * d := by dsimp only [B]; ring
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    have hmul : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp
    have hroot (t : ℝ) (ht : 0 ≤ t) : (t ^ n) ^ (1 / (n : ℝ)) = t := by
      rw [← Real.rpow_natCast_mul ht, hmul, Real.rpow_one]
    have hres := Real.rpow_le_rpow (pow_nonneg hh.le _) hpower (by positivity : 0 ≤ 1 / (n : ℝ))
    rw [hroot h hh.le, Real.mul_rpow (by positivity) hd.le,
      Real.mul_rpow hB.le (pow_nonneg hM.le _), hroot M hM.le] at hres
    rw [abs_of_neg hdepth]
    exact hres.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hM.le) (Real.rpow_nonneg hd.le _))
  · rw [heq, abs_zero]
    exact mul_nonneg (mul_nonneg (hCm.trans_le (le_max_left _ _)).le hM.le)
      (Real.rpow_nonneg hd.le _)

end MongeAmpere
