/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Section.SmallInteriorSections
public import MongeAmpere.Compat.DensityOfMeasureBounds
public import MongeAmpere.Compat.Convexity
public import MongeAmpere.Compat.Section
public import MongeAmpere.Statements.InteriorC1Alpha.ExistsHolderGradientBoundOfHasSectionDoubling
public import MongeAmpere.Statements.InteriorC1Alpha.ExistsHolderOnWithGradientOfDensityBounds
public import Mathlib.Analysis.Convex.Continuous

/-!
# Interior `C^{1,β}` estimate (Figalli, Theorem 4.20) from the `MongeAmpere` library

Adapter for `exists_interior_c1Alpha_bound`. Let `B₁ ⊆ G ⊆ B_D` be open and convex, `V` convex and
`C²` on `G`, continuous on `Ḡ`, `V = 0` on `∂G`, `λ ≤ det D²V ≤ Λ`.

* `neg_le_of_det_le`: `V ≥ -(Λ + 1) D² / 2` on `G`, by comparison (library Lemma B (a),
  `MongeAmpere.le_of_detHessianLE`) with the paraboloid `(Λ + 1)/2 (|y|² - D²)`; with `V ≤ 0`
  this bounds `|V|` and, by Mathlib's `ConvexOn.lipschitzOnWith_of_abs_le`, gives a Lipschitz
  constant `L` of `V` on `B_{3/4}` depending only on `d, Λ, D`.
* `lt_of_mem_sphere`: for `x ∈ B_{1/2}` and `|y - x| = 1/4`,
  `V y - V x - ⟪∇V x, y - x⟫ ≥ t_g`, where `t_g` is the uniform height
  (`exists_section_subset_closedBall`: `S_{t_g}(V, x) ⊆ B̄_{1/4}(x)`); the section is open, so a
  point of height `< t_g` on the sphere would give one just outside `B̄_{1/4}(x)`.
* `holder_pos`, `holder`: the library's quantitative Hölder gradient estimate
  (`exists_holder_gradient_bound_of_hasSectionDoubling`, with doubling constant `A = 2^d Λ / λ` from
  `exists_holderOnWith_gradient_of_density_bounds`) on `D = G`, `K = {x}`, `r = 1/4`,
  `t₀ = t_g / 2`; strict convexity from bridge B6; `β = a / (1 - a) < 1` since `γ > 2^{-1/2}`.
-/

public section

open Set Metric
open scoped InnerProductSpace Gradient NNReal

namespace MongeAmpere.InteriorC1Alpha

open MongeAmpere.Compat MongeAmpere.NormalizedDomain

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Lower bound by comparison with a paraboloid: `-(Λ + 1) D² / 2 ≤ V` on `G`. -/
theorem neg_le_of_det_le (hd : 0 < d) {Λ D : ℝ} (hΛ : 0 < Λ) {G : Set E} {V : E → ℝ}
    (hGo : IsOpen G) (hGc : Convex ℝ G) (hGD : G ⊆ ball 0 D) (hV : ConvexOn ℝ G V)
    (hV2 : ContDiffOn ℝ 2 V G) (hVc : ContinuousOn V (closure G))
    (hfr : ∀ y ∈ frontier G, V y = 0) (hdet : ∀ y ∈ G, (hessianMatrix V y).det ≤ Λ) :
    ∀ y ∈ G, -((Λ + 1) / 2 * D ^ 2) ≤ V y := by
  have : NeZero d := ⟨hd.ne'⟩
  have hGb : Bornology.IsBounded G := isBounded_ball.subset hGD
  set k : ℝ := Λ + 1 with hkdef
  have hk : Λ < k ^ d := by
    have : k ≤ k ^ d := le_self_pow₀ (by linarith) hd.ne'
    linarith
  have hLE := detHessianLE_of_det_hessianMatrix_le hGo hGc hV hV2 hΛ hdet
  have hq : ContDiff ℝ 2 (fun y : E => k / 2 * ‖y - 0‖ ^ 2 + ⟪(0 : E), y⟫_ℝ + -(k / 2 * D ^ 2)) :=
    MongeAmpere.contDiff_quadratic k _ 0 0
  have key := MongeAmpere.le_of_detHessianLE hGo hGb hVc hq.continuous.continuousOn
    hq.contDiffOn hLE
    (fun y _ v => by
      rw [MongeAmpere.hessian_quadratic]
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
      positivity)
    (fun y _ => by rw [MongeAmpere.det_hessian_quadratic]; exact hk)
    (fun y hy => by
      have hyc : y ∈ closedBall (0 : E) D :=
        (closure_mono hGD).trans closure_ball_subset_closedBall hy.1
      have hyn : ‖y‖ ≤ D := mem_closedBall_zero_iff.1 hyc
      have hy2 : ‖y‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyn 2
      rw [hfr y hy]
      simp only [sub_zero, inner_zero_left, add_zero]
      nlinarith)
  intro y hy
  have h := key y hy
  simp only [sub_zero, inner_zero_left, add_zero] at h
  have : 0 ≤ k / 2 * ‖y‖ ^ 2 := by positivity
  linarith

/-- Uniform strict convexity at distance `1/4`: on the sphere `|y - x| = 1/4` around a point
`x ∈ B_{1/2}`, `V y - V x - ⟪∇V x, y - x⟫ ≥ t` whenever `S_t(V, x) ⊆ B̄_{1/4}(x)`. -/
theorem le_of_mem_sphere {G : Set E} {V : E → ℝ} (hGo : IsOpen G) (hB : ball 0 1 ⊆ G)
    (hV2 : ContDiffOn ℝ 2 V G) {x : E} (hx : x ∈ ball (0 : E) (1 / 2)) {t : ℝ}
    (hS : mongeAmpereSection G V x t ⊆ closedBall x (1 / 4)) {y : E}
    (hy : y ∈ sphere x (1 / 4)) : t ≤ V y - V x - ⟪∇ V x, y - x⟫_ℝ := by
  by_contra hlt
  rw [not_le] at hlt
  have hxn : ‖x‖ < 1 / 2 := mem_ball_zero_iff.1 hx
  have hyx : ‖y - x‖ = 1 / 4 := by rw [← dist_eq_norm]; exact mem_sphere.1 hy
  set φ : E → ℝ := fun z => V z - V x - ⟪∇ V x, z - x⟫_ℝ with hφdef
  have hφc : ContinuousOn φ G :=
    ((hV2.continuousOn.sub continuousOn_const).sub (by fun_prop))
  have hO : IsOpen (G ∩ φ ⁻¹' Iio t) := hφc.isOpen_inter_preimage hGo isOpen_Iio
  have hyG : y ∈ G := hB (mem_ball_zero_iff.2 (by
    calc ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      _ < 1 := by rw [hyx]; linarith))
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO y ⟨hyG, hlt⟩
  set y' : E := x + (1 + ε) • (y - x) with hy'def
  have hy'y : dist y' y < ε := by
    have : y' - y = ε • (y - x) := by
      rw [hy'def, add_smul, one_smul]; abel
    rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs, abs_of_pos hε, hyx]
    linarith
  obtain ⟨hy'G, hy'φ⟩ := hεO (mem_ball.2 hy'y)
  have hmem : y' ∈ mongeAmpereSection G V x t := by
    refine ⟨hy'G, ?_⟩
    have h : φ y' < t := hy'φ
    rw [fderiv_apply_eq_inner_gradient]
    simp only [hφdef] at h
    linarith
  have h1 := mem_closedBall.1 (hS hmem)
  have h2 : dist y' x = (1 + ε) / 4 := by
    rw [dist_eq_norm, hy'def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by linarith), hyx]
    ring
  rw [h2] at h1
  linarith

/-- **Interior `C^{1,β}` estimate on normalized domains**, `d ≥ 1`. -/
theorem holder_pos (hd : 0 < d) {lam Λ D : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    ∃ β r₀ C : ℝ, β ∈ Ioo 0 1 ∧ r₀ ∈ Ioc 0 (1 / 4) ∧ 1 ≤ C ∧
      ∀ (G : Set (EuclideanSpace ℝ (Fin d))) (V : EuclideanSpace ℝ (Fin d) → ℝ),
        IsOpen G → Convex ℝ G → Metric.ball 0 1 ⊆ G → G ⊆ Metric.ball 0 D →
        ConvexOn ℝ G V → ContDiffOn ℝ 2 V G → ContinuousOn V (closure G) →
        (∀ y ∈ frontier G, V y = 0) →
        (∀ y ∈ G, lam ≤ (hessianMatrix V y).det ∧ (hessianMatrix V y).det ≤ Λ) →
        ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ∀ y ∈ Metric.ball x r₀,
          0 ≤ V y - (V x + fderiv ℝ V x (y - x)) ∧
            V y - (V x + fderiv ℝ V x (y - x)) ≤ C * ‖y - x‖ ^ (1 + β) := by
  have : NeZero d := ⟨hd.ne'⟩
  have hΛ : 0 < Λ := hlam.trans_le hlamΛ
  set A : ℝ := (2 : ℝ) ^ d * Λ / lam with hAdef
  have hA : 1 ≤ A := by
    rw [hAdef, le_div_iff₀ hlam, one_mul]
    have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    nlinarith
  obtain ⟨γ, hγ1, hγ2, hm⟩ := MongeAmpere.exists_holder_gradient_bound_of_hasSectionDoubling
      (n := d) hA
  obtain ⟨t_g, ⟨ht_g, -⟩, hN2⟩ := exists_section_subset_closedBall hd (D := D) hlam hlamΛ
  set a : ℝ := -Real.log γ / Real.log 2 with hadef
  set β : ℝ := a / (1 - a) with hβdef
  set M : ℝ := (Λ + 1) / 2 * D ^ 2 with hMdef
  set L : ℝ≥0 := max 1 (2 * M / (1 / 4)).toNNReal with hLdef
  set r : ℝ := 1 / 4 with hrdef
  set t₀ : ℝ := t_g / 2 with ht₀def
  set ρ : ℝ := min (r / 2) (t₀ / (4 * (L : ℝ))) with hρdef
  set R₀ : ℝ := ρ / 2 with hR₀def
  set C₀ : ℝ := t₀ / ρ with hC₀def
  set Cnear : ℝ := 4 * C₀ * ((2 : ℝ) ^ (2 - a) / R₀) ^ β with hCneardef
  have hβpos : 0 < β := hm.1
  have hmain : ∀ (D K : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ),
      IsOpen D → D.Nonempty → StrictConvexOn ℝ D u →
      MongeAmpere.HasSectionDoubling D u A → IsCompact K → K ⊆ D →
      (∀ x ∈ K, Metric.closedBall x (2 * r) ⊆ D) →
      (∀ x ∈ K, LipschitzOnWith L u (Metric.closedBall x r)) →
      (∀ x ∈ K, ∀ p : EuclideanSpace ℝ (Fin d),
        (∀ z ∈ D, u x + ⟪p, z - x⟫_ℝ ≤ u z) →
        ∀ y ∈ Metric.sphere x r, t₀ < u y - u x - ⟪p, y - x⟫_ℝ) →
      (∀ x ∈ K, DifferentiableAt ℝ u x) ∧
      (∀ x ∈ K, ∀ y ∈ K, ‖gradient u y - gradient u x‖ ≤
        max Cnear (2 * (L : ℝ) * (2 / R₀) ^ β) * dist y x ^ β) ∧
      (∀ x ∈ K, ∀ y, dist y x ≤ R₀ / 2 →
        |u y - u x - ⟪gradient u x, y - x⟫_ℝ| ≤ Cnear * dist y x ^ (1 + β)) :=
    hm.2 r t₀ L (by norm_num [hrdef]) (by positivity) (le_max_left _ _)
  -- `β < 1`
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγpos : 0 < γ := lt_trans (by positivity) hγ1
  have hlogγ : -(1 / 2) * Real.log 2 < Real.log γ := by
    have h := Real.log_lt_log (by positivity) hγ1
    rwa [Real.log_rpow (by norm_num)] at h
  have ha2 : a < 1 / 2 := by
    rw [hadef, div_lt_iff₀ hlog2]
    linarith
  have hβ1 : β < 1 := by
    rw [hβdef, div_lt_one (by linarith)]
    linarith
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast le_max_left (1 : ℝ≥0) _
  have hρ : 0 < ρ := lt_min (by norm_num [hrdef]) (by positivity)
  have hR₀ : 0 < R₀ := by positivity
  refine ⟨β, min (1 / 4) (R₀ / 2), max 1 Cnear, ⟨hβpos, hβ1⟩,
    ⟨lt_min (by norm_num) (by positivity), min_le_left _ _⟩, le_max_left _ _,
    fun G V hGo hGc hB hGD hV hV2 hVc hfr hdet x hx y hy => ?_⟩
  have hGb : Bornology.IsBounded G := isBounded_ball.subset hGD
  have hxn : ‖x‖ < 1 / 2 := mem_ball_zero_iff.1 hx
  have hxG : x ∈ G := hB (mem_ball_zero_iff.2 (by linarith))
  have hGne : G.Nonempty := ⟨x, hxG⟩
  have hdiff : ∀ z ∈ G, DifferentiableAt ℝ V z := fun z hz =>
    (hV2.differentiableOn (by norm_num)).differentiableAt (hGo.mem_nhds hz)
  -- strict convexity (B6) and doubling
  have hsc : StrictConvexOn ℝ G V := strictConvexOn_of_posDef_hessianMatrix hGo hGc hV2
    fun z hz => posDef_hessianMatrix_of_convexOn_of_det_pos hGo hV hV2 hz
      (hlam.trans_le (hdet z hz).1)
  have hMA : ∀ B ⊆ G, MeasurableSet B →
      ENNReal.ofReal lam * MeasureTheory.volume B ≤
          MeasureTheory.volume (subdifferentialImage G V B) ∧
        MeasureTheory.volume (subdifferentialImage G V B) ≤
          ENNReal.ofReal Λ * MeasureTheory.volume B := fun B hBG hBm =>
    ⟨mAMeasureGE_iff.2 (mAMeasureGE_of_le_det_hessianMatrix hGo hGc hV hV2
        fun z hz => (hdet z hz).1) B hBG hBm,
      mAMeasureLE_iff.2 (mAMeasureLE_of_det_hessianMatrix_le hGo hGc hV hV2
        fun z hz => (hdet z hz).2) B hBG hBm⟩
  obtain ⟨f, hfm, hfb, hfA⟩ := exists_density_of_set_bounds hGo hGne hV hMA
  obtain ⟨β₀, -, hreg⟩ := MongeAmpere.exists_holderOnWith_gradient_of_density_bounds
      (n := d) hlam hlamΛ
  have hdbl : MongeAmpere.HasSectionDoubling G V A :=
    (hreg G V f hGo hGne hV hfm.aemeasurable hfb hfA).1
  -- Lipschitz bound
  have hnonpos : ∀ z ∈ G, V z ≤ 0 := fun z hz =>
    MongeAmpere.nonpos_of_frontier_eq_zero hGb hVc hV hfr z (subset_closure hz)
  have hlow := neg_le_of_det_le hd hΛ hGo hGc hGD hV hV2 hVc hfr fun z hz => (hdet z hz).2
  have hlip0 : LipschitzOnWith (2 * M / (1 / 4)).toNNReal V (ball (0 : E) (1 - 1 / 4)) :=
    (hV.subset hB (convex_ball 0 1)).lipschitzOnWith_of_abs_le (by norm_num) fun z hz => by
      have hzG : z ∈ G := hB (mem_ball.2 hz)
      rw [abs_le]
      exact ⟨hlow z hzG, (hnonpos z hzG).trans (by positivity)⟩
  have hlip : LipschitzOnWith L V (closedBall x r) :=
    (hlip0.weaken (le_max_right _ _)).mono fun z hz => mem_ball_zero_iff.2 (by
      have hz' : ‖z - x‖ ≤ 1 / 4 := by rw [← dist_eq_norm]; exact mem_closedBall.1 hz
      calc ‖z‖ = ‖(z - x) + x‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
        _ < 1 - 1 / 4 := by linarith)
  have hball2 : closedBall x (2 * r) ⊆ G := fun z hz => hB (mem_ball_zero_iff.2 (by
    have hz' : ‖z - x‖ ≤ 2 * r := by rw [← dist_eq_norm]; exact mem_closedBall.1 hz
    rw [hrdef] at hz'
    calc ‖z‖ = ‖(z - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
      _ < 1 := by linarith))
  -- uniform strict convexity on the sphere of radius `r`
  have hsupp : ∀ p : E, (∀ z ∈ G, V x + ⟪p, z - x⟫_ℝ ≤ V z) →
      ∀ y ∈ sphere x r, t₀ < V y - V x - ⟪p, y - x⟫_ℝ := by
    intro p hp y hy
    have hpg : p = ∇ V x := eq_gradient_of_mem_subdifferential hGo hxG (hdiff x hxG) hp
    subst hpg
    have hS := (hN2 G V hGo hGc hB hGD hV hV2 hVc hfr hdet x hx t_g ht_g le_rfl).1
    have := le_of_mem_sphere hGo hB hV2 hx hS hy
    rw [ht₀def]
    linarith
  obtain ⟨-, -, hnear⟩ := hmain G {x} V hGo hGne hsc hdbl isCompact_singleton
    (singleton_subset_iff.2 hxG) (fun z hz => by rw [mem_singleton_iff.1 hz]; exact hball2)
    (fun z hz => by rw [mem_singleton_iff.1 hz]; exact hlip)
    (fun z hz => by rw [mem_singleton_iff.1 hz]; exact hsupp)
  have hyx : dist y x < min (1 / 4) (R₀ / 2) := mem_ball.1 hy
  have hyG : y ∈ G := hB (mem_ball_zero_iff.2 (by
    have hy' : ‖y - x‖ < 1 / 4 := by
      rw [← dist_eq_norm]; exact hyx.trans_le (min_le_left _ _)
    calc ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      _ < 1 := by linarith))
  have hest := hnear x rfl y (hyx.le.trans (min_le_right _ _))
  rw [fderiv_apply_eq_inner_gradient, ← sub_sub, ← dist_eq_norm]
  refine ⟨?_, (le_abs_self _).trans (hest.trans ?_)⟩
  · have := add_inner_gradient_le_of_convexOn hV hxG hyG (hdiff x hxG)
    linarith
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)

/-- Figalli, Theorem 4.20 (interior `C^{1,β}` estimate on normalized domains), the statement
of `exists_interior_c1Alpha_bound`. For `d = 0` the space is a point, so `y = x` and both sides
vanish. -/
theorem holder {d : ℕ} {lam Λ D : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    ∃ β r₀ C : ℝ, β ∈ Ioo 0 1 ∧ r₀ ∈ Ioc 0 (1 / 4) ∧ 1 ≤ C ∧
      ∀ (G : Set (EuclideanSpace ℝ (Fin d))) (V : EuclideanSpace ℝ (Fin d) → ℝ),
        IsOpen G → Convex ℝ G → Metric.ball 0 1 ⊆ G → G ⊆ Metric.ball 0 D →
        ConvexOn ℝ G V → ContDiffOn ℝ 2 V G → ContinuousOn V (closure G) →
        (∀ y ∈ frontier G, V y = 0) →
        (∀ y ∈ G, lam ≤ (hessianMatrix V y).det ∧ (hessianMatrix V y).det ≤ Λ) →
        ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ∀ y ∈ Metric.ball x r₀,
          0 ≤ V y - (V x + fderiv ℝ V x (y - x)) ∧
            V y - (V x + fderiv ℝ V x (y - x)) ≤ C * ‖y - x‖ ^ (1 + β) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1 / 2, 1 / 4, 1, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, le_rfl⟩, le_rfl,
      fun G V _ _ _ _ _ _ _ _ _ x _ y _ => ?_⟩
    have hyx : y = x := Subsingleton.elim _ _
    subst hyx
    simp only [sub_self, map_zero, add_zero, le_refl, norm_zero, true_and]
    rw [Real.zero_rpow (by norm_num), mul_zero]
  · exact holder_pos hd hlam hlamΛ

end MongeAmpere.InteriorC1Alpha

end
