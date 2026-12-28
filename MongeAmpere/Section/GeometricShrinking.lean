/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Section.NormalizedBoundaryEstimate
public import MongeAmpere.Section.SmallInteriorSections

/-!
# Geometric shrinking of sections (Gutiérrez, Theorem 3.3.8) from the `MongeAmpere` library

Adapter for `exists_section_half_subset_homothety_image`.

(a) `S̄_t(V, x) ⊆ G` for `x ∈ B_{1/2}` and `t ≤ t_g`, by uniform smallness
(`exists_section_subset_closedBall`, library Corollary 2(b)).

(b) Shrinking: John-normalize `S = S_t(V, x)` (`Φ`, `U = Φ⁻¹(S) ⊆ B_d`, normalized function `Ŵ`,
N1). For `y ∈ S_{t/2}` and `z = Φ⁻¹(y)`, `Ŵ(z) < -1/2`, while the library's boundary estimate
(`exists_normalized_boundary_estimate`) gives `|Ŵ(z)| ≤ C dist(z, ∂U)^{1/d}`; so
`dist(z, ∂U) > c₀ = (2C)^{-d}`. With `z₀ = Φ⁻¹(x)` and `|z - z₀| < 2d`, the point
`w = z₀ + (1 - δ)⁻¹ (z - z₀)` is within `c₀/2` of `z` when `δ = min(1/2, c₀/(8d))`, hence in `U`
(`ball_subset_of_lt_infDist_frontier`), and `z = z₀ + (1 - δ)(w - z₀)`. Affine maps commute with
homotheties (bridge B7 `apply_homothety`), so `y ∈ x + (1 - δ)(S - x)`.

* `shrinking_pos`: the case `d ≥ 1`; `shrinking`: the statement of
  `exists_section_half_subset_homothety_image`.
-/

public section

open Set Metric

namespace MongeAmpere.SectionShrinking

open MongeAmpere.SectionGeometry MongeAmpere.Compat MongeAmpere.NormalizedDomain

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- If `x ∈ Ω` (open) and `r < dist(x, ∂Ω)`, then `B_r(x) ⊆ Ω`. -/
theorem ball_subset_of_lt_infDist_frontier {Ω : Set E} (hΩ : IsOpen Ω) {x : E} (hx : x ∈ Ω)
    {r : ℝ} (hr : r < infDist x (frontier Ω)) : ball x r ⊆ Ω := by
  rcases le_or_gt r 0 with hr0 | hr0
  · rw [ball_eq_empty.2 hr0]; exact empty_subset _
  have hdisj : Disjoint Ω (closure Ω)ᶜ := disjoint_compl_right.mono_right
    (compl_subset_compl.2 subset_closure)
  refine (convex_ball x r).isPreconnected.subset_left_of_subset_union hΩ
    isClosed_closure.isOpen_compl hdisj (fun y hy => ?_) ⟨x, mem_ball_self hr0, hx⟩
  have hyf : y ∉ frontier Ω := notMem_of_dist_lt_infDist ((mem_ball'.1 hy).trans hr)
  by_cases hyc : y ∈ closure Ω
  · left
    by_contra hyΩ
    exact hyf ⟨hyc, by rwa [hΩ.interior_eq]⟩
  · exact Or.inr hyc

/-- If `x ∈ Ω` (open) and `dist(y, x) < dist(x, ∂Ω)`, then `y ∈ Ω`. -/
theorem mem_of_dist_lt_infDist_frontier {Ω : Set E} (hΩ : IsOpen Ω) {x y : E} (hx : x ∈ Ω)
    (hy : dist y x < infDist x (frontier Ω)) : y ∈ Ω :=
  ball_subset_of_lt_infDist_frontier hΩ hx (r := (dist y x + infDist x (frontier Ω)) / 2)
    (by linarith) (mem_ball.2 (by linarith))

/-- **Geometric shrinking of sections**, `d ≥ 1`. -/
theorem shrinking_pos (hd : 0 < d) {lam Λ D : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    ∃ δ t_g : ℝ, δ ∈ Ioo 0 1 ∧ t_g ∈ Ioc 0 1 ∧
      ∀ (G : Set (EuclideanSpace ℝ (Fin d))) (V : EuclideanSpace ℝ (Fin d) → ℝ),
        IsOpen G → Convex ℝ G → Metric.ball 0 1 ⊆ G → G ⊆ Metric.ball 0 D →
        ConvexOn ℝ G V → ContDiffOn ℝ 2 V G → ContinuousOn V (closure G) →
        (∀ y ∈ frontier G, V y = 0) →
        (∀ y ∈ G, lam ≤ (hessianMatrix V y).det ∧ (hessianMatrix V y).det ≤ Λ) →
        ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ∀ t : ℝ, 0 < t → t ≤ t_g →
          closure (mongeAmpereSection G V x t) ⊆ G ∧
            mongeAmpereSection G V x (t / 2) ⊆
              AffineMap.homothety x (1 - δ) '' mongeAmpereSection G V x t := by
  obtain ⟨c, C, hc, hC, hbe⟩ := exists_normalized_boundary_estimate hd hlam hlamΛ
  obtain ⟨t_g, ht_g, hN2⟩ := exists_section_subset_closedBall hd (D := D) hlam hlamΛ
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set c₀ : ℝ := (1 / (2 * C)) ^ d with hc₀def
  have hc₀ : 0 < c₀ := by positivity
  set δ : ℝ := min (1 / 2) (c₀ / (8 * d)) with hδdef
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ2 : δ ≤ 1 / 2 := min_le_left _ _
  have hδc : δ ≤ c₀ / (8 * d) := min_le_right _ _
  refine ⟨δ, t_g, ⟨hδ0, hδ2.trans_lt (by norm_num)⟩, ht_g,
    fun G V hGo hGc hB hGD hV hV2 hVc hfr hdet x hx t ht htg => ?_⟩
  obtain ⟨-, hcl⟩ := hN2 G V hGo hGc hB hGD hV hV2 hVc hfr hdet x hx t ht htg
  refine ⟨hcl, ?_⟩
  set S := mongeAmpereSection G V x t with hSdef
  have hxG : x ∈ G := hB (ball_subset_ball (by norm_num) hx)
  have hSb : Bornology.IsBounded S :=
    isBounded_ball.subset ((mongeAmpereSection_subset G V x t).trans hGD)
  obtain ⟨c', A, hJ⟩ := exists_isJohnNormalization_section hd hGo hV hV2.continuousOn hxG ht hSb
  obtain ⟨-, -, hW⟩ := hbe G V x t c' A hGo hGc hV hV2 hdet hxG ht hcl hJ
  have hA := hJ.det_ne_zero
  set U := johnMap c' A ⁻¹' S with hUdef
  have hUo : IsOpen U := isOpen_preimage_section hGo hV2.continuousOn x t c' A
  intro y hy
  set z := johnCenter c' A y with hzdef
  have hΦz : johnMap c' A z = y := johnMap_johnCenter c' hA y
  have hzU : z ∈ U := by
    change johnMap c' A z ∈ S
    rw [hΦz]
    exact mongeAmpereSection_mono (by linarith) hy
  have hzhalf : normalizedFn V x t c' A z < 1 / 2 - 1 := by
    refine normalizedFn_lt_of_mem_section (Ω := G) ht (s := 1 / 2) ?_
    change johnMap c' A z ∈ mongeAmpereSection G V x (1 / 2 * t)
    rw [hΦz, show 1 / 2 * t = t / 2 by ring]
    exact hy
  have habs : 1 / 2 < |normalizedFn V x t c' A z| := by
    rw [abs_of_neg (by linarith)]
    linarith
  set r := infDist z (frontier U) with hrdef
  have hr0 : 0 ≤ r := infDist_nonneg
  have hdist : c₀ < r := by
    have h1 : 1 / (2 * C) < r ^ (1 / (d : ℝ)) := by
      rw [div_lt_iff₀ (by positivity)]
      linarith [hW z hzU]
    have h2 := pow_lt_pow_left₀ h1 (by positivity) hd.ne'
    rwa [one_div (d : ℝ), Real.rpow_inv_natCast_pow hr0 hd.ne'] at h2
  set z₀ := johnCenter c' A x with hz₀def
  have hz₀U : z₀ ∈ U := johnCenter_mem_preimage_section hxG ht c' hA
  have hzz₀ : ‖z - z₀‖ < 2 * d := by
    have h1 := mem_ball_zero_iff.1 (hJ.2.2 hzU)
    have h2 := mem_ball_zero_iff.1 (hJ.2.2 hz₀U)
    linarith [norm_sub_le z z₀]
  have h1δ : 0 < 1 - δ := by linarith
  set w : E := z₀ + (1 - δ)⁻¹ • (z - z₀) with hwdef
  have hwz : dist w z < r := by
    have hwz' : w - z = (δ / (1 - δ)) • (z - z₀) := by
      rw [hwdef]
      have : (1 - δ)⁻¹ = δ / (1 - δ) + 1 := by field_simp; ring
      rw [this, add_smul, one_smul]
      abel
    rw [dist_eq_norm, hwz', norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hδ0 h1δ)]
    have hq : δ / (1 - δ) ≤ 2 * δ := by
      rw [div_le_iff₀ h1δ]; nlinarith
    calc δ / (1 - δ) * ‖z - z₀‖ ≤ 2 * δ * (2 * d) := by
          gcongr
      _ ≤ 2 * (c₀ / (8 * d)) * (2 * d) := by gcongr
      _ = c₀ / 2 := by field_simp; ring
      _ < r := by linarith
  have hwU : w ∈ U := mem_of_dist_lt_infDist_frontier hUo hzU hwz
  have hz_eq : AffineMap.homothety z₀ (1 - δ) w = z := by
    rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, hwdef, add_sub_cancel_left,
      smul_smul, mul_inv_cancel₀ h1δ.ne', one_smul, sub_add_cancel]
  refine ⟨johnMap c' A w, hwU, ?_⟩
  calc AffineMap.homothety x (1 - δ) (johnMap c' A w)
      = AffineMap.homothety (johnMap c' A z₀) (1 - δ) (johnMap c' A w) := by
        rw [hz₀def, johnMap_johnCenter c' hA x]
    _ = johnMap c' A (AffineMap.homothety z₀ (1 - δ) w) := (apply_homothety _ _ _ _).symm
    _ = y := by rw [hz_eq, hΦz]

/-- Gutiérrez, Theorem 3.3.8 (geometric shrinking of sections), the statement of
`exists_section_half_subset_homothety_image`. For `d = 0`, `G` is the one-point space and every
section at `x` is `{x}`. -/
theorem shrinking {d : ℕ} {lam Λ D : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    ∃ δ t_g : ℝ, δ ∈ Ioo 0 1 ∧ t_g ∈ Ioc 0 1 ∧
      ∀ (G : Set (EuclideanSpace ℝ (Fin d))) (V : EuclideanSpace ℝ (Fin d) → ℝ),
        IsOpen G → Convex ℝ G → Metric.ball 0 1 ⊆ G → G ⊆ Metric.ball 0 D →
        ConvexOn ℝ G V → ContDiffOn ℝ 2 V G → ContinuousOn V (closure G) →
        (∀ y ∈ frontier G, V y = 0) →
        (∀ y ∈ G, lam ≤ (hessianMatrix V y).det ∧ (hessianMatrix V y).det ≤ Λ) →
        ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ∀ t : ℝ, 0 < t → t ≤ t_g →
          closure (mongeAmpereSection G V x t) ⊆ G ∧
            mongeAmpereSection G V x (t / 2) ⊆
              AffineMap.homothety x (1 - δ) '' mongeAmpereSection G V x t := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1 / 2, 1, ⟨by norm_num, by norm_num⟩, ⟨one_pos, le_rfl⟩,
      fun G V _ _ hB _ _ _ _ _ _ x _ t ht _ => ?_⟩
    have hG : G = univ := eq_univ_of_forall fun y => hB (by
      rw [Subsingleton.elim y 0]
      exact mem_ball_self one_pos)
    have hxG : x ∈ G := by rw [hG]; trivial
    exact ⟨by rw [hG]; exact subset_univ _,
      fun y _ => ⟨x, mem_mongeAmpereSection_self hxG ht, Subsingleton.elim _ _⟩⟩
  · exact shrinking_pos hd hlam hlamΛ

end MongeAmpere.SectionShrinking

end
