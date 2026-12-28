/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.NormalizedWidthLowerBound

/-!
# Savin's Theorem 3.1: the outer inclusion and `|ν_h| ≤ C |log h|`

Source: Savin, arXiv 1101.5436, Theorem 3.1 and the end of §4.

* `RescaleHyp.norm_slide_le`: `S_h ⊆ K₃ E_h` (`E_h = A_h⁻¹ B_{√h}`, `A_h = S_ν`), from the outer
  John inclusion and the axes of `exists_sectionFrame_axes_bounds`;
* `nu_close`: for `h₂ ≤ h₁ ≤ 2h₂`, `|ν_{h₁} - ν_{h₂}| ≤ 6K₃/c₁`, testing both outer inclusions at a
  point of `S_{h₂}` with `x_n ≥ c₁ √h₂ / 2` (Lemma 4.2);
* `exists_localizedSectionFrame`: iterating over dyadic scales, data at every `h ≤ c` with
  `|ν_h| ≤ C(1 + |log h|)`.
-/

public section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryLocalization

open MongeAmpere MongeAmpere.LocalizationClass

variable {m : ℕ}

local notation "F" => EuclideanSpace ℝ (Fin (m + 1))

variable {ρ μ lam Lam : ℝ}

/-- **Outer inclusion** `S_h ⊆ K₃ E_h`, with `K₃ = 2n(√K + K)`. -/
theorem RescaleHyp.norm_slide_le {k₀ C h mm : ℝ} {e ν z₀ : F} {Ω : Set F} {u : F → ℝ}
    {D : F ≃L[ℝ] F} {Q : F ≃ₗᵢ[ℝ] F} {lv : Fin m → ℝ}
    (hR : RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv) {K : ℝ} (hK : 0 ≤ K)
    (hmK : mm ≤ K * Real.sqrt h) (hlK : ∀ i, lv i ≤ K * h) {x : F} (hx : x ∈ sec Ω u h) :
    ‖slide e ν x‖ ≤ 2 * ((m + 1 : ℕ) : ℝ) * (Real.sqrt K + K) * Real.sqrt h := by
  have hh := hR.hh
  obtain ⟨y, hy, hsy⟩ := hR.hd.incl_out x hx
  obtain ⟨w₀, hw₀, hsw₀⟩ := hR.hd.incl_out 0 ⟨hR.hS.zero_mem_closure, by
    rw [hR.hS.zero]; exact hh⟩
  rw [map_zero] at hsw₀
  set w' := Q.symm (y - w₀)
  have hw' : ‖w'‖ ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
    rw [LinearIsometryEquiv.norm_map]
    have := norm_sub_le y w₀
    linarith
  have hsx : slide e ν x = D (Q (tanPart w')) + (mm * xn w') • e := by
    rw [← hR.frame.DQ_decomp, LinearIsometryEquiv.apply_symm_apply, map_sub, hsy]
    have : z₀ = -D w₀ := eq_neg_of_add_eq_zero_left hsw₀.symm
    rw [this]; abel
  have hsum : ∑ i, w' (Fin.castSucc i) ^ 2 ≤ ‖w'‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg (w' (Fin.last m))]
  have hq := Real.sqrt_nonneg h
  have hqK := Real.sqrt_nonneg K
  have h1 : ‖D (Q (tanPart w'))‖ ≤ Real.sqrt K * Real.sqrt h * ‖w'‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [hR.hform, mul_pow, mul_pow, Real.sq_sqrt hK, Real.sq_sqrt hh.le]
    calc ∑ i, lv i * w' (Fin.castSucc i) ^ 2 ≤ ∑ i, K * h * w' (Fin.castSucc i) ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hlK i) (sq_nonneg _)
      _ = K * h * ∑ i, w' (Fin.castSucc i) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ K * h * ‖w'‖ ^ 2 := mul_le_mul_of_nonneg_left hsum (by positivity)
  have hxn : |xn w'| ≤ ‖w'‖ := by
    rw [← inner_en]
    exact (abs_real_inner_le_norm _ _).trans (by rw [norm_en, mul_one])
  have h2 : ‖(mm * xn w') • e‖ ≤ K * Real.sqrt h * ‖w'‖ := by
    rw [norm_smul, hR.hS.norm_e, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hR.hd.m_pos]
    exact mul_le_mul hmK hxn (abs_nonneg _) (by positivity)
  rw [hsx]
  calc ‖D (Q (tanPart w')) + (mm * xn w') • e‖
      ≤ Real.sqrt K * Real.sqrt h * ‖w'‖ + K * Real.sqrt h * ‖w'‖ :=
        (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = (Real.sqrt K + K) * Real.sqrt h * ‖w'‖ := by ring
    _ ≤ (Real.sqrt K + K) * Real.sqrt h * (2 * ((m + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hw' (by positivity)
    _ = _ := by ring

/-- **[S] end of §4**: the slopes at comparable heights are close. -/
theorem SavinSetting.nu_close {e : F} {Ω : Set F} {u : F → ℝ}
    (hS : SavinSetting ρ μ lam Lam e Ω u) {h₁ h₂ K c₁ : ℝ} {ν₁ ν₂ : F} (hh₂ : 0 < h₂)
    (h21 : h₂ ≤ h₁) (h12 : h₁ ≤ 2 * h₂) (hc₁ : 0 < c₁) (hb : c₁ ≤ bU Ω u e h₂) (hK : 0 ≤ K)
    (hup₁ : ∀ x ∈ sec Ω u h₁, ‖slide e ν₁ x‖ ≤ K * Real.sqrt h₁)
    (hup₂ : ∀ x ∈ sec Ω u h₂, ‖slide e ν₂ x‖ ≤ K * Real.sqrt h₂) :
    ‖ν₁ - ν₂‖ ≤ 6 * K / c₁ := by
  have hq : 0 < Real.sqrt h₂ := Real.sqrt_pos.2 hh₂
  have hsup : c₁ * Real.sqrt h₂ / 2 < sSup ((fun x => ⟪x, e⟫) '' secOpen Ω u h₂) := by
    unfold bU at hb
    rw [le_div_iff₀ hq] at hb
    linarith [mul_pos hc₁ hq]
  obtain ⟨_, ⟨x, hx, rfl⟩, hxe⟩ :=
    exists_lt_of_lt_csSup ((hS.secOpen_nonempty hh₂).image _) hsup
  have hx₂ : x ∈ sec Ω u h₂ := secOpen_subset_sec hx
  have hx₁ : x ∈ sec Ω u h₁ := ⟨hx₂.1, hx₂.2.trans_le h21⟩
  have hd : slide e ν₂ x - slide e ν₁ x = ⟪x, e⟫ • (ν₁ - ν₂) := by
    rw [slide_apply, slide_apply, real_inner_comm, smul_sub]; abel
  have hs1 : Real.sqrt h₁ ≤ 2 * Real.sqrt h₂ := by
    have : Real.sqrt h₁ ≤ Real.sqrt (2 ^ 2 * h₂) := Real.sqrt_le_sqrt (by linarith)
    rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at this
  have h1 : ⟪x, e⟫ * ‖ν₁ - ν₂‖ ≤ 3 * K * Real.sqrt h₂ := by
    have := norm_sub_le (slide e ν₂ x) (slide e ν₁ x)
    rw [hd, norm_smul, Real.norm_eq_abs, abs_of_pos (hS.inner_pos x hx.1)] at this
    have := hup₁ x hx₁
    have := hup₂ x hx₂
    nlinarith
  rw [le_div_iff₀ hc₁]
  have hn := norm_nonneg (ν₁ - ν₂)
  have : c₁ * Real.sqrt h₂ / 2 * ‖ν₁ - ν₂‖ ≤ 3 * K * Real.sqrt h₂ :=
    (mul_le_mul_of_nonneg_right hxe.le hn).trans h1
  nlinarith

/-- The data of `exists_sectionFrame_axes_bounds` at one height, with the outer inclusion. -/
@[expose] def LocalizedSectionFrame (ρ μ lam Lam k₀ C K K₃ h : ℝ) (e : F) (Ω : Set F) (u : F → ℝ)
    (ν : F) :
    Prop :=
  ∃ (D : F ≃L[ℝ] F) (mm : ℝ) (z₀ : F) (Q : F ≃ₗᵢ[ℝ] F) (lv : Fin m → ℝ),
    RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv ∧
      K⁻¹ * Real.sqrt h ≤ mm ∧ mm ≤ K * Real.sqrt h ∧
        (∀ i, K⁻¹ * h ≤ lv i ∧ lv i ≤ K * h) ∧
          ∀ x ∈ sec Ω u h, ‖slide e ν x‖ ≤ K₃ * Real.sqrt h

/-- **[S] Theorem 3.1 and the end of §4** (from Proposition 5.1): for `h ≤ c` there is data
`LocalizedSectionFrame` (Prop 4.1's frame with all axes `≍ √h`, and `S_h ⊆ K₃ E_h`) with
`|ν_h| ≤ C_ν (1 + |log h|)`; also `b(h) ≥ c₁` (Lemma 4.2). -/
theorem exists_localizedSectionFrame (h51 : LargeWeightWidthBound m) (hμ : 0 < μ) (hlam : 0 < lam) :
    ∃ k₀ > 0, ∀ ρ > 0, ∃ C > 0, ∃ c > 0, c ≤ 1 ∧ ∃ K > 0, ∃ K₃ > 0, ∃ c₁ > 0, ∃ Cν > 0,
      ∀ (e : F) (Ω : Set F) (u : F → ℝ), SavinSetting ρ μ lam Lam e Ω u →
        ∀ h, 0 < h → h ≤ c → c₁ ≤ bU Ω u e h ∧ ∃ ν : F,
          LocalizedSectionFrame ρ μ lam Lam k₀ C K K₃ h e Ω u ν ∧ ‖ν‖ ≤ Cν *
              (1 + |Real.log h|) := by
  obtain ⟨k₀, hk₀, H⟩ := exists_sectionFrame_axes_bounds (Lam := Lam) h51 hμ hlam
  refine ⟨k₀, hk₀, fun ρ hρ => ?_⟩
  obtain ⟨C, hC, c₀, hc₀, K, hK, HK⟩ := H ρ hρ
  obtain ⟨c₂, hc₂, hc₂1, c₁, hc₁, H42⟩ := exists_le_bU_of_widthBound (Lam := Lam) h51 hμ hlam ρ hρ
  set c := min c₀ c₂
  have hc : 0 < c := lt_min hc₀ hc₂
  have hc1 : c ≤ 1 := (min_le_right _ _).trans hc₂1
  set K₃ := 2 * ((m + 1 : ℕ) : ℝ) * (Real.sqrt K + K)
  have hK₃ : 0 < K₃ := by positivity
  set C₀ := 6 * K₃ / c₁
  have hC₀ : 0 < C₀ := by positivity
  set α : ℝ := ((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)
  set B := Real.sqrt (C / c ^ α)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Cν := B + C₀ + C₀ / Real.log 2
  have hCν : 0 < Cν := by positivity
  refine ⟨C, hC, c, hc, hc1, K, hK, K₃, hK₃, c₁, hc₁, Cν, hCν, fun e Ω u hS => ?_⟩
  have HD : ∀ h, 0 < h → h ≤ c → ∃ ν : F,
      LocalizedSectionFrame ρ μ lam Lam k₀ C K K₃ h e Ω u ν := by
    intro h hh hhc
    obtain ⟨ν, D, mm, z₀, Q, lv, hR, hm1, hm2, hl⟩ :=
      HK e Ω u hS h hh (hhc.trans (min_le_left _ _))
    exact ⟨ν, D, mm, z₀, Q, lv, hR, hm1, hm2, hl, fun x hx =>
      hR.norm_slide_le hK.le hm2 (fun i => (hl i).2) hx⟩
  have hb : ∀ h, 0 < h → h ≤ c → c₁ ≤ bU Ω u e h := fun h hh hhc =>
    H42 e Ω u hS h hh (hhc.trans (min_le_right _ _))
  have hup : ∀ {h ν}, LocalizedSectionFrame ρ μ lam Lam k₀ C K K₃ h e Ω u ν →
      ∀ x ∈ sec Ω u h, ‖slide e ν x‖ ≤ K₃ * Real.sqrt h :=
    fun ⟨_, _, _, _, _, _, _, _, _, h5⟩ => h5
  -- one step: from `h₁ ∈ [h, 2h]` to `h`
  have step : ∀ h h₁ ν₁, 0 < h → h ≤ h₁ → h₁ ≤ 2 * h → h₁ ≤ c →
      LocalizedSectionFrame ρ μ lam Lam k₀ C K K₃ h₁ e Ω u ν₁ →
        ∃ ν, LocalizedSectionFrame ρ μ lam Lam k₀ C K K₃ h e Ω u ν ∧ ‖ν‖ ≤ ‖ν₁‖ + C₀ := by
    intro h h₁ ν₁ hh hhh hh2 hh₁c hD₁
    obtain ⟨ν, hD⟩ := HD h hh (hhh.trans hh₁c)
    refine ⟨ν, hD, ?_⟩
    have := hS.nu_close hh hhh hh2 hc₁ (hb h hh (hhh.trans hh₁c)) hK₃.le (hup hD₁) (hup hD)
    have h2 := norm_sub_le ν₁ (ν₁ - ν)
    rw [sub_sub_cancel] at h2
    linarith
  -- the top scale
  have htop : ∀ ν, LocalizedSectionFrame ρ μ lam Lam k₀ C K K₃ c e Ω u ν → ‖ν‖ ≤ B := by
    rintro ν ⟨D, mm, z₀, Q, lv, hR, -⟩
    have h1 := hR.hd.norm_nu
    have hcα : 0 < c ^ α := Real.rpow_pos_of_pos hc _
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hcα]
    exact h1
  -- dyadic induction
  have hind : ∀ k : ℕ, ∀ h, c / 2 ^ (k + 1) < h → h ≤ c / 2 ^ k →
      ∃ ν, LocalizedSectionFrame ρ μ lam Lam k₀ C K K₃ h e Ω u ν ∧ ‖ν‖ ≤ B + (k + 1) * C₀ := by
    intro k
    induction k with
    | zero =>
      intro h hlo hhi
      simp only [zero_add, pow_one, pow_zero, div_one] at hlo hhi
      have hh : 0 < h := lt_trans (by positivity) hlo
      obtain ⟨νc, hDc⟩ := HD c hc le_rfl
      obtain ⟨ν, hD, hν⟩ := step h c νc hh hhi (by linarith) le_rfl hDc
      refine ⟨ν, hD, ?_⟩
      have := htop νc hDc
      push_cast; linarith
    | succ k ih =>
      intro h hlo hhi
      have h2k : (0 : ℝ) < 2 ^ (k + 1) := by positivity
      have hh : 0 < h := lt_trans (by positivity) hlo
      have hlo' : c / 2 ^ (k + 1) < 2 * h := by
        rw [pow_succ] at hlo; rw [div_lt_iff₀ h2k]
        rw [div_lt_iff₀ (by positivity)] at hlo; linarith
      have hhi' : 2 * h ≤ c / 2 ^ k := by
        rw [pow_succ] at hhi; rw [le_div_iff₀ (by positivity)]
        rw [le_div_iff₀ (by positivity)] at hhi; linarith
      obtain ⟨ν₁, hD₁, hν₁⟩ := ih (2 * h) hlo' hhi'
      have h2c : 2 * h ≤ c := hhi'.trans (div_le_self hc.le (one_le_pow₀ (by norm_num)))
      obtain ⟨ν, hD, hν⟩ := step h (2 * h) ν₁ hh (by linarith) le_rfl h2c hD₁
      refine ⟨ν, hD, ?_⟩
      push_cast at hν₁ ⊢
      linarith
  intro h hh hhc
  refine ⟨hb h hh hhc, ?_⟩
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near ((one_le_div hh).2 hhc) (by norm_num : (1 : ℝ) < 2)
  have hlo : c / 2 ^ (k + 1) < h := by
    rw [div_lt_iff₀ hh] at hk2; rw [div_lt_iff₀ (by positivity)]; linarith
  have hhi : h ≤ c / 2 ^ k := by
    rw [le_div_iff₀ hh] at hk1; rw [le_div_iff₀ (by positivity)]; linarith
  obtain ⟨ν, hD, hν⟩ := hind k h hlo hhi
  refine ⟨ν, hD, hν.trans ?_⟩
  have hlogk : (k : ℝ) * Real.log 2 ≤ |Real.log h| := by
    have h1 : Real.log (2 ^ k) ≤ Real.log (c / h) := Real.log_le_log (by positivity) hk1
    rw [Real.log_pow, Real.log_div hc.ne' hh.ne'] at h1
    have h2 : Real.log c ≤ 0 := Real.log_nonpos hc.le hc1
    have h3 : Real.log h ≤ 0 := Real.log_nonpos hh.le (hhc.trans hc1)
    rw [abs_of_nonpos h3]; linarith
  have hk : (k : ℝ) ≤ |Real.log h| / Real.log 2 := by rw [le_div_iff₀ hlog2]; exact hlogk
  have habs := abs_nonneg (Real.log h)
  have : (k + 1 : ℝ) * C₀ ≤ C₀ + C₀ / Real.log 2 * |Real.log h| := by
    have := mul_le_mul_of_nonneg_left hk hC₀.le
    rw [mul_div_assoc'] at this
    rw [div_mul_eq_mul_div]
    linarith
  have h5 : C₀ / Real.log 2 * |Real.log h| ≤ Cν * |Real.log h| :=
    mul_le_mul_of_nonneg_right (by simp only [Cν]; linarith) habs
  have h7 : 0 ≤ C₀ / Real.log 2 := by positivity
  have h6 : B + C₀ ≤ Cν := by simp only [Cν]; linarith
  rw [mul_add, mul_one]
  linarith

end MongeAmpere.BoundaryLocalization

end
