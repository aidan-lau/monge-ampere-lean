/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.RescaledClassDBoundaryData

/-!
# Savin's `b(h)` and the real induction behind Lemma 4.2

Source: Savin, arXiv 1101.5436, §4 (Lemmas 4.2, 4.3).

* `bU Ω u e h = h^{-1/2} sup_{S_h} ⟪x, e⟫`;
* `SavinSetting.bU_mono`: `b(s) √s' ≤ b(s') √s` for `s' ≤ s` (from `(s'/s) S_s ⊆ S_{s'}`);
* `SectionFrame.m_le_bU`, `SectionFrame.bU_le_m`: `m ≤ 2 √h b(h)` and `√h b(h) ≤ 2n m`;
* `RescaleHyp.bOf_le`: `b_v(t) ≤ √h b(th) / m` for the rescaled `v`;
* `real_induction`: the abstract argument turning Lemma 4.3 into Lemma 4.2.
-/

public section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryLocalization

open MongeAmpere MongeAmpere.LocalizationClass

/-- Savin's `b(h) = h^{-1/2} sup_{S_h} x_n` in the direction `e`. -/
@[expose] noncomputable def bU {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (e : EuclideanSpace ℝ (Fin n)) (h : ℝ) : ℝ :=
  sSup ((fun x => ⟪x, e⟫) '' secOpen Ω u h) / Real.sqrt h

variable {n : ℕ} {ρ μ lam Lam : ℝ} {e : EuclideanSpace ℝ (Fin n)}
  {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}

local notation "E" => EuclideanSpace ℝ (Fin n)

theorem SavinSetting.bddAbove_inner (hS : SavinSetting ρ μ lam Lam e Ω u) (h : ℝ) :
    BddAbove ((fun x => ⟪x, e⟫) '' secOpen Ω u h) :=
  ⟨1 / ρ, by
    rintro _ ⟨x, hx, rfl⟩
    exact (hS.inner_le_norm x).trans (hS.norm_lt x hx.1).le⟩

theorem SavinSetting.le_sup (hS : SavinSetting ρ μ lam Lam e Ω u) {h : ℝ} {x : E}
    (hx : x ∈ secOpen Ω u h) : ⟪x, e⟫ ≤ sSup ((fun x => ⟪x, e⟫) '' secOpen Ω u h) :=
  le_csSup (hS.bddAbove_inner h) ⟨x, hx, rfl⟩

theorem SavinSetting.sup_pos (hS : SavinSetting ρ μ lam Lam e Ω u) {h : ℝ} (hh : 0 < h) :
    0 < sSup ((fun x => ⟪x, e⟫) '' secOpen Ω u h) := by
  obtain ⟨x, hx⟩ := hS.secOpen_nonempty hh
  exact (hS.inner_pos x hx.1).trans_le (hS.le_sup hx)

theorem SavinSetting.bU_nonneg (hS : SavinSetting ρ μ lam Lam e Ω u) {h : ℝ} (hh : 0 < h) :
    0 ≤ bU Ω u e h := div_nonneg (hS.sup_pos hh).le (Real.sqrt_nonneg h)

/-- `(s'/s) sup_{S_s} x_n ≤ sup_{S_{s'}} x_n`, by convexity and `u(0) = 0`. -/
theorem SavinSetting.sup_scale (hS : SavinSetting ρ μ lam Lam e Ω u) {s s' : ℝ} (hs' : 0 < s')
    (hss : s' ≤ s) :
    s' / s * sSup ((fun x => ⟪x, e⟫) '' secOpen Ω u s) ≤
      sSup ((fun x => ⟪x, e⟫) '' secOpen Ω u s') := by
  have hs : 0 < s := hs'.trans_le hss
  set t := s' / s
  have ht0 : 0 < t := div_pos hs' hs
  have ht1 : t ≤ 1 := (div_le_one hs).2 hss
  rw [← le_div_iff₀' ht0]
  refine csSup_le ((hS.secOpen_nonempty hs).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [le_div_iff₀' ht0]
  have hmem : t • x ∈ Ω := by
    have := hS.convex.combo_closure_interior_mem_interior hS.zero_mem_closure
      (by rw [hS.isOpen.interior_eq]; exact hx.1) (by linarith : (0 : ℝ) ≤ 1 - t) ht0
      (by ring)
    rwa [hS.isOpen.interior_eq, smul_zero, zero_add] at this
  have hu := (hS.apply_smul_le (subset_closure hx.1) ht0.le ht1).2
  have hlt : u (t • x) < s' := by
    calc u (t • x) ≤ t * u x := hu
      _ < t * s := mul_lt_mul_of_pos_left hx.2 ht0
      _ = s' := div_mul_cancel₀ _ hs.ne'
  have := hS.le_sup (h := s') ⟨hmem, hlt⟩
  rwa [real_inner_smul_left] at this

/-- **Monotonicity (Savin p. 13)**: `b(s) √s' ≤ b(s') √s` for `0 < s' ≤ s`. -/
theorem SavinSetting.bU_mono (hS : SavinSetting ρ μ lam Lam e Ω u) {s s' : ℝ} (hs' : 0 < s')
    (hss : s' ≤ s) : bU Ω u e s * Real.sqrt s' ≤ bU Ω u e s' * Real.sqrt s := by
  have hs : 0 < s := hs'.trans_le hss
  have h1 := hS.sup_scale hs' hss
  have hq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hq' : 0 < Real.sqrt s' := Real.sqrt_pos.2 hs'
  unfold bU
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hq hq']
  have e1 : Real.sqrt s' * Real.sqrt s' = s' := Real.mul_self_sqrt hs'.le
  have e2 : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.le
  rw [div_mul_eq_mul_div, div_le_iff₀ hs] at h1
  nlinarith [hS.sup_pos hs, hS.sup_pos hs']

variable {k₀ C h : ℝ} {ν : EuclideanSpace ℝ (Fin n)}
  {D : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)} {mm : ℝ}
  {z₀ : EuclideanSpace ℝ (Fin n)}

theorem SectionFrame.inner_D (hS : SavinSetting ρ μ lam Lam e Ω u)
    (hd : SectionFrame ρ μ k₀ C h e Ω u ν D mm z₀) (w : E) : ⟪D w, e⟫ = mm * ⟪w, e⟫ := by
  have hw : w = (w - ⟪w, e⟫ • e) + ⟪w, e⟫ • e := by abel
  have hp : ⟪w - ⟪w, e⟫ • e, e⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, hS.inner_self_e, mul_one, sub_self]
  rw [hw, map_add, inner_add_left, hd.map_perp _ hp, map_smul, hd.map_e, smul_smul,
    real_inner_smul_left, hS.inner_self_e, inner_add_left, hp, real_inner_smul_left,
    hS.inner_self_e]
  ring

/-- `m ≤ 2 √h b(h)`: the inner John inclusion at `y = e/2`. -/
theorem SectionFrame.m_le_bU (hS : SavinSetting ρ μ lam Lam e Ω u)
    (hd : SectionFrame ρ μ k₀ C h e Ω u ν D mm z₀) (hC : 0 < C) (hh : 0 < h) :
    mm ≤ 2 * Real.sqrt h * bU Ω u e h := by
  have hy : ‖(1 / 2 : ℝ) • e‖ < 1 := by rw [norm_smul, hS.norm_e]; norm_num
  obtain ⟨x, hx, hsx⟩ := hd.incl_in _ hy
  have h1 : ⟪x, e⟫ = ⟪z₀, e⟫ + mm / 2 := by
    rw [← inner_slide hd.inner_nu x, hsx, inner_add_left, map_smul, hd.map_e, smul_smul,
      real_inner_smul_left, hS.inner_self_e]
    ring
  have h2 : 0 ≤ ⟪z₀, e⟫ := le_trans (by positivity) hd.center
  have h3 := hS.le_sup hx
  have hq : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  unfold bU
  rw [mul_assoc, mul_div_cancel₀ _ hq.ne']
  linarith

/-- `√h b(h) ≤ 2n m`: the outer John inclusion, with `0 ∈ S_h`. -/
theorem SectionFrame.bU_le_m (hS : SavinSetting ρ μ lam Lam e Ω u)
    (hd : SectionFrame ρ μ k₀ C h e Ω u ν D mm z₀) (hh : 0 < h) :
    Real.sqrt h * bU Ω u e h ≤ 2 * n * mm := by
  have hq : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  have hmm := hd.m_pos
  obtain ⟨w₀, hw₀, hsw₀⟩ := hd.incl_out 0 ⟨hS.zero_mem_closure, by rw [hS.zero]; exact hh⟩
  unfold bU
  rw [mul_div_cancel₀ _ hq.ne']
  refine csSup_le ((hS.secOpen_nonempty hh).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨w, hw, hsw⟩ := hd.incl_out x (secOpen_subset_sec hx)
  have h0 : z₀ = -D w₀ := by
    rw [map_zero] at hsw₀; exact eq_neg_of_add_eq_zero_left hsw₀.symm
  have h1 : ⟪x, e⟫ = mm * ⟪w - w₀, e⟫ := by
    rw [← inner_slide hd.inner_nu x, hsw, h0, ← hd.inner_D hS, map_sub]
    congr 1; abel
  have h2 : ⟪w - w₀, e⟫ ≤ 2 * n := by
    have := (hS.inner_le_norm (w - w₀)).trans (norm_sub_le w w₀)
    linarith
  change ⟪x, e⟫ ≤ _
  rw [h1]
  nlinarith

/-- **The real induction behind Lemma 4.2.** If `b ≥ 0` satisfies the monotonicity
`b(s) √s' ≤ b(s') √s` (`s' ≤ s ≤ h₀`) and Lemma 4.3's dichotomy (`b(H) ≤ θ` forces
`b(r) ≥ 2 b(H)` for some `r ∈ [κH, H]`), then `b(h) ≥ √κ min(θ/2, b(h₀))` on `(0, h₀]`. -/
theorem real_induction (b : ℝ → ℝ) {h₀ θ κ : ℝ} (hκ : 0 < κ) (hκ2 : κ ≤ 1 / 2)
    (hb0 : ∀ s, 0 < s → s ≤ h₀ → 0 ≤ b s)
    (hP : ∀ s s', 0 < s' → s' ≤ s → s ≤ h₀ → b s * Real.sqrt s' ≤ b s' * Real.sqrt s)
    (hL : ∀ H, 0 < H → H ≤ h₀ → b H ≤ θ → ∃ r, κ * H ≤ r ∧ r ≤ H ∧ 2 * b H ≤ b r) :
    ∀ h, 0 < h → h ≤ h₀ → Real.sqrt κ * min (θ / 2) (b h₀) ≤ b h := by
  have hP2 : ∀ s s', 0 < s' → s' ≤ s → s ≤ h₀ → b s ^ 2 * s' ≤ b s' ^ 2 * s := by
    intro s s' hs' hss hs0
    have h1 := pow_le_pow_left₀ (mul_nonneg (hb0 s (hs'.trans_le hss) hs0)
      (Real.sqrt_nonneg _)) (hP s s' hs' hss hs0) 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt hs'.le, Real.sq_sqrt (hs'.trans_le hss).le] at h1
  intro h hh hh0
  by_contra hlt
  push Not at hlt
  set L := min (θ / 2) (b h₀)
  set sk := Real.sqrt κ
  have hsk : 0 < sk := Real.sqrt_pos.2 hκ
  have hsk2 : sk ^ 2 = κ := Real.sq_sqrt hκ.le
  set B₀ := b h / sk
  have hbh : b h = sk * B₀ := by rw [mul_div_cancel₀ _ hsk.ne']
  have hB₀L : B₀ < L := by rw [div_lt_iff₀' hsk]; exact hlt
  have hB₀ : 0 ≤ B₀ := div_nonneg (hb0 h hh hh0) hsk.le
  have hLθ : L ≤ θ / 2 := min_le_left _ _
  have hLb : L ≤ b h₀ := min_le_right _ _
  have sq_le : ∀ x, 0 ≤ x → x ^ 2 ≤ B₀ ^ 2 → x ≤ B₀ := fun x hx hx2 =>
    (pow_le_pow_iff_left₀ hx hB₀ two_ne_zero).1 hx2
  -- below `h/κ`, `b ≤ B₀`
  have hK : ∀ H, h ≤ H → H ≤ h₀ → κ * H ≤ h → b H ≤ B₀ := by
    intro H hH hH0 hκH
    have h1 := hP2 H h hh hH hH0
    rw [hbh, mul_pow, hsk2] at h1
    refine sq_le _ (hb0 H (hh.trans_le hH) hH0) ?_
    have h2 : b H ^ 2 * h ≤ B₀ ^ 2 * h := by nlinarith [sq_nonneg B₀]
    exact le_of_mul_le_mul_right h2 hh
  have hh0' : 0 < h₀ := hh.trans_le hh0
  rcases le_or_gt (κ * h₀) h with hcase | hcase
  · have := hK h₀ hh0 le_rfl hcase
    linarith
  set A := {H | h ≤ H ∧ H ≤ h₀ ∧ B₀ < b H}
  have hA : h₀ ∈ A := ⟨hh0, le_rfl, hB₀L.trans_le hLb⟩
  have hAne : A.Nonempty := ⟨h₀, hA⟩
  have hAbdd : BddBelow A := ⟨h, fun H hH => hH.1⟩
  have hAlow : ∀ H ∈ A, h < κ * H := fun H hH => by
    by_contra hc; push Not at hc; exact absurd (hK H hH.1 hH.2.1 hc) (not_le.2 hH.2.2)
  set H₁ := sInf A
  have hH₁h₀ : H₁ ≤ h₀ := csInf_le hAbdd hA
  have hH₁low : h ≤ κ * H₁ := by
    have : h / κ ≤ H₁ := le_csInf hAne fun H hH => by
      rw [div_le_iff₀ hκ]; linarith [hAlow H hH]
    rwa [div_le_iff₀ hκ, mul_comm] at this
  have hH₁ : 0 < H₁ := by nlinarith
  obtain ⟨H, hHA, hH3⟩ := exists_lt_of_csInf_lt hAne (by linarith : H₁ < 3 / 2 * H₁)
  have hH₁H : H₁ ≤ H := csInf_le hAbdd hHA
  set H' := H₁ / 2
  have hH'h : h ≤ H' := by simp only [H']; nlinarith
  have hH' : b H' ≤ B₀ := by
    by_contra hc; push Not at hc
    exact absurd (csInf_le hAbdd ⟨hH'h, by simp only [H']; linarith, hc⟩)
      (by simp only [H']; linarith)
  have hH'pos : 0 < H' := hh.trans_le hH'h
  have hbH' : 0 ≤ b H' := hb0 H' hH'pos (by simp only [H']; linarith)
  -- `b(H) ≤ 2 B₀ ≤ θ`
  have hbH0 : 0 ≤ b H := hb0 H (hh.trans_le hHA.1) hHA.2.1
  have hbHsq : b H ^ 2 ≤ 3 * B₀ ^ 2 := by
    have h1 := hP2 H H' hH'pos (by simp only [H']; linarith) hHA.2.1
    have h2 : b H' ^ 2 ≤ B₀ ^ 2 := pow_le_pow_left₀ hbH' hH' 2
    have h3 : b H ^ 2 * H' ≤ 3 * B₀ ^ 2 * H' := by
      calc b H ^ 2 * H' ≤ b H' ^ 2 * H := h1
        _ ≤ B₀ ^ 2 * H := mul_le_mul_of_nonneg_right h2 (by linarith)
        _ ≤ 3 * B₀ ^ 2 * H' := by simp only [H']; nlinarith [sq_nonneg B₀]
    exact le_of_mul_le_mul_right h3 hH'pos
  have hbHθ : b H ≤ θ := by
    have : b H ≤ 2 * B₀ := by
      have h4 : b H ^ 2 ≤ (2 * B₀) ^ 2 := by nlinarith [sq_nonneg B₀]
      exact (pow_le_pow_iff_left₀ hbH0 (by linarith) two_ne_zero).1 h4
    linarith
  obtain ⟨r, hr1, hr2, hr3⟩ := hL H (hh.trans_le hHA.1) hHA.2.1 hbHθ
  have hrh : h ≤ r := le_trans hH₁low (le_trans (mul_le_mul_of_nonneg_left hH₁H hκ.le) hr1)
  have hbr : 2 * B₀ < b r := by linarith [hHA.2.2]
  rcases lt_or_ge r H₁ with hr | hr
  · have : r ∉ A := notMem_of_lt_csInf hr hAbdd
    exact this ⟨hrh, hr2.trans hHA.2.1, by linarith⟩
  · have h1 := hP2 r H' hH'pos (by simp only [H']; linarith) (hr2.trans hHA.2.1)
    have h2 : b H' ^ 2 ≤ B₀ ^ 2 := pow_le_pow_left₀ hbH' hH' 2
    have h3 : b r ^ 2 * H' ≤ 3 * B₀ ^ 2 * H' := by
      calc b r ^ 2 * H' ≤ b H' ^ 2 * r := h1
        _ ≤ B₀ ^ 2 * r := mul_le_mul_of_nonneg_right h2 (by linarith)
        _ ≤ 3 * B₀ ^ 2 * H' := by simp only [H']; nlinarith [sq_nonneg B₀]
    have h4 := le_of_mul_le_mul_right h3 hH'pos
    nlinarith

end MongeAmpere.BoundaryLocalization

end
