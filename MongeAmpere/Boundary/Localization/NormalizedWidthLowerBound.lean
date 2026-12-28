/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.NormalizedWidth

/-!
# Savin's Lemmas 4.2, 4.3 and the shape of sections, from Proposition 5.1

Source: O. Savin, *Pointwise `C^{2,α}` estimates at the boundary for the Monge–Ampère
equation*, JAMS 26 (2013), arXiv 1101.5436, §4 (Lemmas 4.2, 4.3) and Theorem 3.1.

Everything is conditional on `LargeWeightWidthBound m`, Savin's Proposition 5.1 for the class
`D^σ_μ(a)` (`IsClassDSigma`), proved in `WidthBound.lean`.

* `exists_rescaleHyp`: for `h` small, Prop 4.1's data, principal axes and the rescaling
  hypotheses `RescaleHyp`, with `σ = 2h/(ρμm) ≤ δ`;
* `exists_two_mul_bU_le_of_widthBound`: `b(h) ≤ θ` forces `b(r) ≥ 2 b(h)` for some `r ∈ [κh, h]`
  (`θ, κ` independent of `ρ`, as in Savin);
* `exists_le_bU_of_widthBound`: `b(h) ≥ c₁` for `h ≤ c` (here `c₁` depends on `ρ`, see below);
* `exists_sectionFrame_axes_bounds`: the John frame of `S_h` has all semi-axes comparable to `√h`:
  `m ≍ √h` and `λᵢ ≍ h`, so `D Q` (with `A_h S_h ⊆ z₀ + D(B_n)`) is `√h` times a uniformly bounded
  and invertible map.

Deviation: Savin's `c` in Lemma 4.2 depends only on the structural constants, ours also on `ρ`,
through the value `b(h₀) ≥ C⁻¹ h₀^α / (2 √h₀)` at the top scale `h₀ = h₀(ρ)` of Prop 4.1.
-/

public section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryLocalization

open MongeAmpere MongeAmpere.LocalizationClass

variable {m : ℕ}

local notation "F" => EuclideanSpace ℝ (Fin (m + 1))

/-- **Savin, Proposition 5.1**, in the notation of `IsClassDSigma`: for all `M` there is `C` such
that every `u ∈ D^σ_μ(a)` with `σ ≤ C⁻¹` and some `aᵢ ≥ C` has `b(h) ≥ M` for some `h ∈ [C⁻¹, 1]`.
-/
@[expose] def LargeWeightWidthBound (m : ℕ) : Prop :=
  ∀ μ lam Lam M : ℝ, 0 < μ → 0 < lam → lam ≤ Lam → 0 < M → ∃ C > 0,
    ∀ (σ : ℝ) (a : Fin m → EReal) (Ω : Set (Ep m)) (u : Ep m → ℝ) (φ : Ep m → EReal)
      (G : Set (Ep m)),
      IsClassDSigma μ σ lam Lam a Ω u φ G → σ ≤ C⁻¹ → (∃ i, (C : EReal) ≤ a i) →
        ∃ h, C⁻¹ ≤ h ∧ h ≤ 1 ∧ M ≤ bOf Ω u h

variable {ρ μ lam Lam : ℝ}

namespace RescaleHyp

variable {k₀ C h mm : ℝ} {e ν z₀ : EuclideanSpace ℝ (Fin (m + 1))}
  {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
  {D : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1))}
  {Q : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))} {lv : Fin m → ℝ}

/-- `m b_v(t) ≤ √h b(th)` for the rescaled `v`. -/
theorem bOf_le (hR : RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) :
    mm * bOf (rescaleMap hR.hd.inner_nu Q D ⁻¹' secOpen Ω u h)
        (fun y => h⁻¹ * u (rescaleMap hR.hd.inner_nu Q D y)) t ≤
      Real.sqrt h * bU Ω u e (t * h) := by
  set Ψ := rescaleMap hR.hd.inner_nu Q D
  have hh := hR.hh
  have hmm := hR.hd.m_pos
  unfold bOf bU
  rw [hR.sect_eq ht1]
  obtain ⟨x, hx⟩ := hR.hS.secOpen_nonempty (mul_pos ht hh)
  have hsup : sSup (xn '' (Ψ ⁻¹' secOpen Ω u (t * h))) ≤
      sSup ((fun x => ⟪x, e⟫) '' secOpen Ω u (t * h)) / mm := by
    refine csSup_le ⟨xn (Ψ.symm x), Ψ.symm x, by simpa using hx, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [le_div_iff₀' hmm, ← hR.frame.inner_rescaleMap]
    exact hR.hS.le_sup hy
  have hq : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hq' : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  rw [Real.sqrt_mul ht.le, mul_div_assoc']
  have e1 : Real.sqrt h * (sSup ((fun x => ⟪x, e⟫) '' secOpen Ω u (t * h)) /
      (Real.sqrt t * Real.sqrt h)) = sSup ((fun x => ⟪x, e⟫) '' secOpen Ω u (t * h)) /
      Real.sqrt t := by field_simp
  rw [e1, div_le_div_iff_of_pos_right hq]
  rwa [le_div_iff₀' hmm] at hsup

end RescaleHyp

/-- For `h` small: Prop 4.1's data, principal axes `Q, λ` of `D` on `e^⊥`, the rescaling
hypotheses, `(∏ λᵢ) m² = det(D)²`, and `σ = 2h/(ρμm) ≤ δ`. -/
theorem exists_rescaleHyp (hμ : 0 < μ) (hlam : 0 < lam) :
    ∃ k₀ > 0, ∀ ρ > 0, ∃ C > 0, ∀ δ > 0, ∃ c > 0, c ≤ 1 ∧ ∀ (e : F) (Ω : Set F) (u : F → ℝ),
      SavinSetting ρ μ lam Lam e Ω u → ∀ h : ℝ, 0 < h → h ≤ c →
        ∃ (ν : F) (D : F ≃L[ℝ] F) (mm : ℝ) (z₀ : F) (Q : F ≃ₗᵢ[ℝ] F) (lv : Fin m → ℝ),
          RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv ∧
            (∏ i, lv i) * mm ^ 2 = (D : F →L[ℝ] F).det ^ 2 ∧ 2 * h / (ρ * μ * mm) ≤ δ := by
  obtain ⟨k₀, hk₀, H41⟩ := exists_sectionFrame (n := m + 1) (Lam := Lam) hμ hlam
  refine ⟨k₀, hk₀, fun ρ hρ => ?_⟩
  obtain ⟨C, hC, c, hc, H⟩ := H41 ρ hρ
  refine ⟨C, hC, fun δ hδ => ?_⟩
  set η := min (min (ρ * μ * δ / (2 * C)) (μ * ρ ^ 2 / (2 * (12 * C + 6)))) 1
  have hη : 0 < η := lt_min (lt_min (by positivity) (by positivity)) one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hηa : η ≤ ρ * μ * δ / (2 * C) := (min_le_left _ _).trans (min_le_left _ _)
  have hηb : η ≤ μ * ρ ^ 2 / (2 * (12 * C + 6)) := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨min c (η ^ (m + 1 + 1)), lt_min hc (pow_pos hη _),
    (min_le_right _ _).trans (pow_le_one₀ hη.le hη1), fun e Ω u hS h hh hhc => ?_⟩
  obtain ⟨ν, D, mm, z₀, hd⟩ := H e Ω u hS h hh (hhc.trans (min_le_left _ _))
  have hvol : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ENNReal.ofReal (k₀ * vB m * (t * h) ^ (((m + 1 : ℕ) : ℝ) / 2)) ≤
          volume (secOpen Ω u (t * h)) ∧
        volume (secOpen Ω u (t * h)) ≤
          ENNReal.ofReal (k₀⁻¹ * (t * h) ^ (((m + 1 : ℕ) : ℝ) / 2)) := by
    intro t ht ht1
    obtain ⟨ν', D', mm', z₀', hd'⟩ := H e Ω u hS (t * h) (mul_pos ht hh)
      ((mul_le_of_le_one_left hh.le ht1).trans (hhc.trans (min_le_left _ _)))
    exact SectionFrame.volume_secOpen hd' hk₀.le (mul_pos ht hh).le
  -- `τ = h^{1/(n+1)}`, `h^α = τⁿ`
  have hn1 : m + 1 + 1 ≠ 0 := Nat.succ_ne_zero _
  set τ := h ^ (((m + 1 + 1 : ℕ) : ℝ)⁻¹)
  have hτ : 0 < τ := Real.rpow_pos_of_pos hh _
  have hτh : τ ^ (m + 1 + 1) = h := Real.rpow_inv_natCast_pow hh.le hn1
  have hτη : τ ≤ η := by
    have := Real.rpow_le_rpow hh.le (hhc.trans (min_le_right _ _))
      (inv_nonneg.2 (Nat.cast_nonneg (m + 1 + 1)))
    rwa [Real.pow_rpow_inv_natCast hη.le hn1] at this
  have hα : h ^ (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)) = τ ^ (m + 1) := by
    rw [← hτh]; exact rpow_alpha (n := m + 1) hτ.le
  have hml := hd.m_lower
  have hnu := hd.norm_nu
  rw [hα] at hml hnu
  have hhτ : h = τ ^ (m + 1) * τ := by rw [← hτh, pow_succ]
  have hτ1 : τ ^ (m + 1) ≤ 1 := pow_le_one₀ hτ.le (hτη.trans hη1)
  have hτp : 0 < τ ^ (m + 1) := pow_pos hτ _
  have hsm : 6 * h * (2 * ‖ν‖ ^ 2 + 1) < μ * ρ ^ 2 := by
    have h1 : 6 * h * (2 * ‖ν‖ ^ 2 + 1) ≤ (12 * C + 6) * τ := by
      rw [hhτ]
      have := mul_le_mul_of_nonneg_right hnu hτ.le
      nlinarith
    have h2 : (12 * C + 6) * τ ≤ (12 * C + 6) * η := mul_le_mul_of_nonneg_left hτη (by positivity)
    have h3 : (12 * C + 6) * η ≤ μ * ρ ^ 2 / 2 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (12 * C + 6))] at hηb; linarith
    have : 0 < μ * ρ ^ 2 := by positivity
    linarith
  have hσ : 2 * h / (ρ * μ * mm) ≤ δ := by
    rw [div_le_iff₀ (by have := hd.m_pos; positivity)]
    have h1 : 2 * C * τ ≤ ρ * μ * δ := by
      rw [le_div_iff₀ (by positivity)] at hηa; nlinarith
    have h2 : C⁻¹ * τ ^ (m + 1) * (ρ * μ * δ) ≤ mm * (ρ * μ * δ) :=
      mul_le_mul_of_nonneg_right hml (by positivity)
    have h3 : 2 * h ≤ C⁻¹ * τ ^ (m + 1) * (ρ * μ * δ) := by
      rw [hhτ]
      have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (inv_nonneg.2 hC.le) hτp.le)
      rw [show C⁻¹ * τ ^ (m + 1) * (2 * C * τ) = 2 * (τ ^ (m + 1) * τ) by field_simp] at this
      exact this
    linarith
  obtain ⟨Q, lv, hQe, hform, hprod⟩ :=
    exists_principal_axes hS.norm_e (D : F →L[ℝ] F) hd.map_e hd.map_perp
  exact ⟨ν, D, mm, z₀, Q, lv, ⟨hS, hk₀, hh, hd, hvol, hsm, hQe, hform⟩, hprod, hσ⟩

/-- `det(D)² ≥ k₀² h^n` in the form used below. -/
theorem RescaleHyp.det_sq_ge {k₀ C h mm : ℝ} {e ν z₀ : F} {Ω : Set F} {u : F → ℝ}
    {D : F ≃L[ℝ] F} {Q : F ≃ₗᵢ[ℝ] F} {lv : Fin m → ℝ}
    (hR : RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv) :
    k₀ ^ 2 * h ^ (m + 1) ≤ (D : F →L[ℝ] F).det ^ 2 ∧
      (D : F →L[ℝ] F).det ^ 2 ≤ k₀⁻¹ ^ 2 * h ^ (m + 1) := by
  have h1 := hR.det_sq_bounds
  have e1 : ((rescaleMap hR.hd.inner_nu Q D : F ≃L[ℝ] F) : F →L[ℝ] F).det ^ 2 =
      (D : F →L[ℝ] F).det ^ 2 := by
    rw [← sq_abs, hR.abs_det, sq_abs]
  rwa [e1] at h1

/-- **[S] Lemma 4.3**, from Proposition 5.1: there are `θ, κ` (independent of `ρ`) such that,
for `h ≤ c(ρ)`, `b(h) ≤ θ` implies `b(r) ≥ 2 b(h)` for some `r ∈ [κh, h]`. -/
theorem exists_two_mul_bU_le_of_widthBound (h51 : LargeWeightWidthBound m) (hμ : 0 < μ)
    (hlam : 0 < lam) :
    ∃ θ > 0, ∃ κ > 0, κ ≤ 1 / 2 ∧ ∀ ρ > 0, ∃ c > 0, c ≤ 1 ∧
      ∀ (e : F) (Ω : Set F) (u : F → ℝ), SavinSetting ρ μ lam Lam e Ω u →
        ∀ h, 0 < h → h ≤ c → bU Ω u e h ≤ θ →
          ∃ r, κ * h ≤ r ∧ r ≤ h ∧ 2 * bU Ω u e h ≤ bU Ω u e r := by
  obtain ⟨k₀, hk₀, HR⟩ := exists_rescaleHyp (m := m) (Lam := Lam) hμ hlam
  obtain ⟨C₅, hC₅, H5⟩ := h51 (muV m μ k₀) (lam * k₀ ^ 2) (LamV lam Lam k₀)
    (4 * ((m + 1 : ℕ) : ℝ)) (muV_pos hμ hk₀) (by positivity) (le_max_right _ _) (by positivity)
  set θ := k₀ / (2 * (C₅ ^ m + 1))
  have hCm : 0 < C₅ ^ m := pow_pos hC₅ m
  have hθ : 0 < θ := by positivity
  refine ⟨θ, hθ, min C₅⁻¹ (1 / 2), lt_min (inv_pos.2 hC₅) (by norm_num), min_le_right _ _,
    fun ρ hρ => ?_⟩
  obtain ⟨C, hC, HRρ⟩ := HR ρ hρ
  obtain ⟨c, hc, hc1, Hc⟩ := HRρ C₅⁻¹ (inv_pos.2 hC₅)
  refine ⟨c, hc, hc1, fun e Ω u hS h hh hhc hbθ => ?_⟩
  obtain ⟨ν, D, mm, z₀, Q, lv, hR, hprod, hσ⟩ := Hc e Ω u hS h hh hhc
  have hmm := hR.hd.m_pos
  have hai : ∃ i, (C₅ : EReal) ≤ wts lv h i := by
    by_contra hne
    push Not at hne
    have hle : ∀ i, lv i / h ≤ C₅ ^ 2 := fun i => by
      have h1 := hne i
      unfold wts at h1
      rw [EReal.coe_lt_coe_iff] at h1
      rw [← Real.sq_sqrt (div_nonneg (hR.lv_nonneg i) hh.le)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1.le 2
    have hpl : ∏ i, (lv i / h) ≤ ∏ _i : Fin m, C₅ ^ 2 :=
      Finset.prod_le_prod₀ (fun i _ => div_nonneg (hR.lv_nonneg i) hh.le) (fun i _ => hle i)
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, div_le_iff₀ (pow_pos hh m)] at hpl
    have hmb : mm ≤ 2 * Real.sqrt h * θ :=
      (hR.hd.m_le_bU hR.hS hC hh).trans
        (mul_le_mul_of_nonneg_left hbθ (by positivity))
    have hmb2 : mm ^ 2 ≤ 4 * h * θ ^ 2 := by
      have := pow_le_pow_left₀ hmm.le hmb 2
      rw [mul_pow, mul_pow, Real.sq_sqrt hh.le] at this
      linarith
    have hdet := hR.det_sq_ge.1
    rw [← hprod] at hdet
    have hθ2 : 4 * θ ^ 2 * (C₅ ^ m + 1) ^ 2 = k₀ ^ 2 := by
      simp only [θ]; field_simp; ring
    have hP0 : 0 ≤ ∏ i, lv i := Finset.prod_nonneg fun i _ => hR.lv_nonneg i
    have h1 : k₀ ^ 2 * h ^ (m + 1) ≤ (C₅ ^ m) ^ 2 * (4 * θ ^ 2) * h ^ (m + 1) := by
      calc k₀ ^ 2 * h ^ (m + 1) ≤ (∏ i, lv i) * mm ^ 2 := hdet
        _ ≤ ((C₅ ^ 2) ^ m * h ^ m) * (4 * h * θ ^ 2) :=
            mul_le_mul hpl hmb2 (sq_nonneg _) (by positivity)
        _ = (C₅ ^ m) ^ 2 * (4 * θ ^ 2) * h ^ (m + 1) := by ring
    have h2 := le_of_mul_le_mul_right h1 (pow_pos hh _)
    have h3 : (C₅ ^ m) ^ 2 * (4 * θ ^ 2) < (C₅ ^ m + 1) ^ 2 * (4 * θ ^ 2) :=
      mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
    linarith
  obtain ⟨t, ht1, ht2, hM⟩ := H5 _ _ _ _ _ _ hR.isClassDSigma hσ hai
  have ht : 0 < t := lt_of_lt_of_le (inv_pos.2 hC₅) ht1
  have hb := hR.bOf_le ht ht2
  have hup := hR.hd.bU_le_m hR.hS hh
  have hq : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  refine ⟨t * h, mul_le_mul_of_nonneg_right ((min_le_left _ _).trans ht1) hh.le,
    mul_le_of_le_one_left hh.le ht2, ?_⟩
  refine le_of_mul_le_mul_left ?_ hq
  have := mul_le_mul_of_nonneg_left hM hmm.le
  push_cast at hup this ⊢
  nlinarith

/-- **[S] Lemma 4.2**, from Proposition 5.1: `b(h) ≥ c₁` for `0 < h ≤ c`. -/
theorem exists_le_bU_of_widthBound (h51 : LargeWeightWidthBound m) (hμ : 0 < μ) (hlam : 0 < lam) :
    ∀ ρ > 0, ∃ c > 0, c ≤ 1 ∧ ∃ c₁ > 0, ∀ (e : F) (Ω : Set F) (u : F → ℝ),
      SavinSetting ρ μ lam Lam e Ω u → ∀ h, 0 < h → h ≤ c → c₁ ≤ bU Ω u e h := by
  obtain ⟨θ, hθ, κ, hκ, hκ2, H43⟩ := exists_two_mul_bU_le_of_widthBound (Lam := Lam) h51 hμ hlam
  obtain ⟨k₀, hk₀, HR⟩ := exists_rescaleHyp (m := m) (Lam := Lam) hμ hlam
  intro ρ hρ
  obtain ⟨c, hc, hc1, Hc⟩ := H43 ρ hρ
  obtain ⟨C, hC, HRρ⟩ := HR ρ hρ
  obtain ⟨c', hc', -, Hc'⟩ := HRρ 1 one_pos
  set h₀ := min c c'
  have hh₀ : 0 < h₀ := lt_min hc hc'
  set β := C⁻¹ * h₀ ^ (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)) / (2 * Real.sqrt h₀)
  have hq : 0 < Real.sqrt h₀ := Real.sqrt_pos.2 hh₀
  have hβ : 0 < β := by
    have := Real.rpow_pos_of_pos hh₀ (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + 1))
    positivity
  refine ⟨h₀, hh₀, (min_le_left _ _).trans hc1, Real.sqrt κ * min (θ / 2) β,
    mul_pos (Real.sqrt_pos.2 hκ) (lt_min (by positivity) hβ), fun e Ω u hS h hh hh0 => ?_⟩
  have hbh₀ : β ≤ bU Ω u e h₀ := by
    obtain ⟨ν, D, mm, z₀, Q, lv, hR, -, -⟩ := Hc' e Ω u hS h₀ hh₀ (min_le_right _ _)
    have h1 := hR.hd.m_le_bU hS hC hh₀
    have h2 := hR.hd.m_lower
    rw [div_le_iff₀ (by positivity)]
    push_cast at h2 ⊢
    linarith
  have key := real_induction (bU Ω u e) hκ hκ2 (fun s hs _ => hS.bU_nonneg hs)
    (fun s s' hs' hss _ => hS.bU_mono hs' hss)
    (fun H hH hH0 hbH => Hc e Ω u hS H hH (hH0.trans (min_le_left _ _)) hbH) h hh hh0
  exact le_trans (mul_le_mul_of_nonneg_left (min_le_min le_rfl hbh₀) (Real.sqrt_nonneg _)) key

/-- **[S] Theorem 3.1, the shape of `S_h`** (from Proposition 5.1): for `h ≤ c`, the John frame
`D Q` of `A_h S_h` (`A_h S_h ⊆ z₀ + D(B_n)`, `z₀ + D(B_1) ⊆ A_h S_h`, `SectionFrame`) has
`K⁻¹ √h ≤ m ≤ K √h` along `e` and `K⁻¹ h ≤ λᵢ ≤ K h` (`λᵢ` the squared semi-axes on `e^⊥`). -/
theorem exists_sectionFrame_axes_bounds (h51 : LargeWeightWidthBound m) (hμ : 0 < μ)
    (hlam : 0 < lam) :
    ∃ k₀ > 0, ∀ ρ > 0, ∃ C > 0, ∃ c > 0, ∃ K > 0, ∀ (e : F) (Ω : Set F) (u : F → ℝ),
      SavinSetting ρ μ lam Lam e Ω u → ∀ h, 0 < h → h ≤ c →
        ∃ (ν : F) (D : F ≃L[ℝ] F) (mm : ℝ) (z₀ : F) (Q : F ≃ₗᵢ[ℝ] F) (lv : Fin m → ℝ),
          RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv ∧
            K⁻¹ * Real.sqrt h ≤ mm ∧ mm ≤ K * Real.sqrt h ∧
              ∀ i, K⁻¹ * h ≤ lv i ∧ lv i ≤ K * h := by
  obtain ⟨k₀, hk₀, HR⟩ := exists_rescaleHyp (m := m) (Lam := Lam) hμ hlam
  refine ⟨k₀, hk₀, fun ρ hρ => ?_⟩
  obtain ⟨C, hC, HRρ⟩ := HR ρ hρ
  obtain ⟨c', hc', hc'1, Hc'⟩ := HRρ 1 one_pos
  obtain ⟨c₂, hc₂, -, c₁, hc₁, H42⟩ := exists_le_bU_of_widthBound (Lam := Lam) h51 hμ hlam ρ hρ
  set μ' := muV m μ k₀
  have hμ' : 0 < μ' := muV_pos hμ hk₀
  have hμ'1 : μ' ≤ 1 := (muV_le μ k₀).2.1.trans
    (by rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)
  set P := (μ' ^ 2) ^ m
  have hP : 0 < P := by positivity
  set N : ℝ := ((m + 1 : ℕ) : ℝ) with hNd
  have hN : 0 < N := by positivity
  set d := c₁ / (2 * N)
  have hd : 0 < d := by positivity
  set K₁ := k₀⁻¹ ^ 2 / P
  set K₂ := μ' ^ 2 * k₀⁻¹ ^ 2 / (P * d ^ 2)
  set K := max (max (μ' ^ 2)⁻¹ d⁻¹) (max (K₁ + 1) K₂)
  have hK1 : (μ' ^ 2)⁻¹ ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK2 : d⁻¹ ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hK3 : K₁ + 1 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK4 : K₂ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK : 0 < K := by linarith
  refine ⟨C, hC, min c' c₂, lt_min hc' hc₂, K, hK, fun e Ω u hS h hh hhc => ?_⟩
  obtain ⟨ν, D, mm, z₀, Q, lv, hR, hprod, -⟩ := Hc' e Ω u hS h hh (hhc.trans (min_le_left _ _))
  have hb := H42 e Ω u hS h hh (hhc.trans (min_le_right _ _))
  have hup := hR.hd.bU_le_m hS hh
  have hmm := hR.hd.m_pos
  have hh1 : h ≤ 1 := (hhc.trans (min_le_left _ _)).trans hc'1
  have hq : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  have hmlow : d * Real.sqrt h ≤ mm := by
    have : c₁ * Real.sqrt h ≤ 2 * N * mm := by
      have := mul_le_mul_of_nonneg_right hb hq.le
      rw [← hNd] at hup
      linarith [mul_comm (Real.sqrt h) (bU Ω u e h)]
    simp only [d]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  have hlvlow : ∀ i, μ' ^ 2 * h ≤ lv i := fun i => by
    have h1 := hR.a_ge' i
    unfold wts at h1
    rw [EReal.coe_le_coe_iff, Real.le_sqrt hμ'.le (div_nonneg (hR.lv_nonneg i) hh.le),
      le_div_iff₀ hh] at h1
    exact h1
  have hf0 : 0 ≤ μ' ^ 2 * h := by positivity
  have hPprod : ∀ s : Finset (Fin m), ∏ _i ∈ s, μ' ^ 2 * h ≤ ∏ i ∈ s, lv i := fun s =>
    Finset.prod_le_prod₀ (fun _ _ => hf0) (fun i _ => hlvlow i)
  have hdet := hR.det_sq_ge.2
  rw [← hprod] at hdet
  have hhm : 0 < h ^ m := pow_pos hh m
  have hPh : P * h ^ m = ∏ _i : Fin m, μ' ^ 2 * h := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
  -- `m² ≤ K₁ h`
  have hm2 : mm ^ 2 ≤ K₁ * h := by
    have h1 : P * h ^ m * mm ^ 2 ≤ k₀⁻¹ ^ 2 * h ^ (m + 1) :=
      (mul_le_mul_of_nonneg_right (hPh.trans_le (hPprod _)) (sq_nonneg _)).trans hdet
    rw [pow_succ h m] at h1
    simp only [K₁]
    rw [div_mul_eq_mul_div, le_div_iff₀ hP]
    have h2 : (mm ^ 2 * P) * h ^ m ≤ (k₀⁻¹ ^ 2 * h) * h ^ m := by linarith
    exact le_of_mul_le_mul_right h2 hhm
  refine ⟨ν, D, mm, z₀, Q, lv, hR, ?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ hd hK2) hq.le) hmlow
  · refine (pow_le_pow_iff_left₀ hmm.le (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt hh.le]
    refine hm2.trans (mul_le_mul_of_nonneg_right ?_ hh.le)
    nlinarith
  · exact le_trans (mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ (by positivity) hK1) hh.le)
      (hlvlow i)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hK4 hh.le)
    have he := Finset.mul_prod_erase Finset.univ lv (Finset.mem_univ i)
    have hc := Finset.mul_prod_erase Finset.univ (fun _ => μ' ^ 2 * h) (Finset.mem_univ i)
    have hE := hPprod (Finset.univ.erase i)
    have hmd : d ^ 2 * h ≤ mm ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hmlow 2
      rwa [mul_pow, Real.sq_sqrt hh.le] at this
    have hl0 := hR.lv_nonneg i
    have hE0 : 0 ≤ ∏ j ∈ Finset.univ.erase i, lv j :=
      Finset.prod_nonneg fun j _ => hR.lv_nonneg j
    -- `P hᵐ λᵢ d² h ≤ μ'² h det² ≤ μ'² h k₀⁻² h^{m+1}`
    have h1 : P * h ^ m * (lv i * (d ^ 2 * h)) ≤
        μ' ^ 2 * h * (k₀⁻¹ ^ 2 * h ^ (m + 1)) := by
      have hA : P * h ^ m ≤ μ' ^ 2 * h * ∏ j ∈ Finset.univ.erase i, lv j := by
        rw [hPh, ← hc]; exact mul_le_mul_of_nonneg_left hE hf0
      calc P * h ^ m * (lv i * (d ^ 2 * h))
          ≤ (μ' ^ 2 * h * ∏ j ∈ Finset.univ.erase i, lv j) * (lv i * mm ^ 2) :=
            mul_le_mul hA (mul_le_mul_of_nonneg_left hmd hl0) (by positivity) (by positivity)
        _ = μ' ^ 2 * h * ((lv i * ∏ j ∈ Finset.univ.erase i, lv j) * mm ^ 2) := by ring
        _ = μ' ^ 2 * h * ((∏ j, lv j) * mm ^ 2) := by rw [he]
        _ ≤ μ' ^ 2 * h * (k₀⁻¹ ^ 2 * h ^ (m + 1)) := mul_le_mul_of_nonneg_left hdet hf0
    simp only [K₂]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h2 : (lv i * (P * d ^ 2)) * (h ^ m * h) ≤ (μ' ^ 2 * k₀⁻¹ ^ 2 * h) * (h ^ m * h) := by
      rw [pow_succ h m] at h1; linarith
    exact le_of_mul_le_mul_right h2 (by positivity)

end MongeAmpere.BoundaryLocalization

end
