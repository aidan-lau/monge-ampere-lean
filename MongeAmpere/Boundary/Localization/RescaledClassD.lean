/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.RescaledFrame

/-!
# The rescaled function is in Savin's class `D^σ_{μ'}(a)`

Source: O. Savin, JAMS 26 (2013), arXiv 1101.5436, p. 13–14 (the function `v` of Lemma 4.3 and
(4.7)) and p. 16 ("the function `v` of the previous section satisfies the hypotheses above
(after renaming the constant `μ`)").

`SavinSetting.isClassDSigma_rescale`: with `Ψ = rescaleMap` (`y ↦ S_ν⁻¹ D Q y`),
`v = h⁻¹ u ∘ Ψ` on `Ψ⁻¹ S_h` belongs to `D^σ_{μ'}(a)` (`IsClassDSigma`) with `aᵢ = (λᵢ/h)^{1/2}`,
`σ = 2h/(ρμm)`, `λ' = λk₀²`, `Λ' = max(Λ₊/k₀², λk₀²)`, and `μ' = muV m μ k₀` depending only on
`n, μ, k₀`.
-/

public section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryLocalization

open MongeAmpere MongeAmpere.LocalizationClass MongeAmpere.BoundaryViscosity

variable {m : ℕ}

local notation "F" => EuclideanSpace ℝ (Fin (m + 1))

/-- `|B₁|` in `ℝ^{m+1}`. -/
@[expose] noncomputable def vB (m : ℕ) : ℝ :=
  (volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)).toReal

/-- The class constant `μ'` of the rescaling. -/
@[expose] noncomputable def muV (m : ℕ) (μ k₀ : ℝ) : ℝ :=
  min (μ / (8 * (m + 1))) (min (1 / (2 * (m + 1) + 2)) (min (k₀ ^ 2 * vB m) (k₀ ^ 2)))

/-- The upper determinant constant of the rescaling. -/
@[expose] noncomputable def LamV (lam Lam k₀ : ℝ) : ℝ := max (max Lam 0 / k₀ ^ 2) (lam * k₀ ^ 2)

/-- The weights `aᵢ = (λᵢ/h)^{1/2}`. -/
@[expose] noncomputable def wts (lv : Fin m → ℝ) (h : ℝ) : Fin m → EReal :=
  fun i => ((Real.sqrt (lv i / h) : ℝ) : EReal)

theorem vB_pos : 0 < vB m := vol_ball_pos (n := m + 1)

theorem muV_pos {μ k₀ : ℝ} (hμ : 0 < μ) (hk₀ : 0 < k₀) : 0 < muV m μ k₀ := by
  have := vB_pos (m := m)
  unfold muV
  exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))

/-- [S] Def. 2.5 for data continuous up to the boundary. -/
theorem hasBdryData_of_continuousOn' {D : Set F} {u : F → ℝ}
    (hu : ConvexOn ℝ D u) (huc : ContinuousOn u (closure D)) :
    HasBdryData D u fun z => (u z : EReal) := by
  have hval := hasBdryValues_of_continuousOn huc
  unfold HasBdryValues at hval
  unfold HasBdryData envelopeGraph
  refine le_antisymm ?_ ?_
  · rw [hval]
    exact subset_inter subset_closedConvexHull (fun p hp => ⟨hp.1, mem_univ _⟩)
  · rintro p ⟨hp, hpf⟩
    have hsub : closedConvexHull ℝ (dataGraph D fun z => (u z : EReal)) ⊆
        closure (upperGraph D u) := by
      refine closedConvexHull_min ?_ (hu.convex_epigraph.closure) isClosed_closure
      rw [← hval]
      exact inter_subset_left
    exact ⟨hsub hp, hpf⟩

variable {ρ μ lam Lam : ℝ} {e : EuclideanSpace ℝ (Fin (m + 1))}
  {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}

theorem tanPart_single_castSucc (i : Fin m) :
    tanPart (EuclideanSpace.single (Fin.castSucc i) (1 : ℝ) : F) =
      EuclideanSpace.single (Fin.castSucc i) 1 := by
  have : xn (EuclideanSpace.single (Fin.castSucc i) (1 : ℝ) : F) = 0 := by
    simp [xn, (Fin.castSucc_lt_last i).ne]
  rw [tanPart, this, zero_smul, sub_zero]


theorem muV_le (μ k₀ : ℝ) :
    muV m μ k₀ ≤ μ / (8 * (m + 1)) ∧ muV m μ k₀ ≤ 1 / (2 * (m + 1) + 2) ∧
      muV m μ k₀ ≤ k₀ ^ 2 * vB m ∧ muV m μ k₀ ≤ k₀ ^ 2 :=
  ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _),
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)⟩

theorem muV_le_eighth {μ k₀ : ℝ} (hμ : 0 < μ) : muV m μ k₀ ≤ μ / 8 :=
  (muV_le μ k₀).1.trans (div_le_div_of_nonneg_left hμ.le (by norm_num)
    (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith))

/-- The hypotheses of the rescaling. -/
structure RescaleHyp (ρ μ lam Lam k₀ C h : ℝ) (e : F) (Ω : Set F) (u : F → ℝ) (ν : F)
    (D : F ≃L[ℝ] F) (mm : ℝ) (z₀ : F) (Q : F ≃ₗᵢ[ℝ] F) (lv : Fin m → ℝ) : Prop where
  hS : SavinSetting ρ μ lam Lam e Ω u
  hk₀ : 0 < k₀
  hh : 0 < h
  hd : SectionFrame ρ μ k₀ C h e Ω u ν D mm z₀
  hvol : ∀ t : ℝ, 0 < t → t ≤ 1 →
    ENNReal.ofReal (k₀ * vB m * (t * h) ^ (((m + 1 : ℕ) : ℝ) / 2)) ≤
        volume (secOpen Ω u (t * h)) ∧
      volume (secOpen Ω u (t * h)) ≤ ENNReal.ofReal (k₀⁻¹ * (t * h) ^ (((m + 1 : ℕ) : ℝ) / 2))
  hsm : 6 * h * (2 * ‖ν‖ ^ 2 + 1) < μ * ρ ^ 2
  hQe : Q (en m) = e
  hform : ∀ y : F, ‖D (Q (tanPart y))‖ ^ 2 = ∑ i, lv i * y (Fin.castSucc i) ^ 2

namespace RescaleHyp

variable {ρ μ lam Lam k₀ C h mm : ℝ} {e ν z₀ : EuclideanSpace ℝ (Fin (m + 1))}
  {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
  {D : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1))}
  {Q : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))} {lv : Fin m → ℝ}

theorem frame (hR : RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv) :
    RescaleFrame e ν Q D mm :=
  ⟨hR.hS.norm_e, hR.hd.inner_nu, hR.hQe, hR.hd.map_e, hR.hd.map_perp, hR.hd.m_pos⟩

theorem lv_eq (hR : RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv) (i : Fin m) :
    lv i = ‖D (Q (tanPart (EuclideanSpace.single (Fin.castSucc i) (1 : ℝ) : F)))‖ ^ 2 := by
  rw [hR.hform]
  simp [PiLp.single_apply, Fin.castSucc_inj]

theorem lv_nonneg (hR : RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv) (i : Fin m) :
    0 ≤ lv i := by rw [hR.lv_eq]; positivity

theorem finSq_eq (hR : RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv) (y : F) :
    finSq (wts lv h) y = ‖D (Q (tanPart y))‖ ^ 2 / h := by
  rw [hR.hform, Finset.sum_div]
  unfold finSq wts
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ite_eq_right_iff.2 (fun h' => absurd h' (EReal.coe_ne_top _)), EReal.toReal_coe,
    Real.sq_sqrt (div_nonneg (hR.lv_nonneg i) hR.hh.le)]
  ring

/-- `|det Ψ| = |det D|`. -/
theorem abs_det (hR : RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv) :
    |((rescaleMap hR.hd.inner_nu Q D : F ≃L[ℝ] F) : F →L[ℝ] F).det| =
      |(D : F →L[ℝ] F).det| := by
  have h1 : ((rescaleMap hR.hd.inner_nu Q D : F ≃L[ℝ] F) : F →L[ℝ] F).det =
      (slide e (-ν)).det * ((D : F →L[ℝ] F).det * (Q.toContinuousLinearEquiv : F →L[ℝ] F).det) := by
    rw [← LinearMap.det_comp, ← LinearMap.det_comp]; rfl
  have h' : ⟪e, -ν⟫ = 0 := by rw [inner_neg_right, hR.hd.inner_nu, neg_zero]
  have hQ1 : (Q.toContinuousLinearEquiv : F →L[ℝ] F).det ^ 2 = 1 := by
    rw [det_sq_of_norm_sq _ (fun _ => 1) fun y => ?_]
    · simp
    · simp only [one_mul]
      rw [show (Q.toContinuousLinearEquiv : F →L[ℝ] F) y = Q y from rfl,
        LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
  have hQabs : |(Q.toContinuousLinearEquiv : F →L[ℝ] F).det| = 1 := by
    have h2 : |(Q.toContinuousLinearEquiv : F →L[ℝ] F).det| ^ 2 = 1 ^ 2 := by
      rw [sq_abs, hQ1, one_pow]
    exact (pow_left_inj₀ (abs_nonneg _) zero_le_one two_ne_zero).1 h2
  rw [h1, det_slide h', one_mul, abs_mul, hQabs, mul_one]

theorem det_sq_bounds (hR : RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv) :
    k₀ ^ 2 * h ^ (m + 1) ≤ ((rescaleMap hR.hd.inner_nu Q D : F ≃L[ℝ] F) : F →L[ℝ] F).det ^ 2 ∧
      ((rescaleMap hR.hd.inner_nu Q D : F ≃L[ℝ] F) : F →L[ℝ] F).det ^ 2 ≤
        k₀⁻¹ ^ 2 * h ^ (m + 1) := by
  have hH2 := rpow_half_sq (n := m + 1) hR.hh.le
  have hk := hR.hk₀
  have h1 := pow_le_pow_left₀ (mul_nonneg hk.le (Real.rpow_nonneg hR.hh.le _)) hR.hd.det_lower 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hR.hd.det_upper 2
  rw [mul_pow, hH2] at h1 h2
  rw [← sq_abs (((rescaleMap hR.hd.inner_nu Q D : F ≃L[ℝ] F) : F →L[ℝ] F).det), hR.abs_det]
  exact ⟨h1, h2⟩

/-- The facts used at points of `G`. -/
theorem G_facts (hR : RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv) {y : F}
    (hcl : rescaleMap hR.hd.inner_nu Q D y ∈ closure (secOpen Ω u h))
    (hfr : rescaleMap hR.hd.inner_nu Q D y ∈ frontier Ω) :
    u (rescaleMap hR.hd.inner_nu Q D y) ≤ h ∧ μ * ‖rescaleMap hR.hd.inner_nu Q D y‖ ^ 2 ≤ h ∧
      ‖D (Q (tanPart y))‖ ^ 2 ≤ 2 * ‖rescaleMap hR.hd.inner_nu Q D y‖ ^ 2 ∧
      ‖rescaleMap hR.hd.inner_nu Q D y‖ ^ 2 ≤ 2 * ‖D (Q (tanPart y))‖ ^ 2 ∧
      mm * xn y ≤ ρ⁻¹ * ‖D (Q (tanPart y))‖ ^ 2 ∧
      μ / 2 * ‖D (Q (tanPart y))‖ ^ 2 ≤ u (rescaleMap hR.hd.inner_nu Q D y) ∧
      u (rescaleMap hR.hd.inner_nu Q D y) ≤ 2 * μ⁻¹ * ‖D (Q (tanPart y))‖ ^ 2 := by
  have hux := hR.hS.le_of_mem_closure_secOpen hcl
  obtain ⟨f1, f2, f3, -, f5, f6⟩ := hR.hd.frontier_est _ hfr hux
  rw [hR.frame.tilde_rescaleMap, hR.frame.inner_rescaleMap] at *
  exact ⟨hux, (hR.hS.sep_lower _ hfr).trans hux, f1, f2, f3, f5, f6⟩

theorem sect_eq (hR : RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv) {t : ℝ}
    (ht1 : t ≤ 1) :
    sect (rescaleMap hR.hd.inner_nu Q D ⁻¹' secOpen Ω u h)
        (fun y => h⁻¹ * u (rescaleMap hR.hd.inner_nu Q D y)) t =
      rescaleMap hR.hd.inner_nu Q D ⁻¹' secOpen Ω u (t * h) := by
  have hh := hR.hh
  ext y
  simp only [sect, secOpen, mem_preimage, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hy1, -⟩, hy2⟩
    refine ⟨hy1, ?_⟩
    rwa [inv_mul_lt_iff₀ hh, mul_comm] at hy2
  · rintro ⟨hy1, hy2⟩
    refine ⟨⟨hy1, hy2.trans_le (by nlinarith)⟩, ?_⟩
    rwa [inv_mul_lt_iff₀ hh, mul_comm]

theorem vol_preimage (hR : RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv) (A : Set F) :
    volume (rescaleMap hR.hd.inner_nu Q D ⁻¹' A) =
      ENNReal.ofReal |(D : F →L[ℝ] F).det|⁻¹ * volume A := by
  rw [Measure.addHaar_preimage_continuousLinearEquiv]
  have := ContinuousLinearEquiv.det_coe_symm (rescaleMap hR.hd.inner_nu Q D)
  rw [show LinearMap.det ((rescaleMap hR.hd.inner_nu Q D).symm : F →ₗ[ℝ] F) =
    ((rescaleMap hR.hd.inner_nu Q D).symm : F →L[ℝ] F).det from rfl, this, abs_inv, hR.abs_det]

/-! ### The fields of `IsClassD` -/

theorem detGE' (hR : RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv) :
    DetHessianGE (rescaleMap hR.hd.inner_nu Q D ⁻¹' secOpen Ω u h)
      (fun y => h⁻¹ * u (rescaleMap hR.hd.inner_nu Q D y)) (lam * k₀ ^ 2) := by
  set Ψ := rescaleMap hR.hd.inner_nu Q D
  have hh := hR.hh
  have h1 := (hR.hS.detGE.mono (hR.hS.isOpen_secOpen h) (fun x hx => hx.1)).affine_image Ψ.symm
    0 0 0 (inv_pos.2 hh)
  have himg : (fun x => Ψ.symm x + 0) '' secOpen Ω u h = Ψ ⁻¹' secOpen Ω u h := by
    simp only [add_zero]; exact Ψ.image_symm_eq_preimage _
  rw [himg] at h1
  refine (h1.congr fun y _ => by simp).mono_const ?_
  rw [ContinuousLinearEquiv.det_coe_symm]
  have e1 : lam * h⁻¹ ^ (m + 1) / ((Ψ : F →L[ℝ] F).det)⁻¹ ^ 2 =
      lam * ((h ^ (m + 1))⁻¹ * (Ψ : F →L[ℝ] F).det ^ 2) := by
    rw [inv_pow, inv_pow, div_inv_eq_mul]; ring
  rw [e1]
  have hhn : 0 < h ^ (m + 1) := pow_pos hh _
  have : k₀ ^ 2 ≤ (h ^ (m + 1))⁻¹ * (Ψ : F →L[ℝ] F).det ^ 2 := by
    rw [inv_mul_eq_div, le_div_iff₀ hhn]; exact hR.det_sq_bounds.1
  exact mul_le_mul_of_nonneg_left this hR.hS.lam_pos.le

theorem detLE' (hR : RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv) :
    DetHessianLE (rescaleMap hR.hd.inner_nu Q D ⁻¹' secOpen Ω u h)
      (fun y => h⁻¹ * u (rescaleMap hR.hd.inner_nu Q D y)) (LamV lam Lam k₀) := by
  set Ψ := rescaleMap hR.hd.inner_nu Q D
  have hh := hR.hh
  have hk := hR.hk₀
  have h1 := (hR.hS.detLE.mono (hR.hS.isOpen_secOpen h) (fun x hx => hx.1)).affine_image Ψ.symm
    0 0 0 (inv_pos.2 hh)
  have himg : (fun x => Ψ.symm x + 0) '' secOpen Ω u h = Ψ ⁻¹' secOpen Ω u h := by
    simp only [add_zero]; exact Ψ.image_symm_eq_preimage _
  rw [himg] at h1
  refine (h1.congr fun y _ => by simp).mono_const ?_
  rw [ContinuousLinearEquiv.det_coe_symm]
  have e1 : Lam * h⁻¹ ^ (m + 1) / ((Ψ : F →L[ℝ] F).det)⁻¹ ^ 2 =
      Lam * (h ^ (m + 1))⁻¹ * (Ψ : F →L[ℝ] F).det ^ 2 := by
    rw [inv_pow, inv_pow, div_inv_eq_mul]
  rw [e1]
  have hhn : 0 < h ^ (m + 1) := pow_pos hh _
  have hX : (h ^ (m + 1))⁻¹ * (Ψ : F →L[ℝ] F).det ^ 2 ≤ (k₀ ^ 2)⁻¹ := by
    rw [inv_mul_eq_div, div_le_iff₀ hhn, ← inv_pow]; exact hR.det_sq_bounds.2
  have hX0 : 0 ≤ (h ^ (m + 1))⁻¹ * (Ψ : F →L[ℝ] F).det ^ 2 := by positivity
  calc Lam * (h ^ (m + 1))⁻¹ * (Ψ : F →L[ℝ] F).det ^ 2
      = Lam * ((h ^ (m + 1))⁻¹ * (Ψ : F →L[ℝ] F).det ^ 2) := by ring
    _ ≤ max Lam 0 * ((h ^ (m + 1))⁻¹ * (Ψ : F →L[ℝ] F).det ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hX0
    _ ≤ max Lam 0 * (k₀ ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hX (le_max_right _ _)
    _ = max Lam 0 / k₀ ^ 2 := by rw [div_eq_mul_inv]
    _ ≤ LamV lam Lam k₀ := le_max_left _ _

theorem zero_mem' (hR : RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv) :
    (0 : F) ∈ frontier (rescaleMap hR.hd.inner_nu Q D ⁻¹' secOpen Ω u h) := by
  set Ψ := rescaleMap hR.hd.inner_nu Q D
  have hpf := Ψ.toHomeomorph.preimage_frontier (secOpen Ω u h)
  rw [ContinuousLinearEquiv.coe_toHomeomorph] at hpf
  rw [← hpf, mem_preimage]
  rw [map_zero, (hR.hS.isOpen_secOpen h).frontier_eq]
  exact ⟨hR.hS.zero_mem_closure_secOpen hR.hh, fun h0 => hR.hS.zero_not_mem h0.1⟩

theorem ball_sub' (hR : RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv) :
    ∃ x₀, ball x₀ (muV m μ k₀) ⊆ rescaleMap hR.hd.inner_nu Q D ⁻¹' secOpen Ω u h := by
  set Ψ := rescaleMap hR.hd.inner_nu Q D
  have hμ' := muV_pos (m := m) hR.hS.mu_pos hR.hk₀
  refine ⟨Q.symm (D.symm z₀), fun y hy => ?_⟩
  rw [mem_ball, dist_eq_norm] at hy
  have hw : ‖Q y - D.symm z₀‖ < 1 := by
    have : Q y - D.symm z₀ = Q (y - Q.symm (D.symm z₀)) := by
      rw [map_sub, LinearIsometryEquiv.apply_symm_apply]
    rw [this, LinearIsometryEquiv.norm_map]
    refine hy.trans_le ((muV_le μ k₀).2.1.trans ?_)
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  obtain ⟨x, hx, hsx⟩ := hR.hd.incl_in _ hw
  rw [map_sub, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel] at hsx
  have : x = Ψ y := by
    calc x = slide e (-ν) (slide e ν x) := (slide_slide_neg hR.hd.inner_nu x).symm
      _ = Ψ y := by rw [hsx]; rfl
  change Ψ y ∈ secOpen Ω u h
  rw [← this]; exact hx

theorem sub_ball' (hR : RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv) :
    rescaleMap hR.hd.inner_nu Q D ⁻¹' secOpen Ω u h ⊆ ball 0 (muV m μ k₀)⁻¹ := by
  have hμ' := muV_pos (m := m) hR.hS.mu_pos hR.hk₀
  intro y hy
  rw [mem_ball_zero_iff]
  obtain ⟨w, hw, hsw⟩ := hR.hd.incl_out _ (secOpen_subset_sec hy)
  obtain ⟨w₀, hw₀, hsw₀⟩ := hR.hd.incl_out 0 ⟨hR.hS.zero_mem_closure, by
    rw [hR.hS.zero]; exact hR.hh⟩
  rw [map_zero] at hsw₀
  rw [slide_rescaleMap] at hsw
  have hQy : Q y = w - w₀ := by
    apply D.injective
    rw [hsw, map_sub]
    have : z₀ = -D w₀ := eq_neg_of_add_eq_zero_left hsw₀.symm
    rw [this]; abel
  have hny : ‖y‖ ≤ 2 * ((m : ℝ) + 1) := by
    rw [← LinearIsometryEquiv.norm_map Q, hQy]
    have := norm_sub_le w w₀
    push_cast at hw hw₀
    linarith
  have : 2 * ((m : ℝ) + 1) + 2 ≤ (muV m μ k₀)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hμ', ← one_div]; exact (muV_le μ k₀).2.1
  linarith

theorem xn_nonneg' (hR : RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv) :
    ∀ y ∈ rescaleMap hR.hd.inner_nu Q D ⁻¹' secOpen Ω u h, 0 ≤ xn y := by
  intro y hy
  have h2 : 0 < ⟪rescaleMap hR.hd.inner_nu Q D y, e⟫ := hR.hS.inner_pos _ hy.1
  rw [hR.frame.inner_rescaleMap] at h2
  exact (pos_of_mul_pos_right h2 hR.hd.m_pos.le).le

theorem vol_lower' (hR : RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv) :
    ∀ t, 0 < t → t ≤ 1 →
      ENNReal.ofReal (muV m μ k₀ * t ^ (((m + 1 : ℕ) : ℝ) / 2)) ≤
        volume (sect (rescaleMap hR.hd.inner_nu Q D ⁻¹' secOpen Ω u h)
          (fun y => h⁻¹ * u (rescaleMap hR.hd.inner_nu Q D y)) t) := by
  intro t ht ht1
  have hh := hR.hh
  have hk := hR.hk₀
  have hvB := vB_pos (m := m)
  rw [hR.sect_eq ht1, hR.vol_preimage]
  set H := h ^ (((m + 1 : ℕ) : ℝ) / 2) with hH_def
  have hH : 0 < H := Real.rpow_pos_of_pos hh _
  have hdhi : |(D : F →L[ℝ] F).det| ≤ k₀⁻¹ * H := hR.hd.det_upper
  have hD0 : 0 < |(D : F →L[ℝ] F).det| := lt_of_lt_of_le (by positivity) hR.hd.det_lower
  have htn : 0 ≤ t ^ (((m + 1 : ℕ) : ℝ) / 2) := by positivity
  have hinv : k₀ * H⁻¹ ≤ |(D : F →L[ℝ] F).det|⁻¹ := by
    rw [← inv_inv k₀, ← mul_inv]
    exact inv_anti₀ hD0 hdhi
  calc ENNReal.ofReal (muV m μ k₀ * t ^ (((m + 1 : ℕ) : ℝ) / 2))
      ≤ ENNReal.ofReal (|(D : F →L[ℝ] F).det|⁻¹ *
          (k₀ * vB m * (t * h) ^ (((m + 1 : ℕ) : ℝ) / 2))) := by
        apply ENNReal.ofReal_le_ofReal
        rw [Real.mul_rpow ht.le hh.le, ← hH_def]
        calc muV m μ k₀ * t ^ (((m + 1 : ℕ) : ℝ) / 2)
            ≤ k₀ ^ 2 * vB m * t ^ (((m + 1 : ℕ) : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right (muV_le μ k₀).2.2.1 htn
          _ = (k₀ * H⁻¹) * (k₀ * vB m * (t ^ (((m + 1 : ℕ) : ℝ) / 2) * H)) := by
              field_simp
          _ ≤ |(D : F →L[ℝ] F).det|⁻¹ * (k₀ * vB m * (t ^ (((m + 1 : ℕ) : ℝ) / 2) * H)) :=
              mul_le_mul_of_nonneg_right hinv (by positivity)
    _ = ENNReal.ofReal |(D : F →L[ℝ] F).det|⁻¹ *
          ENNReal.ofReal (k₀ * vB m * (t * h) ^ (((m + 1 : ℕ) : ℝ) / 2)) :=
        ENNReal.ofReal_mul (inv_nonneg.2 (abs_nonneg _))
    _ ≤ _ := by gcongr; exact (hR.hvol t ht ht1).1

theorem vol_upper' (hR : RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv) :
    ∀ t, 0 < t → t ≤ 1 →
      volume (sect (rescaleMap hR.hd.inner_nu Q D ⁻¹' secOpen Ω u h)
          (fun y => h⁻¹ * u (rescaleMap hR.hd.inner_nu Q D y)) t) ≤
        ENNReal.ofReal ((muV m μ k₀)⁻¹ * t ^ (((m + 1 : ℕ) : ℝ) / 2)) := by
  intro t ht ht1
  have hh := hR.hh
  have hk := hR.hk₀
  have hμ' := muV_pos (m := m) hR.hS.mu_pos hk
  rw [hR.sect_eq ht1, hR.vol_preimage]
  set H := h ^ (((m + 1 : ℕ) : ℝ) / 2) with hH_def
  have hH : 0 < H := Real.rpow_pos_of_pos hh _
  have hdlo : k₀ * H ≤ |(D : F →L[ℝ] F).det| := hR.hd.det_lower
  have htn : 0 ≤ t ^ (((m + 1 : ℕ) : ℝ) / 2) := by positivity
  have hinv : |(D : F →L[ℝ] F).det|⁻¹ ≤ (k₀ * H)⁻¹ := inv_anti₀ (by positivity) hdlo
  have hkk : (k₀ ^ 2)⁻¹ ≤ (muV m μ k₀)⁻¹ := inv_anti₀ hμ' (muV_le μ k₀).2.2.2
  calc ENNReal.ofReal |(D : F →L[ℝ] F).det|⁻¹ * volume (secOpen Ω u (t * h))
      ≤ ENNReal.ofReal |(D : F →L[ℝ] F).det|⁻¹ *
          ENNReal.ofReal (k₀⁻¹ * (t * h) ^ (((m + 1 : ℕ) : ℝ) / 2)) := by
        gcongr; exact (hR.hvol t ht ht1).2
    _ = ENNReal.ofReal (|(D : F →L[ℝ] F).det|⁻¹ * (k₀⁻¹ * (t * h) ^ (((m + 1 : ℕ) : ℝ) / 2))) :=
        (ENNReal.ofReal_mul (inv_nonneg.2 (abs_nonneg _))).symm
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [Real.mul_rpow ht.le hh.le, ← hH_def]
        calc |(D : F →L[ℝ] F).det|⁻¹ * (k₀⁻¹ * (t ^ (((m + 1 : ℕ) : ℝ) / 2) * H))
            ≤ (k₀ * H)⁻¹ * (k₀⁻¹ * (t ^ (((m + 1 : ℕ) : ℝ) / 2) * H)) :=
              mul_le_mul_of_nonneg_right hinv (by positivity)
          _ = (k₀ ^ 2)⁻¹ * t ^ (((m + 1 : ℕ) : ℝ) / 2) := by field_simp
          _ ≤ (muV m μ k₀)⁻¹ * t ^ (((m + 1 : ℕ) : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right hkk htn

theorem a_ge' (hR : RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv) (i : Fin m) :
    ((muV m μ k₀ : ℝ) : EReal) ≤ wts lv h i := by
  have hh := hR.hh
  have hμ := hR.hS.mu_pos
  have hμ1 := hR.hS.mu_le_one
  have hμ' := muV_pos (m := m) hμ hR.hk₀
  unfold wts
  rw [EReal.coe_le_coe_iff, Real.le_sqrt hμ'.le (div_nonneg (hR.lv_nonneg i) hh.le)]
  set yi : F := EuclideanSpace.single (Fin.castSucc i) (1 : ℝ)
  have h1 := hR.hd.symm_perp _ (hR.frame.inner_DQ_tan yi)
  rw [ContinuousLinearEquiv.symm_apply_apply, LinearIsometryEquiv.norm_map, ← hR.lv_eq,
    tanPart_single_castSucc] at h1
  have hn1 : ‖yi‖ = 1 := by simp [yi]
  rw [hn1] at h1
  rw [le_div_iff₀ hh]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h2 : μ * h ≤ 32 * ((m : ℝ) + 1) ^ 2 * lv i := by push_cast at h1; linarith
  have h3 : muV m μ k₀ * (8 * ((m : ℝ) + 1)) ≤ μ := by
    have := (muV_le (m := m) μ k₀).1
    rwa [le_div_iff₀ (by positivity)] at this
  have h4 : (muV m μ k₀ * (8 * ((m : ℝ) + 1))) ^ 2 ≤ μ ^ 2 :=
    pow_le_pow_left₀ (by positivity) h3 2
  have h5 : μ ^ 2 ≤ μ := by nlinarith
  have h6 : muV m μ k₀ ^ 2 * (32 * ((m : ℝ) + 1) ^ 2) * 2 ≤ μ := by nlinarith
  have h7 : muV m μ k₀ ^ 2 * h * (32 * ((m : ℝ) + 1) ^ 2) ≤ lv i * (32 * ((m : ℝ) + 1) ^ 2) := by
    have : muV m μ k₀ ^ 2 * (32 * ((m : ℝ) + 1) ^ 2) * h ≤ μ * h := by
      have := mul_le_mul_of_nonneg_right h6 hh.le
      nlinarith [sq_nonneg (muV m μ k₀)]
    nlinarith
  exact le_of_mul_le_mul_right h7 (by positivity)

end RescaleHyp

end MongeAmpere.BoundaryLocalization

end
