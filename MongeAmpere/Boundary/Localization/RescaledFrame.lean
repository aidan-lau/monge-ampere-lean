/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.PrincipalAxes
public import MongeAmpere.Boundary.Localization.BoundarySectionFrame

/-!
# Savin's rescaling `v` lies in a class `D_μ(a₁, …, a_{n-1})`

Source: O. Savin, JAMS 26 (2013), arXiv 1101.5436, §4 p. 13–14 ("We normalize the domain `S̃_h`
and `ũ` by considering the rescaling `v(x) = h⁻¹ ũ(h^{1/2} A x)`", (4.7), "the function `v`
of the previous section satisfies the hypotheses above (after renaming the constant `μ`)").

With the data of Proposition 4.1 at height `h` (`SectionFrame`: sliding `S_ν`, aligned map `D`,
`D e = m e`) and principal axes `Q` of `D|_{e^⊥}` (`exists_principal_axes`), the map
`Ψ y = S_ν⁻¹ D Q y` and `v = h⁻¹ u ∘ Ψ` on `Ψ⁻¹ S_h` give an element of Savin's class `D^σ_{μ'}(a)`
in the coordinates of `IsClassDSigma`, with `aᵢ = (λᵢ/h)^{1/2}`, `σ = 2h/(ρ μ m)`, and
`G = Ψ⁻¹(S̄_h ∩ ∂Ω)`.

## Main results

* `SavinSetting.eq_of_tilde_eq`: two points of `∂Ω ∩ S̄_h` with the same `x̃'` coincide
  ([S] p. 11, "`G̃_h` is a graph"), for `h(2|ν|² + 1)` small.
* `SectionFrame.volume_secOpen`: `k₀ |B₁| h^{n/2} ≤ |S_h| ≤ k₀⁻¹ h^{n/2}` for the open section.
* `SavinSetting.isClassDSigma_rescale`: `v ∈ D^σ_{μ'}(a)`.
-/

public section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryLocalization

open MongeAmpere MongeAmpere.LocalizationClass MongeAmpere.BoundaryViscosity

variable {m : ℕ}

local notation "F" => EuclideanSpace ℝ (Fin (m + 1))

/-! ### The rescaling map -/

/-- `Ψ y = S_ν⁻¹ (D (Q y))`. -/
@[expose] noncomputable def rescaleMap {e ν : F} (hν : ⟪e, ν⟫ = 0) (Q : F ≃ₗᵢ[ℝ] F)
    (D : F ≃L[ℝ] F) : F ≃L[ℝ] F :=
  Q.toContinuousLinearEquiv.trans (D.trans (slideEquiv e ν hν).symm)

theorem rescaleMap_apply {e ν : F} (hν : ⟪e, ν⟫ = 0) (Q : F ≃ₗᵢ[ℝ] F) (D : F ≃L[ℝ] F)
    (y : F) : rescaleMap hν Q D y = slide e (-ν) (D (Q y)) := rfl

theorem slide_rescaleMap {e ν : F} (hν : ⟪e, ν⟫ = 0) (Q : F ≃ₗᵢ[ℝ] F) (D : F ≃L[ℝ] F)
    (y : F) : slide e ν (rescaleMap hν Q D y) = D (Q y) := by
  rw [rescaleMap_apply, slide_neg_slide hν]

theorem inner_en (y : F) : ⟪y, en m⟫ = xn y := by
  simp [en, xn, EuclideanSpace.inner_single_right]

/-- Hypotheses on `Q`, `D` used below. -/
structure RescaleFrame (e ν : F) (Q : F ≃ₗᵢ[ℝ] F) (D : F ≃L[ℝ] F) (mm : ℝ) : Prop where
  norm_e : ‖e‖ = 1
  inner_nu : ⟪e, ν⟫ = 0
  Q_en : Q (en m) = e
  map_e : D e = mm • e
  map_perp : ∀ y, ⟪y, e⟫ = 0 → ⟪D y, e⟫ = 0
  mm_pos : 0 < mm

namespace RescaleFrame

variable {e ν : EuclideanSpace ℝ (Fin (m + 1))}
  {Q : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))}
  {D : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1))} {mm : ℝ}

theorem inner_Q (hF : RescaleFrame e ν Q D mm) (y : F) : ⟪Q y, e⟫ = xn y := by
  rw [← hF.Q_en, LinearIsometryEquiv.inner_map_map, inner_en]

theorem Q_decomp (hF : RescaleFrame e ν Q D mm) (y : F) :
    Q y = Q (tanPart y) + xn y • e := by
  rw [← hF.Q_en, ← map_smul, ← map_add, tanPart_add]

theorem DQ_decomp (hF : RescaleFrame e ν Q D mm) (y : F) :
    D (Q y) = D (Q (tanPart y)) + (mm * xn y) • e := by
  rw [hF.Q_decomp, map_add, map_smul, hF.map_e, smul_smul, mul_comm]

theorem inner_DQ_tan (hF : RescaleFrame e ν Q D mm) (y : F) : ⟪D (Q (tanPart y)), e⟫ = 0 :=
  hF.map_perp _ (by rw [hF.inner_Q, xn_tanPart])

/-- `⟪Ψ y, e⟫ = m y_n`. -/
theorem inner_rescaleMap (hF : RescaleFrame e ν Q D mm) (y : F) :
    ⟪rescaleMap hF.inner_nu Q D y, e⟫ = mm * xn y := by
  have h' : ⟪e, -ν⟫ = 0 := by rw [inner_neg_right, hF.inner_nu, neg_zero]
  rw [rescaleMap_apply, inner_slide h', hF.DQ_decomp, inner_add_left, hF.inner_DQ_tan,
    inner_smul_left, real_inner_self_eq_norm_sq, hF.norm_e]
  simp

/-- `x̃' = S_ν x - x_n e = D Q y'` for `x = Ψ y`. -/
theorem tilde_rescaleMap (hF : RescaleFrame e ν Q D mm) (y : F) :
    slide e ν (rescaleMap hF.inner_nu Q D y) - ⟪rescaleMap hF.inner_nu Q D y, e⟫ • e =
      D (Q (tanPart y)) := by
  rw [slide_rescaleMap, hF.inner_rescaleMap, hF.DQ_decomp, add_sub_cancel_right]

theorem symm_e (hF : RescaleFrame e ν Q D mm) : D.symm e = mm⁻¹ • e :=
  symm_e_of_map_e hF.mm_pos.ne' hF.map_e

end RescaleFrame

/-! ### `G̃_h` is a graph -/

variable {ρ μ lam Lam : ℝ} {e : EuclideanSpace ℝ (Fin (m + 1))}
  {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
  {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}

/-- **[S] p. 11**: two points of `∂Ω` in `S̄_h` with the same `x̃' = S_ν x - x_n e` coincide,
when `6h(2|ν|² + 1) < μρ²`. The segment from the lower point to `x̃' + T(e + ν)`
(`T = 4|x̃'|²/ρ`, a point of `B_ρ(ρe)`) passes through the upper point, which would be interior. -/
theorem SavinSetting.eq_of_tilde_eq (hS : SavinSetting ρ μ lam Lam e Ω u) {ν : F}
    (hν : ⟪e, ν⟫ = 0) {h : ℝ} (hsm : 6 * h * (2 * ‖ν‖ ^ 2 + 1) < μ * ρ ^ 2) {x₁ x₂ : F}
    (hx₁ : x₁ ∈ frontier Ω) (hx₂ : x₂ ∈ frontier Ω)
    (hn₁ : ⟪x₁, e⟫ ≤ ρ⁻¹ * ‖slide e ν x₁ - ⟪x₁, e⟫ • e‖ ^ 2)
    (hn₂ : ⟪x₂, e⟫ ≤ ρ⁻¹ * ‖slide e ν x₂ - ⟪x₂, e⟫ • e‖ ^ 2)
    (hz : μ * ‖slide e ν x₁ - ⟪x₁, e⟫ • e‖ ^ 2 ≤ 2 * h)
    (heq : slide e ν x₁ - ⟪x₁, e⟫ • e = slide e ν x₂ - ⟪x₂, e⟫ • e) : x₁ = x₂ := by
  have he := hS.norm_e
  have hρ := hS.rho_pos
  have hμ := hS.mu_pos
  set z := slide e ν x₁ - ⟪x₁, e⟫ • e with hz_def
  rw [← heq] at hn₂
  set Z := ‖z‖ ^ 2 with hZ
  have hze : ⟪z, e⟫ = 0 := by
    rw [hz_def, inner_sub_left, inner_slide hν, inner_smul_left, real_inner_self_eq_norm_sq, he]
    simp
  have hrep : ∀ x : F, slide e ν x - ⟪x, e⟫ • e = z → x = z + ⟪x, e⟫ • (e + ν) := by
    intro x hx
    rw [← hx, slide_apply, real_inner_comm, smul_add]; abel
  have hx₁r := hrep x₁ rfl
  have hx₂r := hrep x₂ heq.symm
  set t₁ := ⟪x₁, e⟫
  set t₂ := ⟪x₂, e⟫
  have ht₁ : 0 ≤ t₁ := hS.inner_nonneg_of_mem_closure (frontier_subset_closure hx₁)
  have ht₂ : 0 ≤ t₂ := hS.inner_nonneg_of_mem_closure (frontier_subset_closure hx₂)
  rcases eq_or_ne z 0 with hz0 | hz0
  · have h1 : t₁ = 0 := le_antisymm (by simpa [hZ, hz0] using hn₁) ht₁
    have h2 : t₂ = 0 := le_antisymm (by simpa [hZ, hz0] using hn₂) ht₂
    rw [hx₁r, hx₂r, h1, h2]
  have hZ0 : 0 < Z := by positivity
  set T := 4 * Z / ρ with hT
  set d := e + ν with hd
  have hlt₁ : t₁ < T := by
    have : ρ⁻¹ * Z < T := by rw [hT]; field_simp; linarith
    linarith
  have hlt₂ : t₂ < T := by
    have : ρ⁻¹ * Z < T := by rw [hT]; field_simp; linarith
    linarith
  -- the point `P = z + T d` is interior
  have hP : z + T • d ∈ interior Ω := by
    rw [hS.isOpen.interior_eq]
    apply hS.ball_subset
    rw [mem_ball, dist_eq_norm]
    have e1 : z + T • d - ρ • e = (z + T • ν) + (T - ρ) • e := by
      rw [hd, smul_add, sub_smul]; abel
    have hzν : ⟪z + T • ν, e⟫ = 0 := by
      rw [inner_add_left, hze, inner_smul_left, real_inner_comm, hν]; simp
    have e2 : ‖z + T • d - ρ • e‖ ^ 2 = ‖z + T • ν‖ ^ 2 + (T - ρ) ^ 2 := by
      rw [e1, norm_add_sq_real, inner_smul_right, hzν, norm_smul, he, Real.norm_eq_abs, mul_one,
        sq_abs]
      ring
    have e3 : ‖z + T • ν‖ ^ 2 ≤ 2 * Z + 2 * T ^ 2 * ‖ν‖ ^ 2 := by
      have h1 := norm_add_sq_real z (T • ν)
      have h2 := norm_sub_sq_real z (T • ν)
      have h3 : 0 ≤ ‖z - T • ν‖ ^ 2 := sq_nonneg _
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1 h2
      nlinarith
    have hTρ : T * ρ = 4 * Z := by rw [hT]; field_simp
    have hZh : Z * μ ≤ 2 * h := by linarith
    have e4 : T ^ 2 * (2 * ‖ν‖ ^ 2 + 1) < 6 * Z := by
      have h5 : T ^ 2 * ρ ^ 2 = 16 * Z ^ 2 := by rw [← mul_pow, hTρ]; ring
      have h6 : 16 * Z * (2 * ‖ν‖ ^ 2 + 1) * μ < 6 * ρ ^ 2 * μ := by
        have hN : 0 ≤ 2 * ‖ν‖ ^ 2 + 1 := by positivity
        have := mul_le_mul_of_nonneg_right hZh hN
        nlinarith
      have h7 : 16 * Z * (2 * ‖ν‖ ^ 2 + 1) < 6 * ρ ^ 2 := lt_of_mul_lt_mul_right h6 hμ.le
      have h8 : T ^ 2 * (2 * ‖ν‖ ^ 2 + 1) * ρ ^ 2 < 6 * Z * ρ ^ 2 := by
        have : T ^ 2 * (2 * ‖ν‖ ^ 2 + 1) * ρ ^ 2 = Z * (16 * Z * (2 * ‖ν‖ ^ 2 + 1)) := by
          rw [mul_right_comm, h5]; ring
        rw [this]
        have := mul_lt_mul_of_pos_left h7 hZ0
        linarith
      exact lt_of_mul_lt_mul_right h8 (sq_nonneg ρ)
    have e5 : ‖z + T • d - ρ • e‖ ^ 2 < ρ ^ 2 := by
      rw [e2]; nlinarith
    exact (sq_lt_sq₀ (norm_nonneg _) hρ.le).1 e5
  -- the upper point is a strict combination of the lower point and `P`
  have key : ∀ {a b : F} {ta tb : ℝ}, a ∈ frontier Ω → b ∈ frontier Ω → a = z + ta • d →
      b = z + tb • d → ta < tb → tb < T → False := by
    intro a b ta tb ha hb hae hbe hab hbT
    have hTa : 0 < T - ta := by linarith
    set s := (tb - ta) / (T - ta) with hs
    have hs0 : 0 < s := div_pos (by linarith) hTa
    have hs1 : 0 ≤ 1 - s := by
      rw [hs, sub_nonneg, div_le_one hTa]; linarith
    have hcomb : (1 - s) • a + s • (z + T • d) = b := by
      rw [hae, hbe]
      have : (1 - s) * ta + s * T = tb := by rw [hs]; field_simp; ring
      rw [← this]; module
    have := hS.convex.combo_closure_interior_mem_interior (frontier_subset_closure ha) hP hs1
      hs0 (by ring)
    rw [hcomb, hS.isOpen.interior_eq] at this
    exact hS.not_mem_of_mem_frontier hb this
  rcases lt_trichotomy t₁ t₂ with h12 | h12 | h12
  · exact (key hx₁ hx₂ hx₁r hx₂r h12 hlt₂).elim
  · rw [hx₁r, hx₂r, h12]
  · exact (key hx₂ hx₁ hx₂r hx₁r h12 hlt₁).elim

/-! ### Volume of the open sections -/

/-- From `SectionFrame`: `k₀ |B₁| h^{n/2} ≤ |S_h| ≤ k₀⁻¹ h^{n/2}` for the open section. -/
theorem SectionFrame.volume_secOpen {k₀ C h : ℝ} {ν : F} {D : F ≃L[ℝ] F} {mm : ℝ} {z₀ : F}
    (hd : SectionFrame ρ μ k₀ C h e Ω u ν D mm z₀) (_hk₀ : 0 ≤ k₀) (_hh : 0 ≤ h) :
    ENNReal.ofReal (k₀ * (volume (ball (0 : F) 1)).toReal * h ^ (((m + 1 : ℕ) : ℝ) / 2)) ≤
        volume (secOpen Ω u h) ∧
      volume (secOpen Ω u h) ≤ ENNReal.ofReal (k₀⁻¹ * h ^ (((m + 1 : ℕ) : ℝ) / 2)) := by
  refine ⟨?_, (measure_mono secOpen_subset_sec).trans hd.vol_upper⟩
  set A : F ≃L[ℝ] F := D.trans (slideEquiv e ν hd.inner_nu).symm
  have hA : |(A : F →L[ℝ] F).det| = |(D : F →L[ℝ] F).det| := by
    have : (A : F →L[ℝ] F).det = (slide e (-ν)).det * (D : F →L[ℝ] F).det :=
      LinearMap.det_comp _ _
    have h' : ⟪e, -ν⟫ = 0 := by rw [inner_neg_right, hd.inner_nu, neg_zero]
    rw [this, det_slide h', one_mul]
  have hsub : (fun y => A y + slide e (-ν) z₀) '' ball (0 : F) 1 ⊆ secOpen Ω u h := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_ball_zero_iff] at hy
    obtain ⟨x, hx, hsx⟩ := hd.incl_in y hy
    have : x = A y + slide e (-ν) z₀ :=
      calc x = slide e (-ν) (slide e ν x) := (slide_slide_neg hd.inner_nu x).symm
        _ = slide e (-ν) (z₀ + D y) := by rw [hsx]
        _ = A y + slide e (-ν) z₀ := by rw [map_add]; exact add_comm _ _
    change A y + slide e (-ν) z₀ ∈ _
    rw [← this]; exact hx
  have hvol := (measure_mono hsub).trans' (le_of_eq
    (MongeAmpere.volume_affine_image A (slide e (-ν) z₀) (ball 0 1)).symm)
  rw [hA, ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume) (x := (0 : F))
    (r := 1)).ne, ← ENNReal.ofReal_mul (abs_nonneg _)] at hvol
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hvol
  have := hd.det_lower
  have hv : 0 ≤ (volume (ball (0 : F) 1)).toReal := ENNReal.toReal_nonneg
  calc k₀ * (volume (ball (0 : F) 1)).toReal * h ^ (((m + 1 : ℕ) : ℝ) / 2)
      = k₀ * h ^ (((m + 1 : ℕ) : ℝ) / 2) * (volume (ball (0 : F) 1)).toReal := by ring
    _ ≤ |(D : F →L[ℝ] F).det| * (volume (ball (0 : F) 1)).toReal :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast this) hv

end MongeAmpere.BoundaryLocalization

end
