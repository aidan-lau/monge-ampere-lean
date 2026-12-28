/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.ClassDLinearTransport

/-!
# The normalized section is in a class `D⁰_μ̄(β)` (Savin p. 22–23)

Savin (p. 22–23): "We define the rescaling `w(x) = h⁻¹ ũ(h^{1/2} A x)` … This implies that
`w ∈ D⁰_μ̄(β₁, …, β_k, ∞, …, ∞)` for some small `μ̄`." With a normalizing frame `L` of the section
`S_h` (`NormFrame`, which absorbs Savin's `T_h⁻¹ h^{1/2} A`), the function `w = h⁻¹ u ∘ L` on
`L⁻¹ S_h`, with data `h⁻¹ ψ_h ∘ L` and `G_w = L⁻¹ G_h`
(`Boundary/Localization/SectionBoundaryData.lean`), belongs to `D⁰_μ̄(wtE a wt)`
(`IsClassD.rescale`). The constant `μ̄` depends only on `μ`, the bound `C` of the finite weights and
the frame radii `r, R`.
-/

public section

open Set Filter Topology Metric MeasureTheory
open scoped RealInnerProductSpace

namespace MongeAmpere.LocalizationClass

open MongeAmpere.BoundaryViscosity

variable {m : ℕ} {μ lam Lam : ℝ} {a : Fin m → EReal} {Ω : Set (Ep m)} {u : Ep m → ℝ}
  {φ : Ep m → EReal} {G : Set (Ep m)}

namespace IsClassD

/-- The weights of the normalized section are `≥ μ̄` (Savin p. 22, "`βᵢ ≥ c > 0`", from
`G̃_h ⊆ S̃_h`). -/
theorem rescale_wt_ge (hD : IsClassD μ 0 lam Lam a Ω u φ G) {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ i, a i ≠ ⊤ → a i ≤ (C : EReal)) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    {L : Ep m ≃L[ℝ] Ep m} {wt : Fin m → ℝ} {θ r R : ℝ}
    (hF : NormFrame a (sect Ω u h) h L wt θ r R) {μ' : ℝ} (hμ' : 0 < μ') (hμr : μ' ≤ r)
    (hμa : 2 * (R + 1) * C * μ' ≤ μ) (i : Fin m) : (μ' : EReal) ≤ wtE a wt i := by
  have hμ := hD.μ_pos
  have hμ1 := hD.μ_le_one
  set S := sect Ω u h with hS
  have hR := hF.R_pos (hμ'.trans_le hμr)
  have hup : ∀ v, IsY a v → finSq a (L v) ≤ C ^ 2 * (h * finSq (wtE a wt) v) := fun v hv => by
    rw [← hF.norm_sq v hv]; exact hD.finSq_le hC _
  by_cases hi : a i = ⊤
  · simp [wtE, hi]
  · simp only [wtE, hi, ite_false, EReal.coe_le_coe_iff]
    by_contra hlt
    push Not at hlt
    set v : Ep m := (2 * R) • EuclideanSpace.single (Fin.castSucc i) (1 : ℝ) with hv
    have hvY : IsY a v := isY_smul (isY_single ⟨i, hi, rfl⟩) _
    have hfv : finSq (wtE a wt) v = wt i ^ 2 * (2 * R) ^ 2 := by
      rw [finSq_wtE, Finset.sum_eq_single i]
      · simp [hv, hi]
      · intro j _ hji
        have : Fin.castSucc j ≠ Fin.castSucc i := fun h' => hji (Fin.castSucc_injective _ h')
        simp [hv, this]
      · simp
    have hwt := hF.wt_nonneg i
    have h1 : finSq a (L v) < μ * h := by
      have h2 := hup v hvY
      rw [hfv] at h2
      have h3 : C * (wt i * (2 * R)) < μ := by
        have : C * (wt i * (2 * R)) < C * (μ' * (2 * (R + 1))) := by
          apply mul_lt_mul_of_pos_left _ hC0
          nlinarith
        nlinarith
      have h4 : 0 ≤ C * (wt i * (2 * R)) := by positivity
      have h5 : (C * (wt i * (2 * R))) ^ 2 < μ ^ 2 := by nlinarith
      have h6 : μ ^ 2 ≤ μ := by nlinarith
      nlinarith
    have hG := hD.mem_Gsec hh1 (hF.isY_map v hvY) (by
      rw [inv_mul_lt_iff₀ hμ]; exact h1)
    have hcl : v ∈ closure (L ⁻¹' S) := by
      rw [← L.preimage_closure]; exact hG.1.2
    have hb := closure_mono hF.sub_ball hcl
    rw [closure_ball _ hR.ne'] at hb
    have : ‖v‖ ≤ R := by simpa using hb
    have hnv : ‖v‖ = 2 * R := by
      rw [hv, norm_smul]; simp [abs_of_pos hR]
    rw [hnv] at this
    linarith

/-- **Savin p. 22–23**: the normalized section `w = h⁻¹ u ∘ L` lies in `D⁰_μ̄(wtE a wt)`. -/
theorem rescale (hD : IsClassD μ 0 lam Lam a Ω u φ G) {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ i, a i ≠ ⊤ → a i ≤ (C : EReal)) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    {L : Ep m ≃L[ℝ] Ep m} {wt : Fin m → ℝ} {θ r R : ℝ}
    (hF : NormFrame a (sect Ω u h) h L wt θ r R) {μ' : ℝ} (hμ' : 0 < μ') (hμr : μ' ≤ r)
    (hμR : R ≤ μ'⁻¹) (hμ3 : μ' ≤ μ ^ 3) (hμC : 2 * C ^ 2 * μ' ≤ μ)
    (hμa : 2 * (R + 1) * C * μ' ≤ μ) :
    IsClassD μ' 0 lam Lam (wtE a wt) (L ⁻¹' sect Ω u h) (fun x => h⁻¹ * u (L x))
      (fun x => ((h⁻¹ * psiSec Ω u φ G a μ h (L x) : ℝ) : EReal))
      (L ⁻¹' Gsec Ω u G a μ h) := by
  have hμ := hD.μ_pos
  have hμ1 := hD.μ_le_one
  set S := sect Ω u h with hS
  have hSo : IsOpen S := isOpen_sect hD.isOpen hD.convexOn h
  have hSc : Convex ℝ S := convex_sect hD.convexOn h
  have hfr : frontier (L ⁻¹' S) = L ⁻¹' frontier S := (L.toHomeomorph.preimage_frontier S).symm
  have hR := hF.R_pos (hμ'.trans_le hμr)
  have hμμ : μ' ≤ μ := hμ3.trans (by nlinarith [pow_le_one₀ hμ.le hμ1 (n := 2)])
  set e : ℝ := ((m + 1 : ℕ) : ℝ) / 2
  have hdeth : Real.sqrt h ^ (m + 1) = h ^ e := sqrt_pow_eq_rpow hh.le (m + 1)
  have hhe : 0 < h ^ e := Real.rpow_pos_of_pos hh e
  -- `L x` is a `y`-vector exactly when `x` is
  have hGY : ∀ x ∈ L ⁻¹' Gsec Ω u G a μ h, IsY a x := fun x hx =>
    (hF.isY_iff x).1 (hD.isY_of_mem_G hx.1.1)
  -- the two comparisons of `finSq a ∘ L` with `h finSq (wtE a wt)`
  have hlow : ∀ v, IsY a v → μ ^ 2 * (h * finSq (wtE a wt) v) ≤ finSq a (L v) := fun v hv => by
    rw [← hF.norm_sq v hv]; exact hD.sq_norm_le_finSq (hF.isY_map v hv)
  have hup : ∀ v, IsY a v → finSq a (L v) ≤ C ^ 2 * (h * finSq (wtE a wt) v) := fun v hv => by
    rw [← hF.norm_sq v hv]; exact hD.finSq_le hC _
  have hfs : ∀ v, 0 ≤ finSq (wtE a wt) v := finSq_nonneg _
  refine
    { μ_pos := hμ'
      isOpen := hSo.preimage L.continuous
      convex := hSc.linear_preimage (L : Ep m →ₗ[ℝ] Ep m)
      convexOn := ?_
      detGE := ?_
      detLE := ?_
      nonneg := fun x hx => mul_nonneg (inv_nonneg.2 hh.le) (hD.nonneg _ hx.1)
      le_one := fun x hx => by
        rw [inv_mul_le_iff₀ hh, mul_one]; exact hx.2.le
      zero_mem := ?_
      ball_sub := ?_
      sub_ball := hF.sub_ball.trans (ball_subset_ball hμR)
      xn_nonneg := fun x hx => by
        have := hD.xn_nonneg _ hx.1
        rw [hF.xn_map] at this
        by_contra hc; push Not at hc; nlinarith [hF.θ_pos]
      vol_lower := ?_
      vol_upper := ?_
      a_ge := ?_
      G_closed := (hD.isClosed_Gsec h).preimage L.continuous
      G_sub := fun x hx => by rw [hfr]; exact hD.Gsec_sub_frontier h hx
      G_xn := fun x hx => (hGY x hx).1.le
      G_outer := ?_
      G_inner := ?_
      bdry := hasBdryData_comp L (inv_pos.2 hh) (hD.restrict_hasBdryData hh1)
      data_off := ?_
      data_lower := ?_
      data_upper := ?_ }
  · have hu : ConvexOn ℝ S u := hD.convexOn.subset (sect_subset Ω u h) hSc
    exact (hu.comp_linearMap (L : Ep m →ₗ[ℝ] Ep m)).smul (inv_nonneg.2 hh.le)
  · have h1 := (hD.detGE.mono hSo (sect_subset Ω u h)).affine_image L.symm 0 0 0 (inv_pos.2 hh)
    have himg : (fun x => L.symm x + 0) '' S = L ⁻¹' S := by
      simp only [add_zero]; exact L.image_symm_eq_preimage S
    have hconst : lam * h⁻¹ ^ (m + 1) / (L.symm : Ep m →L[ℝ] Ep m).det ^ 2 = lam := by
      have hne := hh.ne'
      rw [L.det_coe_symm, inv_pow, inv_pow, hF.det_sq hh.le]; field_simp
    rw [himg, hconst] at h1
    convert h1 using 2 with X
    simp
  · have h1 := (hD.detLE.mono hSo (sect_subset Ω u h)).affine_image L.symm 0 0 0 (inv_pos.2 hh)
    have himg : (fun x => L.symm x + 0) '' S = L ⁻¹' S := by
      simp only [add_zero]; exact L.image_symm_eq_preimage S
    have hconst : Lam * h⁻¹ ^ (m + 1) / (L.symm : Ep m →L[ℝ] Ep m).det ^ 2 = Lam := by
      have hne := hh.ne'
      rw [L.det_coe_symm, inv_pow, inv_pow, hF.det_sq hh.le]; field_simp
    rw [himg, hconst] at h1
    convert h1 using 2 with X
    simp
  · rw [hfr]
    change L 0 ∈ frontier S
    rw [map_zero]
    exact hD.Gsec_sub_frontier h
      (hD.mem_Gsec hh1 (isY_zero a) (by simpa [finSq] using hh))
  · obtain ⟨x₀, hx₀⟩ := hF.ball_sub
    exact ⟨x₀, (ball_subset_ball hμr).trans hx₀⟩
  · intro t ht ht1
    rw [sect_rescale L hh ht1, hF.volume_preimage]
    have hl := hD.vol_lower (h * t) (by positivity) (by nlinarith)
    have hte := Real.rpow_pos_of_pos ht e
    have heq : (Real.sqrt h ^ (m + 1))⁻¹ * (μ * (h * t) ^ e) = μ * t ^ e := by
      rw [Real.mul_rpow hh.le ht.le, hdeth]; field_simp
    calc ENNReal.ofReal (μ' * t ^ e) ≤ ENNReal.ofReal ((Real.sqrt h ^ (m + 1))⁻¹ *
          (μ * (h * t) ^ e)) := ENNReal.ofReal_le_ofReal (by rw [heq]; gcongr)
      _ = ENNReal.ofReal ((Real.sqrt h ^ (m + 1))⁻¹) * ENNReal.ofReal (μ * (h * t) ^ e) :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ _ := by gcongr
  · intro t ht ht1
    rw [sect_rescale L hh ht1, hF.volume_preimage]
    have hl := hD.vol_upper (h * t) (by positivity) (by nlinarith)
    have hte := Real.rpow_pos_of_pos ht e
    have heq : (Real.sqrt h ^ (m + 1))⁻¹ * (μ⁻¹ * (h * t) ^ e) = μ⁻¹ * t ^ e := by
      rw [Real.mul_rpow hh.le ht.le, hdeth]; field_simp
    calc ENNReal.ofReal ((Real.sqrt h ^ (m + 1))⁻¹) * volume (sect Ω u (h * t))
        ≤ ENNReal.ofReal ((Real.sqrt h ^ (m + 1))⁻¹) * ENNReal.ofReal (μ⁻¹ * (h * t) ^ e) := by
          gcongr
      _ = ENNReal.ofReal ((Real.sqrt h ^ (m + 1))⁻¹ * (μ⁻¹ * (h * t) ^ e)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          rw [heq]; gcongr)
  · exact fun i => hD.rescale_wt_ge hC0 hC hh hh1 hF hμ' hμr hμa i
  · intro x hx
    have hY := hGY x hx
    refine ⟨flat_wtE.2 hY.2, ?_⟩
    have h1 := hx.2
    change μ * finSq a (L x) ≤ h at h1
    have h2 := hlow x hY
    have h3 := hfs x
    have h4 : μ ^ 3 * finSq (wtE a wt) x ≤ 1 := by
      have : μ * (μ ^ 2 * (h * finSq (wtE a wt) x)) ≤ h :=
        (mul_le_mul_of_nonneg_left h2 hμ.le).trans h1
      have h5 : h * (μ ^ 3 * finSq (wtE a wt) x) ≤ h * 1 := by nlinarith
      exact le_of_mul_le_mul_left h5 hh
    exact (mul_le_mul_of_nonneg_right hμ3 h3).trans h4
  · intro x hx hxs
    have hY : IsY a (tanPart x) := isY_tanPart (flat_wtE.1 hx)
    have hfx : finSq (wtE a wt) (tanPart x) = finSq (wtE a wt) x := finSq_tanPart _ x
    refine ⟨tanPart x, ?_, fun i => tanPart_castSucc x i⟩
    have h1 : finSq (wtE a wt) x ≤ μ' := by
      rwa [inv_mul_le_iff₀ hμ', mul_one] at hxs
    have h2 := hup _ hY
    rw [hfx] at h2
    refine hD.mem_Gsec hh1 (hF.isY_map _ hY) ?_
    rw [inv_mul_lt_iff₀ hμ]
    have h3 : C ^ 2 * (h * finSq (wtE a wt) x) ≤ C ^ 2 * (h * μ') := by gcongr
    have h4 : C ^ 2 * (h * μ') < μ * h := by nlinarith [mul_pos (pow_pos hC0 2) hμ']
    linarith
  · intro z hz hzG
    rw [hfr] at hz
    rw [psiSec_of_not_mem hzG, inv_mul_cancel₀ hh.ne']
    rfl
  · intro z hz
    have hY := hGY z hz
    have hb := (hD.psiSec_bounds hz).1
    have h2 := hlow z hY
    have h3 := hfs z
    rw [EReal.coe_le_coe_iff, le_inv_mul_iff₀ hh]
    have : μ' * finSq (wtE a wt) z ≤ μ ^ 3 * finSq (wtE a wt) z :=
      mul_le_mul_of_nonneg_right hμ3 h3
    nlinarith
  · intro z hz
    have hY := hGY z hz
    have hb := (hD.psiSec_bounds hz).2
    have hle := psiSec_le (Ω := Ω) (u := u) (φ := φ) (G := G) (a := a) (μ := μ) h (L z)
    have h2 := hup z hY
    have h3 := hfs z
    rw [EReal.coe_le_coe_iff]
    refine le_min ?_ ?_
    · rw [inv_mul_le_iff₀ hh, mul_one]; exact hle
    · rw [inv_mul_le_iff₀ hh]
      have h4 : μ⁻¹ * finSq a (L z) ≤ μ⁻¹ * (C ^ 2 * (h * finSq (wtE a wt) z)) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hμ.le)
      have h5 : μ⁻¹ * C ^ 2 ≤ μ'⁻¹ := by
        rw [inv_mul_le_iff₀ hμ, ← div_eq_mul_inv, le_div_iff₀ hμ']; nlinarith
      have h6 : μ⁻¹ * (C ^ 2 * (h * finSq (wtE a wt) z)) ≤
          h * (μ'⁻¹ * finSq (wtE a wt) z) := by
        have := mul_le_mul_of_nonneg_right h5 (mul_nonneg hh.le h3)
        linarith [this]
      linarith

end IsClassD

end MongeAmpere.LocalizationClass

end
