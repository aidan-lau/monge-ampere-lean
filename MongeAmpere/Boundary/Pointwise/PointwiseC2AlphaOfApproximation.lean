/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pointwise.PolynomialApproximation
public import MongeAmpere.Boundary.Pointwise.RescaledDataExistence

/-!
# Savin's Theorem 7.1

Source: Savin, JAMS 2013 (arXiv 1101.5436), Theorem 7.1 (p. 27–28) and its proof (pp. 28–33):
Lemma 7.4 (rescaling `u_h`), Lemma 7.5 (`ũ` close to `P₀`), normalization `f(0) = 1`,
Lemma 7.6 (approximation at the scales `r₀^j`), the limit polynomial (Campanato), rescaling
back, and (7.3) for the linear term.

* `slideScale`: the linear map `x ↦ t (x + x_n ν)` (`T = ϱ₀ h^{1/2} A_h⁻¹` of [S] p. 32).
* `f_zero_mem`: `λ ≤ f(0) ≤ Λ` from (7.2) and the Hölder bound at `0`.
* `exists_pointwise_c2Alpha_of_quadraticApproximation`: **[S] Theorem 7.1** for a fixed direction
  `e`, conditional only on the premise `QuadraticApproximation` (Lemma 7.4 is
  `rescaledDataExists_holds`, Lemma 7.6 is `polynomialApproximation_holds`).
-/

public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryExpansion

open MongeAmpere MongeAmpere.BoundaryLocalization

variable {m : ℕ}

local notation "F" => EuclideanSpace ℝ (Fin (m + 1))

/-! ### The scaled sliding -/

section Slide

variable {e ν : EuclideanSpace ℝ (Fin (m + 1))} (hν : ⟪e, ν⟫ = 0) {t : ℝ} (ht : t ≠ 0)
include hν ht

theorem slideScale_left (y : F) : (t • slide e (-ν)) ((t⁻¹ • slide e ν) y) = y := by
  rw [smul_apply, smul_apply, map_smul,
    slide_slide_neg hν, smul_smul, mul_inv_cancel₀ ht, one_smul]

theorem slideScale_right (x : F) : (t⁻¹ • slide e ν) ((t • slide e (-ν)) x) = x := by
  rw [smul_apply, smul_apply, map_smul,
    slide_neg_slide hν, smul_smul, inv_mul_cancel₀ ht, one_smul]

end Slide

/-- `x ↦ t (x + x_n ν)` as a linear equivalence. -/
@[expose] noncomputable def slideScale (e ν : F) (hν : ⟪e, ν⟫ = 0) (t : ℝ) (ht : t ≠ 0) :
    F ≃L[ℝ] F :=
  ContinuousLinearEquiv.ofContinuousLinearMap (t • slide e (-ν)) (t⁻¹ • slide e ν)
    (ContinuousLinearMap.ext (slideScale_left hν ht))
    (ContinuousLinearMap.ext (slideScale_right hν ht))

section SlideFacts

variable {e ν : EuclideanSpace ℝ (Fin (m + 1))} (hν : ⟪e, ν⟫ = 0) {t : ℝ} (ht : t ≠ 0)

theorem slideScale_apply (x : F) : slideScale e ν hν t ht x = t • slide e (-ν) x := rfl

theorem slideScale_symm_coe :
    ((slideScale e ν hν t ht).symm : F →L[ℝ] F) = t⁻¹ • slide e ν := rfl

theorem inner_slideScale (x : F) : ⟪slideScale e ν hν t ht x, e⟫ = t * ⟪x, e⟫ := by
  have hν' : ⟪e, -ν⟫ = 0 := by rw [inner_neg_right, hν, neg_zero]
  rw [slideScale_apply, real_inner_smul_left, inner_slide hν']

theorem slideScale_eq_tMap {ϱ h : ℝ} (htt : t = ϱ * Real.sqrt h) (x : F) :
    slideScale e ν hν t ht x = tMap e ν h (ϱ • x) := by
  rw [slideScale_apply, tMap, smul_apply, map_smul, smul_smul, htt,
    mul_comm]

theorem norm_slide_le (he : ‖e‖ = 1) (x : F) : ‖slide e ν x‖ ≤ (1 + ‖ν‖) * ‖x‖ := by
  rw [slide_apply]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have := abs_real_inner_le_norm e x
  rw [he, one_mul] at this
  nlinarith [norm_nonneg ν]

theorem norm_slideScale_symm_le (he : ‖e‖ = 1) (htp : 0 < t) :
    ‖((slideScale e ν hν t ht).symm : F →L[ℝ] F)‖ ≤ t⁻¹ * (1 + ‖ν‖) := by
  rw [slideScale_symm_coe]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 htp.le),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_slide_le he x) (inv_nonneg.2 htp.le)

theorem det_slideScale_symm :
    ((slideScale e ν hν t ht).symm : F →L[ℝ] F).det = (t⁻¹) ^ (m + 1) := by
  rw [slideScale_symm_coe, det_smul_clm, det_slide hν, mul_one]

end SlideFacts

/-! ### `f(0)` -/

theorem f_zero_mem {ρ μ lam Lam M α : ℝ} {e : F} {Ω : Set F} {u f : F → ℝ}
    (hS : SavinSetting ρ μ lam Lam e Ω u) (hα : 0 < α) (hM : 0 ≤ M)
    (hfb : ∀ x ∈ Ω, lam ≤ f x ∧ f x ≤ Lam)
    (hf : ∀ x ∈ Ω, ‖x‖ < ρ → |f x - f 0| ≤ M * ‖x‖ ^ α) : lam ≤ f 0 ∧ f 0 ≤ Lam := by
  have hρ := hS.rho_pos
  have key : ∀ η > 0, lam - η ≤ f 0 ∧ f 0 ≤ Lam + η := by
    intro η hη
    obtain ⟨t, ht0, ht1, ht⟩ := small_rpow hα (ε := η / (M + 1)) (by positivity)
    set s := min t (ρ / 2) with hs
    have hs0 : 0 < s := lt_min ht0 (by positivity)
    have hsρ : s < ρ := (min_le_right _ _).trans_lt (by linarith)
    have hx := savin_smul_e_mem hS hs0 hsρ
    have hn : ‖s • e‖ = s := by rw [norm_smul, hS.norm_e, mul_one, Real.norm_of_nonneg hs0.le]
    have h1 := hf _ hx (by rw [hn]; exact hsρ)
    rw [hn] at h1
    have h2 := ht s hs0.le (min_le_left _ _)
    have h3 : M * s ^ α ≤ η := by
      calc M * s ^ α ≤ M * (η / (M + 1)) := mul_le_mul_of_nonneg_left h2 hM
        _ ≤ η := by
          rw [mul_div_assoc']
          rw [div_le_iff₀ (by positivity)]
          nlinarith
    have h4 := hfb _ hx
    rw [abs_le] at h1
    constructor <;> linarith [h1.1, h1.2, h4.1, h4.2]
  constructor
  · by_contra hc
    have := (key ((lam - f 0) / 2) (by linarith [not_le.1 hc])).1
    linarith [not_le.1 hc]
  · by_contra hc
    have := (key ((f 0 - Lam) / 2) (by linarith [not_le.1 hc])).2
    linarith [not_le.1 hc]

/-! ### The theorem -/

/-- **Savin, Theorem 7.1** (pointwise `C^{2,α}` at a boundary point), conditional on Lemma
7.5 (`QuadraticApproximation`). Fix the inner normal `e`, `ρ` (the constant of (7.1)–(7.4)) and the
data
bounds `M, M_q, M_p`. The face quadratic `p` satisfies `μ|x'|² ≤ p(x') ≤ μ⁻¹|x'|²` (Savin
derives this on p. 28 from (7.1), (7.4); here it is a hypothesis). There are `C, r₁ > 0` such
that for `(Ω, u)` in Savin's setting
with `det D²u = f` (viscosity), `λ ≤ f ≤ Λ` in `Ω`, `|f - f(0)| ≤ M|x|^α` in `Ω ∩ B_ρ`,
`|x_n - q(x')| ≤ M|x|^{2+α}` and `|u - p(x')| ≤ M|x|^{2+α}` on `∂Ω ∩ B_ρ`
(`‖q‖ ≤ M_q`, `‖p‖ ≤ M_p`), there is a convex quadratic `P₀ = ⟪A x, x⟫/2` with
`det D²P₀ = f(0)`, `‖D²P₀‖ ≤ C` and `|u - P₀| ≤ C|x|^{2+α}` in `Ω ∩ B_{r₁}`. -/
theorem exists_pointwise_c2Alpha_of_quadraticApproximation {μ lam Lam α : ℝ} (hμ : 0 < μ)
    (hlam : 0 < lam) (hα : 0 < α) (hα1 : α < 1)
    (h75 : ∀ k > 0, QuadraticApproximation m k α lam Lam μ) {e : F} (he : ‖e‖ = 1) :
    ∀ ρ > 0, ∀ M Mq Mp : ℝ, 0 ≤ M → 0 ≤ Mq → 0 ≤ Mp → ∃ C > 0, ∃ r₁ > 0,
      ∀ (Ω : Set F) (u f : F → ℝ) (Bq Bp : F →L[ℝ] F →L[ℝ] ℝ),
        SavinSetting ρ μ lam Lam e Ω u →
        MongeAmpere.DetHessianGEFun Ω u f → MongeAmpere.DetHessianLEFun Ω u f →
        (∀ x ∈ Ω, lam ≤ f x ∧ f x ≤ Lam) →
        (∀ x ∈ Ω, ‖x‖ < ρ → |f x - f 0| ≤ M * ‖x‖ ^ α) →
        ‖Bq‖ ≤ Mq → ‖Bp‖ ≤ Mp →
        (∀ x ∈ frontier Ω, ‖x‖ < ρ →
          |⟪x, e⟫ - Bq (tanPart e x) (tanPart e x)| ≤ M * ‖x‖ ^ (2 + α)) →
        (∀ x ∈ frontier Ω, ‖x‖ < ρ →
          |u x - Bp (tanPart e x) (tanPart e x)| ≤ M * ‖x‖ ^ (2 + α)) →
        (∀ x, μ * ‖tanPart e x‖ ^ 2 ≤ Bp (tanPart e x) (tanPart e x)) →
        (∀ x, Bp (tanPart e x) (tanPart e x) ≤ μ⁻¹ * ‖tanPart e x‖ ^ 2) →
        ∃ A : F →L[ℝ] F, (∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) ∧ (∀ v, 0 ≤ ⟪A v, v⟫) ∧
          A.det = f 0 ∧ ‖A‖ ≤ C ∧
          ∀ x ∈ Ω, ‖x‖ < r₁ → |u x - ⟪A x, x⟫ / 2| ≤ C * ‖x‖ ^ (2 + α) := by
  intro ρ hρ M Mq Mp hM hMq hMp
  have h74 := rescaledDataExists_holds (m := m) (Lam := Lam) hμ hlam
  have h76 := polynomialApproximation_holds hα hα1 he
  unfold RescaledDataExists at h74
  unfold PolynomialApproximation at h76
  obtain ⟨k, hk, Cν, hCν, H74⟩ := h74 ρ hρ
  have h75k := h75 k hk
  unfold QuadraticApproximation at h75k
  obtain ⟨C₀, hC₀1, H75⟩ := h75k hμ
  have hn0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  set ι : ℝ := ((m + 1 : ℕ) : ℝ)⁻¹ with hι
  have hι0 : 0 < ι := inv_pos.2 hn0
  set cmax := (lam ^ ι)⁻¹ with hcmax
  have hcmax0 : 0 < cmax := inv_pos.2 (Real.rpow_pos_of_pos hlam _)
  set cLam := |Lam| ^ ι with hcLam
  have hcLam0 : 0 ≤ cLam := Real.rpow_nonneg (abs_nonneg _) _
  set C₀' := C₀ * (cmax + cLam + 1) with hC₀'
  have hC₀'1 : 1 ≤ C₀' := by
    have : 1 ≤ cmax + cLam + 1 := by linarith
    nlinarith
  obtain ⟨δ, hδ, ε, hε, r₀, hr₀, hr₀1, H76⟩ := h76 C₀' hC₀'1
  set ε₁ := min ε (1 / (8 * δ)) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min hε (by positivity)
  have hε₁δ : 2 * ε₁ * δ ≤ 1 / 4 := by
    have : ε₁ ≤ 1 / (8 * δ) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set δ₅ := δ / (cmax + lam⁻¹ + 1) with hδ₅
  have hδ₅0 : 0 < δ₅ := by positivity
  obtain ⟨σ, hσ, ϱ, hϱ, hϱ1, H75'⟩ := H75 δ₅ ε₁ hδ₅0 hε₁0
  obtain ⟨h₀, hh₀, H74'⟩ := H74 α M Mq Mp σ hα hα1.le hM hMq hMp hσ
  obtain ⟨K, hK, HK⟩ := campanato_limit (m := m) hr₀ hr₀1 hα
  set N := Cν * (1 + |Real.log h₀|) with hN
  have hN0 : 0 ≤ N := by positivity
  set t := ϱ * Real.sqrt h₀ with ht
  have ht0 : 0 < t := mul_pos hϱ (Real.sqrt_pos.2 hh₀)
  set Λ₁ := t⁻¹ * (1 + N) with hΛ₁
  have hΛ₁0 : 0 < Λ₁ := by positivity
  set B₀ := C₀' + δ with hB₀
  set Ca := t ^ 2 * cLam with hCa
  set C₁ := Ca * (Λ₁ ^ 2 * (K * (B₀ + δ))) with hC₁
  set C₂ := K * δ * Ca * Λ₁ ^ (2 + α) with hC₂
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨C₁ + C₂ + 1, by positivity, Λ₁⁻¹, inv_pos.2 hΛ₁0, ?_⟩
  intro Ω u f Bq Bp hS hGE hLE hfb hf hBq hBp hq hp hpl hpu
  obtain ⟨hf0l, hf0u⟩ := f_zero_mem hS hα hM hfb hf
  have hf00 : 0 < f 0 := lt_of_lt_of_le hlam hf0l
  obtain ⟨ν, hν, hνN, hR⟩ := H74' e Ω u f Bq Bp hS hGE hLE hf hBq hBp hq hp h₀ hh₀ le_rfl
  have hsq0 : Real.sqrt h₀ ≠ 0 := (Real.sqrt_pos.2 hh₀).ne'
  have hz74 : (0 : F) ∈ closure (tDom e ν h₀ Ω) := by
    set L₀ := slideScale e ν hν (1 * Real.sqrt h₀) (by rw [one_mul]; exact hsq0)
    have hset : tDom e ν h₀ Ω = L₀ ⁻¹' Ω := by
      ext x
      simp only [tDom, mem_preimage, L₀, slideScale_eq_tMap hν _ rfl x, one_smul]
    rw [hset, closure_preimage_cle, mem_preimage, map_zero]
    exact savin_zero_mem_closure hS
  obtain ⟨γ₅, -, A₅, Bq₅, hPD⟩ := H75' (f 0) e _ _ _ _ _ hf0l hf0u hR hz74 hpl hpu
  -- normalization `c = f(0)^{-1/n}`
  set c := (f 0 ^ ι)⁻¹ with hc
  have hroot : 0 < f 0 ^ ι := Real.rpow_pos_of_pos hf00 _
  have hc0 : 0 < c := inv_pos.2 hroot
  have hcf : c ^ (m + 1) * f 0 = 1 := by
    rw [hc, inv_pow, hι, Real.rpow_inv_natCast_pow hf00.le (by omega)]
    exact inv_mul_cancel₀ hf00.ne'
  have hcmaxc : c ≤ cmax := by
    rw [hc, hcmax]
    exact inv_anti₀ (Real.rpow_pos_of_pos hlam _) (Real.rpow_le_rpow hlam.le hf0l hι0.le)
  have hcinv : c⁻¹ ≤ cLam := by
    rw [hc, inv_inv, hcLam]
    exact Real.rpow_le_rpow hf00.le (hf0u.trans (le_abs_self _)) hι0.le
  have hcn : c ^ (m + 1) ≤ lam⁻¹ := by
    have : c ^ (m + 1) = (f 0)⁻¹ := by
      exact eq_inv_of_mul_eq_one_left hcf
    rw [this]; exact inv_anti₀ hlam hf0l
  have hD1 : 0 < cmax + lam⁻¹ + 1 := by positivity
  have hδ₅' : δ₅ * (cmax + lam⁻¹ + 1) = δ := by rw [hδ₅]; field_simp
  have hC0p : 0 < C₀ := by linarith
  have hs1 : c * C₀ ≤ C₀' := by
    rw [hC₀']; exact mul_comm C₀ c ▸ mul_le_mul_of_nonneg_left (by linarith) hC0p.le
  have hs2 : c⁻¹ * C₀ ≤ C₀' := by
    rw [hC₀']; exact mul_comm C₀ c⁻¹ ▸ mul_le_mul_of_nonneg_left (by linarith) hC0p.le
  have hilam : 0 < lam⁻¹ := inv_pos.2 hlam
  have hs3 : c * δ₅ ≤ δ := by
    rw [← hδ₅']; exact mul_comm δ₅ c ▸ mul_le_mul_of_nonneg_left (by linarith) hδ₅0.le
  have hs4 : c ^ (m + 1) * δ₅ ≤ δ := by
    rw [← hδ₅']
    exact mul_comm δ₅ (c ^ (m + 1)) ▸ mul_le_mul_of_nonneg_left (by linarith) hδ₅0.le
  have hs5 : δ₅ ≤ δ := by
    rw [← hδ₅']; exact le_mul_of_one_le_right hδ₅0.le (by linarith)
  have hPD' := hPD.scale hc0 hε₁0.le hcf hs1 hs2 hC0p hs3 hs4 hs5
  -- the linear change of variables `L x = ϱ₀ h^{1/2} (x + x_n ν)`
  set L := slideScale e ν hν t ht0.ne' with hLdef
  have hL : ∀ x, ⟪L x, e⟫ = t * ⟪x, e⟫ := inner_slideScale hν ht0.ne'
  set a := c / (ϱ ^ 2 * h₀) with ha
  have ha0 : 0 < a := by positivity
  set b := c * γ₅ / ϱ with hb
  set κ := c ^ (m + 1) with hκ
  have ht2 : t ^ 2 = ϱ ^ 2 * h₀ := by rw [ht, mul_pow, Real.sq_sqrt hh₀.le]
  have hdetS : ((L.symm : F →L[ℝ] F)).det = (t⁻¹) ^ (m + 1) := det_slideScale_symm hν ht0.ne'
  have hκ' : a ^ (m + 1) * (((L.symm : F →L[ℝ] F).det) ^ 2)⁻¹ = κ := by
    rw [hdetS, ← pow_mul, inv_pow, inv_inv, mul_comm (m + 1) 2, pow_mul, ht2, ← mul_pow, ha,
      div_mul_cancel₀ _ (by positivity)]
  set W : F → ℝ := fun x => a * u (L x) - b * ⟪x, e⟫ with hWdef
  set G : F → ℝ := fun x => κ * f (L x) with hGdef
  have hLx : ∀ x, L x = tMap e ν h₀ (ϱ • x) := fun x => slideScale_eq_tMap hν ht0.ne' rfl x
  have hDset : {x | ϱ • x ∈ tDom e ν h₀ Ω} = L ⁻¹' Ω := by
    ext x; simp only [Set.mem_ofPred_eq, tDom, mem_preimage, hLx]
  have hW : (fun x => c * ((tFun e ν h₀ u (ϱ • x) - γ₅ * ⟪ϱ • x, e⟫) / ϱ ^ 2)) = W := by
    funext x
    simp only [hWdef, hLx, tFun, real_inner_smul_left, ha, hb]
    field_simp
  have hG : (fun x => c ^ (m + 1) * f (tMap e ν h₀ (ϱ • x))) = G := by
    funext x; simp only [hGdef, hLx, hκ]
  have hPD2 : PtData C₀' δ ε₁ α 1 e (L ⁻¹' Ω) W G (c • A₅) Bq₅ := by
    rw [← hDset, ← hW, ← hG]; exact hPD'
  obtain ⟨hq1, hq2, hq3, hq4, hq5, hq6, hq7⟩ := transform_qual L hS (b := b) ht0 hL ha0
  obtain ⟨hd1, hd2⟩ := transform_det L hGE hLE (b := b) ha0 hκ'
  have hPS : PtSetting C₀' δ ε₁ α e (L ⁻¹' Ω) W G (c • A₅) Bq₅ :=
    { toPtData := hPD2
      norm_e := he
      isOpen := hq1
      convex := hq2
      inner_pos := hq3
      zero_mem := hq4
      continuousOn := hq5
      convexOn := hq6
      zero := hq7
      detGE := hd1
      detLE := hd2 }
  -- Lemma 7.6 at all scales `r₀^j`
  choose γs As hAs using H76 (L ⁻¹' Ω) W G (c • A₅) Bq₅ (hPS.mono_eps hδ.le (min_le_left _ _))
  -- the boundary is flat: `x_n ≤ 2ε₁δ|x|²`
  have hfr : ∀ x ∈ frontier (L ⁻¹' Ω), ‖x‖ < 1 → ⟪x, e⟫ ≤ 2 * ε₁ * δ * ‖x‖ ^ 2 := by
    intro x hx hx1
    have h1 := hPD2.bdry_q x hx hx1
    have h2 := hPD2.q_small
    have h3 : |Bq₅ (tanPart e x) (tanPart e x)| ≤ ‖Bq₅‖ * ‖x‖ ^ 2 := by
      have := Bq₅.le_opNorm₂ (tanPart e x) (tanPart e x)
      rw [Real.norm_eq_abs] at this
      have h4 := norm_tanPart_le he x
      calc _ ≤ ‖Bq₅‖ * ‖tanPart e x‖ * ‖tanPart e x‖ := this
        _ ≤ ‖Bq₅‖ * ‖x‖ * ‖x‖ := by gcongr
        _ = _ := by ring
    have h5 : ‖x‖ ^ (2 + α) ≤ ‖x‖ ^ 2 := by
      rw [rpow_two_add_eq (norm_nonneg _) hα.le]
      exact mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one (norm_nonneg _) hx1.le hα.le)
    have h6 : ‖Bq₅‖ * ‖x‖ ^ 2 ≤ ε₁ * δ * ‖x‖ ^ 2 := by gcongr
    have h7 : ε₁ * δ * ‖x‖ ^ (2 + α) ≤ ε₁ * δ * ‖x‖ ^ 2 := by gcongr
    rw [abs_le] at h1 h3
    linarith [h1.2, h3.2]
  have hB0 : ∀ x ∈ L ⁻¹' Ω, ‖x‖ < 1 → |W x| ≤ B₀ := by
    intro x hx hx1
    have h1 := hPD2.close x hx hx1
    have h2 : |⟪(c • A₅) x, x⟫| ≤ ‖c • A₅‖ * ‖x‖ ^ 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      have := (c • A₅).le_opNorm x
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
    have h3 : ‖c • A₅‖ * ‖x‖ ^ 2 ≤ C₀' * 1 := by
      exact mul_le_mul hPD2.norm_le (pow_le_one₀ (norm_nonneg _) hx1.le) (by positivity)
        (by linarith)
    have h4 := abs_sub_abs_le_abs_sub (W x) (⟪(c • A₅) x, x⟫ / 2)
    rw [abs_div, abs_two] at h4
    rw [hB₀]
    linarith
  obtain ⟨γ', A', hA'sym, hA'lim, hA'norm, hγ', hexp⟩ :=
    HK e (L ⁻¹' Ω) W δ B₀ (2 * ε₁ * δ) γs As he hq1 hq2 hq4 hq3 (by positivity) hε₁δ hfr
      hδ.le (fun j => (hAs j).1) (fun j => (hAs j).2.2) hB0
  -- `det A' = 1`
  have hdetA' : A'.det = 1 := by
    have h1 := ((continuous_clm_det (m := m)).tendsto A').comp hA'lim
    have h2 : (fun j => (As j).det) = fun _ => (1 : ℝ) := funext fun j => (hAs j).2.1
    rw [Function.comp_def, h2] at h1
    exact tendsto_nhds_unique tendsto_const_nhds h1 |>.symm
  -- rescale back
  have hback := expansion_back L (r := 1) (K := K * δ) ht0 hL ha0 (by positivity) hα.le
    (A := A') (γ := γ') (b := b) hexp
  have hnormS : ‖(L.symm : F →L[ℝ] F)‖ ≤ Λ₁ := by
    refine (norm_slideScale_symm_le hν ht0.ne' he ht0).trans ?_
    rw [hΛ₁]; gcongr
  have hLS0 := norm_nonneg (L.symm : F →L[ℝ] F)
  have hainv : a⁻¹ ≤ Ca := by
    rw [ha, inv_div, hCa, ← ht2, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hcinv (by positivity)
  set Kb := K * δ / a * Λ₁ ^ (2 + α) with hKb
  have hback' : ∀ z ∈ Ω, ‖z‖ < Λ₁⁻¹ →
      |u z - (γ' + b) / (a * t) * ⟪z, e⟫ - ⟪backForm L a A' z, z⟫ / 2| ≤ Kb * ‖z‖ ^ (2 + α) := by
    intro z hz hzr
    have hz1 : ‖(L.symm : F →L[ℝ] F)‖ * ‖z‖ < 1 := by
      calc _ ≤ Λ₁ * ‖z‖ := by gcongr
        _ < Λ₁ * Λ₁⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hΛ₁0.ne'
    refine (hback z hz hz1).trans ?_
    rw [hKb]
    gcongr
  have hdetB : (backForm L a A').det = f 0 := by
    rw [backForm_det, hdetA', mul_one, hdetS, ← pow_mul, mul_comm (m + 1) 2, pow_mul, ← mul_pow,
      inv_pow, ← mul_inv, ht2, ha, div_mul_cancel₀ _ (by positivity),
      hc, inv_inv, hι, Real.rpow_inv_natCast_pow hf00.le (by omega)]
  have hsymB := backForm_symm L a hA'sym
  obtain ⟨hpsd, -⟩ := linear_term_zero hS hsymB (by rw [hdetB]; exact hf00.ne')
    (inv_pos.2 hΛ₁0) hα (by positivity) hback'
  have hlin := (linear_term_zero hS hsymB (by rw [hdetB]; exact hf00.ne')
    (inv_pos.2 hΛ₁0) hα (by positivity) hback').2
  refine ⟨backForm L a A', hsymB, hpsd, hdetB, ?_, ?_⟩
  · have h1 := backForm_norm_le L ha0 A'
    have h2 : ‖backForm L a A'‖ ≤ C₁ := by
      refine h1.trans ?_
      rw [hC₁]
      gcongr
    linarith
  · intro x hx hxr
    have h1 := hback' x hx hxr
    rw [hlin, zero_mul, sub_zero] at h1
    refine h1.trans ?_
    have hK2 : Kb ≤ C₂ := by
      rw [hKb, hC₂, div_eq_mul_inv]
      have : K * δ * a⁻¹ ≤ K * δ * Ca := by gcongr
      have hp : 0 ≤ Λ₁ ^ (2 + α) := by positivity
      calc K * δ * a⁻¹ * Λ₁ ^ (2 + α) ≤ K * δ * Ca * Λ₁ ^ (2 + α) := by gcongr
        _ = _ := rfl
    have hp : 0 ≤ ‖x‖ ^ (2 + α) := by positivity
    gcongr
    linarith

end MongeAmpere.BoundaryExpansion

end
