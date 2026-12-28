/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.RescaledClassD

/-!
# The rescaled function is in `D^σ_{μ'}(a)`: boundary fields and assembly

Source: Savin, arXiv 1101.5436, p. 13–16. The fields of `IsClassD` concerning `G`, the boundary
data and the graph property of `IsClassDSigma`, and the assembled
`RescaleHyp.isClassDSigma`.
-/

public section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryLocalization

open MongeAmpere MongeAmpere.LocalizationClass MongeAmpere.BoundaryViscosity

variable {m : ℕ}

local notation "F" => EuclideanSpace ℝ (Fin (m + 1))

namespace RescaleHyp

variable {ρ μ lam Lam k₀ C h mm : ℝ} {e ν z₀ : EuclideanSpace ℝ (Fin (m + 1))}
  {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
  {D : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1))}
  {Q : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))} {lv : Fin m → ℝ}

theorem frontier_pre (hR : RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv) :
    frontier (rescaleMap hR.hd.inner_nu Q D ⁻¹' secOpen Ω u h) =
      rescaleMap hR.hd.inner_nu Q D ⁻¹' (closure (secOpen Ω u h) \ secOpen Ω u h) := by
  have hpf := (rescaleMap hR.hd.inner_nu Q D).toHomeomorph.preimage_frontier (secOpen Ω u h)
  rw [ContinuousLinearEquiv.coe_toHomeomorph] at hpf
  rw [← hpf, (hR.hS.isOpen_secOpen h).frontier_eq]

theorem closure_pre (hR : RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv) :
    closure (rescaleMap hR.hd.inner_nu Q D ⁻¹' secOpen Ω u h) =
      rescaleMap hR.hd.inner_nu Q D ⁻¹' closure (secOpen Ω u h) := by
  have hpf := (rescaleMap hR.hd.inner_nu Q D).toHomeomorph.preimage_closure (secOpen Ω u h)
  rw [ContinuousLinearEquiv.coe_toHomeomorph] at hpf
  exact hpf.symm

theorem G_sub' (hR : RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv) :
    rescaleMap hR.hd.inner_nu Q D ⁻¹' (closure (secOpen Ω u h) ∩ frontier Ω) ⊆
      frontier (rescaleMap hR.hd.inner_nu Q D ⁻¹' secOpen Ω u h) := by
  rw [hR.frontier_pre]
  rintro y ⟨hcl, hfr⟩
  exact ⟨hcl, fun hS' => hR.hS.not_mem_of_mem_frontier hfr hS'.1⟩

theorem G_xn' (hR : RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv) :
    ∀ y ∈ rescaleMap hR.hd.inner_nu Q D ⁻¹' (closure (secOpen Ω u h) ∩ frontier Ω),
      xn y ≤ 2 * h / (ρ * μ * mm) := by
  rintro y ⟨hcl, hfr⟩
  have hμ := hR.hS.mu_pos
  have hρ := hR.hS.rho_pos
  have hmm := hR.hd.m_pos
  obtain ⟨-, hX, f1, -, f3, -, -⟩ := hR.G_facts hcl hfr
  rw [le_div_iff₀ (by positivity)]
  have h1 : ρ * (mm * xn y) ≤ ‖D (Q (tanPart y))‖ ^ 2 := by
    rw [inv_mul_eq_div, le_div_iff₀ hρ] at f3; linarith
  have h2 : μ * ‖D (Q (tanPart y))‖ ^ 2 ≤ 2 * h := by nlinarith
  calc xn y * (ρ * μ * mm) = μ * (ρ * (mm * xn y)) := by ring
    _ ≤ μ * ‖D (Q (tanPart y))‖ ^ 2 := mul_le_mul_of_nonneg_left h1 hμ.le
    _ ≤ 2 * h := h2

theorem G_outer' (hR : RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv) :
    ∀ y ∈ rescaleMap hR.hd.inner_nu Q D ⁻¹' (closure (secOpen Ω u h) ∩ frontier Ω),
      Flat (wts lv h) y ∧ muV m μ k₀ * finSq (wts lv h) y ≤ 1 := by
  rintro y ⟨hcl, hfr⟩
  have hμ := hR.hS.mu_pos
  have hh := hR.hh
  refine ⟨fun i hi => absurd hi (EReal.coe_ne_top _), ?_⟩
  obtain ⟨-, hX, f1, -, -, -, -⟩ := hR.G_facts hcl hfr
  rw [hR.finSq_eq, mul_div_assoc', div_le_one hh]
  have h1 : μ * ‖D (Q (tanPart y))‖ ^ 2 ≤ 2 * h := by nlinarith
  have h2 : muV m μ k₀ * ‖D (Q (tanPart y))‖ ^ 2 ≤ μ / 8 * ‖D (Q (tanPart y))‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (muV_le_eighth hμ) (sq_nonneg _)
  nlinarith

theorem G_inner' (hR : RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv) :
    ∀ y : F, Flat (wts lv h) y → (muV m μ k₀)⁻¹ * finSq (wts lv h) y ≤ 1 →
      ∃ g ∈ rescaleMap hR.hd.inner_nu Q D ⁻¹' (closure (secOpen Ω u h) ∩ frontier Ω),
        ∀ i, g (Fin.castSucc i) = y (Fin.castSucc i) := by
  intro y _ hy
  have hμ := hR.hS.mu_pos
  have hh := hR.hh
  have hmm := hR.hd.m_pos
  have hμ' := muV_pos (m := m) hμ hR.hk₀
  rw [hR.finSq_eq, inv_mul_le_iff₀ hμ', mul_one, div_le_iff₀ hh] at hy
  have hz : ⟪D (Q (tanPart y)), e⟫ = 0 := hR.frame.inner_DQ_tan y
  have hzh : ‖D (Q (tanPart y))‖ ^ 2 < μ * h / 4 := by
    have : muV m μ k₀ * h ≤ μ / 8 * h := mul_le_mul_of_nonneg_right (muV_le_eighth hμ) hh.le
    nlinarith
  obtain ⟨x, hxf, hux, hsx⟩ := hR.hd.graph _ hz hzh
  set Ψ := rescaleMap hR.hd.inner_nu Q D
  refine ⟨Ψ.symm x, ?_, fun i => ?_⟩
  · rw [mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨hR.hS.sec_subset_closure ⟨frontier_subset_closure hxf, hux⟩, hxf⟩
  · have h1 : D (Q (Ψ.symm x)) = D (Q (tanPart y + (mm⁻¹ * ⟪x, e⟫) • en m)) := by
      rw [← slide_rescaleMap hR.hd.inner_nu Q D, ContinuousLinearEquiv.apply_symm_apply, hsx,
        map_add, map_smul, hR.hQe, map_add, map_smul, hR.hd.map_e, smul_smul,
        mul_comm mm⁻¹, mul_assoc, inv_mul_cancel₀ hmm.ne', mul_one]
    have h2 := Q.injective (D.injective h1)
    rw [h2, PiLp.add_apply, PiLp.smul_apply, tanPart_castSucc, en_castSucc, smul_zero,
      add_zero]

theorem bdry' (hR : RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv) :
    HasBdryData (rescaleMap hR.hd.inner_nu Q D ⁻¹' secOpen Ω u h)
      (fun y => h⁻¹ * u (rescaleMap hR.hd.inner_nu Q D y))
      (fun y => ((h⁻¹ * u (rescaleMap hR.hd.inner_nu Q D y) : ℝ) : EReal)) := by
  set Ψ := rescaleMap hR.hd.inner_nu Q D
  have hconv : ConvexOn ℝ (Ψ ⁻¹' secOpen Ω u h) fun y => h⁻¹ * u (Ψ y) :=
    ((hR.hS.convexOn.subset secOpen_subset_closure (hR.hS.convex_secOpen h)).comp_linearMap
      (Ψ : F →ₗ[ℝ] F)).smul (inv_nonneg.2 hR.hh.le)
  have hcont : ContinuousOn (fun y => h⁻¹ * u (Ψ y)) (closure (Ψ ⁻¹' secOpen Ω u h)) := by
    rw [hR.closure_pre]
    refine continuousOn_const.mul (hR.hS.continuousOn.comp Ψ.continuous.continuousOn ?_)
    intro y hy; exact hR.hS.closure_secOpen_subset hy
  exact hasBdryData_of_continuousOn' hconv hcont

theorem data_off' (hR : RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv) :
    ∀ z ∈ frontier (rescaleMap hR.hd.inner_nu Q D ⁻¹' secOpen Ω u h),
      z ∉ rescaleMap hR.hd.inner_nu Q D ⁻¹' (closure (secOpen Ω u h) ∩ frontier Ω) →
        ((h⁻¹ * u (rescaleMap hR.hd.inner_nu Q D z) : ℝ) : EReal) = 1 := by
  intro z hz hzG
  set Ψ := rescaleMap hR.hd.inner_nu Q D
  rw [hR.frontier_pre] at hz
  have hnf : Ψ z ∉ frontier Ω := fun hf => hzG ⟨hz.1, hf⟩
  have hΩ : Ψ z ∈ Ω := by
    have hcl := hR.hS.closure_secOpen_subset hz.1
    by_contra hn
    exact hnf ⟨hcl, by rwa [hR.hS.isOpen.interior_eq]⟩
  have hle := hR.hS.le_of_mem_closure_secOpen hz.1
  have hge : h ≤ u (Ψ z) := by
    by_contra hlt; push Not at hlt; exact hz.2 ⟨hΩ, hlt⟩
  rw [le_antisymm hle hge, inv_mul_cancel₀ hR.hh.ne']
  rfl

theorem data_lower' (hR : RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv) :
    ∀ z ∈ rescaleMap hR.hd.inner_nu Q D ⁻¹' (closure (secOpen Ω u h) ∩ frontier Ω),
      ((muV m μ k₀ * finSq (wts lv h) z : ℝ) : EReal) ≤
        ((h⁻¹ * u (rescaleMap hR.hd.inner_nu Q D z) : ℝ) : EReal) := by
  rintro z ⟨hcl, hfr⟩
  have hμ := hR.hS.mu_pos
  have hμ' := muV_pos (m := m) hμ hR.hk₀
  obtain ⟨-, -, -, -, -, f5, -⟩ := hR.G_facts hcl hfr
  rw [EReal.coe_le_coe_iff, hR.finSq_eq, mul_div_assoc', inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ hR.hh.le
  have : muV m μ k₀ ≤ μ / 2 := (muV_le_eighth hμ).trans (by linarith)
  nlinarith [sq_nonneg ‖D (Q (tanPart z))‖]

theorem data_upper' (hR : RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv) :
    ∀ z ∈ rescaleMap hR.hd.inner_nu Q D ⁻¹' (closure (secOpen Ω u h) ∩ frontier Ω),
      ((h⁻¹ * u (rescaleMap hR.hd.inner_nu Q D z) : ℝ) : EReal) ≤
        ((min 1 ((muV m μ k₀)⁻¹ * finSq (wts lv h) z) : ℝ) : EReal) := by
  rintro z ⟨hcl, hfr⟩
  have hμ := hR.hS.mu_pos
  have hh := hR.hh
  have hμ' := muV_pos (m := m) hμ hR.hk₀
  obtain ⟨hux, -, -, -, -, -, f6⟩ := hR.G_facts hcl hfr
  rw [EReal.coe_le_coe_iff, le_min_iff, hR.finSq_eq]
  refine ⟨by rw [inv_mul_le_iff₀ hh, mul_one]; exact hux, ?_⟩
  rw [inv_mul_eq_div, div_le_iff₀ hh, mul_div_assoc', div_mul_cancel₀ _ hh.ne']
  have : 2 * μ⁻¹ ≤ (muV m μ k₀)⁻¹ := by
    rw [← div_eq_mul_inv, le_inv_comm₀ (by positivity) hμ', inv_div]
    have := muV_le_eighth (m := m) (k₀ := k₀) hμ
    linarith
  nlinarith [sq_nonneg ‖D (Q (tanPart z))‖]

theorem graph' (hR : RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv) :
    ∀ x ∈ rescaleMap hR.hd.inner_nu Q D ⁻¹' (closure (secOpen Ω u h) ∩ frontier Ω),
      ∀ y ∈ rescaleMap hR.hd.inner_nu Q D ⁻¹' (closure (secOpen Ω u h) ∩ frontier Ω),
        (∀ i, x (Fin.castSucc i) = y (Fin.castSucc i)) → x = y := by
  rintro y₁ ⟨hcl₁, hfr₁⟩ y₂ ⟨hcl₂, hfr₂⟩ hco
  set Ψ := rescaleMap hR.hd.inner_nu Q D
  have hμ := hR.hS.mu_pos
  have htan : tanPart y₁ = tanPart y₂ := by
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact (xn_tanPart y₁).trans (xn_tanPart y₂).symm
    · rw [tanPart_castSucc, tanPart_castSucc, hco i]
  obtain ⟨-, hX₁, f1₁, -, -, -, -⟩ := hR.G_facts hcl₁ hfr₁
  have hd₁ := hR.hd.frontier_est _ hfr₁ (hR.hS.le_of_mem_closure_secOpen hcl₁)
  have hd₂ := hR.hd.frontier_est _ hfr₂ (hR.hS.le_of_mem_closure_secOpen hcl₂)
  have hz : μ * ‖slide e ν (Ψ y₁) - ⟪Ψ y₁, e⟫ • e‖ ^ 2 ≤ 2 * h := by
    rw [hR.frame.tilde_rescaleMap]; nlinarith
  have heq : slide e ν (Ψ y₁) - ⟪Ψ y₁, e⟫ • e = slide e ν (Ψ y₂) - ⟪Ψ y₂, e⟫ • e := by
    rw [hR.frame.tilde_rescaleMap, hR.frame.tilde_rescaleMap, htan]
  exact Ψ.injective (hR.hS.eq_of_tilde_eq hR.hd.inner_nu hR.hsm hfr₁ hfr₂ hd₁.2.2.1 hd₂.2.2.1
    hz heq)

/-- **Savin p. 13–16**: the rescaled function `v = h⁻¹ u ∘ Ψ` is in `D^σ_{μ'}(a)`. -/
theorem isClassDSigma (hR : RescaleHyp ρ μ lam Lam k₀ C h e Ω u ν D mm z₀ Q lv) :
    IsClassDSigma (muV m μ k₀) (2 * h / (ρ * μ * mm)) (lam * k₀ ^ 2) (LamV lam Lam k₀)
      (wts lv h) (rescaleMap hR.hd.inner_nu Q D ⁻¹' secOpen Ω u h)
      (fun y => h⁻¹ * u (rescaleMap hR.hd.inner_nu Q D y))
      (fun y => ((h⁻¹ * u (rescaleMap hR.hd.inner_nu Q D y) : ℝ) : EReal))
      (rescaleMap hR.hd.inner_nu Q D ⁻¹' (closure (secOpen Ω u h) ∩ frontier Ω)) := by
  set Ψ := rescaleMap hR.hd.inner_nu Q D
  have hh := hR.hh
  refine ⟨⟨muV_pos hR.hS.mu_pos hR.hk₀, (hR.hS.isOpen_secOpen h).preimage Ψ.continuous,
    (hR.hS.convex_secOpen h).linear_preimage (Ψ : F →ₗ[ℝ] F), ?_, hR.detGE', hR.detLE',
    fun y hy => mul_nonneg (inv_nonneg.2 hh.le) (hR.hS.nonneg _ (subset_closure hy.1)),
    fun y hy => ?_, hR.zero_mem', hR.ball_sub', hR.sub_ball', hR.xn_nonneg', hR.vol_lower',
    hR.vol_upper', hR.a_ge', (isClosed_closure.inter isClosed_frontier).preimage Ψ.continuous,
    hR.G_sub', hR.G_xn', hR.G_outer', hR.G_inner', hR.bdry', hR.data_off', hR.data_lower',
    hR.data_upper'⟩, fun i => EReal.coe_ne_top _, hR.graph'⟩
  · exact ((hR.hS.convexOn.subset secOpen_subset_closure (hR.hS.convex_secOpen h)).comp_linearMap
      (Ψ : F →ₗ[ℝ] F)).smul (inv_nonneg.2 hh.le)
  · rw [inv_mul_le_iff₀ hh, mul_one]; exact hy.2.le

end RescaleHyp

end MongeAmpere.BoundaryLocalization

end
