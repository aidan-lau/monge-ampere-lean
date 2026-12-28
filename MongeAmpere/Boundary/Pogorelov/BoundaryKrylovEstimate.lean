/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pogorelov.PulledBackEquation
import MongeAmpere.Boundary.Pogorelov.InteriorHessianHolder
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.KrylovBoundaryEstimate
import MongeAmpere.Viscosity.Alexandrov.SmoothDirichletBall
import MongeAmpere.Pogorelov.InteriorMaximum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The uniform local boundary Krylov estimate

`exists_boundary_taylor_tangentPhi`: there are `α ∈ (0,1)`, `K` and `r > 0` depending only on
`n, k` such that for every `HalfDomainSetting` with `δ ≤ min(1/2, deltaSmall n k)`, every
tangential `τ` (`|τ| ≤ 1`, `⟪τ, e⟫ = 0`), every face point `x̄` (`ρ_δ(x̄) = 0`, `|x̄| ≤ r`) and
every `x ∈ closure Ω ∩ B̄_r`,

  `|φ_τ(x) - Dφ_τ(x̄)(x - x̄)| ≤ K |x - x̄|^{1+α}`.

Proof: MA's `exists_boundary_taylor` on the fixed ball `U₀` (constants depend on `U₀` and the
ellipticity constants only), applied to `φ̃ = η · (φ_τ ∘ Ĝ)` with the coefficient of
`exists_coeff_krylovFn`; then pull back by the chart, whose Taylor remainder is `O(|y - ȳ|²)`.
-/

public section

open Set Metric Filter Topology
open scoped InnerProductSpace
open MongeAmpere

namespace MongeAmpere.HalfDomainPogorelov

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-! ### Functions vanishing near a point -/

theorem fderiv_eq_zero_of_eventually {f : E → ℝ} {y : E} (hf : f =ᶠ[𝓝 y] fun _ => 0) :
    fderiv ℝ f y = 0 := by
  rw [hf.fderiv_eq]; exact fderiv_const_apply _

theorem gradient_eq_zero_of_eventually {f : E → ℝ} {y : E} (hf : f =ᶠ[𝓝 y] fun _ => 0) :
    gradient f y = 0 := by
  rw [gradient, fderiv_eq_zero_of_eventually hf, map_zero]

theorem hessian_eq_zero_of_eventually {f : E → ℝ} {y : E} (hf : f =ᶠ[𝓝 y] fun _ => 0) :
    hessian f y = 0 := by
  have h1 : fderiv ℝ f =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [hf.eventuallyEq_nhds] with z hz
    exact fderiv_eq_zero_of_eventually hz
  have h2 : fderiv ℝ (fderiv ℝ f) y = 0 := by rw [h1.fderiv_eq]; exact fderiv_const_apply _
  refine ContinuousLinearMap.ext fun v => ext_inner_right ℝ fun w => ?_
  rw [hessian_inner, h2]; simp

/-- `t² ≤ t^{1+α} ≤ (16/9)² s^{1+α}` for `0 ≤ t ≤ min(1, 16 s/9)`. -/
theorem rpow_chart_bounds {α t s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht0 : 0 ≤ t)
    (ht : t ≤ 16 / 9 * s) (ht1 : t ≤ 1) :
    t ^ 2 ≤ t ^ (1 + α) ∧ t ^ (1 + α) ≤ (16 / 9) ^ 2 * s ^ (1 + α) := by
  have hs : 0 ≤ s := by linarith
  refine ⟨?_, ?_⟩
  · rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge' ht0 ht1 (by linarith) (by linarith)
  · calc t ^ (1 + α) ≤ (16 / 9 * s) ^ (1 + α) := Real.rpow_le_rpow ht0 ht (by linarith)
      _ = (16 / 9 : ℝ) ^ (1 + α) * s ^ (1 + α) := Real.mul_rpow (by norm_num) hs
      _ ≤ (16 / 9 : ℝ) ^ (2 : ℝ) * s ^ (1 + α) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
            (Real.rpow_nonneg hs _)
      _ = (16 / 9) ^ 2 * s ^ (1 + α) := by rw [Real.rpow_two]

variable [NeZero n]

theorem krylovFn_eventually_zero {k : ℝ} (hk : 0 < k) {δ : ℝ} {e τ : E} {u : E → ℝ} {y : E}
    (hy : chartRad n k / 2 < ‖y‖) : krylovFn n hk δ e τ u =ᶠ[𝓝 y] fun _ => 0 := by
  filter_upwards [krylovBump_eventually_zero hk hy] with z hz
  simp [krylovFn, hz]

namespace HalfDomainSetting

variable {δ k : ℝ} {e : EuclideanSpace ℝ (Fin n)} {Ω V : Set (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → ℝ}

/-- `Dφ̃ = η D(φ∘Ĝ) + (φ∘Ĝ) Dη`, and `|Dφ̃| ≤ 2 tanLip + phiBound · M` on `closure U₀ ∩ B_{ρ₁}`. -/
theorem norm_fderiv_krylovFn_le (h : HalfDomainSetting δ k e Ω V u) (hk : 0 < k)
    (hδ2 : δ ≤ 1 / 2) (hδs : δ ≤ deltaSmall n k) {τ : E} (hτ : ‖τ‖ ≤ 1) {M : ℝ}
    (hM : ∀ y : E, ‖fderiv ℝ (krylovBump n hk) y‖ ≤ M) {y : E} (hyU : modelQ y ≤ 0)
    (hyr : ‖y‖ ≤ chartRad n k) :
    ‖fderiv ℝ (krylovFn n hk δ e τ u) y‖ ≤ 2 * tanLip n k + phiBound n k * M := by
  have he := h.norm_e
  have hδ := h.delta_nonneg
  have hy4 : ‖y‖ ≤ 1 / 4 := hyr.trans (chartRad_le_quarter n k)
  set x := chartMap δ e y with hxdef
  have hx : x ∈ closure Ω := h.chartMap_mem_closure hδ2 hyr hyU
  have hxr : ‖x‖ ≤ pogRadius n k := h.norm_chartMap_le_pogRadius hδ2 hyr
  have hxk2 : ‖x‖ ≤ k / 2 := hxr.trans (pogRadius_le h.k_pos h.k_le_one)
  set φ := tangentPhi δ e τ u
  set η := krylovBump n hk
  have hφx : ContDiffAt ℝ 2 φ x := h.contDiffAt_tangentPhi τ hx
  have hψ : ContDiffAt ℝ 2 (fun z => φ (chartMap δ e z)) y :=
    contDiffAt_comp_chartMap he hδ hδ2 hy4 hφx
  have hTL : 0 ≤ tanLip n k := by
    have := hessBound_pos n hk; have := lipConst_pos n hk; unfold tanLip; positivity
  have hDφ : ‖fderiv ℝ φ x‖ ≤ tanLip n k := h.norm_fderiv_tangentPhi_le hδ2 hδs hτ hx hxr
  have hDψ : ‖fderiv ℝ (fun z => φ (chartMap δ e z)) y‖ ≤ 2 * tanLip n k := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [fderiv_comp_chartMap_apply he hδ hδ2 hy4 (hφx.differentiableAt (by norm_num)),
      Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith [(chartSigma_bounds he hδ hδ2 hy4).1])]
    have h5 : |fderiv ℝ φ x (chartO δ e y v)| ≤ tanLip n k * ‖v‖ := by
      refine (abs_clm_apply_le _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]; gcongr
    have hσ2 := (chartSigma_bounds he hδ hδ2 hy4).2
    calc chartSigma δ e y * |fderiv ℝ φ x (chartO δ e y v)| ≤ 2 * (tanLip n k * ‖v‖) :=
          mul_le_mul (by linarith) h5 (abs_nonneg _) (by norm_num)
      _ = 2 * tanLip n k * ‖v‖ := by ring
  have hφ0 : |φ x| ≤ phiBound n k := h.abs_tangentPhi_le hδ2 hτ hx hxk2
  rw [show krylovFn n hk δ e τ u = fun z => η z * φ (chartMap δ e z) from rfl,
    fderiv_fun_mul ((η.contDiff (n := 1)).contDiffAt.differentiableAt (by norm_num))
      (hψ.differentiableAt (by norm_num))]
  calc ‖η y • fderiv ℝ (fun z => φ (chartMap δ e z)) y + φ (chartMap δ e y) • fderiv ℝ η y‖
      ≤ |η y| * ‖fderiv ℝ (fun z => φ (chartMap δ e z)) y‖ + |φ x| * ‖fderiv ℝ η y‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 * (2 * tanLip n k) + phiBound n k * M := by
        rw [abs_of_nonneg η.nonneg]
        have hφb : 0 ≤ phiBound n k := by have := lipConst_pos n hk; unfold phiBound; positivity
        exact add_le_add (mul_le_mul η.le_one hDψ (norm_nonneg _) zero_le_one)
          (mul_le_mul hφ0 (hM y) (norm_nonneg _) hφb)
    _ = 2 * tanLip n k + phiBound n k * M := by ring

end HalfDomainSetting

omit [NeZero n] in
theorem krylovLam_pos (n : ℕ) {k : ℝ} (hk : 0 < k) : 0 < krylovLam n k := by
  have := hessBound_pos n hk; unfold krylovLam; positivity

omit [NeZero n] in
theorem krylovLam_le_krylovLAM (n : ℕ) {k : ℝ} (hk : 0 < k) : krylovLam n k ≤ krylovLAM n k := by
  have hE0 := ellipConst_pos n hk
  have hH0 := hessBound_pos n hk
  unfold krylovLam krylovLAM
  have h1 : (hessBound n k)⁻¹ ≤ (ellipConst n k)⁻¹ :=
    (inv_le_inv₀ hH0 hE0).2 (ellipConst_le_hessBound n hk)
  have h2 : 0 ≤ (hessBound n k)⁻¹ := by positivity
  nlinarith

/-- **Item 1: the uniform local boundary Krylov estimate.** Constants depend only on `n, k`. -/
theorem exists_boundary_taylor_tangentPhi {k : ℝ} (hk : 0 < k) :
    ∃ α K r : ℝ, 0 < α ∧ α < 1 ∧ 0 ≤ K ∧ 0 < r ∧
      ∀ (δ : ℝ) (e : E) (Ω V : Set E) (u : E → ℝ), HalfDomainSetting δ k e Ω V u →
        δ ≤ 1 / 2 → δ ≤ deltaSmall n k → ∀ τ : E, ‖τ‖ ≤ 1 → ⟪τ, e⟫_ℝ = 0 →
        ∀ xb : E, ‖xb‖ ≤ r → rhoDelta δ e xb = 0 → ∀ x ∈ closure Ω, ‖x‖ ≤ r →
          |tangentPhi δ e τ u x - fderiv ℝ (tangentPhi δ e τ u) xb (x - xb)| ≤
            K * ‖x - xb‖ ^ (1 + α) := by
  obtain ⟨c₂, hc₂0, hc₂⟩ := exists_norm_fderiv_fderiv_chartMap_le (n := n)
  obtain ⟨M, hM0, hM⟩ := exists_krylovBump_bound (n := n) hk
  have hE0 := ellipConst_pos n hk
  have hH0 := hessBound_pos n hk
  have hlam := krylovLam_pos n hk
  have hLam := krylovLam_le_krylovLAM n hk
  have hU : MongeAmpere.IsSmoothUniformlyConvexDomain (modelDom (n := n)) :=
    isSmoothUniformlyConvexDomain_ball _ (by norm_num)
  obtain ⟨α, CB, hα0, hα1, hB⟩ := exists_boundary_taylor hU hlam hLam
  have hTL : 0 ≤ tanLip n k := by
    have := lipConst_pos n hk; unfold tanLip; positivity
  have hφb : 0 ≤ phiBound n k := by have := lipConst_pos n hk; unfold phiBound; positivity
  have hTT : 0 ≤ tanTrace n k := by
    unfold tanTrace; exact add_nonneg (by positivity) (div_nonneg (by positivity) hE0.le)
  have hLAM0 : 0 ≤ krylovLAM n k := mul_nonneg (by norm_num) (inv_nonneg.2 hE0.le)
  have hB0 : 0 ≤ tanLip n k * c₂ + phiBound n k * M + 4 * M * tanLip n k := by
    have := mul_nonneg hTL hc₂0; have := mul_nonneg hφb hM0
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hM0) hTL; linarith
  have hrest : 0 ≤ tanTrace n k + n * krylovLAM n k *
      (tanLip n k * c₂ + phiBound n k * M + 4 * M * tanLip n k) := by
    have := mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hLAM0) hB0; linarith
  have hC₀0 : 0 ≤ krylovC0 n k c₂ M := by
    unfold krylovC0; have := mul_nonneg hφb hM0; linarith
  have hρ₁ := chartRad_pos n hk
  have hρ₁4 := chartRad_le_quarter n k
  have hρ₁r := chartRad_le n k
  have hK0 : 0 ≤ (max CB 0 * krylovC0 n k c₂ M + tanLip n k * c₂) * (16 / 9) ^ 2 :=
    mul_nonneg (add_nonneg (mul_nonneg (le_max_right _ _) hC₀0) (mul_nonneg hTL hc₂0))
      (by norm_num)
  refine ⟨α, (max CB 0 * krylovC0 n k c₂ M + tanLip n k * c₂) * (16 / 9) ^ 2,
    3 * chartRad n k / 16, hα0, hα1, hK0, by positivity, ?_⟩
  intro δ e Ω V u h hδ2 hδs τ hτ hτe xb hxb hxb0 x hx hxr
  have he := h.norm_e
  have hδ := h.delta_nonneg
  have hc₂' : ∀ y : E, ‖y‖ ≤ 1 / 4 → ‖fderiv ℝ (fderiv ℝ (chartMap δ e)) y‖ ≤ c₂ :=
    hc₂ e he δ hδ hδ2
  set ρ₁ := chartRad n k with hρ₁def
  set C₀ := krylovC0 n k c₂ M with hC₀def
  set φ := tangentPhi δ e τ u with hφdef
  set f := krylovFn n hk δ e τ u with hfdef
  classical
  -- the coefficient
  set a : E → E →L[ℝ] E := fun y => if hy : y ∈ modelDom ∧ ‖y‖ < ρ₁ then
      Classical.choose (h.exists_coeff_krylovFn hk hδ2 hδs hτ hc₂' hM hy.1 hy.2)
    else krylovLam n k • ContinuousLinearMap.id ℝ E with hadef
  have ha : ∀ y ∈ modelDom, MongeAmpere.EllipticCoeff (krylovLam n k) (krylovLAM n k) (a y) ∧
      |MongeAmpere.traceComp (a y) (hessian f y)| ≤ C₀ := by
    intro y hyU
    by_cases hy : y ∈ modelDom ∧ ‖y‖ < ρ₁
    · have := Classical.choose_spec (h.exists_coeff_krylovFn hk hδ2 hδs hτ hc₂' hM hy.1 hy.2)
      simp only [hadef]
      rw [dite_eq_left_of_eq_true (eq_true hy)]
      exact this
    · have hyr : ρ₁ ≤ ‖y‖ := by
        by_contra hlt; exact hy ⟨hyU, lt_of_not_ge hlt⟩
      simp only [hadef]
      rw [dite_eq_right_of_eq_false (eq_false hy)]
      refine ⟨fun ξ => ?_, ?_⟩
      · rw [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
          real_inner_self_eq_norm_sq]
        exact ⟨le_rfl, mul_le_mul_of_nonneg_right hLam (sq_nonneg _)⟩
      · rw [hessian_eq_zero_of_eventually (krylovFn_eventually_zero hk (by linarith))]
        simpa [MongeAmpere.traceComp] using hC₀0
  -- the open set `O`
  set U2 : Set E := {x | ContDiffAt ℝ 2 φ x} with hU2def
  have hU2 : IsOpen U2 := isOpen_setOf_contDiffAt_two φ
  have hcont : ContinuousOn (chartMap δ e) (ball 0 ρ₁) := fun z hz =>
    (contDiffAt_chartMap (m := 0) (chartW_ne_zero he hδ hδ2 (by
      rw [mem_ball, dist_zero_right] at hz; linarith))).continuousAt.continuousWithinAt
  set O : Set E := (ball 0 ρ₁ ∩ chartMap δ e ⁻¹' U2) ∪ {y | ρ₁ / 2 < ‖y‖} with hOdef
  have hOo : IsOpen O :=
    (hcont.isOpen_inter_preimage isOpen_ball hU2).union (isOpen_lt continuous_const continuous_norm)
  have hUO : closure modelDom ⊆ O := by
    intro y hy
    rw [mem_closure_modelDom_iff] at hy
    by_cases hyr : ρ₁ / 2 < ‖y‖
    · exact Or.inr hyr
    · push Not at hyr
      refine Or.inl ⟨by rw [mem_ball, dist_zero_right]; linarith, ?_⟩
      exact h.contDiffAt_tangentPhi τ (h.chartMap_mem_closure hδ2 (by linarith) hy)
  have hfO : ContDiffOn ℝ 2 f O := by
    intro y hy
    refine ContDiffAt.contDiffWithinAt ?_
    rcases hy with ⟨hy1, hy2⟩ | hy
    · rw [mem_ball, dist_zero_right] at hy1
      exact (krylovBump n hk).contDiff.contDiffAt.mul
        (contDiffAt_comp_chartMap he hδ hδ2 (by linarith) hy2)
    · exact contDiffAt_const.congr_of_eventuallyEq (krylovFn_eventually_zero hk hy)
  have hzero : ∀ y ∈ frontier modelDom, f y = 0 := by
    intro y hy
    rw [mem_frontier_modelDom_iff] at hy
    by_cases hyr : ρ₁ / 2 ≤ ‖y‖
    · simp [hfdef, krylovFn, krylovBump_eq_zero hk hyr]
    · push Not at hyr
      have h0 := h.rhoDelta_chartMap_eq_zero hδ2 (by linarith) hy
      have hk' := h.norm_chartMap_lt_k hδ2 (by linarith : ‖y‖ ≤ ρ₁)
      simp [hfdef, krylovFn, h.tangentPhi_eq_zero hk' h0 hτe]
  have hgrad : ∀ y ∈ closure modelDom, ‖gradient f y‖ ≤ C₀ := by
    intro y hy
    rw [mem_closure_modelDom_iff] at hy
    by_cases hyr : ρ₁ / 2 < ‖y‖
    · rw [gradient_eq_zero_of_eventually (krylovFn_eventually_zero hk hyr), norm_zero]
      exact hC₀0
    · push Not at hyr
      have hn : ‖gradient f y‖ = ‖fderiv ℝ f y‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map _
      rw [hn]
      refine (h.norm_fderiv_krylovFn_le hk hδ2 hδs hτ (fun z => (hM z).1) hy
        (by linarith)).trans ?_
      rw [hC₀def]; unfold krylovC0; linarith
  have hB' := hB a f O C₀ hOo hUO hfO (fun y hy => (ha y hy).1) (fun y hy => (ha y hy).2)
    hzero hgrad
  -- pull back to `x`-space
  have hr : 3 * ρ₁ / 16 ≤ 3 / 64 := by linarith
  have hxb4 : ‖xb‖ ≤ 1 / 4 := by linarith
  have hx4 : ‖x‖ ≤ 1 / 4 := by linarith
  set yb := chartInv δ e xb with hybdef
  set y := chartInv δ e x with hydef
  have hyb : ‖yb‖ ≤ ρ₁ / 4 := (norm_chartInv_le he hδ hδ2 hxb4).trans (by linarith)
  have hy : ‖y‖ ≤ ρ₁ / 4 := (norm_chartInv_le he hδ hδ2 hx4).trans (by linarith)
  have hyb4 : ‖yb‖ ≤ 1 / 4 := by linarith
  have hy4 : ‖y‖ ≤ 1 / 4 := by linarith
  have hGyb : chartMap δ e yb = xb := chartMap_chartInv hδ hδ2 xb
  have hGy : chartMap δ e y = x := chartMap_chartInv hδ hδ2 x
  have hybF : yb ∈ frontier modelDom := by
    rw [mem_frontier_modelDom_iff]
    have h1 := rhoDelta_chartMap he hδ hδ2 hyb4
    rw [hGyb, hxb0, zero_mul] at h1
    rw [modelQ]; linarith
  have hyC : y ∈ closure modelDom :=
    mem_closure_modelDom_iff.2 (h.modelQ_chartInv_nonpos hδ2 hx (by linarith))
  have hT := hB' yb hybF y hyC
  have hxbk : ‖xb‖ < k := by
    have := pogRadius_le (n := n) h.k_pos h.k_le_one
    have := pogRadius_pos n hk
    linarith
  have hxbC : xb ∈ closure Ω :=
    frontier_subset_closure (h.mem_frontier_of_rhoDelta_eq_zero hxbk hxb0)
  have hφxb : φ xb = 0 := h.tangentPhi_eq_zero hxbk hxb0 hτe
  have hφd : ContDiffAt ℝ 2 φ xb := h.contDiffAt_tangentPhi τ hxbC
  have hfy : f y = φ x := by
    simp only [hfdef, krylovFn, krylovBump_eq_one hk hy, hGy, one_mul]
    rfl
  have hGd : DifferentiableAt ℝ (chartMap δ e) yb :=
    (contDiffAt_chartMap (m := 1) (chartW_ne_zero he hδ hδ2 hyb4)).differentiableAt
      (by norm_num)
  have hφd' : DifferentiableAt ℝ φ (chartMap δ e yb) := by
    rw [hGyb]; exact hφd.differentiableAt (by norm_num)
  have hψd : DifferentiableAt ℝ (fun z => φ (chartMap δ e z)) yb := hφd'.comp yb hGd
  have hgradyb : ∀ v : E, ⟪gradient f yb, v⟫_ℝ =
      fderiv ℝ φ xb (fderiv ℝ (chartMap δ e) yb v) := by
    intro v
    rw [MongeAmpere.inner_gradient_eq_fderiv_apply, hfdef,
      show krylovFn n hk δ e τ u = fun z => krylovBump n hk z * φ (chartMap δ e z) from rfl,
      fderiv_fun_mul (((krylovBump n hk).contDiff (n := 1)).contDiffAt.differentiableAt
        (by norm_num)) hψd]
    rw [add_apply, smul_apply, smul_apply, krylovBump_eq_one hk hyb, hGyb, hφxb, zero_smul,
      add_zero, one_smul, show (fun z => φ (chartMap δ e z)) = φ ∘ chartMap δ e from rfl,
      fderiv_comp yb hφd' hGd, ContinuousLinearMap.comp_apply, hGyb]
  have hTay := norm_chartMap_taylor_le he hδ hδ2 hc₂' hy4 hyb4
  rw [hGy, hGyb] at hTay
  have hdist := (dist_chartMap_bounds he hδ hδ2 hy4 hyb4).1
  rw [hGy, hGyb, dist_eq_norm, dist_eq_norm] at hdist
  have ht : ‖y - yb‖ ≤ 16 / 9 * ‖x - xb‖ := by linarith
  have ht1 : ‖y - yb‖ ≤ 1 := (norm_sub_le _ _).trans (by linarith)
  obtain ⟨hsq, hpow⟩ := rpow_chart_bounds hα0 hα1 (norm_nonneg (y - yb)) ht ht1
  have hdecomp : φ x - fderiv ℝ φ xb (x - xb) = (f y - ⟪gradient f yb, y - yb⟫_ℝ) +
      fderiv ℝ φ xb (fderiv ℝ (chartMap δ e) yb (y - yb) - (x - xb)) := by
    rw [hfy, hgradyb, map_sub (fderiv ℝ φ xb) (fderiv ℝ (chartMap δ e) yb (y - yb)) (x - xb)]
    ring
  have hxbr : ‖xb‖ ≤ pogRadius n k := by linarith
  have hDφxb : ‖fderiv ℝ φ xb‖ ≤ tanLip n k :=
    h.norm_fderiv_tangentPhi_le hδ2 hδs hτ hxbC hxbr
  have hrem : |fderiv ℝ φ xb (fderiv ℝ (chartMap δ e) yb (y - yb) - (x - xb))| ≤
      tanLip n k * c₂ * ‖y - yb‖ ^ 2 := by
    refine (HalfDomainSetting.abs_clm_apply_le _ _).trans ?_
    have h1 : ‖fderiv ℝ (chartMap δ e) yb (y - yb) - (x - xb)‖ ≤ c₂ * ‖y - yb‖ ^ 2 := by
      rw [norm_sub_rev]; exact hTay
    calc ‖fderiv ℝ φ xb‖ * ‖fderiv ℝ (chartMap δ e) yb (y - yb) - (x - xb)‖
        ≤ tanLip n k * (c₂ * ‖y - yb‖ ^ 2) := mul_le_mul hDφxb h1 (norm_nonneg _) hTL
      _ = tanLip n k * c₂ * ‖y - yb‖ ^ 2 := by ring
  have hpos : 0 ≤ ‖y - yb‖ ^ (1 + α) := Real.rpow_nonneg (norm_nonneg _) _
  have hCB : CB * C₀ * ‖y - yb‖ ^ (1 + α) ≤ max CB 0 * C₀ * ‖y - yb‖ ^ (1 + α) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hC₀0) hpos
  rw [hdecomp]
  calc |(f y - ⟪gradient f yb, y - yb⟫_ℝ) +
        fderiv ℝ φ xb (fderiv ℝ (chartMap δ e) yb (y - yb) - (x - xb))|
      ≤ |f y - ⟪gradient f yb, y - yb⟫_ℝ| +
        |fderiv ℝ φ xb (fderiv ℝ (chartMap δ e) yb (y - yb) - (x - xb))| := abs_add_le _ _
    _ ≤ max CB 0 * C₀ * ‖y - yb‖ ^ (1 + α) + tanLip n k * c₂ * ‖y - yb‖ ^ (1 + α) :=
        add_le_add (hT.trans hCB)
          (hrem.trans (mul_le_mul_of_nonneg_left hsq (mul_nonneg hTL hc₂0)))
    _ = (max CB 0 * C₀ + tanLip n k * c₂) * ‖y - yb‖ ^ (1 + α) := by ring
    _ ≤ (max CB 0 * C₀ + tanLip n k * c₂) * ((16 / 9) ^ 2 * ‖x - xb‖ ^ (1 + α)) :=
        mul_le_mul_of_nonneg_left hpow
          (add_nonneg (mul_nonneg (le_max_right _ _) hC₀0) (mul_nonneg hTL hc₂0))
    _ = (max CB 0 * C₀ + tanLip n k * c₂) * (16 / 9) ^ 2 * ‖x - xb‖ ^ (1 + α) := by ring

end MongeAmpere.HalfDomainPogorelov

end
