/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pointwise.CampanatoLimit
public import MongeAmpere.Basic.DetPositive

/-!
# Affine changes of variables and the tangent plane in Savin's Theorem 7.1

Source: Savin, arXiv 1101.5436, pp. 32–33 (the rescaling `ũ = (u - l)(T x)/(det T)^{2/n}`,
"Rescaling back, we obtain ... which, by (7.3), proves Theorem 7.1").

* `transform_*`: for a linear `L` with `⟪L x, e⟫ = s ⟪x, e⟫` (`s > 0`), `a > 0`, the function
  `W x = a u(L x) - b x_n` on `L⁻¹ Ω` inherits the qualitative hypotheses of Lemma 7.6 from
  Savin's setting (3.1)–(3.4), and `det D²W = κ f(L x)` with `κ = a^n (det L⁻¹)^{-2}`.
* `expansion_back`: a pointwise `C^{2,α}` expansion of `W` at `0` gives one of `u`.
* `linear_term_zero`: [S] (7.3): in an expansion `|u - κ x_n - ⟪A x, x⟫/2| ≤ K|x|^{2+α}` with
  `det A ≠ 0`, the slope `κ` vanishes (and `A ≥ 0`).
-/

public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryExpansion

open MongeAmpere MongeAmpere.BoundaryLocalization

variable {m : ℕ}

local notation "F" => EuclideanSpace ℝ (Fin (m + 1))

/-! ### Elementary facts -/

theorem rpow_two_add_eq {y α : ℝ} (hy : 0 ≤ y) (hα : 0 ≤ α) : y ^ (2 + α) = y ^ 2 * y ^ α := by
  rw [Real.rpow_add' hy (by linarith), Real.rpow_two]

theorem small_rpow {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ t > 0, t ≤ 1 ∧ ∀ y, 0 ≤ y → y ≤ t → y ^ α ≤ ε := by
  refine ⟨min 1 (ε ^ α⁻¹), lt_min one_pos (Real.rpow_pos_of_pos hε _), min_le_left _ _,
    fun y hy hyt => ?_⟩
  calc y ^ α ≤ (ε ^ α⁻¹) ^ α := Real.rpow_le_rpow hy (hyt.trans (min_le_right _ _)) hα.le
    _ = ε := Real.rpow_inv_rpow hε.le hα.ne'

variable {ρ μ lam Lam : ℝ} {e : EuclideanSpace ℝ (Fin (m + 1))}
  {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {u f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}

theorem savin_mem_of_near_axis (hS : SavinSetting ρ μ lam Lam e Ω u) {s : ℝ} (hs : 0 < s)
    (hsρ : s < ρ) {v : F} (hv : ‖v‖ ≤ s / 2) : s • e + v ∈ Ω := by
  apply hS.ball_subset
  rw [mem_ball, dist_eq_norm]
  have e1 : s • e + v - ρ • e = (s - ρ) • e + v := by module
  rw [e1]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, hS.norm_e, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith)]
  linarith

theorem savin_smul_e_mem (hS : SavinSetting ρ μ lam Lam e Ω u) {s : ℝ} (hs : 0 < s)
    (hsρ : s < ρ) : s • e ∈ Ω := by
  simpa using savin_mem_of_near_axis hS hs hsρ (v := 0) (by simp; linarith)

theorem savin_zero_mem_closure (hS : SavinSetting ρ μ lam Lam e Ω u) :
    (0 : F) ∈ closure Ω := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hρ := hS.rho_pos
  refine ⟨min (ε / 2) (ρ / 2) • e, savin_smul_e_mem hS (by positivity)
    ((min_le_right _ _).trans_lt (by linarith)), ?_⟩
  rw [dist_eq_norm, zero_sub, norm_neg, norm_smul, hS.norm_e, mul_one, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  exact (min_le_left _ _).trans_lt (by linarith)

/-! ### The transformed function -/

variable (L : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))

theorem closure_preimage_cle (Ω : Set F) : closure (L ⁻¹' Ω) = L ⁻¹' closure Ω :=
  (L.toHomeomorph.preimage_closure Ω).symm

theorem frontier_preimage_cle (Ω : Set F) : frontier (L ⁻¹' Ω) = L ⁻¹' frontier Ω :=
  (L.toHomeomorph.preimage_frontier Ω).symm

/-- The qualitative hypotheses of Lemma 7.6 for `W x = a u(L x) - b x_n` on `L⁻¹ Ω`. -/
theorem transform_qual (hS : SavinSetting ρ μ lam Lam e Ω u) {s a b : ℝ} (hs : 0 < s)
    (hL : ∀ x, ⟪L x, e⟫ = s * ⟪x, e⟫) (ha : 0 < a) :
    IsOpen (L ⁻¹' Ω) ∧ Convex ℝ (L ⁻¹' Ω) ∧ (∀ x ∈ L ⁻¹' Ω, 0 < ⟪x, e⟫) ∧
      (0 : F) ∈ closure (L ⁻¹' Ω) ∧
      ContinuousOn (fun x => a * u (L x) - b * ⟪x, e⟫) (closure (L ⁻¹' Ω)) ∧
      ConvexOn ℝ (closure (L ⁻¹' Ω)) (fun x => a * u (L x) - b * ⟪x, e⟫) ∧
      (fun x => a * u (L x) - b * ⟪x, e⟫) 0 = 0 := by
  have hcl := closure_preimage_cle L Ω
  refine ⟨hS.isOpen.preimage L.continuous, hS.convex.linear_preimage (L : F →ₗ[ℝ] F),
    fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · have := hS.inner_pos _ hx
    rw [hL] at this
    exact pos_of_mul_pos_right this hs.le
  · rw [hcl]; show L 0 ∈ closure Ω; rw [map_zero]; exact savin_zero_mem_closure hS
  · rw [hcl]
    refine ContinuousOn.sub (continuousOn_const.mul (hS.continuousOn.comp L.continuous.continuousOn
      (mapsTo_preimage _ _)))
      (continuousOn_const.mul (continuous_id.inner continuous_const).continuousOn)
  · rw [hcl]
    have h1 : ConvexOn ℝ (L ⁻¹' closure Ω) (fun x => a * u (L x)) :=
      (hS.convexOn.comp_linearMap (L : F →ₗ[ℝ] F)).smul ha.le
    refine ⟨h1.1, fun x hx y hy p q hp hq hpq => ?_⟩
    have h2 := h1.2 hx hy hp hq hpq
    simp only [smul_eq_mul] at h2 ⊢
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith
  · simp [hS.zero]

/-- `det D²W = κ f(L x)` (viscosity sense), `κ = a^n (det L⁻¹)^{-2}`. -/
theorem transform_det (hGE : MongeAmpere.DetHessianGEFun Ω u f)
    (hLE : MongeAmpere.DetHessianLEFun Ω u f)
    {a b κ : ℝ} (ha : 0 < a) (hκ : a ^ (m + 1) * (((L.symm : F →L[ℝ] F).det) ^ 2)⁻¹ = κ) :
    MongeAmpere.DetHessianGEFun (L ⁻¹' Ω) (fun x => a * u (L x) - b * ⟪x, e⟫)
        (fun x => κ * f (L x)) ∧
      MongeAmpere.DetHessianLEFun (L ⁻¹' Ω) (fun x => a * u (L x) - b * ⟪x, e⟫)
        (fun x => κ * f (L x)) := by
  have hset : (fun x => L.symm x + 0) '' Ω = L ⁻¹' Ω := by
    simp only [add_zero]
    rw [L.symm.image_eq_preimage_symm, ContinuousLinearEquiv.symm_symm]
  have hfun : (fun X => a * u (L.symm.symm (X - 0)) + (⟪-b • e, X⟫ + 0)) =
      fun x => a * u (L x) - b * ⟪x, e⟫ := by
    funext X
    simp only [sub_zero, ContinuousLinearEquiv.symm_symm, add_zero,
      real_inner_smul_left, real_inner_comm e X]
    ring
  have hrhs : (fun X => a ^ (m + 1) * (((L.symm : F →L[ℝ] F).det) ^ 2)⁻¹ *
      f (L.symm.symm (X - 0))) = fun x => κ * f (L x) := by
    funext X
    rw [hκ]; simp
  have k1 := MongeAmpere.detHessianGEFun_affine_image hGE L.symm 0 (-b • e) 0 ha
  have k2 := MongeAmpere.detHessianLEFun_affine_image hLE L.symm 0 (-b • e) 0 ha
  rw [hset, hfun, hrhs] at k1 k2
  exact ⟨k1, k2⟩

/-! ### Transporting an expansion back -/

/-- The quadratic form `a⁻¹ S† A S` (`S = L⁻¹`). -/
@[expose] noncomputable def backForm (a : ℝ) (A : F →L[ℝ] F) : F →L[ℝ] F :=
  a⁻¹ • (ContinuousLinearMap.adjoint (L.symm : F →L[ℝ] F) ∘L A ∘L (L.symm : F →L[ℝ] F))

theorem backForm_inner (a : ℝ) (A : F →L[ℝ] F) (z w : F) :
    ⟪backForm L a A z, w⟫ = a⁻¹ * ⟪A (L.symm z), L.symm w⟫ := by
  simp only [backForm, smul_apply, ContinuousLinearMap.comp_apply,
    real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
  rfl

theorem backForm_symm (a : ℝ) {A : F →L[ℝ] F} (hA : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) (v w : F) :
    ⟪backForm L a A v, w⟫ = ⟪v, backForm L a A w⟫ := by
  rw [backForm_inner, real_inner_comm (backForm L a A w) v, backForm_inner, hA (L.symm v),
    real_inner_comm (A (L.symm w)) (L.symm v)]

theorem backForm_det (a : ℝ) (A : F →L[ℝ] F) :
    (backForm L a A).det = (a⁻¹) ^ (m + 1) * ((L.symm : F →L[ℝ] F).det ^ 2 * A.det) := by
  rw [backForm, det_smul_clm]
  congr 1
  have h1 : ((ContinuousLinearMap.adjoint (L.symm : F →L[ℝ] F) ∘L A ∘L (L.symm : F →L[ℝ] F)) :
      F →ₗ[ℝ] F) = (ContinuousLinearMap.adjoint (L.symm : F →L[ℝ] F) : F →ₗ[ℝ] F) ∘ₗ
        ((A : F →ₗ[ℝ] F) ∘ₗ ((L.symm : F →L[ℝ] F) : F →ₗ[ℝ] F)) := rfl
  rw [ContinuousLinearMap.det, h1, LinearMap.det_comp, LinearMap.det_comp,
    ← ContinuousLinearMap.det, ← ContinuousLinearMap.det, ← ContinuousLinearMap.det,
    MongeAmpere.det_continuousLinearMap_adjoint]
  ring

theorem backForm_norm_le {a : ℝ} (ha : 0 < a) (A : F →L[ℝ] F) :
    ‖backForm L a A‖ ≤ a⁻¹ * (‖(L.symm : F →L[ℝ] F)‖ ^ 2 * ‖A‖) := by
  rw [backForm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha.le)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 ha.le)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  have := ContinuousLinearMap.opNorm_comp_le A (L.symm : F →L[ℝ] F)
  have h0 := norm_nonneg (L.symm : F →L[ℝ] F)
  nlinarith [norm_nonneg A]

/-- **Rescaling back** ([S] p. 33). An expansion of `W x = a u(L x) - b x_n` at `0` on
`L⁻¹ Ω ∩ B_r` gives an expansion of `u` on `Ω ∩ B_{r/‖L⁻¹‖}`. -/
theorem expansion_back {s a b γ K r α : ℝ} (hs : 0 < s) (hL : ∀ x, ⟪L x, e⟫ = s * ⟪x, e⟫)
    (ha : 0 < a) (hK : 0 ≤ K) (hα : 0 ≤ α) {A : F →L[ℝ] F}
    (h : ∀ x ∈ L ⁻¹' Ω, ‖x‖ < r →
      |(a * u (L x) - b * ⟪x, e⟫) - γ * ⟪x, e⟫ - ⟪A x, x⟫ / 2| ≤ K * ‖x‖ ^ (2 + α)) :
    ∀ z ∈ Ω, ‖(L.symm : F →L[ℝ] F)‖ * ‖z‖ < r →
      |u z - (γ + b) / (a * s) * ⟪z, e⟫ - ⟪backForm L a A z, z⟫ / 2| ≤
        K / a * ‖(L.symm : F →L[ℝ] F)‖ ^ (2 + α) * ‖z‖ ^ (2 + α) := by
  intro z hz hzr
  set x := L.symm z with hx
  have hLx : L x = z := L.apply_symm_apply z
  have hxΩ : x ∈ L ⁻¹' Ω := by show L x ∈ Ω; rw [hLx]; exact hz
  have hxn : ‖x‖ ≤ ‖(L.symm : F →L[ℝ] F)‖ * ‖z‖ := (L.symm : F →L[ℝ] F).le_opNorm z
  have h1 := h x hxΩ (hxn.trans_lt hzr)
  rw [hLx] at h1
  have hzn : ⟪z, e⟫ = s * ⟪x, e⟫ := by rw [← hLx, hL]
  have e1 : u z - (γ + b) / (a * s) * ⟪z, e⟫ - ⟪backForm L a A z, z⟫ / 2 =
      a⁻¹ * ((a * u z - b * ⟪x, e⟫) - γ * ⟪x, e⟫ - ⟪A x, x⟫ / 2) := by
    rw [backForm_inner, hzn]
    field_simp
    ring
  rw [e1, abs_mul, abs_of_pos (inv_pos.2 ha)]
  have h2 : ‖x‖ ^ (2 + α) ≤ (‖(L.symm : F →L[ℝ] F)‖ * ‖z‖) ^ (2 + α) :=
    Real.rpow_le_rpow (norm_nonneg _) hxn (by linarith)
  rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)] at h2
  calc a⁻¹ * |a * u z - b * ⟪x, e⟫ - γ * ⟪x, e⟫ - ⟪A x, x⟫ / 2| ≤ a⁻¹ * (K * ‖x‖ ^ (2 + α)) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 ha.le)
    _ ≤ a⁻¹ * (K * (‖(L.symm : F →L[ℝ] F)‖ ^ (2 + α) * ‖z‖ ^ (2 + α))) := by gcongr
    _ = K / a * ‖(L.symm : F →L[ℝ] F)‖ ^ (2 + α) * ‖z‖ ^ (2 + α) := by ring

/-! ### The tangent plane ([S] (7.3)) -/

/-- **[S] (7.3) kills the linear term.** If `|u - κ x_n - ⟪A x, x⟫/2| ≤ K|x|^{2+α}` on `Ω ∩ B_r`
with `A` self-adjoint, `det A ≠ 0`, then `A ≥ 0` and `κ = 0`. -/
theorem linear_term_zero (hS : SavinSetting ρ μ lam Lam e Ω u) {κ K r α : ℝ}
    {A : F →L[ℝ] F} (hA : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) (hdet : A.det ≠ 0) (hr : 0 < r)
    (hα : 0 < α) (hK : 0 ≤ K)
    (h : ∀ z ∈ Ω, ‖z‖ < r → |u z - κ * ⟪z, e⟫ - ⟪A z, z⟫ / 2| ≤ K * ‖z‖ ^ (2 + α)) :
    (∀ v, 0 ≤ ⟪A v, v⟫) ∧ κ = 0 := by
  have hρ := hS.rho_pos
  have he := hS.norm_e
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hcl : ∀ z ∈ Ω, z ∈ closure Ω := fun z hz => subset_closure hz
  -- `A ≥ 0` on unit vectors, by convexity of `u`
  have hpsd1 : ∀ w : F, ‖w‖ ≤ 1 → 0 ≤ ⟪A w, w⟫ := by
    intro w hw
    by_contra hneg
    have hc : 0 < -⟪A w, w⟫ := by linarith
    set c := -⟪A w, w⟫ with hc_def
    obtain ⟨t, ht0, ht1, ht⟩ := small_rpow hα (ε := c / (64 * K + 1)) (by positivity)
    set s := min (ρ / 2) (min (r / 4) (t / 2)) with hs_def
    have hs0 : 0 < s := by positivity
    have hsρ : s < ρ := (min_le_left _ _).trans_lt (by linarith)
    have hsr : 2 * s < r := by
      have : s ≤ r / 4 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hst : 2 * s ≤ t := by
      have : s ≤ t / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    have hv : ‖(s / 2) • w‖ ≤ s / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      nlinarith [norm_nonneg w]
    have hv' : ‖-((s / 2) • w)‖ ≤ s / 2 := by rwa [norm_neg]
    have x1 := savin_mem_of_near_axis hS hs0 hsρ hv
    have x2 := savin_mem_of_near_axis hS hs0 hsρ hv'
    have x0 := savin_smul_e_mem hS hs0 hsρ
    have hn : ∀ v : F, ‖v‖ ≤ s / 2 → ‖s • e + v‖ ≤ 2 * s := by
      intro v hv
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg hs0.le]
      linarith
    have n1 := hn _ hv
    have n2 := hn _ hv'
    have n0 : ‖s • e‖ ≤ 2 * s := by
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg hs0.le]; linarith
    have hb : ∀ z : F, ‖z‖ ≤ 2 * s → ‖z‖ ^ (2 + α) ≤ 4 * s ^ 2 * (c / (64 * K + 1)) := by
      intro z hz
      have h1 := Real.rpow_le_rpow (norm_nonneg z) hz (by linarith : (0 : ℝ) ≤ 2 + α)
      rw [rpow_two_add_eq (y := 2 * s) (by positivity) hα.le] at h1
      have h2 := ht (2 * s) (by positivity) hst
      calc ‖z‖ ^ (2 + α) ≤ (2 * s) ^ 2 * (2 * s) ^ α := h1
        _ ≤ (2 * s) ^ 2 * (c / (64 * K + 1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 4 * s ^ 2 * (c / (64 * K + 1)) := by ring
    have e1 := h _ x1 ((n1.trans_lt hsr))
    have e2 := h _ x2 ((n2.trans_lt hsr))
    have e0 := h _ x0 ((n0.trans_lt hsr))
    have b1 := hb _ n1
    have b2 := hb _ n2
    have b0 := hb _ n0
    have hconv := hS.convexOn.2 (hcl _ x1) (hcl _ x2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid : (1 / 2 : ℝ) • (s • e + (s / 2) • w) + (1 / 2 : ℝ) • (s • e + -((s / 2) • w)) =
        s • e := by module
    rw [hmid] at hconv
    simp only [smul_eq_mul] at hconv
    have hd := quad_second_diff A κ e (s • e) w (s / 2)
    rw [sub_eq_add_neg (s • e) ((s / 2) • w)] at hd
    -- combine
    have hK' : K * (4 * s ^ 2 * (c / (64 * K + 1))) * 4 < s ^ 2 / 4 * c := by
      have hcK : K * (c / (64 * K + 1)) * 64 < c := by
        rw [mul_div_assoc', div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
      have hs2 : 0 < s ^ 2 := by positivity
      nlinarith
    have k1 := (abs_le.1 e1).2
    have k2 := (abs_le.1 e2).2
    have k0 := (abs_le.1 e0).1
    have m1 := mul_le_mul_of_nonneg_left b1 hK
    have m2 := mul_le_mul_of_nonneg_left b2 hK
    have m0 := mul_le_mul_of_nonneg_left b0 hK
    have hd' : (s / 2) ^ 2 * ⟪A w, w⟫ = -(s ^ 2 / 4 * c) := by rw [hc_def]; ring
    nlinarith
  have hpsd : ∀ v, 0 ≤ ⟪A v, v⟫ := by
    intro v
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
    have h1 := hpsd1 (‖v‖⁻¹ • v) (by rw [norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hv0.ne'])
    rw [map_smul, real_inner_smul_left, real_inner_smul_right] at h1
    have e1 : ⟪A v, v⟫ = ‖v‖ ^ 2 * (‖v‖⁻¹ * (‖v‖⁻¹ * ⟪A v, v⟫)) := by field_simp
    rw [e1]
    exact mul_nonneg (sq_nonneg _) h1
  refine ⟨hpsd, ?_⟩
  -- `κ ≥ 0`: `u ≥ 0` on the axis
  have hκ0 : 0 ≤ κ := by
    by_contra hneg
    have hk : 0 < -κ := by linarith
    set s := min (ρ / 2) (min (r / 2) (min 1 (-κ / (2 * (‖A‖ + K + 1))))) with hs_def
    have hs0 : 0 < s := by positivity
    have hsρ : s < ρ := (min_le_left _ _).trans_lt (by linarith)
    have hsr : s < r := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    have hs1 : s ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hsk : s ≤ -κ / (2 * (‖A‖ + K + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have x0 := savin_smul_e_mem hS hs0 hsρ
    have hn : ‖s • e‖ = s := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hs0.le]
    have e0 := h _ x0 (by rw [hn]; exact hsr)
    rw [hn, real_inner_smul_left, hee, map_smul, real_inner_smul_left,
      real_inner_smul_right] at e0
    have hu := hS.nonneg _ (hcl _ x0)
    have hAe : ⟪A e, e⟫ ≤ ‖A‖ := by
      have := real_inner_le_norm (A e) e
      have h2 := A.le_opNorm e
      rw [he, mul_one] at this h2
      linarith
    have hpow : s ^ (2 + α) ≤ s ^ 2 := by
      rw [rpow_two_add_eq hs0.le hα.le]
      exact mul_le_of_le_one_right (sq_nonneg _) (Real.rpow_le_one hs0.le hs1 hα.le)
    have h3 : s * (2 * (‖A‖ + K + 1)) ≤ -κ := by
      rwa [le_div_iff₀ (by positivity)] at hsk
    have k := (abs_le.1 e0).2
    have hKs := mul_le_mul_of_nonneg_left hpow hK
    nlinarith [norm_nonneg A]
  -- `κ ≤ 0`: otherwise `x_{n+1} = (κ/2) x_n` supports `u`
  obtain ⟨c, hc, hcA⟩ := MongeAmpere.exists_pos_mul_le_inner_of_det_ne_zero hA hpsd hdet
  by_contra hne
  have hκ : 0 < κ := lt_of_le_of_ne hκ0 (Ne.symm hne)
  obtain ⟨x, hx, hux⟩ := hS.tangent (κ / 2) (by positivity)
  set p : F := ρ • e with hp
  have hpΩ : p ∈ Ω := hS.ball_subset (mem_ball_self hρ)
  have hux0 := hS.nonneg x hx
  have hd0 : 0 < κ / 2 * ⟪x, e⟫ - u x := by linarith
  set d := κ / 2 * ⟪x, e⟫ - u x with hd
  set E := u p - κ / 2 * ⟪p, e⟫ with hE
  set l := d / (2 * (d + |E| + 1)) with hl
  have hl0 : 0 < l := by positivity
  have hl2 : l * (2 * (d + |E| + 1)) = d := by rw [hl]; field_simp
  have hl12 : l < 1 / 2 := by
    rw [hl, div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg E]
  have hl1 : l < 1 := by linarith
  have hlE : l * (E + d) < d := by
    have h1 : l * (E + d) ≤ l * (|E| + d) :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self E]) hl0.le
    have h2 : l * (|E| + d) < l * (2 * (d + |E| + 1)) :=
      mul_lt_mul_of_pos_left (by linarith [abs_nonneg E]) hl0
    linarith
  have hint : interior Ω = Ω := hS.isOpen.interior_eq
  set w := l • p + (1 - l) • x with hw_def
  have hwΩ : w ∈ Ω := by
    have hseg := hS.convex.openSegment_interior_closure_subset_interior (hint.symm ▸ hpΩ) hx
    rw [hint] at hseg
    exact hseg ⟨l, 1 - l, hl0, by linarith, by ring, rfl⟩
  have huw : u w ≤ l * u p + (1 - l) * u x := by
    have := hS.convexOn.2 (hcl _ hpΩ) hx hl0.le (by linarith : (0 : ℝ) ≤ 1 - l)
      (show l + (1 - l) = 1 by ring)
    simpa only [smul_eq_mul] using this
  have hwn : ⟪w, e⟫ = l * ⟪p, e⟫ + (1 - l) * ⟪x, e⟫ := by
    simp only [hw_def, inner_add_left, real_inner_smul_left]
  have hw : u w < κ / 2 * ⟪w, e⟫ := by
    rw [hwn]
    have key : l * u p + (1 - l) * u x - κ / 2 * (l * ⟪p, e⟫ + (1 - l) * ⟪x, e⟫) =
        l * (E + d) - d := by rw [hE, hd]; ring
    linarith
  have hwpos : 0 < ⟪w, e⟫ := hS.inner_pos w hwΩ
  obtain ⟨t, ht0, -, ht⟩ := small_rpow hα (ε := c / (2 * (K + 1))) (by positivity)
  set τ := min (1 / 2) (min r t / (2 * (‖w‖ + 1))) with hτ
  have hτ0 : 0 < τ := by
    have : 0 < min r t := lt_min hr ht0
    positivity
  have hτ1 : τ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hzn : ‖τ • w‖ < min r t := by
    rw [norm_smul, Real.norm_of_nonneg hτ0.le]
    have h1 : τ ≤ min r t / (2 * (‖w‖ + 1)) := min_le_right _ _
    have h2 : τ * (2 * (‖w‖ + 1)) ≤ min r t := by rwa [le_div_iff₀ (by positivity)] at h1
    nlinarith [norm_nonneg w, lt_min hr ht0]
  have hzΩ : τ • w ∈ Ω := by
    have hseg := hS.convex.openSegment_interior_closure_subset_interior (hint.symm ▸ hwΩ)
      (savin_zero_mem_closure hS)
    rw [hint] at hseg
    exact hseg ⟨τ, 1 - τ, hτ0, by linarith, by ring, by simp⟩
  have huz : u (τ • w) ≤ τ * u w := by
    have := hS.convexOn.2 (hcl _ hwΩ) (savin_zero_mem_closure hS) hτ0.le (by linarith : 0 ≤ 1 - τ)
      (show τ + (1 - τ) = 1 by ring)
    simp only [smul_eq_mul, smul_zero, add_zero, hS.zero, mul_zero] at this
    exact this
  have e0 := (abs_le.1 (h _ hzΩ (hzn.trans_le (min_le_left _ _)))).1
  have hcz := hcA (τ • w)
  have hpz : ‖τ • w‖ ^ α ≤ c / (2 * (K + 1)) :=
    ht _ (norm_nonneg _) (hzn.le.trans (min_le_right _ _))
  have hKz : K * ‖τ • w‖ ^ (2 + α) ≤ c / 2 * ‖τ • w‖ ^ 2 := by
    rw [rpow_two_add_eq (norm_nonneg _) hα.le]
    have h1 : K * (c / (2 * (K + 1))) ≤ c / 2 := by
      have hq : K / (K + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      calc K * (c / (2 * (K + 1))) = c / 2 * (K / (K + 1)) := by field_simp
        _ ≤ c / 2 * 1 := mul_le_mul_of_nonneg_left hq (by positivity)
        _ = c / 2 := mul_one _
    have h2 := (mul_le_mul_of_nonneg_left hpz hK).trans h1
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖τ • w‖)
    have e1 : K * (‖τ • w‖ ^ 2 * ‖τ • w‖ ^ α) = ‖τ • w‖ ^ 2 * (K * ‖τ • w‖ ^ α) := by ring
    have e2 : c / 2 * ‖τ • w‖ ^ 2 = ‖τ • w‖ ^ 2 * (c / 2) := by ring
    rw [e1, e2]; exact h3
  have hzn' : ⟪τ • w, e⟫ = τ * ⟪w, e⟫ := real_inner_smul_left _ _ _
  rw [hzn'] at e0
  have h5 : τ * u w < τ * (κ / 2 * ⟪w, e⟫) := mul_lt_mul_of_pos_left hw hτ0
  have hP : 0 < κ * (τ * ⟪w, e⟫) := mul_pos hκ (mul_pos hτ0 hwpos)
  have e3 : τ * (κ / 2 * ⟪w, e⟫) = κ * (τ * ⟪w, e⟫) / 2 := by ring
  linarith

end MongeAmpere.BoundaryExpansion

end
