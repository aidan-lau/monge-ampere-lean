/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pointwise.ComparisonSectionData
public import MongeAmpere.Boundary.Pogorelov.HalfDomainEstimate
public import MongeAmpere.Viscosity.Basic

/-!
# The premise of Savin's Lemma 7.6 from Thm 6.4

Source: O. Savin, JAMS 26 (2013), arXiv 1101.5436, proof of Lemma 7.6, p. 35 ("by Theorem 6.4"),
and Thm 6.4 (pp. 26–27).

`exists_halfDomainC2Beta` discharges the premise `HalfDomainC2Beta e lam Lam η₀ β c₀` of
`exists_iteration_step_of_halfDomainC2Beta` from the unconditional
`exists_halfDomain_c2_lipschitz_bound`, with `η₀, c₀` depending only on `n, lam, Lam` (and not on
`e`, `β`). Savin's implicit step: for `w` with `|w - P| ≤ η₀` in `B⁺_{1/8}` and `w = P` on the face,
take the section `S = {w < t} ∩ B⁺_{1/8}` (`t = s²`, `s = min(1/8, lam/32)`, `η₀ = t/4`) and the
rescaling `v(y) = t⁻¹ w(s y)` on `Ω' = s⁻¹ S`. Then `B⁺_k ⊆ Ω' ⊆ B_{1/k}`, `det D²v = 1` and
`v = savinDataQ (⟪A y, y⟫/2) e` on `∂Ω'` (Def. 2.5, `hasBdryData_sect` and `hasBdryData_comp_smul`),
so Thm 6.4 applies (with `lam/2`, `max lam Lam` for `p = ⟪A y, y⟫/2`); its `C^{1,1}` bound on `D²v`
transfers back to `w(x) = s² v(x/s)` and gives the `β`-Hölder bound on the set `B_{c₀} ∩ {x_n > 0}`
of diameter `≤ 1` (`hasC2AlphaBound_of_hessian`).

* `hasC2AlphaBound_of_hessian`: MA's `HasC2AlphaBound` from gradient/Hessian data;
* `hasGradientAt_scale`, `hasFDerivAt_gradient_scale`: derivatives of `s² v(x/s)`;
* `secDom`, `secFun`: the rescaled section and function, with the hypotheses of Thm 6.4
  (`mem_secDom_of_norm_lt`, `norm_lt_of_mem_secDom`, `detHessian_secFun`, `hasBdryData_secFun`);
* `hasC2AlphaBound_of_rescaled`: Thm 6.4's conclusions transferred back to `w`;
* `exists_halfDomainC2Beta`: **the premise**;
* `exists_quadratic_improvement`: Lemma 7.6 (`exists_iteration_step_of_halfDomainC2Beta`) without
  the premise.

Deviation: the premise is produced for `0 ≤ β ≤ 1` (Thm 6.4 gives `D²w` Lipschitz), with
`η₀ = s²/4`, `c₀ = min(s min(c₁, k), 1/8)` independent of `β` and `e`.
-/

public section

open Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryPointwise

open MongeAmpere MongeAmpere.BoundaryViscosity

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-! ### `HasC2AlphaBound` from gradient and Hessian data -/

/-- The second Fréchet derivative is the Hessian composed with the Riesz map (no regularity). -/
theorem fderiv_fderiv_eq_innerSL_comp (f : E → ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ f) x = (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp (hessian f x) := by
  ext v w
  rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, hessian_inner]

theorem norm_innerSL_comp (H : E →L[ℝ] E) :
    ‖(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp H‖ = ‖H‖ :=
  ContinuousLinearMap.opNorm_ext _ _ fun v => by
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_norm]

/-- **`C^{2,β}` bound from gradient/Hessian data.** On an open `V`, if `f` has gradient
`∇f` and `∇f` has derivative `D²f` at every point, `D²f` is Lipschitz, and `|f|, |∇f|, ‖D²f‖ ≤ C`,
`‖D²f(x) - D²f(y)‖ ≤ C |x - y|^β`, then `HasC2AlphaBound V f β C`. -/
theorem hasC2AlphaBound_of_hessian {V : Set E} {f : E → ℝ} {β C K : ℝ} (hV : IsOpen V)
    (hg : ∀ x ∈ V, HasGradientAt f (gradient f x) x)
    (hh : ∀ x ∈ V, HasFDerivAt (gradient f) (hessian f x) x)
    (hL : ∀ x ∈ V, ∀ y ∈ V, ‖hessian f x - hessian f y‖ ≤ K * ‖x - y‖)
    (hb : ∀ x ∈ V, |f x| ≤ C ∧ ‖gradient f x‖ ≤ C ∧ ‖hessian f x‖ ≤ C)
    (hH : ∀ x ∈ V, ∀ y ∈ V, ‖hessian f x - hessian f y‖ ≤ C * dist x y ^ β) :
    MongeAmpere.HasC2AlphaBound V f β C := by
  have hD1 : ∀ x ∈ V, fderiv ℝ f x = (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) (gradient f x) := by
    intro x hx
    rw [(hg x hx).hasFDerivAt.fderiv]
    ext v
    simp [innerSL_apply_apply]
  have hcontH : ContinuousOn (hessian f) V := by
    have hlip := LipschitzOnWith.of_dist_le' (K := K) (f := hessian f) (s := V)
      fun x hx y hy => by rw [dist_eq_norm, dist_eq_norm]; exact hL x hx y hy
    exact hlip.continuousOn
  have hgrad1 : ContDiffOn ℝ 1 (gradient f) V := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_fderiv_of_isOpen hV]
    refine ⟨fun x hx => (hh x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hcontH
  have hC2 : ContDiffOn ℝ 2 f V := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hV]
    refine ⟨fun x hx => (hg x hx).hasFDerivAt.differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    have h1 : ContDiffOn ℝ 1
        (fun x => (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) (gradient f x)) V :=
      (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).contDiff.comp_contDiffOn hgrad1
    exact h1.congr hD1
  refine ⟨hV, hC2, fun x hx y hy => ⟨(hb x hx).1, ?_, ?_, ?_⟩⟩
  · rw [hD1 x hx, innerSL_apply_norm]
    exact (hb x hx).2.1
  · rw [fderiv_fderiv_eq_innerSL_comp, norm_innerSL_comp]
    exact (hb x hx).2.2
  · rw [fderiv_fderiv_eq_innerSL_comp, fderiv_fderiv_eq_innerSL_comp,
      ← ContinuousLinearMap.comp_sub, norm_innerSL_comp]
    exact hH x hx y hy

/-! ### Derivatives of `s² v(x/s)` -/

theorem hasGradientAt_scale {v : E → ℝ} {s : ℝ} (hs : s ≠ 0) {g x : E}
    (h : HasGradientAt v g (s⁻¹ • x)) :
    HasGradientAt (fun x => s ^ 2 * v (s⁻¹ • x)) (s • g) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at h ⊢
  have hL : HasFDerivAt (fun x : E => s⁻¹ • x) (s⁻¹ • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).const_smul s⁻¹
  have h2 := (h.comp x hL).const_mul (s ^ 2)
  have heq : (toDual ℝ E) (s • g) =
      s ^ 2 • ((toDual ℝ E g).comp (s⁻¹ • ContinuousLinearMap.id ℝ E)) := by
    refine ContinuousLinearMap.ext fun u => ?_
    simp
    field_simp
  rw [heq]
  exact h2

theorem hasFDerivAt_gradient_scale {v : E → ℝ} {s : ℝ} (hs : s ≠ 0) {U : Set E}
    (hU : IsOpen U) (hg : ∀ x ∈ U, HasGradientAt v (gradient v (s⁻¹ • x)) (s⁻¹ • x))
    {x : E} (hx : x ∈ U) {H : E →L[ℝ] E} (hH : HasFDerivAt (gradient v) H (s⁻¹ • x)) :
    HasFDerivAt (gradient fun x => s ^ 2 * v (s⁻¹ • x)) H x := by
  have hev : (gradient fun x => s ^ 2 * v (s⁻¹ • x)) =ᶠ[𝓝 x]
      fun x' => s • gradient v (s⁻¹ • x') := by
    filter_upwards [hU.mem_nhds hx] with x' hx'
    exact (hasGradientAt_scale hs (hg x' hx')).gradient
  have hL : HasFDerivAt (fun x : E => s⁻¹ • x) (s⁻¹ • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).const_smul s⁻¹
  have h2 := (hH.comp x hL).const_smul s
  refine (h2.congr_of_eventuallyEq hev).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun u => ?_
  simp [smul_smul, hs]

/-- The dilation `y ↦ s y` as a continuous linear equivalence. -/
theorem exists_smulEquiv {s : ℝ} (hs : s ≠ 0) :
    ∃ L : E ≃L[ℝ] E, (∀ y, L y = s • y) ∧ (L : E →L[ℝ] E).det = s ^ n := by
  refine ⟨ContinuousLinearEquiv.ofContinuousLinearMap (s • ContinuousLinearMap.id ℝ E)
    (s⁻¹ • ContinuousLinearMap.id ℝ E)
    (ContinuousLinearMap.ext fun x => by simp [smul_smul, hs])
    (ContinuousLinearMap.ext fun x => by simp [smul_smul, hs]), fun y => rfl, ?_⟩
  change (s • ContinuousLinearMap.id ℝ E).det = _
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
    finrank_euclideanSpace_fin]
  simp

theorem quadP_smul_arg (A : E →L[ℝ] E) (s : ℝ) (y : E) : quadP A (s • y) = s ^ 2 * quadP A y := by
  simp only [quadP_def, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

/-! ### The rescaled section -/

/-- Savin's rescaled section `Ω' = s⁻¹ ({w < s²} ∩ B⁺_{1/8})`. -/
@[expose] def secDom (e : E) (w : E → ℝ) (s : ℝ) : Set E :=
  {y | s • y ∈ halfBall e (1 / 8) ∧ w (s • y) < s ^ 2}

/-- The rescaled function `v(y) = s⁻² w(s y)`. -/
@[expose] noncomputable def secFun (w : E → ℝ) (s : ℝ) (y : E) : ℝ := (s ^ 2)⁻¹ * w (s • y)

theorem secDom_eq_preimage (e : E) (w : E → ℝ) (s : ℝ) :
    secDom e w s = (fun y : E => s • y) ⁻¹' {x | x ∈ halfBall e (1 / 8) ∧ w x < s ^ 2} := rfl

theorem isOpen_secDom (e : E) {w : E → ℝ} (s : ℝ) (hwc : ConvexOn ℝ (halfBall e (1 / 8)) w) :
    IsOpen (secDom e w s) := by
  have hHo := halfBall_isOpen e (1 / 8)
  have hSo : IsOpen {x | x ∈ halfBall e (1 / 8) ∧ w x < s ^ 2} :=
    (hwc.continuousOn hHo).isOpen_inter_preimage hHo isOpen_Iio
  rw [secDom_eq_preimage]
  exact hSo.preimage (continuous_const_smul s)

theorem convex_secDom (e : E) {w : E → ℝ} (s : ℝ) (hwc : ConvexOn ℝ (halfBall e (1 / 8)) w) :
    Convex ℝ (secDom e w s) := by
  have hSc := hwc.convex_lt (s ^ 2)
  intro y₁ h₁ y₂ h₂ a b ha hb hab
  change s • (a • y₁ + b • y₂) ∈ {x | x ∈ halfBall e (1 / 8) ∧ w x < s ^ 2}
  rw [smul_add, smul_comm s a, smul_comm s b]
  exact hSc h₁ h₂ ha hb hab

/-- `B⁺_k ⊆ Ω'`: on `B⁺_{sk}`, `w ≤ P + s²/4 ≤ L' s² k²/2 + s²/4 < s²`. -/
theorem mem_secDom_of_norm_lt {e : E} {lam Lam L' k s : ℝ} (hL'0 : 0 < L') (hLamL' : Lam ≤ L')
    (hk0 : 0 < k) (hk1 : k ≤ 1) (hkL : k ≤ 1 / (L' + 1)) (hs0 : 0 < s) (hs8 : s ≤ 1 / 8)
    {A : E →L[ℝ] E} {w : E → ℝ} (hA : QuadClass lam Lam A)
    (hwP : ∀ x ∈ halfBall e (1 / 8), |w x - quadP A x| ≤ s ^ 2 / 4) {y : E} (hy : ‖y‖ < k)
    (hye : 0 < ⟪y, e⟫) : y ∈ secDom e w s := by
  have hnorm : ‖s • y‖ = s * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hs0.le]
  have hsk : s * k ≤ 1 / 8 := by
    calc s * k ≤ s * 1 := mul_le_mul_of_nonneg_left hk1 hs0.le
      _ ≤ 1 / 8 := by linarith
  have hsy : ‖s • y‖ < s * k := by rw [hnorm]; exact mul_lt_mul_of_pos_left hy hs0
  have hpos : 0 < ⟪s • y, e⟫ := by rw [real_inner_smul_left]; positivity
  have hsyH : s • y ∈ halfBall e (1 / 8) := ⟨mem_ball_zero_iff.2 (by linarith), hpos⟩
  refine ⟨hsyH, ?_⟩
  have h1 := hwP (s • y) hsyH
  rw [abs_le, quadP_def] at h1
  have h2 := hA.upper (s • y)
  have h2' : Lam * ‖s • y‖ ^ 2 ≤ L' * ‖s • y‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hLamL' (sq_nonneg _)
  have h3 : ‖s • y‖ ^ 2 ≤ s ^ 2 * k ^ 2 := by
    rw [hnorm, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy.le 2) (sq_nonneg s)
  have h4 : L' * k ^ 2 < 1 := by
    have h5 : L' * k ≤ L' / (L' + 1) := by
      calc L' * k ≤ L' * (1 / (L' + 1)) := mul_le_mul_of_nonneg_left hkL hL'0.le
        _ = L' / (L' + 1) := by ring
    have h6 : L' / (L' + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have h7 : k ^ 2 ≤ k := by nlinarith
    have h8 : L' * k ^ 2 ≤ L' * k := mul_le_mul_of_nonneg_left h7 hL'0.le
    linarith
  have h5 : L' * ‖s • y‖ ^ 2 ≤ L' * (s ^ 2 * k ^ 2) := mul_le_mul_of_nonneg_left h3 hL'0.le
  have h6 : s ^ 2 * (L' * k ^ 2) < s ^ 2 * 1 :=
    mul_lt_mul_of_pos_left h4 (pow_pos hs0 2)
  nlinarith [h1.2]

/-- `Ω' ⊆ B_{1/k}`: on `{w < s²}`, `lam |x|²/2 ≤ P ≤ w + s²/4 < 5 s²/4`. -/
theorem norm_lt_of_mem_secDom {e : E} {lam Lam k s : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1)
    (hklam : k ≤ lam / 3) (hs0 : 0 < s) {A : E →L[ℝ] E} {w : E → ℝ} (hA : QuadClass lam Lam A)
    (hwP : ∀ x ∈ halfBall e (1 / 8), |w x - quadP A x| ≤ s ^ 2 / 4) {y : E}
    (hy : y ∈ secDom e w s) : ‖y‖ < 1 / k := by
  obtain ⟨hyH, hyw⟩ := hy
  have h1 := hwP _ hyH
  rw [abs_le, quadP_def] at h1
  have h2 := hA.lower (s • y)
  have hnorm : ‖s • y‖ ^ 2 = s ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hs0.le, mul_pow]
  rw [hnorm] at h2
  have h3 : s ^ 2 * (lam * ‖y‖ ^ 2) < s ^ 2 * (5 / 2) := by linarith [h1.1]
  have h4 : lam * ‖y‖ ^ 2 < 5 / 2 := lt_of_mul_lt_mul_left h3 (sq_nonneg s)
  rw [lt_div_iff₀ hk0]
  have hk2 : k ^ 2 ≤ lam / 3 := by nlinarith
  have h5 : (‖y‖ * k) ^ 2 < 1 := by
    calc (‖y‖ * k) ^ 2 = ‖y‖ ^ 2 * k ^ 2 := by ring
      _ ≤ ‖y‖ ^ 2 * (lam / 3) := mul_le_mul_of_nonneg_left hk2 (sq_nonneg _)
      _ < 1 := by nlinarith
  nlinarith [mul_nonneg (norm_nonneg y) hk0.le]

theorem inner_pos_of_mem_secDom {e : E} {w : E → ℝ} {s : ℝ} (hs0 : 0 < s) {y : E}
    (hy : y ∈ secDom e w s) : 0 < ⟪y, e⟫ := by
  have h1 : 0 < ⟪s • y, e⟫ := hy.1.2
  rw [real_inner_smul_left] at h1
  exact pos_of_mul_pos_right h1 hs0.le

theorem convexOn_secFun {e : E} {w : E → ℝ} {s : ℝ} (hwc : ConvexOn ℝ (halfBall e (1 / 8)) w) :
    ConvexOn ℝ (secDom e w s) (secFun w s) := by
  refine ⟨convex_secDom e s hwc, fun y₁ h₁ y₂ h₂ a b ha hb hab => ?_⟩
  have hwS : ConvexOn ℝ {x | x ∈ halfBall e (1 / 8) ∧ w x < s ^ 2} w :=
    hwc.subset (fun x hx => hx.1) (hwc.convex_lt _)
  have h := hwS.2 h₁ h₂ ha hb hab
  simp only [secFun, smul_eq_mul, smul_add, smul_comm s a, smul_comm s b] at h ⊢
  calc _ ≤ (s ^ 2)⁻¹ * (a * w (s • y₁) + b * w (s • y₂)) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.2 (sq_nonneg s))
    _ = _ := by ring

/-- `det D²v = 1` in `Ω'` (MA's affine invariance, Lemma A). -/
theorem detHessian_secFun {e : E} {w : E → ℝ} {s : ℝ} (hs0 : 0 < s)
    (hwc : ConvexOn ℝ (halfBall e (1 / 8)) w) (hge : DetHessianGE (halfBall e (1 / 8)) w 1)
    (hle : DetHessianLE (halfBall e (1 / 8)) w 1) :
    DetHessianGE (secDom e w s) (secFun w s) 1 ∧ DetHessianLE (secDom e w s) (secFun w s) 1 := by
  obtain ⟨L, hLapp, hLdet⟩ := exists_smulEquiv (n := n) hs0.ne'
  have hHo := halfBall_isOpen e (1 / 8)
  have hSo : IsOpen {x | x ∈ halfBall e (1 / 8) ∧ w x < s ^ 2} :=
    (hwc.continuousOn hHo).isOpen_inter_preimage hHo isOpen_Iio
  have hSH : {x | x ∈ halfBall e (1 / 8) ∧ w x < s ^ 2} ⊆ halfBall e (1 / 8) := fun x hx => hx.1
  have himg : (fun x => L.symm x + 0) '' {x | x ∈ halfBall e (1 / 8) ∧ w x < s ^ 2} =
      secDom e w s := by
    simp only [add_zero]
    rw [L.image_symm_eq_preimage]
    ext y
    simp only [mem_preimage, hLapp]
    exact Iff.rfl
  have hconst : 1 * ((s ^ 2)⁻¹) ^ n / ((L.symm : E →L[ℝ] E).det) ^ 2 = 1 := by
    rw [L.det_coe_symm, hLdet, one_mul, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm 2 n]
    exact div_self (inv_ne_zero (pow_ne_zero _ hs0.ne'))
  have hfun : EqOn (fun X => (s ^ 2)⁻¹ * w (L.symm.symm (X - 0)) + (⟪(0 : E), X⟫ + 0))
      (secFun w s) (secDom e w s) := fun X _ => by
    simp [secFun, hLapp]
  refine ⟨?_, ?_⟩
  · have h1 := (hge.mono hSo hSH).affine_image L.symm 0 0 0 (inv_pos.2 (pow_pos hs0 2))
    rw [himg, hconst] at h1
    exact h1.congr hfun
  · have h1 := (hle.mono hSo hSH).affine_image L.symm 0 0 0 (inv_pos.2 (pow_pos hs0 2))
    rw [himg, hconst] at h1
    exact h1.congr hfun

/-- **The Def. 2.5 data of `v` on `∂Ω'` are Savin's Thm 6.4 data** `savinDataQ p e`,
`p(y) = ⟪A y, y⟫/2` (p on the face where `p < 1`, `1` elsewhere). -/
theorem hasBdryData_secFun {e : E} {lam Lam s : ℝ} (hlam : 0 < lam) (hs0 : 0 < s)
    (hs8 : s ≤ 1 / 8) (hslam : s ≤ lam / 32) {A : E →L[ℝ] E} {w : E → ℝ}
    (hA : QuadClass lam Lam A) (hwc : ConvexOn ℝ (halfBall e (1 / 8)) w)
    (hwP : ∀ x ∈ halfBall e (1 / 8), |w x - quadP A x| ≤ s ^ 2 / 4)
    (hface : ∀ z : E, ⟪z, e⟫ = 0 → ‖z‖ < 1 / 8 →
      bdryValue (halfBall e (1 / 8)) w z = (quadP A z : EReal)) :
    HasBdryData (secDom e w s) (secFun w s)
      (fun x => (HalfDomainViscosity.savinDataQ (fun y => ⟪A y, y⟫ / 2) e x : EReal)) := by
  have ht0 : 0 < s ^ 2 := pow_pos hs0 2
  have htlam : s ^ 2 ≤ lam / 256 := by
    rw [sq]
    calc s * s ≤ (1 / 8) * (lam / 32) := mul_le_mul hs8 hslam hs0.le (by norm_num)
      _ = lam / 256 := by ring
  have hsmall : ∀ x ∈ halfBall e (1 / 8), w x < s ^ 2 → ‖x‖ ^ 2 ≤ 5 * s ^ 2 / (2 * lam) := by
    intro x hx hwx
    have h1 := hwP x hx
    rw [abs_le, quadP_def] at h1
    have h2 := hA.lower x
    rw [le_div_iff₀ (by positivity)]
    linarith [h1.1]
  have hR : 5 * s ^ 2 / (2 * lam) < (1 / 8 : ℝ) ^ 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hbdS := hasBdryData_sect (A := A) (by norm_num : (0 : ℝ) < 1 / 8) hR hwc hface hsmall
  obtain ⟨L, hLapp, -⟩ := exists_smulEquiv (n := n) hs0.ne'
  have h := hasBdryData_comp_smul L (inv_pos.2 ht0) hbdS
  have hdom : L ⁻¹' {x | x ∈ halfBall e (1 / 8) ∧ w x < s ^ 2} = secDom e w s := by
    ext y
    simp only [mem_preimage, hLapp]
    exact Iff.rfl
  have hfun : (fun x => (s ^ 2)⁻¹ * w (L x)) = secFun w s := by
    funext y
    simp only [secFun, hLapp]
  have hdat : ∀ y : E, (s ^ 2)⁻¹ * secData e A (s ^ 2) (L y) =
      HalfDomainViscosity.savinDataQ (fun y => ⟪A y, y⟫ / 2) e y := by
    intro y
    rw [hLapp]
    unfold secData HalfDomainViscosity.savinDataQ
    rw [real_inner_smul_left]
    by_cases hy : ⟪y, e⟫ = 0
    · simp only [hy, mul_zero, ↓reduceIte]
      rw [quadP_smul_arg, mul_min_of_nonneg _ _ (inv_nonneg.2 ht0.le),
        inv_mul_cancel₀ ht0.ne', ← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul, quadP_def]
    · have hsy : s * ⟪y, e⟫ ≠ 0 := mul_ne_zero hs0.ne' hy
      simp only [hsy, hy, ↓reduceIte]
      exact inv_mul_cancel₀ ht0.ne'
  rw [hdom, hfun] at h
  simp only [hdat] at h
  exact h

/-! ### Back to `w(x) = s² v(x/s)` -/

/-- **Transfer of Thm 6.4's conclusions.** If `v` satisfies the conclusions of
`exists_halfDomain_c2_lipschitz_bound` on `Ω' ∩ B_{c₁}` and `B⁺_k ⊆ Ω'`, then `x ↦ s² v(x/s)` is
`C^{2,β}` on `B⁺_{c₀}` with bound `c₀⁻¹`, for `c₀ ≤ min(s min(c₁, k), 1/8)`. -/
theorem hasC2AlphaBound_of_rescaled {e : E} {s c₁ k c₀ β : ℝ} (hs0 : 0 < s) (hs8 : s ≤ 1 / 8)
    (hc₁ : 0 < c₁) (hc₀0 : 0 < c₀) (hc₀s : c₀ ≤ s * min c₁ k) (hc₀8 : c₀ ≤ 1 / 8)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {Ω' : Set E} {v : E → ℝ}
    (hin : ∀ y : E, ‖y‖ < k → 0 < ⟪y, e⟫ → y ∈ Ω')
    (hThm : ∀ x ∈ Ω', ‖x‖ < c₁ →
      HasGradientAt v (gradient v x) x ∧ HasFDerivAt (gradient v) (hessian v x) x ∧
      |v x| ≤ c₁⁻¹ ∧ ‖gradient v x‖ ≤ c₁⁻¹ ∧ ‖hessian v x‖ ≤ c₁⁻¹ ∧
      (∀ z : E, c₁ * ‖z‖ ^ 2 ≤ ⟪hessian v x z, z⟫) ∧
      ∀ y ∈ Ω', ‖y‖ < c₁ → ‖hessian v x - hessian v y‖ ≤ c₁⁻¹ * ‖x - y‖) :
    MongeAmpere.HasC2AlphaBound (ball (0 : E) c₀ ∩ {x | 0 < ⟪x, e⟫})
      (fun x => s ^ 2 * v (s⁻¹ • x)) β c₀⁻¹ := by
  set V := ball (0 : E) c₀ ∩ {x | 0 < ⟪x, e⟫} with hV
  have hVo : IsOpen V := isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))
  have hc₀c₁ : c₀ ≤ s * c₁ := hc₀s.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hs0.le)
  have hyV : ∀ x ∈ V, s⁻¹ • x ∈ Ω' ∧ ‖s⁻¹ • x‖ < c₁ := by
    intro x hx
    have hx1 : ‖x‖ < c₀ := mem_ball_zero_iff.1 hx.1
    have hn : ‖s⁻¹ • x‖ = s⁻¹ * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs0.le)]
    have hlt : ‖s⁻¹ • x‖ < min c₁ k := by
      rw [hn, inv_mul_lt_iff₀ hs0]
      linarith
    refine ⟨hin _ (hlt.trans_le (min_le_right _ _)) ?_, hlt.trans_le (min_le_left _ _)⟩
    rw [real_inner_smul_left]
    exact mul_pos (inv_pos.2 hs0) hx.2
  have hgv : ∀ x ∈ V, HasGradientAt v (gradient v (s⁻¹ • x)) (s⁻¹ • x) := fun x hx =>
    (hThm _ (hyV x hx).1 (hyV x hx).2).1
  have hgf : ∀ x ∈ V, HasGradientAt (fun x => s ^ 2 * v (s⁻¹ • x))
      (s • gradient v (s⁻¹ • x)) x := fun x hx => hasGradientAt_scale hs0.ne' (hgv x hx)
  have hhf : ∀ x ∈ V, HasFDerivAt (gradient fun x => s ^ 2 * v (s⁻¹ • x))
      (hessian v (s⁻¹ • x)) x := fun x hx =>
    hasFDerivAt_gradient_scale hs0.ne' hVo hgv hx (hThm _ (hyV x hx).1 (hyV x hx).2).2.1
  have hgradf : ∀ x ∈ V, gradient (fun x => s ^ 2 * v (s⁻¹ • x)) x =
      s • gradient v (s⁻¹ • x) := fun x hx => (hgf x hx).gradient
  have hhessf : ∀ x ∈ V, hessian (fun x => s ^ 2 * v (s⁻¹ • x)) x = hessian v (s⁻¹ • x) :=
    fun x hx => (hhf x hx).fderiv
  have hinv : c₁⁻¹ ≤ c₀⁻¹ := inv_anti₀ hc₀0 (hc₀c₁.trans (by nlinarith))
  have hinv2 : c₁⁻¹ * s⁻¹ ≤ c₀⁻¹ := by
    rw [← mul_inv, mul_comm]
    exact inv_anti₀ hc₀0 hc₀c₁
  have hLip : ∀ x ∈ V, ∀ y ∈ V, ‖hessian (fun x => s ^ 2 * v (s⁻¹ • x)) x -
      hessian (fun x => s ^ 2 * v (s⁻¹ • x)) y‖ ≤ (c₁⁻¹ * s⁻¹) * ‖x - y‖ := by
    intro x hx y hy
    rw [hhessf x hx, hhessf y hy]
    have h1 := (hThm _ (hyV x hx).1 (hyV x hx).2).2.2.2.2.2.2 _ (hyV y hy).1 (hyV y hy).2
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs0.le)] at h1
    calc _ ≤ c₁⁻¹ * (s⁻¹ * ‖x - y‖) := h1
      _ = _ := by ring
  refine hasC2AlphaBound_of_hessian hVo (fun x hx => ?_) (fun x hx => ?_) hLip
    (fun x hx => ?_) (fun x hx y hy => ?_)
  · rw [hgradf x hx]
    exact hgf x hx
  · rw [hhessf x hx]
    exact hhf x hx
  · obtain ⟨-, -, h1, h2, h3, -⟩ := hThm _ (hyV x hx).1 (hyV x hx).2
    have hs2 : s ^ 2 ≤ 1 := by nlinarith
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
      calc s ^ 2 * |v (s⁻¹ • x)| ≤ 1 * c₁⁻¹ :=
            mul_le_mul hs2 h1 (abs_nonneg _) zero_le_one
        _ ≤ c₀⁻¹ := by linarith
    · rw [hgradf x hx, norm_smul, Real.norm_of_nonneg hs0.le]
      calc s * ‖gradient v (s⁻¹ • x)‖ ≤ 1 * c₁⁻¹ :=
            mul_le_mul (by linarith) h2 (norm_nonneg _) zero_le_one
        _ ≤ c₀⁻¹ := by linarith
    · rw [hhessf x hx]
      exact h3.trans hinv
  · have hxy : ‖x - y‖ ≤ 1 := by
      have h1 := mem_ball_zero_iff.1 hx.1
      have h2 := mem_ball_zero_iff.1 hy.1
      have := norm_sub_le x y
      linarith
    have hpow : ‖x - y‖ ≤ dist x y ^ β := by
      rw [dist_eq_norm]
      calc ‖x - y‖ = ‖x - y‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ‖x - y‖ ^ β := Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hxy hβ0 hβ1
    calc _ ≤ (c₁⁻¹ * s⁻¹) * ‖x - y‖ := hLip x hx y hy
      _ ≤ c₀⁻¹ * dist x y ^ β :=
          mul_le_mul hinv2 hpow (norm_nonneg _) (inv_nonneg.2 hc₀0.le)

/-! ### The premise -/

/-- **Savin Thm 6.4 in the form used on p. 35** (`HalfDomainC2Beta`), from
`exists_halfDomain_c2_lipschitz_bound`. For `lam > 0` and `0 ≤ β ≤ 1` there are `η₀ > 0` and
`0 < c₀ ≤ 1/8`, depending only on `n, lam, Lam`, such that `HalfDomainC2Beta e lam Lam η₀ β c₀`
holds for every unit `e`: a convex viscosity solution of `det D²w = 1` in `B⁺_{1/8}` with
`|w - P| ≤ η₀` there and `w = P` on the face (`P = quadP A`, `A ∈ QuadClass lam Lam`) has
`‖w‖_{C^{2,β}(B⁺_{c₀})} ≤ c₀⁻¹`. -/
theorem exists_halfDomainC2Beta [NeZero n] {lam Lam β : ℝ} (hlam : 0 < lam) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) :
    ∃ η₀ c₀ : ℝ, 0 < η₀ ∧ 0 < c₀ ∧ c₀ ≤ 1 / 8 ∧
      ∀ e : E, ‖e‖ = 1 → HalfDomainC2Beta e lam Lam η₀ β c₀ := by
  set L' := max lam Lam with hL'
  have hL'0 : 0 < L' := lt_max_of_lt_left hlam
  have hLamL' : Lam ≤ L' := le_max_right _ _
  set k : ℝ := min (min 1 (1 / (L' + 1))) (lam / 3) with hk
  have hk0 : 0 < k := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have hk1 : k ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hkL : k ≤ 1 / (L' + 1) := (min_le_left _ _).trans (min_le_right _ _)
  have hklam : k ≤ lam / 3 := min_le_right _ _
  obtain ⟨c₁, hc₁, -, hT⟩ := HalfDomainViscosity.exists_halfDomain_c2_lipschitz_bound
      (n := n) hk0 hk1 (half_pos hlam)
    (show lam / 2 ≤ L' by linarith [le_max_left lam Lam])
  set s : ℝ := min (1 / 8) (lam / 32) with hs
  have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
  have hs8 : s ≤ 1 / 8 := min_le_left _ _
  have hslam : s ≤ lam / 32 := min_le_right _ _
  set c₀ : ℝ := min (s * min c₁ k) (1 / 8) with hc₀
  have hc₀0 : 0 < c₀ := lt_min (mul_pos hs0 (lt_min hc₁ hk0)) (by norm_num)
  refine ⟨s ^ 2 / 4, c₀, by positivity, hc₀0, min_le_right _ _, ?_⟩
  intro e he A w hA hwc hge hle hwP hface
  have hin := fun y (hy : ‖y‖ < k) (hye : 0 < ⟪y, e⟫) =>
    mem_secDom_of_norm_lt hL'0 hLamL' hk0 hk1 hkL hs0 hs8 hA hwP hy hye
  obtain ⟨hvGE, hvLE⟩ := detHessian_secFun hs0 hwc hge hle
  have hThm := hT e A (secDom e w s) (secFun w s) he (fun x y => hA.symm x y)
    (fun x _ => by have := hA.lower x; linarith)
    (fun x _ => by
      have h1 := hA.upper x
      have h2 : Lam * ‖x‖ ^ 2 ≤ L' * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hLamL' (sq_nonneg _)
      nlinarith [mul_nonneg hL'0.le (sq_nonneg ‖x‖)])
    (isOpen_secDom e s hwc) (convex_secDom e s hwc) hin
    (fun y hy => norm_lt_of_mem_secDom hk0 hk1 hklam hs0 hA hwP hy)
    (fun y hy => inner_pos_of_mem_secDom hs0 hy) (convexOn_secFun hwc) hvGE hvLE
    (hasBdryData_secFun hlam hs0 hs8 hslam hA hwc hwP hface)
  have hwf : w = fun x => s ^ 2 * secFun w s (s⁻¹ • x) := by
    funext x
    simp only [secFun, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hs0.ne'), one_mul]
  rw [hwf]
  exact hasC2AlphaBound_of_rescaled hs0 hs8 hc₁ hc₀0 (min_le_left _ _) (min_le_right _ _) hβ0
    hβ1 hin hThm

/-- **Savin, Lemma 7.6 (p. 33–36), one step at the rescaled level, unconditional**:
`exists_iteration_step_of_halfDomainC2Beta` with its premise `HalfDomainC2Beta` discharged by
`exists_halfDomainC2Beta`. -/
theorem exists_quadratic_improvement [NeZero n] {e : E} (he : ‖e‖ = 1) {lam Lam α β K₁ : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hαβ : α < β) (hβ1 : β < 1) (hK₁ : 0 ≤ K₁) :
    ∃ r₀ δ₀ ε₂ C₄ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 8 ∧ 0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧ 0 < ε₂ ∧ 0 < C₄ ∧
      ∀ (ε : ℝ) (Ω : Set E) (v : E → ℝ) (A : E →L[ℝ] E),
        StepData e lam Lam K₁ δ₀ ε Ω v A → 0 < ε → ε ≤ ε₂ →
        ∃ (γ : ℝ) (B : E →L[ℝ] E), IsSymmOp B ∧ (∀ x, ⟪x, e⟫ = 0 → quadP B x = 0) ∧
          (A + B).det = 1 ∧ |γ| ≤ C₄ * ε ∧ ‖B‖ ≤ C₄ * ε ∧
          ∀ x ∈ closure Ω ∩ ball 0 r₀,
            |v x - quadP (A + B) x - γ * ⟪x, e⟫| ≤ ε * r₀ ^ (2 + α) := by
  obtain ⟨η₀, c₀, hη₀, hc₀, hc₀8, hP⟩ :=
    exists_halfDomainC2Beta (n := n) (Lam := Lam) hlam (hα.trans hαβ).le hβ1.le
  exact exists_iteration_step_of_halfDomainC2Beta he hlam hα hαβ hβ1 hη₀ hc₀ hc₀8 hK₁ (hP e he)

end MongeAmpere.BoundaryPointwise

end
