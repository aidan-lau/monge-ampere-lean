/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import MongeAmpere.Section.SectionGeometry
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Sections at deep points of a normalized domain

The size of sections ([Le] Thm 2.11, [G] Thm 3.3.8). The proved input
`exists_section_half_subset_homothety_image` (premise `h338`, verbatim) controls the sections of a
function `V` on a domain `B₁ ⊆ G ⊆ B_D` at centres `x ∈ B_{1/2}`. Here it is transported to centres
`ζ` at distance `≥ η` from `∂G`, for a domain `G ⊆ B_R`, by the rescaling `Ψ w = ζ + η w`,
`V = η⁻² W ∘ Ψ` (`isNormalizedPair_rescale`), which makes `Ψ⁻¹(G)` a domain with
`B₁ ⊆ Ψ⁻¹(G) ⊆ B_{2R/η}`, `Ψ⁻¹ ζ = 0`, and keeps the determinant bounds.

* `IsNormalizedPair G W R λ Λ` (no premises): the hypotheses of
  `exists_section_half_subset_homothety_image` on `(G, W)` except the inner ball, with `G ⊆ B_R`;
* `exists_deep_section` (premise `h338`): there are `σ, C, μ > 0`, depending only on
  `d, λ, Λ, R, η`, with `closure S_σ(W, ζ) ⊆ G` and `S_h(W, ζ) ⊆ B(ζ, C h^μ)` for `0 < h ≤ σ`,
  whenever `B(ζ, η) ⊆ G`. The second part iterates the shrinking `S_{s/2} ⊆ (1 - δ) S_s`
  (`mongeAmpereSection_subset_ball_pow'`), with `μ = log₂ (1 - δ)⁻¹`.
-/

public section

open Set Metric MeasureTheory

namespace MongeAmpere.SectionGeometry

open MongeAmpere.Compat

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

set_option hygiene false in
local notation "toE" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)

/-- `(G, W)` satisfies the hypotheses of `exists_section_half_subset_homothety_image` other than `B₁
⊆ G`, with
`G ⊆ B_R` and `λ ≤ det D²W ≤ Λ`: `G` open convex, `W` convex `C²` on `G`, continuous on the
closure, zero on the frontier. -/
@[expose] def IsNormalizedPair (G : Set E) (W : E → ℝ) (R lam Λ : ℝ) : Prop :=
  IsOpen G ∧ Convex ℝ G ∧ G ⊆ ball 0 R ∧ ConvexOn ℝ G W ∧ ContDiffOn ℝ 2 W G ∧
    ContinuousOn W (closure G) ∧ (∀ y ∈ frontier G, W y = 0) ∧
    ∀ y ∈ G, lam ≤ (hessianMatrix W y).det ∧ (hessianMatrix W y).det ≤ Λ

theorem toE_smul_one_apply (η : ℝ) (w : E) : toE (η • (1 : Mat)) w = η • w := by
  simp

/-- The rescaling `Ψ w = ζ + η w` is the John map of `(ζ, η • 1)`. -/
theorem johnMap_smul_one_apply (ζ : E) (η : ℝ) (w : E) :
    johnMap ζ (η • (1 : Mat)) w = ζ + η • w := by
  rw [johnMap_apply, toE_smul_one_apply]

theorem det_smul_one_ne_zero {η : ℝ} (hη : η ≠ 0) : (η • (1 : Mat)).det ≠ 0 := by
  rw [Matrix.det_smul, Matrix.det_one, mul_one]
  exact pow_ne_zero _ hη

/-- Sections of a positive multiple: `S_s(k f, y) = S_{s/k}(f, y)`. -/
theorem mongeAmpereSection_const_mul (D : Set E) {f : E → ℝ} {y : E}
    (hf : DifferentiableAt ℝ f y) {k : ℝ} (hk : 0 < k) (s : ℝ) :
    mongeAmpereSection D (fun w => k * f w) y s = mongeAmpereSection D f y (s / k) := by
  have h := mongeAmpereSection_mul_sub_affine D hf hk 0 0 y s
  simpa using h

/-- **Rescaling at a deep point**: for `ζ ∈ G` and `η > 0`, with `Ψ w = ζ + η w`, the pair
`(Ψ⁻¹(G), η⁻² W ∘ Ψ)` is normalized with outer radius `2R/η` and the same determinant bounds. -/
theorem isNormalizedPair_rescale {G : Set E} {W : E → ℝ} {R lam Λ : ℝ}
    (hP : IsNormalizedPair G W R lam Λ) {ζ : E} (hζ : ζ ∈ G) {η : ℝ} (hη : 0 < η) :
    IsNormalizedPair (johnMap ζ (η • (1 : Mat)) ⁻¹' G)
      (fun w => (η ^ 2)⁻¹ * W (johnMap ζ (η • (1 : Mat)) w)) (2 * R / η) lam Λ := by
  obtain ⟨hGo, hGc, hGR, hWc, hW2, hWcl, hWfr, hdet⟩ := hP
  set Ψ := johnMap ζ (η • (1 : Mat)) with hΨ
  have hA : (η • (1 : Mat)).det ≠ 0 := det_smul_one_ne_zero hη.ne'
  have hAs : (η • (1 : Mat)).IsSymm := Matrix.isSymm_one.smul η
  have hk : (0 : ℝ) ≤ (η ^ 2)⁻¹ := by positivity
  have hG'o : IsOpen (Ψ ⁻¹' G) := hGo.preimage (continuous_johnMap _ _)
  refine ⟨hG'o, hGc.affine_preimage Ψ, fun w hw => ?_, ?_, ?_, ?_, fun w hw => ?_,
    fun w hw => ?_⟩
  · -- `Ψ⁻¹(G) ⊆ B_{2R/η}`
    have h1 := mem_ball_zero_iff.1 (hGR hw)
    have h2 := mem_ball_zero_iff.1 (hGR hζ)
    rw [mem_ball_zero_iff, lt_div_iff₀ hη]
    have h3 : Ψ w - ζ = η • w := by rw [hΨ, johnMap_smul_one_apply]; abel
    have h4 : ‖η • w‖ = η * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hη.le]
    have h5 : ‖Ψ w - ζ‖ ≤ ‖Ψ w‖ + ‖ζ‖ := norm_sub_le _ _
    rw [h3, h4] at h5
    linarith
  · exact (hWc.comp_affineMap Ψ).smul hk
  · exact contDiffOn_const.mul (contDiffOn_comp_johnMap hW2 ζ _)
  · rw [preimage_closure_johnMap ζ hA]
    exact continuousOn_const.mul (hWcl.comp (continuous_johnMap _ _).continuousOn
      fun _ h => h)
  · rw [preimage_frontier_johnMap ζ hA] at hw
    simp only [mem_preimage] at hw
    simp only [hΨ, hWfr _ hw, mul_zero]
  · -- the determinant is unchanged: `D²V(w) = η⁻² (η 1) D²W(Ψ w) (η 1) = D²W(Ψ w)`
    have hcd : ContDiffAt ℝ 2 (fun w => W (Ψ w)) w :=
      (contDiffOn_comp_johnMap hW2 ζ _).contDiffAt (hG'o.mem_nhds hw)
    have hH : hessianMatrix (fun w => (η ^ 2)⁻¹ * W (Ψ w)) w = hessianMatrix W (Ψ w) := by
      have h := hessianMatrix_lineComb hcd hcd (η ^ 2)⁻¹ 0
      simp only [zero_mul, add_zero, zero_smul] at h
      rw [h, hΨ, hessianMatrix_comp_johnMap hAs hA, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_smul]
      have : (η ^ 2)⁻¹ * η * η = 1 := by field_simp
      rw [this, one_smul]
    rw [hH]
    exact hdet _ hw

/-- **Iterated geometric shrinking**: if `S_{s/2} ⊆ x + (1 - δ)(S_s - x)` for `0 < s ≤ t₁` and
`S_{t₁} ⊆ B_ρ(x)`, then `S_{t₁/2^k} ⊆ B_{(1-δ)^k ρ}(x)`. -/
theorem mongeAmpereSection_subset_ball_pow' {G : Set E} {V : E → ℝ} {x : E} {δ t₁ ρ : ℝ}
    (hδ : δ ∈ Ioo 0 1) (ht₁ : 0 < t₁)
    (hshr : ∀ s, 0 < s → s ≤ t₁ → mongeAmpereSection G V x (s / 2) ⊆
      AffineMap.homothety x (1 - δ) '' mongeAmpereSection G V x s)
    (h0 : mongeAmpereSection G V x t₁ ⊆ ball x ρ) (k : ℕ) :
    mongeAmpereSection G V x (t₁ / 2 ^ k) ⊆ ball x ((1 - δ) ^ k * ρ) := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    intro y hy
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have hs : t₁ / 2 ^ (k + 1) = t₁ / 2 ^ k / 2 := by rw [pow_succ, div_div]
    rw [hs] at hy
    obtain ⟨z, hz, rfl⟩ := hshr (t₁ / 2 ^ k) (div_pos ht₁ h2k)
      (div_le_self ht₁.le (one_le_pow₀ (by norm_num))) hy
    have hz' := ih hz
    have h1 : 0 < 1 - δ := by linarith [hδ.2]
    rw [mem_ball] at hz' ⊢
    rw [dist_homothety_center, dist_comm, Real.norm_of_nonneg h1.le, pow_succ]
    calc (1 - δ) * dist z x < (1 - δ) * ((1 - δ) ^ k * ρ) := mul_lt_mul_of_pos_left hz' h1
      _ = (1 - δ) ^ k * (1 - δ) * ρ := by ring

/-- From the dyadic bound to a power bound: if `S_{t₁/2^k} ⊆ B_{(1-δ)^k ρ}(x)` for every `k`,
then `S_s ⊆ B_{ρ (2s/t₁)^μ}(x)` for `0 < s ≤ t₁`, with `μ = log₂ (1 - δ)⁻¹ > 0`. -/
theorem mongeAmpereSection_subset_ball_rpow {G : Set E} {V : E → ℝ} {x : E} {δ t₁ ρ : ℝ}
    (hδ : δ ∈ Ioo 0 1) (ht₁ : 0 < t₁) (hρ : 0 ≤ ρ)
    (hk : ∀ k : ℕ, mongeAmpereSection G V x (t₁ / 2 ^ k) ⊆ ball x ((1 - δ) ^ k * ρ))
    {s : ℝ} (hs : 0 < s) (hst : s ≤ t₁) :
    mongeAmpereSection G V x s ⊆ ball x (ρ * (2 * s / t₁) ^ Real.logb 2 (1 - δ)⁻¹) := by
  have h1δ : 0 < 1 - δ := by linarith [hδ.2]
  have h1δ' : 1 - δ < 1 := by linarith [hδ.1]
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (x := t₁ / s) (y := 2)
    ((one_le_div hs).2 hst) (by norm_num)
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hsle : s ≤ t₁ / 2 ^ k := by rw [le_div_iff₀ h2k, mul_comm]; exact (le_div_iff₀ hs).1 hk1
  refine (mongeAmpereSection_mono hsle).trans ((hk k).trans (ball_subset_ball ?_))
  -- `(1 - δ)^k = (2^{-k})^μ ≤ (2s/t₁)^μ`
  set μ := Real.logb 2 (1 - δ)⁻¹ with hμ
  have hμ0 : 0 < μ := Real.logb_pos (by norm_num) (one_lt_inv_iff₀.2 ⟨h1δ, h1δ'⟩)
  have h2μ : (2 : ℝ) ^ (-μ) = 1 - δ := by
    rw [Real.rpow_neg (by norm_num), hμ, Real.rpow_logb (by norm_num) (by norm_num)
      (inv_pos.2 h1δ), inv_inv]
  have hpow : (1 - δ) ^ k = ((2 : ℝ) ^ k)⁻¹ ^ μ := by
    rw [← h2μ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.inv_rpow (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]
    ring_nf
  have hlt : ((2 : ℝ) ^ k)⁻¹ ≤ 2 * s / t₁ := by
    rw [inv_le_iff_one_le_mul₀ h2k, show 2 * s / t₁ * (2 : ℝ) ^ k = 2 ^ (k + 1) * s / t₁ by
      rw [pow_succ]; ring, le_div_iff₀ ht₁, one_mul]
    rw [div_lt_iff₀ hs] at hk2
    linarith
  rw [hpow, mul_comm ρ]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hlt hμ0.le) hρ

/-- `Ψ = johnMap ζ (η • 1)` with `η ≠ 0` is onto. -/
theorem johnMap_smul_one_surjective (ζ : E) {η : ℝ} (hη : η ≠ 0) :
    Function.Surjective (johnMap ζ (η • (1 : Mat))) := fun y =>
  ⟨johnCenter ζ (η • (1 : Mat)) y, johnMap_johnCenter ζ (det_smul_one_ne_zero hη) y⟩

/-- **Sections at deep points of a normalized domain** ([Le] Thm 2.11, [G] Thm 3.3.8 transported
to deep centres), conditional on `exists_section_half_subset_homothety_image` (premise `h338`,
verbatim): for
`0 < λ ≤ Λ`, `R, η > 0` there are `σ, C, μ > 0`, depending only on `d, λ, Λ, R, η`, such that for
every normalized pair `(G, W)` (`G ⊆ B_R`, `λ ≤ det D²W ≤ Λ`) and every `ζ` with `B(ζ, η) ⊆ G`:
`closure S_σ(W, ζ) ⊆ G`, and `S_h(W, ζ) ⊆ B(ζ, C h^μ)` for `0 < h ≤ σ`. -/
theorem exists_deep_section
    (h338 : ∀ {d : ℕ} {lam Λ D : ℝ}, 0 < lam → lam ≤ Λ →
      ∃ δ t_g : ℝ, δ ∈ Ioo 0 1 ∧ t_g ∈ Ioc 0 1 ∧
        ∀ (G : Set (EuclideanSpace ℝ (Fin d))) (V : EuclideanSpace ℝ (Fin d) → ℝ),
          IsOpen G → Convex ℝ G → Metric.ball 0 1 ⊆ G → G ⊆ Metric.ball 0 D →
          ConvexOn ℝ G V → ContDiffOn ℝ 2 V G → ContinuousOn V (closure G) →
          (∀ y ∈ frontier G, V y = 0) →
          (∀ y ∈ G, lam ≤ (hessianMatrix V y).det ∧ (hessianMatrix V y).det ≤ Λ) →
          ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ∀ t : ℝ, 0 < t → t ≤ t_g →
            closure (mongeAmpereSection G V x t) ⊆ G ∧
              mongeAmpereSection G V x (t / 2) ⊆
                AffineMap.homothety x (1 - δ) '' mongeAmpereSection G V x t)
    {lam Λ R η : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) (hR : 0 < R) (hη : 0 < η) :
    ∃ σ C μ : ℝ, 0 < σ ∧ 0 < C ∧ 0 < μ ∧
      ∀ (G : Set E) (W : E → ℝ), IsNormalizedPair G W R lam Λ →
        ∀ ζ : E, ball ζ η ⊆ G →
          closure (mongeAmpereSection G W ζ σ) ⊆ G ∧
            ∀ h : ℝ, 0 < h → h ≤ σ → mongeAmpereSection G W ζ h ⊆ ball ζ (C * h ^ μ) := by
  obtain ⟨δ, t_g, hδ, htg, hGt⟩ := h338 (d := d) (D := 2 * R / η) hlam hlamΛ
  have htg0 : 0 < t_g := htg.1
  have h1δ : 0 < 1 - δ := by linarith [hδ.2]
  have hμ0 : 0 < Real.logb 2 (1 - δ)⁻¹ :=
    Real.logb_pos (by norm_num) (one_lt_inv_iff₀.2 ⟨h1δ, by linarith [hδ.1]⟩)
  set μ := Real.logb 2 (1 - δ)⁻¹ with hμ
  set D := 2 * R / η with hD
  have hD0 : 0 < D := by positivity
  refine ⟨η ^ 2 * t_g, η * D * (2 / (η ^ 2 * t_g)) ^ μ, μ, by positivity, by positivity, hμ0,
    fun G W hP ζ hball => ?_⟩
  have hζ : ζ ∈ G := hball (mem_ball_self hη)
  set Ψ := johnMap ζ (η • (1 : Mat)) with hΨ
  set V : E → ℝ := fun w => (η ^ 2)⁻¹ * W (Ψ w) with hV
  have hΨw : ∀ w, Ψ w - ζ = η • w := fun w => by rw [hΨ, johnMap_smul_one_apply]; abel
  have hnorm : ∀ w : E, ‖η • w‖ = η * ‖w‖ := fun w => by
    rw [norm_smul, Real.norm_of_nonneg hη.le]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := isNormalizedPair_rescale hP hζ hη
  have hB1 : ball 0 1 ⊆ Ψ ⁻¹' G := fun w hw => hball (by
    rw [mem_ball, dist_eq_norm, hΨw, hnorm]
    have := mem_ball_zero_iff.1 hw
    nlinarith)
  have key := hGt (Ψ ⁻¹' G) V h1 h2 hB1 h3 h4 h5 h6 h7 h8 0 (by simp)
  -- section correspondence `S_s(V, 0) = Ψ⁻¹ S_{η² s}(W, ζ)`
  have hΨ0 : Ψ 0 = ζ := by rw [hΨ, johnMap_smul_one_apply, smul_zero, add_zero]
  have hWd : DifferentiableAt ℝ W (Ψ 0) := by
    rw [hΨ0]
    exact (hP.2.2.2.2.1.differentiableOn (by norm_num)).differentiableAt
      (hP.1.mem_nhds hζ)
  have hcorr : ∀ s, mongeAmpereSection (Ψ ⁻¹' G) V 0 s =
      Ψ ⁻¹' mongeAmpereSection G W ζ (η ^ 2 * s) := by
    intro s
    have hWΨd : DifferentiableAt ℝ (W ∘ Ψ) 0 :=
      hWd.comp 0 (hasFDerivAt_johnMap _ _ 0).differentiableAt
    rw [hV, show (fun w => (η ^ 2)⁻¹ * W (Ψ w)) = fun w => (η ^ 2)⁻¹ * (W ∘ Ψ) w from rfl,
      mongeAmpereSection_const_mul _ hWΨd (inv_pos.2 (by positivity)),
      mongeAmpereSection_comp_johnMap G ζ _ hWd, hΨ0, div_inv_eq_mul, mul_comm]
  have hsurj := johnMap_smul_one_surjective ζ hη.ne'
  refine ⟨?_, fun h hh hhσ => ?_⟩
  · have hc := (key t_g htg0 le_rfl).1
    rw [hcorr, preimage_closure_johnMap ζ (det_smul_one_ne_zero hη.ne')] at hc
    exact (preimage_subset_preimage_iff (by rw [hsurj.range_eq]; exact subset_univ _)).1 hc
  · -- the dyadic shrinking of `S_s(V, 0)`, then the power bound
    have hshr : ∀ s, 0 < s → s ≤ t_g → mongeAmpereSection (Ψ ⁻¹' G) V 0 (s / 2) ⊆
        AffineMap.homothety 0 (1 - δ) '' mongeAmpereSection (Ψ ⁻¹' G) V 0 s :=
      fun s hs hst => (key s hs hst).2
    have h0 : mongeAmpereSection (Ψ ⁻¹' G) V 0 t_g ⊆ ball 0 D :=
      (mongeAmpereSection_subset _ _ _ _).trans h3
    have hpow := mongeAmpereSection_subset_ball_rpow hδ htg0 hD0.le
      (mongeAmpereSection_subset_ball_pow' hδ htg0 hshr h0)
      (s := h / η ^ 2) (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
    intro y hy
    obtain ⟨w, rfl⟩ := hsurj y
    have hw : w ∈ mongeAmpereSection (Ψ ⁻¹' G) V 0 (h / η ^ 2) := by
      rw [hcorr, mem_preimage, mul_div_cancel₀ _ (by positivity)]; exact hy
    have hw' := mem_ball_zero_iff.1 (hpow hw)
    rw [mem_ball, dist_eq_norm, hΨw, hnorm]
    have hrw : D * (2 * (h / η ^ 2) / t_g) ^ μ = D * (2 / (η ^ 2 * t_g)) ^ μ * h ^ μ := by
      rw [mul_assoc, ← Real.mul_rpow (by positivity) hh.le]
      congr 2
      field_simp
    rw [hrw] at hw'
    calc η * ‖w‖ < η * (D * (2 / (η ^ 2 * t_g)) ^ μ * h ^ μ) := mul_lt_mul_of_pos_left hw' hη
      _ = η * D * (2 / (η ^ 2 * t_g)) ^ μ * h ^ μ := by ring

end MongeAmpere.SectionGeometry

end
