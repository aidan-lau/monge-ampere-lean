/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Analysis.Mollification.Mollifier

/-!
# Smooth cutoffs between thickenings of a compact set

For a compact `K`, `0 ≤ a < b` and
`K_r = {dist(·, K) ≤ r}` (`Metric.cthickening r K`), the function
`ζ = η_{(b−a)/4} ⋆ 1_{K_{(a+b)/2}}` (`smoothCutoff`) is `C^∞` with compact support,
`0 ≤ ζ ≤ 1`, `ζ = 1` on `K_a`, `tsupport ζ ⊆ K_b`, and
`‖Dζ‖_∞ ≤ C₁ (b − a)^{-1}`, `‖D²ζ‖_∞ ≤ C₂ (b − a)^{-2}`, with `C₁, C₂` depending only on the
ambient space (for `EuclideanSpace ℝ (Fin d)`: only on `d`). Here `D²ζ = fderiv ℝ (fderiv ℝ ζ)`,
the form used by `hessianMatrix`; the bound on its operator norm bounds every entry of the
Hessian matrix.

Proof: the derivative bounds come from `norm_iteratedFDeriv_convolution_le` (derivatives fall
on the mollifier, `‖1_A‖ ≤ 1`) and the scaling `‖Dⁿη_ρ‖_{L¹} ≤ ρ^{-n} ‖Dⁿη₁‖_{L¹}`
(`integral_norm_iteratedFDeriv_stdMollifier_le`).
-/

public section

open MeasureTheory Set Filter Metric ContinuousLinearMap Function Module
open scoped Topology Convolution ContDiff

namespace MongeAmpere

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
/-- Pointwise scaling of the iterated derivative of `x ↦ c η(ρ⁻¹ x)`. -/
theorem norm_iteratedFDeriv_rescale_le {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (c : ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y => c * η (ρ⁻¹ • y)) x‖
      ≤ |c| * (ρ⁻¹) ^ n * ‖iteratedFDeriv ℝ n η (ρ⁻¹ • x)‖ := by
  set A : E →L[ℝ] E := ρ⁻¹ • ContinuousLinearMap.id ℝ E
  have h1 : (fun y => c * η (ρ⁻¹ • y)) = c • (η ∘ A) := by
    funext y; simp [A]
  have hA : ‖A‖ ≤ ρ⁻¹ := by
    refine (norm_smul_le ρ⁻¹ (ContinuousLinearMap.id ℝ E)).trans ?_
    rw [Real.norm_of_nonneg (inv_nonneg.2 hρ.le)]
    exact mul_le_of_le_one_right (inv_nonneg.2 hρ.le) (norm_id_le)
  have hcomp : ContDiff ℝ ∞ (η ∘ A) := hη.comp A.contDiff
  rw [h1, iteratedFDeriv_const_smul_apply (hcomp.contDiffAt.of_le (by simp)), norm_smul,
    Real.norm_eq_abs, A.iteratedFDeriv_comp_right hη x (by simp)]
  rw [mul_assoc]
  gcongr
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  gcongr
  simp [A]

/-- `L¹` scaling of the derivatives of the standard mollifier:
`‖Dⁿη_ρ‖_{L¹} ≤ ρ^{-n} ‖Dⁿη₁‖_{L¹}`. -/
theorem integral_norm_iteratedFDeriv_stdMollifier_le (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x, ‖iteratedFDeriv ℝ n (stdMollifier E ρ) x‖
      ≤ (ρ ^ n)⁻¹ * ∫ x, ‖iteratedFDeriv ℝ n (baseMollifier E) x‖ := by
  have hb := isMollifier_baseMollifier (E := E)
  have hcont : Continuous fun x => ‖iteratedFDeriv ℝ n (baseMollifier E) x‖ :=
    (hb.contDiff.continuous_iteratedFDeriv (by simp)).norm
  have hint : Integrable fun x => ‖iteratedFDeriv ℝ n (baseMollifier E) x‖ :=
    hcont.integrable_of_hasCompactSupport (hb.hasCompactSupport.iteratedFDeriv n).norm
  set c : ℝ := (ρ ^ finrank ℝ E)⁻¹
  have hc : 0 ≤ c := by positivity
  have hle : ∀ x, ‖iteratedFDeriv ℝ n (stdMollifier E ρ) x‖
      ≤ c * (ρ⁻¹) ^ n * ‖iteratedFDeriv ℝ n (baseMollifier E) (ρ⁻¹ • x)‖ := fun x => by
    have h := norm_iteratedFDeriv_rescale_le hb.contDiff c hρ n x
    rw [abs_of_nonneg hc] at h
    exact h
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    ((hint.comp_smul (inv_ne_zero hρ.ne')).const_mul _) (Eventually.of_forall hle)).trans
    (le_of_eq ?_)
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y => ‖iteratedFDeriv ℝ n (baseMollifier E) y‖) hρ.le, smul_eq_mul]
  have : ρ ^ finrank ℝ E ≠ 0 := (pow_pos hρ _).ne'
  simp only [c, inv_pow]
  field_simp

/-- The smooth cutoff `ζ = η_{(b−a)/4} ⋆ 1_{K_{(a+b)/2}}` between `K_a` and `K_b`. -/
@[expose] noncomputable def smoothCutoff (K : Set E) (a b : ℝ) : E → ℝ :=
  stdMollifier E ((b - a) / 4) ⋆[lsmul ℝ ℝ] (cthickening ((a + b) / 2) K).indicator 1

variable {K : Set E} {a b : ℝ}

/-- The indicator of a closed thickening is locally integrable. -/
theorem locallyIntegrable_indicator_cthickening (r : ℝ) :
    LocallyIntegrable ((cthickening r K).indicator (1 : E → ℝ)) :=
  (locallyIntegrable_const (1 : ℝ)).indicator isClosed_cthickening.measurableSet

/-- The cutoff is `C^∞`. -/
theorem contDiff_smoothCutoff (hab : a < b) : ContDiff ℝ ∞ (smoothCutoff K a b) := by
  have h := isMollifier_stdMollifier (E := E) (by linarith : 0 < (b - a) / 4)
  exact contDiff_convolution _ h.contDiff h.hasCompactSupport
    (locallyIntegrable_indicator_cthickening _)

/-- The cutoff takes values in `[0, 1]`. -/
theorem smoothCutoff_mem_Icc (hab : a < b) (x : E) : smoothCutoff K a b x ∈ Icc 0 1 := by
  have h := isMollifier_stdMollifier (E := E) (by linarith : 0 < (b - a) / 4)
  have hd : dist (smoothCutoff K a b x) (1 / 2) ≤ 1 / 2 := by
    refine dist_convolution_le (by norm_num) h.support_subset h.nonneg h.integral_eq_one
      (locallyIntegrable_indicator_cthickening _).aestronglyMeasurable fun y _ => ?_
    by_cases hy : y ∈ cthickening ((a + b) / 2) K
    · simp [indicator_of_mem hy, Real.dist_eq]; norm_num
    · simp [indicator_of_notMem hy, Real.dist_eq]
  rw [Real.dist_eq, abs_le] at hd
  constructor <;> linarith [hd.1, hd.2]

/-- The cutoff equals `1` on `K_a`. -/
theorem smoothCutoff_eq_one (ha : 0 ≤ a) (hab : a < b) {x : E} (hx : x ∈ cthickening a K) :
    smoothCutoff K a b x = 1 := by
  have hρ : 0 < (b - a) / 4 := by linarith
  have h := isMollifier_stdMollifier (E := E) hρ
  have hd : dist (smoothCutoff K a b x) 1 ≤ 0 := by
    refine dist_convolution_le le_rfl h.support_subset h.nonneg h.integral_eq_one
      (locallyIntegrable_indicator_cthickening _).aestronglyMeasurable fun y hy => ?_
    have hy' : y ∈ cthickening ((a + b) / 2) K := by
      have h1 : y ∈ cthickening ((b - a) / 4) (cthickening a K) :=
        mem_cthickening_of_dist_le y x _ _ hx (mem_ball.1 hy).le
      have h2 := cthickening_cthickening_subset hρ.le ha K h1
      exact cthickening_mono (by linarith) K h2
    simp [indicator_of_mem hy']
  exact dist_le_zero.1 hd

/-- The cutoff is supported in `K_b`. -/
theorem tsupport_smoothCutoff_subset (ha : 0 ≤ a) (hab : a < b) :
    tsupport (smoothCutoff K a b) ⊆ cthickening b K := by
  have hρ : 0 < (b - a) / 4 := by linarith
  have h := isMollifier_stdMollifier (E := E) hρ
  have hs : support (smoothCutoff K a b) ⊆ cthickening b K := by
    refine (h.support_convolution_subset (support_indicator_subset)).trans ?_
    refine (cthickening_cthickening_subset hρ.le (by linarith) K).trans ?_
    exact cthickening_mono (by linarith) K
  exact closure_minimal hs isClosed_cthickening

/-- The cutoff of a compact set has compact support. -/
theorem hasCompactSupport_smoothCutoff (hK : IsCompact K) (ha : 0 ≤ a) (hab : a < b) :
    HasCompactSupport (smoothCutoff K a b) :=
  hK.cthickening.of_isClosed_subset (isClosed_tsupport _) (tsupport_smoothCutoff_subset ha hab)

/-- Derivative bounds for the cutoff: `‖Dⁿζ(x)‖ ≤ 4ⁿ ‖Dⁿη₁‖_{L¹} (b − a)^{-n}`. -/
theorem norm_iteratedFDeriv_smoothCutoff_le (hab : a < b) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (smoothCutoff K a b) x‖
      ≤ 4 ^ n * (∫ t, ‖iteratedFDeriv ℝ n (baseMollifier E) t‖) / (b - a) ^ n := by
  have hρ : 0 < (b - a) / 4 := by linarith
  have h := isMollifier_stdMollifier (E := E) hρ
  have hM : ∀ y, ‖(cthickening ((a + b) / 2) K).indicator (1 : E → ℝ) y‖ ≤ 1 := fun y => by
    by_cases hy : y ∈ cthickening ((a + b) / 2) K
    · simp [indicator_of_mem hy]
    · simp [indicator_of_notMem hy]
  refine (norm_iteratedFDeriv_convolution_le n (lsmul ℝ ℝ) h.contDiff h.hasCompactSupport
    (locallyIntegrable_indicator_cthickening _) hM x).trans ?_
  have hI : 0 ≤ ∫ t, ‖iteratedFDeriv ℝ n (stdMollifier E ((b - a) / 4)) t‖ :=
    integral_nonneg fun _ => norm_nonneg _
  calc ‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖
        * (∫ t, ‖iteratedFDeriv ℝ n (stdMollifier E ((b - a) / 4)) t‖) * 1
      ≤ 1 * (∫ t, ‖iteratedFDeriv ℝ n (stdMollifier E ((b - a) / 4)) t‖) * 1 := by
        gcongr; exact opNorm_lsmul_le
    _ ≤ (((b - a) / 4) ^ n)⁻¹ * ∫ t, ‖iteratedFDeriv ℝ n (baseMollifier E) t‖ := by
        simpa using integral_norm_iteratedFDeriv_stdMollifier_le n hρ
    _ = _ := by
        rw [div_pow, inv_div]; ring

/-- **Smooth cutoffs.** There are constants `C₁, C₂`
depending only on the ambient space such that for every compact `K` and `0 ≤ a < b` there is
`ζ ∈ C^∞_c` with `0 ≤ ζ ≤ 1`, `ζ = 1` on `K_a`, `tsupport ζ ⊆ K_b`,
`‖Dζ‖ ≤ C₁ (b − a)^{-1}` and `‖D²ζ‖ ≤ C₂ (b − a)^{-2}` everywhere. The cutoff is
`smoothCutoff K a b = η_{(b−a)/4} ⋆ 1_{K_{(a+b)/2}}`. -/
theorem exists_smoothCutoff : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ K : Set E, IsCompact K →
    ∀ a b : ℝ, 0 ≤ a → a < b → ∃ ζ : E → ℝ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧
      (∀ x, ζ x ∈ Icc 0 1) ∧ (∀ x ∈ cthickening a K, ζ x = 1) ∧
      tsupport ζ ⊆ cthickening b K ∧ (∀ x, ‖fderiv ℝ ζ x‖ ≤ C₁ / (b - a)) ∧
      ∀ x, ‖fderiv ℝ (fderiv ℝ ζ) x‖ ≤ C₂ / (b - a) ^ 2 := by
  refine ⟨4 * ∫ t, ‖iteratedFDeriv ℝ 1 (baseMollifier E) t‖,
    16 * ∫ t, ‖iteratedFDeriv ℝ 2 (baseMollifier E) t‖,
    by positivity, by positivity, fun K hK a b ha hab => ⟨smoothCutoff K a b,
      contDiff_smoothCutoff hab, hasCompactSupport_smoothCutoff hK ha hab,
      smoothCutoff_mem_Icc hab, fun x hx => smoothCutoff_eq_one ha hab hx,
      tsupport_smoothCutoff_subset ha hab, fun x => ?_, fun x => ?_⟩⟩
  · rw [← norm_iteratedFDeriv_one]
    simpa using norm_iteratedFDeriv_smoothCutoff_le (K := K) hab 1 x
  · rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    have := norm_iteratedFDeriv_smoothCutoff_le (K := K) hab 2 x
    norm_num at this ⊢
    exact this

end MongeAmpere
