/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.W2p.Envelope.MatrixInequality
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Lemma 5, Steps 5 and 6: pointwise matrix inequalities and the change of variables

Generic forms of Step 5 (`w2p:lem5:step5`) and the integral estimate of Step 6
(`w2p:lem5:step6`) of the proof of Lemma 5.

* `ae_inv_le_det_fderiv`: Step 5 (i), `det S ≥ 1/Λ` a.e. on `F`, from (push) and (F3)(ii)
  (`w2p:lem5:step5#apply-area`).
* `inner_sub_comp_nonneg`: Step 5 (ii), `((I - WS)h) · (Sh) ≥ 0` at a density point of `F`.
* `abs_det_id_sub_comp_le`: Step 5 (iii), `|det(I - WS)| ≤ (1 - (det W / Λ)^{1/n})_+^n`.
* `setLIntegral_comp_le`: Step 6, `∫_F Φ(X(q)) dq ≤ Λ ∫_E Φ` from (push).

The classical input (F3)(ii) is taken as an explicit hypothesis, the public statement
`MongeAmpere.nullMeasurableSet_image_and_volume_image_le_of_lipschitzWith` verbatim.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped InnerProductSpace NNReal ENNReal

variable {n : ℕ}

/-- The classical input (F3)(ii) (`w2p:F:area.lipschitz`), verbatim:
`MongeAmpere.nullMeasurableSet_image_and_volume_image_le_of_lipschitzWith`. -/
abbrev LipschitzImageVolumeBound : Prop :=
  ∀ {n : ℕ} {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ≥0},
    LipschitzWith L Φ → ∀ {F : Set (EuclideanSpace ℝ (Fin n))}, NullMeasurableSet F volume →
      NullMeasurableSet (Φ '' F) volume ∧
        volume (Φ '' F) ≤ ∫⁻ q in F, ENNReal.ofReal |(fderiv ℝ Φ q).det|

/-- **Lemma 5, Step 5 (i)** (`w2p:lem5:step5`, with `w2p:lem5:step5#apply-area`): if `X` is
Lipschitz, `|F'| ≤ Λ |X(F')|` for every `F' ⊆ F` (display (push)), `|X(F)| < ∞`, and
`det DX ≥ 0` wherever `X` is differentiable, then `det DX(q) ≥ 1/Λ` for a.e. `q ∈ F`. -/
theorem ae_inv_le_det_fderiv (hF3 : LipschitzImageVolumeBound) {Λ : ℝ} (hΛ : 0 < Λ)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ≥0} (hX : LipschitzWith L X)
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : NullMeasurableSet F volume)
    (hfin : volume (X '' F) ≠ ∞)
    (hpush : ∀ F' ⊆ F, volume F' ≤ ENNReal.ofReal Λ * volume (X '' F'))
    (hdet : ∀ q, DifferentiableAt ℝ X q → 0 ≤ (fderiv ℝ X q).det) :
    ∀ᵐ q ∂volume, q ∈ F → DifferentiableAt ℝ X q → Λ⁻¹ ≤ (fderiv ℝ X q).det := by
  have hdm : Measurable fun q => (fderiv ℝ X q).det :=
    ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ X)
  set A := F ∩ {q | DifferentiableAt ℝ X q ∧ (fderiv ℝ X q).det < Λ⁻¹}
  have hAm : NullMeasurableSet A volume :=
    hF.inter ((measurableSet_of_differentiableAt ℝ X).inter
      (measurableSet_lt hdm measurable_const)).nullMeasurableSet
  suffices hA : volume A = 0 by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hA] with q hq hqF hd
    by_contra h
    exact hq ⟨hqF, hd, not_le.1 h⟩
  by_contra hA0
  have hAfin : volume A ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := Λ)) hfin) ?_
    refine (hpush A inter_subset_left).trans ?_
    gcongr
    exact inter_subset_left
  have hlt : ∀ᵐ q ∂volume.restrict A,
      ENNReal.ofReal |(fderiv ℝ X q).det| < ENNReal.ofReal Λ⁻¹ := by
    refine (ae_restrict_iff'₀ hAm).2 (Eventually.of_forall fun q hq => ?_)
    rw [abs_of_nonneg (hdet q hq.2.1)]
    exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 hΛ)).2 hq.2.2
  have hconst : ∫⁻ _ in A, ENNReal.ofReal Λ⁻¹ = ENNReal.ofReal Λ⁻¹ * volume A :=
    setLIntegral_const _ _
  have h2 : ∫⁻ q in A, ENNReal.ofReal |(fderiv ℝ X q).det| <
      ∫⁻ _ in A, ENNReal.ofReal Λ⁻¹ := by
    refine lintegral_strict_mono (Measure.restrict_eq_zero.not.2 hA0) aemeasurable_const ?_ hlt
    refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae (hlt.mono fun _ h => h.le))
    rw [hconst]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAfin
  have h1 : volume A ≤ ENNReal.ofReal Λ * ∫⁻ q in A, ENNReal.ofReal |(fderiv ℝ X q).det| :=
    (hpush A inter_subset_left).trans (by gcongr; exact (hF3 hX hAm).2)
  have h3 : ENNReal.ofReal Λ * ∫⁻ q in A, ENNReal.ofReal |(fderiv ℝ X q).det| <
      ENNReal.ofReal Λ * ∫⁻ _ in A, ENNReal.ofReal Λ⁻¹ :=
    ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hΛ).ne' ENNReal.ofReal_ne_top h2
  rw [hconst, ← mul_assoc, ← ENNReal.ofReal_mul hΛ.le, mul_inv_cancel₀ hΛ.ne',
    ENNReal.ofReal_one, one_mul] at h3
  exact lt_irrefl _ (h1.trans_lt h3)

/-- **Lemma 5, Step 5 (ii)** (`w2p:lem5:step5`): let `X` and `P = Π` be differentiable at `q` with
`DX(q) = S` and `DP(q) = I - WS`, let `(P(q₁) - P(q₂)) · (X(q₁) - X(q₂)) ≥ 0` on `F`
(monotonicity of `∂Γ`), and let `q ∈ F` be a point at which every unit direction is a limit of
directions to points of `F` ((F5), `ext:w2p:F:density`). Then `((I - WS)h) · (Sh) ≥ 0`. -/
theorem inner_sub_comp_nonneg {F : Set (EuclideanSpace ℝ (Fin n))}
    {X P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {q : EuclideanSpace ℝ (Fin n)}
    {S W : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hX : HasFDerivAt X S q)
    (hP' : HasFDerivAt P (ContinuousLinearMap.id ℝ _ - W.comp S) q)
    (hmono : ∀ q₁ ∈ F, ∀ q₂ ∈ F, 0 ≤ ⟪P q₁ - P q₂, X q₁ - X q₂⟫_ℝ) (hqF : q ∈ F)
    (hdens : ∀ h : EuclideanSpace ℝ (Fin n), ‖h‖ = 1 → ∀ ε > 0, ∀ δ > 0,
      ∃ q' ∈ F, 0 < ‖q' - q‖ ∧ ‖q' - q‖ < δ ∧ ‖‖q' - q‖⁻¹ • (q' - q) - h‖ < ε)
    (h : EuclideanSpace ℝ (Fin n)) : 0 ≤ ⟪h - W (S h), S h⟫_ℝ := by
  -- unit vectors first
  have unit : ∀ h : EuclideanSpace ℝ (Fin n), ‖h‖ = 1 → 0 ≤ ⟪h - W (S h), S h⟫_ℝ := by
    intro h hh
    have hk : ∀ k : ℕ, ∃ q' ∈ F, 0 < ‖q' - q‖ ∧ ‖q' - q‖ < 1 / ((k : ℝ) + 1) ∧
        ‖‖q' - q‖⁻¹ • (q' - q) - h‖ < 1 / ((k : ℝ) + 1) := fun k =>
      hdens h hh _ (by positivity) _ (by positivity)
    choose q' hq'F hq'0 hq'δ hq'ε using hk
    set d : ℕ → EuclideanSpace ℝ (Fin n) := fun k => q' k - q
    set c : ℕ → ℝ := fun k => ‖d k‖⁻¹
    have hlim0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have dlim : Tendsto d atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hlim0
      simpa [d] using (hq'δ k).le
    have cdlim : Tendsto (fun k => c k • d k) atTop (𝓝 h) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun k => (hq'ε k).le) hlim0
    have tX := hX.hasFDerivWithinAt.lim (s := univ) dlim (Eventually.of_forall fun _ => trivial)
      cdlim
    have tP := hP'.hasFDerivWithinAt.lim (s := univ) dlim (Eventually.of_forall fun _ => trivial)
      cdlim
    have ht := tP.inner (𝕜 := ℝ) tX
    refine ge_of_tendsto' ht fun k => ?_
    have hqk : q + d k = q' k := by simp [d]
    rw [hqk, real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
    exact mul_nonneg (mul_self_nonneg _) (hmono _ (hq'F k) _ hqF)
  rcases eq_or_ne h 0 with rfl | h0
  · simp
  have hn : 0 < ‖h‖ := norm_pos_iff.2 h0
  have hu := unit (‖h‖⁻¹ • h) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
  simp only [map_smul, ← smul_sub, real_inner_smul_left, real_inner_smul_right] at hu
  have : 0 < ‖h‖⁻¹ * ‖h‖⁻¹ := by positivity
  nlinarith

/-- **Lemma 5, Step 5 (iii)** (`w2p:lem5:step5`): for symmetric `S, W ≥ 0` with
`((I - WS)h) · (Sh) ≥ 0` and `det S ≥ 1/Λ`,
`|det(I - WS)| ≤ (1 - (det W / Λ)^{1/n})_+^n`. -/
theorem abs_det_id_sub_comp_le [NeZero n] {Λ : ℝ} (hΛ : 0 < Λ)
    {S W : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hSs : ∀ v w, ⟪S v, w⟫_ℝ = ⟪v, S w⟫_ℝ) (hSp : ∀ h, 0 ≤ ⟪S h, h⟫_ℝ)
    (hWs : ∀ v w, ⟪W v, w⟫_ℝ = ⟪v, W w⟫_ℝ) (hWp : ∀ h, 0 ≤ ⟪W h, h⟫_ℝ)
    (hP : ∀ h, 0 ≤ ⟪h - W (S h), S h⟫_ℝ) (hdetS : Λ⁻¹ ≤ S.det) :
    |(ContinuousLinearMap.id ℝ _ - W.comp S).det| ≤
      max (1 - (W.det / Λ) ^ (1 / (n : ℝ))) 0 ^ n := by
  obtain ⟨h1, h2, h3⟩ := @det_one_sub_comp_le n (S : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)
    (W : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) _ (fun v w => by simpa using hSs v w)
    (fun h => by simpa using hSp h) (fun v w => by simpa using hWs v w)
    (fun h => by simpa using hWp h) (fun h => by simpa using hP h)
  have hdet : (ContinuousLinearMap.id ℝ _ - W.comp S).det =
      LinearMap.det (1 - (W : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) *
        (S : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) := rfl
  have hW0 : 0 ≤ LinearMap.det (W : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) :=
    @det_nonneg_of_isSymmetric n (W : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)
      (fun v w => by simpa using hWs v w) (fun h => by simpa using hWp h)
  rw [hdet, abs_of_nonneg h2, one_div]
  change _ ≤ (1 - (LinearMap.det (W : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) *
    LinearMap.det (S : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) ^ _) ^ n
    at h3
  change Λ⁻¹ ≤ LinearMap.det (S : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) at hdetS
  change _ ≤ max (1 - (LinearMap.det
    (W : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) / Λ) ^ _) 0 ^ n
  set dW := LinearMap.det (W : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)
  set dS := LinearMap.det (S : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)
  have hab : (dW / Λ) ^ ((n : ℝ)⁻¹) ≤ (dW * dS) ^ ((n : ℝ)⁻¹) := by
    refine Real.rpow_le_rpow (div_nonneg hW0 hΛ.le) ?_ (by positivity)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hdetS hW0
  have hb1 : (dW * dS) ^ ((n : ℝ)⁻¹) ≤ 1 :=
    Real.rpow_le_one (mul_nonneg hW0 ((inv_pos.2 hΛ).le.trans hdetS)) h1 (by positivity)
  refine h3.trans (pow_le_pow_left₀ (by linarith) ?_ n)
  exact le_max_of_le_left (by linarith)

/-- **Lemma 5, Step 6** (`w2p:lem5:step6`), the integral estimate: if `|F'| ≤ Λ |X(F')|` for
every `F' ⊆ F` (display (push)) and `X(F) ⊆ E`, then `∫_F Φ(X(q)) dq ≤ Λ ∫_E Φ dx` for every
measurable `Φ ≥ 0`. -/
theorem setLIntegral_comp_le {Λ : ℝ} {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hXm : Measurable X) {F E : Set (EuclideanSpace ℝ (Fin n))}
    (hpush : ∀ F' ⊆ F, volume F' ≤ ENNReal.ofReal Λ * volume (X '' F'))
    (hXF : ∀ q ∈ F, X q ∈ E) {Φ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ q in F, Φ (X q) ≤ ENNReal.ofReal Λ * ∫⁻ x in E, Φ x := by
  have hle : Measure.map X (volume.restrict F) ≤ ENNReal.ofReal Λ • volume.restrict E := by
    refine Measure.le_iff.2 fun G hG => ?_
    rw [Measure.map_apply hXm hG, Measure.restrict_apply (hXm hG), smul_apply,
      smul_eq_mul, Measure.restrict_apply hG]
    refine (hpush _ inter_subset_right).trans ?_
    gcongr
    rintro _ ⟨q, ⟨hqG, hqF⟩, rfl⟩
    exact ⟨hqG, hXF q hqF⟩
  calc ∫⁻ q in F, Φ (X q) = ∫⁻ x, Φ x ∂(Measure.map X (volume.restrict F)) :=
        (lintegral_map hΦ hXm).symm
    _ ≤ ∫⁻ x, Φ x ∂(ENNReal.ofReal Λ • volume.restrict E) := lintegral_mono' hle le_rfl
    _ = ENNReal.ofReal Λ * ∫⁻ x in E, Φ x := lintegral_smul_measure _ _

end MongeAmpere

end
