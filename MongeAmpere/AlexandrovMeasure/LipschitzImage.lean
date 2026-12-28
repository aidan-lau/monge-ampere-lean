/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Proof of `MongeAmpere.nullMeasurableSet_image_and_volume_image_le_of_lipschitzWith`

This module proves the public statement
`MongeAmpere.nullMeasurableSet_image_and_volume_image_le_of_lipschitzWith`
(stated in `MongeAmpere.Statements.Classical.NullMeasurableSetImageAndVolumeImageLeOfLipschitzWith`),
in namespace `MongeAmpere`.
It does not import the statement module.

## Proof outline

* A Lipschitz self-map of `ℝⁿ` sends Lebesgue-null sets to Lebesgue-null sets: transport to
  `Fin n → ℝ`, where `volume = μH[n]`, and use `LipschitzWith.hausdorffMeasure_image_le`.
* By Rademacher's theorem the differentiability set `D` of `Φ` is measurable and conull. Write
  `F = s ∪ N` with `s ⊆ F ∩ D` measurable and `N` null. On `s`, `Φ` has derivative `fderiv ℝ Φ`,
  so `Φ '' s` is measurable and `|Φ '' s| ≤ ∫_s |det DΦ|` by
  `MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv`; `Φ '' N` is null.
-/

public section

namespace MongeAmpere

open Set MeasureTheory
open scoped NNReal ENNReal

/-- A Lipschitz self-map of `EuclideanSpace ℝ (Fin n)` maps Lebesgue-null sets to null sets. -/
theorem volume_image_eq_zero_of_lipschitzWith {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ≥0}
    (hΦ : LipschitzWith L Φ) {S : Set (EuclideanSpace ℝ (Fin n))} (hS : volume S = 0) :
    volume (Φ '' S) = 0 := by
  set e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have he : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm
  have key : ∀ T : Set (EuclideanSpace ℝ (Fin n)), volume T = volume (e ⁻¹' T) :=
    fun T => (he.measure_preimage_equiv T).symm
  let g : (Fin n → ℝ) → (Fin n → ℝ) := fun x => WithLp.ofLp (Φ (WithLp.toLp 2 x))
  have hg : LipschitzWith _ g :=
    ((PiLp.lipschitzWith_ofLp 2 (fun _ : Fin n => ℝ)).comp hΦ).comp
      (PiLp.lipschitzWith_toLp 2 (fun _ : Fin n => ℝ))
  have himg : e ⁻¹' (Φ '' S) = g '' (e ⁻¹' S) := by
    ext x
    simp only [mem_preimage, mem_image, e, MeasurableEquiv.coe_toLp, g]
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact ⟨WithLp.ofLp y, by simpa using hy, by simp [hxy]⟩
    · rintro ⟨y, hy, hxy⟩
      exact ⟨WithLp.toLp 2 y, hy, by rw [← hxy]⟩
  have hS' : volume (e ⁻¹' S) = 0 := by rw [← key]; exact hS
  rw [key, himg]
  have hd : (0 : ℝ) ≤ (Fintype.card (Fin n) : ℝ) := Nat.cast_nonneg _
  have h1 := hg.hausdorffMeasure_image_le hd (e ⁻¹' S)
  simp only [hausdorffMeasure_pi_real] at h1
  rw [hS', mul_zero] at h1
  exact le_antisymm h1 zero_le

/-- A measurable subset of `EuclideanSpace ℝ (Fin n)` is, up to a null set, a countable union
of compact subsets. -/
theorem exists_isCompact_subset_volume_sdiff_iUnion_eq_zero {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    ∃ K : ℕ × ℕ → Set (EuclideanSpace ℝ (Fin n)),
      (∀ i, IsCompact (K i)) ∧ (∀ i, K i ⊆ A) ∧ volume (A \ ⋃ i, K i) = 0 := by
  have hfin : ∀ j : ℕ, volume (A ∩ Metric.closedBall 0 j) ≠ ∞ := fun j =>
    ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono inter_subset_right)
  have hε : ∀ k : ℕ, ((k : ℝ≥0∞)⁻¹) ≠ 0 := fun k => ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top k)
  choose K hKsub hKc hKlt using fun i : ℕ × ℕ =>
    (hA.inter measurableSet_closedBall).exists_isCompact_sdiff_lt (hfin i.1) (hε i.2)
  refine ⟨K, hKc, fun i => (hKsub i).trans inter_subset_left, ?_⟩
  have hsub : A \ ⋃ i, K i ⊆ ⋃ j : ℕ, ((A ∩ Metric.closedBall 0 j) \ ⋃ k : ℕ, K (j, k)) := by
    intro x ⟨hxA, hxK⟩
    obtain ⟨j, hj⟩ := exists_nat_ge ‖x‖
    refine mem_iUnion.2 ⟨j, ⟨hxA, by simpa using hj⟩, fun hx => hxK ?_⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨(j, k), hk⟩
  refine measure_mono_null hsub (measure_iUnion_null fun j => ?_)
  refine le_antisymm (ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero fun k => ?_) zero_le
  exact (measure_mono (sdiff_subset_sdiff_right (subset_iUnion (fun k => K (j, k)) k))).trans
    (hKlt (j, k)).le

/-- A Lipschitz self-map of `EuclideanSpace ℝ (Fin n)` maps Lebesgue-measurable sets to
Lebesgue-measurable sets. -/
theorem nullMeasurableSet_image_of_lipschitzWith {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ≥0}
    (hΦ : LipschitzWith L Φ) {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : NullMeasurableSet F volume) : NullMeasurableSet (Φ '' F) volume := by
  obtain ⟨t, htF, htm, htae⟩ := hF.exists_measurable_subset_ae_eq
  obtain ⟨K, hKc, hKt, hKnull⟩ := exists_isCompact_subset_volume_sdiff_iUnion_eq_zero htm
  have hsub : (⋃ i, K i) ⊆ F := iUnion_subset fun i => (hKt i).trans htF
  have hnull : volume (F \ ⋃ i, K i) = 0 := by
    have h1 : volume (F \ t) = 0 := (ae_eq_set.1 htae).2
    refine measure_mono_null ?_ (measure_union_null h1 hKnull)
    intro x ⟨hxF, hxK⟩
    by_cases hxt : x ∈ t
    · exact Or.inr ⟨hxt, hxK⟩
    · exact Or.inl ⟨hxF, hxt⟩
  have heq : Φ '' F = (⋃ i, Φ '' K i) ∪ Φ '' (F \ ⋃ i, K i) := by
    rw [← image_iUnion, ← image_union, union_sdiff_cancel hsub]
  rw [heq]
  refine NullMeasurableSet.union ?_ ?_
  · exact (MeasurableSet.iUnion fun i =>
      ((hKc i).image hΦ.continuous).isClosed.measurableSet).nullMeasurableSet
  · exact NullMeasurableSet.of_null (volume_image_eq_zero_of_lipschitzWith hΦ hnull)

/-- (F3)(ii) (`w2p:F:area`): if `Φ : ℝⁿ → ℝⁿ` is Lipschitz and `F` is Lebesgue measurable, then
`Φ(F)` is Lebesgue measurable and `|Φ(F)| ≤ ∫_F |det DΦ(q)| dq`. -/
theorem Proofs.nullMeasurableSet_image_and_volume_image_le_of_lipschitzWith {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ≥0}
    (hΦ : LipschitzWith L Φ) {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : NullMeasurableSet F volume) :
    NullMeasurableSet (Φ '' F) volume ∧
      volume (Φ '' F) ≤ ∫⁻ q in F, ENNReal.ofReal |(fderiv ℝ Φ q).det| := by
  set D : Set (EuclideanSpace ℝ (Fin n)) := {x | DifferentiableAt ℝ Φ x}
  have hDm : MeasurableSet D := measurableSet_of_differentiableAt ℝ Φ
  have hDc : volume Dᶜ = 0 := by
    have := hΦ.ae_differentiableAt (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    rwa [ae_iff] at this
  obtain ⟨t, htF, htm, htae⟩ := hF.exists_measurable_subset_ae_eq
  set s := t ∩ D
  have hsm : MeasurableSet s := htm.inter hDm
  have hsF : s ⊆ F := inter_subset_left.trans htF
  set N := F \ s
  have hN : volume N = 0 := by
    have h1 : volume (F \ t) = 0 := by
      have := (ae_eq_set.1 htae).2
      exact this
    refine measure_mono_null (t := (F \ t) ∪ Dᶜ) ?_ (measure_union_null h1 hDc)
    intro x ⟨hxF, hxs⟩
    by_cases hxt : x ∈ t
    · exact Or.inr fun hxD => hxs ⟨hxt, hxD⟩
    · exact Or.inl ⟨hxF, hxt⟩
  have hFsN : F = s ∪ N := (union_sdiff_cancel hsF).symm
  have hderiv : ∀ x ∈ s, HasFDerivWithinAt Φ (fderiv ℝ Φ x) s x :=
    fun x hx => (hx.2 : DifferentiableAt ℝ Φ x).hasFDerivAt.hasFDerivWithinAt
  have hNimg : volume (Φ '' N) = 0 := volume_image_eq_zero_of_lipschitzWith hΦ hN
  refine ⟨nullMeasurableSet_image_of_lipschitzWith hΦ hF, ?_⟩
  calc volume (Φ '' F) = volume (Φ '' s ∪ Φ '' N) := by rw [hFsN, image_union]
    _ ≤ volume (Φ '' s) + volume (Φ '' N) := measure_union_le _ _
    _ = volume (Φ '' s) := by rw [hNimg, add_zero]
    _ ≤ ∫⁻ q in s, ENNReal.ofReal |(fderiv ℝ Φ q).det| :=
        addHaar_image_le_lintegral_abs_det_fderiv volume hsm hderiv
    _ ≤ ∫⁻ q in F, ENNReal.ofReal |(fderiv ℝ Φ q).det| := lintegral_mono_set hsF

end MongeAmpere

end
