/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Defs.IsMongeAmpereMeasure
public import MongeAmpere.Statements.InteriorC1Alpha.IsAlexandrovMeasure
public import MongeAmpere.Statements.InteriorC1Alpha.SubgradientImage
public import MongeAmpere.Viscosity.Alexandrov.RelativeSubdifferential
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Bridge B4 to the `MongeAmpere` library: Monge–Ampère measures

Our `subdifferentialImage Ω u A` takes `x ∈ A`; the library's `subgradientImage D u E` takes
`x ∈ E ∩ D`. Our `IsMongeAmpereMeasure Ω u μ` tests Borel `A ⊆ Ω`; the library's
`IsAlexandrovMeasure D u μ` tests every Borel `E`, so it corresponds to `μ.restrict Ω`.

* `subgradientImage_eq_subdifferentialImage_inter`, `subdifferentialImage_eq_subgradientImage`;
* `isMongeAmpereMeasure_iff_isAlexandrovMeasure_restrict`;
* `isMongeAmpereMeasure_withDensity_iff_isAlexandrovMeasure` (the density form used by
  `exists_holderOnWith_gradient_of_density_bounds` and
  `isAlexandrovMeasure_withDensity_det_fderiv_gradient`);
* `isMongeAmpereMeasure_withDensity_iff_isWeakMASolution` (`IsWeakMASolution`);
* `mAMeasureGE_iff`, `mAMeasureLE_iff`: the set bounds of
  `contactSet_eq_singleton_or_exposedPoints_eq_empty` are the library's `MAMeasureGE`/`MAMeasureLE`.
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace MongeAmpere.Compat

variable {d : ℕ}

/-- B4: the library's subgradient image of `E` is our subdifferential image of `E ∩ Ω`. -/
theorem subgradientImage_eq_subdifferentialImage_inter (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) :
    MongeAmpere.subgradientImage Ω u E = subdifferentialImage Ω u (E ∩ Ω) := by
  ext p
  simp only [MongeAmpere.subgradientImage, subdifferentialImage, subdifferential,
    mem_ofPred_eq, mem_iUnion, exists_prop]

/-- B4: for `A ⊆ Ω` the two subgradient images agree. -/
theorem subdifferentialImage_eq_subgradientImage {Ω A : Set (EuclideanSpace ℝ (Fin d))}
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (hA : A ⊆ Ω) :
    subdifferentialImage Ω u A = MongeAmpere.subgradientImage Ω u A := by
  rw [subgradientImage_eq_subdifferentialImage_inter, inter_eq_left.2 hA]

/-- B4: `μ` is the Monge–Ampère measure of `u` in `Ω` (our sense) iff `μ.restrict Ω` is the
library's Alexandrov measure of `u` on `Ω`. -/
theorem isMongeAmpereMeasure_iff_isAlexandrovMeasure_restrict
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) :
    IsMongeAmpereMeasure Ω u μ ↔ MongeAmpere.IsAlexandrovMeasure Ω u (μ.restrict Ω) := by
  constructor
  · intro h E hE
    rw [Measure.restrict_apply hE, subgradientImage_eq_subdifferentialImage_inter,
      h _ inter_subset_right (hE.inter hΩ)]
  · intro h A hAΩ hA
    rw [subdifferentialImage_eq_subgradientImage u hAΩ, ← h A hA, Measure.restrict_apply hA,
      inter_eq_left.2 hAΩ]

/-- B4, density form: `f dx` is the Monge–Ampère measure of `u` in `Ω` iff
`(vol|Ω).withDensity f` is the library's Alexandrov measure. -/
theorem isMongeAmpereMeasure_withDensity_iff_isAlexandrovMeasure
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hΩ : MeasurableSet Ω) :
    IsMongeAmpereMeasure Ω u (volume.withDensity f) ↔
      MongeAmpere.IsAlexandrovMeasure Ω u ((volume.restrict Ω).withDensity f) := by
  rw [isMongeAmpereMeasure_iff_isAlexandrovMeasure_restrict hΩ, restrict_withDensity hΩ]

/-- B4: `ofReal ∘ f dx` is the Monge–Ampère measure of `u` in `Ω` iff `u` is a weak solution of
`det D²u = f` in the library's sense (`IsWeakMASolution`). -/
theorem isMongeAmpereMeasure_withDensity_iff_isWeakMASolution
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsMongeAmpereMeasure Ω u (volume.withDensity fun x => ENNReal.ofReal (f x)) ↔
      MongeAmpere.IsWeakMASolution Ω u f := by
  constructor
  · intro h E hE hEΩ
    rw [← subdifferentialImage_eq_subgradientImage u hEΩ, h E hEΩ hE, withDensity_apply _ hE]
  · intro h A hAΩ hA
    rw [subdifferentialImage_eq_subgradientImage u hAΩ, h A hA hAΩ, withDensity_apply _ hA]

/-- B4: the lower set bound of `contactSet_eq_singleton_or_exposedPoints_eq_empty` is the library's
`MAMeasureGE`. -/
theorem mAMeasureGE_iff {Ω : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : ℝ} :
    (∀ A ⊆ Ω, MeasurableSet A →
      ENNReal.ofReal lam * volume A ≤ volume (subdifferentialImage Ω u A)) ↔
      MongeAmpere.MAMeasureGE Ω u lam := by
  constructor
  · intro h E hE hEΩ
    rw [← subdifferentialImage_eq_subgradientImage u hEΩ]
    exact h E hEΩ hE
  · intro h A hAΩ hA
    rw [subdifferentialImage_eq_subgradientImage u hAΩ]
    exact h A hA hAΩ

/-- B4: the upper set bound of `contactSet_eq_singleton_or_exposedPoints_eq_empty` is the library's
`MAMeasureLE`. -/
theorem mAMeasureLE_iff {Ω : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {Λ : ℝ} :
    (∀ A ⊆ Ω, MeasurableSet A →
      volume (subdifferentialImage Ω u A) ≤ ENNReal.ofReal Λ * volume A) ↔
      MongeAmpere.MAMeasureLE Ω u Λ := by
  constructor
  · intro h E hE hEΩ
    rw [← subdifferentialImage_eq_subgradientImage u hEΩ]
    exact h E hEΩ hE
  · intro h A hAΩ hA
    rw [subdifferentialImage_eq_subgradientImage u hAΩ]
    exact h A hA hAΩ

end MongeAmpere.Compat

end
