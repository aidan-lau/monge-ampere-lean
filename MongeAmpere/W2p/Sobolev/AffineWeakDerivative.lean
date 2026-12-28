/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.W2p.Sobolev.WeakDerivative
public import MongeAmpere.Convex.AffineNormalization
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Weak derivatives under affine changes of variables

The change of variables for weak derivatives under an affine bijection `T x = A x + b`, used in
Theorem L (`w2p:thm:L#part-a`) to pass the `W^{2,q}` bound of Theorem 1(a) for
`ũ = c₀ (u - ℓ - h) ∘ T⁻¹` on `T(S_h)` back to `u` near `x₀` (left implicit in `w2p:thm:L#part-a`).

## Main results

* `map_restrict_affine`: `T` maps Lebesgue measure on `s` to `|det A|⁻¹` times Lebesgue measure
  on `T '' s`.
* `integral_comp_affine`, `IntegrableOn.comp_affine`, `MemLp.comp_affine`,
  `LocallyIntegrableOn.comp_affine`: the change of variables.
* `testDeriv_comp_affine`: the chain rule for test derivatives.
* `HasWeakDerivOn.comp_affine`, `HasW2q.comp_affine`: `v ∈ W^{2,q}(T '' s)` implies
  `v ∘ T ∈ W^{2,q}(s)`.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff

variable {n : ℕ} (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
  (b : EuclideanSpace ℝ (Fin n))

/-- The Jacobian factor `|det A|⁻¹` of the affine change of variables `T x = A x + b`. -/
noncomputable abbrev affineJac : ENNReal :=
  ENNReal.ofReal |(LinearMap.det (A.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin n)))⁻¹|

/-- `T x = A x + b` maps Lebesgue measure to `|det A|⁻¹` times Lebesgue measure. -/
theorem map_volume_affine :
    Measure.map (fun x => A x + b) (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      affineJac A • volume := by
  set L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := A.toLinearEquiv.toLinearMap
  have h : (fun x => A x + b) = (fun x => x + b) ∘ L := rfl
  rw [h, ← Measure.map_map (measurable_add_const b) L.continuous_of_finiteDimensional.measurable,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume A.toLinearEquiv.isUnit_det'.ne_zero,
    Measure.map_smul, map_add_right_eq_self]
  exact (measurable_add_const b).aemeasurable

/-- `T x = A x + b` maps Lebesgue measure on `s` to `|det A|⁻¹` times Lebesgue measure on
`T '' s`. -/
theorem map_restrict_affine (s : Set (EuclideanSpace ℝ (Fin n))) :
    Measure.map (fun x => A x + b) (volume.restrict s) =
      affineJac A • volume.restrict ((fun x => A x + b) '' s) := by
  set e := (affineImageHomeomorph A b).toMeasurableEquiv
  have he : ⇑e = fun x => A x + b := rfl
  have h1 : volume.restrict s = volume.restrict (e ⁻¹' (e '' s)) := by
    rw [e.preimage_image]
  rw [← he, h1, ← e.measurableEmbedding.restrict_map, he, map_volume_affine,
    Measure.restrict_smul]

theorem integral_comp_affine (s : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ x in s, F (A x + b) = (affineJac A).toReal * ∫ X in (fun x => A x + b) '' s, F X := by
  set e := (affineImageHomeomorph A b).toMeasurableEquiv
  have he : ⇑e = fun x => A x + b := rfl
  have h := integral_map_equiv e F (μ := volume.restrict s)
  rw [he, map_restrict_affine, integral_smul_measure, smul_eq_mul] at h
  exact h.symm

theorem IntegrableOn.comp_affine {s : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (h : IntegrableOn F ((fun x => A x + b) '' s)) :
    IntegrableOn (fun x => F (A x + b)) s := by
  set e := (affineImageHomeomorph A b).toMeasurableEquiv
  have he : ⇑e = fun x => A x + b := rfl
  have := (integrable_map_equiv e F (μ := volume.restrict s)).1 (by
    rw [he, map_restrict_affine]; exact h.smul_measure ENNReal.ofReal_ne_top)
  exact this

theorem MemLp.comp_affine {s : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {p : ENNReal}
    (h : MemLp F p (volume.restrict ((fun x => A x + b) '' s))) :
    MemLp (fun x => F (A x + b)) p (volume.restrict s) := by
  set e := (affineImageHomeomorph A b).toMeasurableEquiv
  have he : ⇑e = fun x => A x + b := rfl
  exact (e.memLp_map_measure_iff (μ := volume.restrict s)).1 (by
    rw [he, map_restrict_affine]; exact h.smul_measure ENNReal.ofReal_ne_top)

theorem LocallyIntegrableOn.comp_affine {s : Set (EuclideanSpace ℝ (Fin n))} (hs : IsOpen s)
    {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : LocallyIntegrableOn F ((fun x => A x + b) '' s) volume) :
    LocallyIntegrableOn (fun x => F (A x + b)) s volume := by
  rw [locallyIntegrableOn_iff hs.isLocallyClosed]
  intro K hK hKc
  refine IntegrableOn.comp_affine A b (h.integrableOn_compact_subset (image_mono hK) ?_)
  exact hKc.image (affineImageHomeomorph A b).continuous

/-! ### Test functions -/

/-- The test function `φ ∘ T⁻¹`. -/
theorem contDiff_comp_affine_symm {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun X => φ (A.symm (X - b))) :=
  hφ.comp ((A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).contDiff.comp
    (contDiff_id.sub contDiff_const))

theorem tsupport_comp_affine_symm (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    tsupport (fun X => φ (A.symm (X - b))) = (fun x => A x + b) '' tsupport φ := by
  have h : (fun X => φ (A.symm (X - b))) = φ ∘ (affineImageHomeomorph A b).symm := by
    ext X; simp
  rw [h, tsupport_comp_eq_preimage, Homeomorph.preimage_symm, coe_affineImageHomeomorph]

theorem hasCompactSupport_comp_affine_symm {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : HasCompactSupport φ) : HasCompactSupport (fun X => φ (A.symm (X - b))) := by
  have h : (fun X => φ (A.symm (X - b))) = φ ∘ (affineImageHomeomorph A b).symm := by
    ext X; simp
  rw [h]
  exact hφ.comp_homeomorph _

/-- The coefficient `∏ₗ (A e_{α l})_{β l}` of the chain rule for `∂^α (ψ ∘ T)`. -/
noncomputable abbrev affineCoef {k : ℕ} (α β : Fin k → Fin n) : ℝ :=
  ∏ l, (A (EuclideanSpace.single (α l) (1 : ℝ))) (β l)

/-- The chain rule for test derivatives under `T x = A x + b`. -/
theorem testDeriv_comp_affine {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ) {k : ℕ}
    (α : Fin k → Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    testDeriv (fun x => ψ (A x + b)) α x =
      ∑ β : Fin k → Fin n, affineCoef A α β * testDeriv ψ β (A x + b) := by
  classical
  have hψ' : ContDiff ℝ ∞ (fun z => ψ (z + b)) := hψ.comp (contDiff_id.add contDiff_const)
  have h1 : (fun x => ψ (A x + b)) = (fun z => ψ (z + b)) ∘
      (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := rfl
  simp only [testDeriv]
  rw [h1, ContinuousLinearMap.iteratedFDeriv_comp_right _ hψ' x (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_right]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearEquiv.coe_coe]
  have hexp : (fun l : Fin k => A (EuclideanSpace.single (α l) (1 : ℝ))) = fun l =>
      ∑ i, (A (EuclideanSpace.single (α l) (1 : ℝ))) i • EuclideanSpace.single i (1 : ℝ) := by
    funext l
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr
      (A (EuclideanSpace.single (α l) (1 : ℝ)))]
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  rw [hexp, ContinuousMultilinearMap.map_sum]
  simp only [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]

/-! ### Weak derivatives -/

/-- **Change of variables for weak derivatives.** If `v` has weak derivatives `g β` of order
`k` on `T '' s` (`s` open), then `v ∘ T` has the weak derivative
`∑_β (∏ₗ (A e_{α l})_{β l}) (g β ∘ T)` on `s`. -/
theorem HasWeakDerivOn.comp_affine {s : Set (EuclideanSpace ℝ (Fin n))} (hs : IsOpen s)
    {k : ℕ} {v : EuclideanSpace ℝ (Fin n) → ℝ} {g : (Fin k → Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ β, MongeAmpere.HasWeakDerivOn ((fun x => A x + b) '' s) v β (g β)) (α : Fin k → Fin n)
    (hv : LocallyIntegrableOn v ((fun x => A x + b) '' s) volume) :
    MongeAmpere.HasWeakDerivOn s (fun x => v (A x + b)) α
      (fun x => ∑ β : Fin k → Fin n, affineCoef A α β * g β (A x + b)) := by
  classical
  set T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => A x + b with hT
  refine ⟨LocallyIntegrableOn.comp_affine A b hs hv, ?_, fun φ hφ hc hsupp => ?_⟩
  · rw [locallyIntegrableOn_iff hs.isLocallyClosed]
    intro K hK hKc
    refine integrable_finsetSum _ fun β _ => (Integrable.const_mul ?_ _)
    exact IntegrableOn.comp_affine A b (((hg β).2.1).integrableOn_compact_subset (image_mono hK)
      (hKc.image (affineImageHomeomorph A b).continuous))
  set ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun X => φ (A.symm (X - b)) with hψdef
  have hψ : ContDiff ℝ ∞ ψ := contDiff_comp_affine_symm A b hφ
  have hψc : HasCompactSupport ψ := hasCompactSupport_comp_affine_symm A b hc
  have hψs : tsupport ψ ⊆ T '' s := by
    rw [hψdef, tsupport_comp_affine_symm]; exact image_mono hsupp
  have hφψ : φ = fun x => ψ (A x + b) := by ext x; simp [hψdef]
  have hint1 : ∀ β : Fin k → Fin n,
      IntegrableOn (fun x => v (T x) * testDeriv ψ β (T x)) s := fun β =>
    IntegrableOn.comp_affine A b (F := fun X => v X * testDeriv ψ β X)
      (integrable_mul_testDeriv (hg β).1 hψ hψc hψs β).integrableOn
  have hint2 : ∀ β : Fin k → Fin n,
      IntegrableOn (fun x => g β (T x) * ψ (T x)) s := fun β =>
    IntegrableOn.comp_affine A b (F := fun X => g β X * ψ X)
      (integrable_mul_test (hg β).2.1 hψ hψc hψs).integrableOn
  have lhs : ∫ x in s, v (T x) * testDeriv φ α x =
      ∑ β : Fin k → Fin n, affineCoef A α β *
        ((affineJac A).toReal * ((-1) ^ k * ∫ X in T '' s, g β X * ψ X)) := by
    have e1 : ∀ x, v (T x) * testDeriv φ α x =
        ∑ β : Fin k → Fin n, affineCoef A α β * (v (T x) * testDeriv ψ β (T x)) := by
      intro x
      rw [hφψ, testDeriv_comp_affine A b hψ α x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      ring
    simp only [e1]
    rw [integral_finsetSum _ fun β _ => (hint1 β).const_mul _]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [integral_const_mul, integral_comp_affine A b s (fun X => v X * testDeriv ψ β X),
      (hg β).2.2 ψ hψ hψc hψs]
  have rhs : ∫ x in s, (∑ β : Fin k → Fin n, affineCoef A α β * g β (T x)) * φ x =
      ∑ β : Fin k → Fin n, affineCoef A α β *
        ((affineJac A).toReal * ∫ X in T '' s, g β X * ψ X) := by
    have e1 : ∀ x, (∑ β : Fin k → Fin n, affineCoef A α β * g β (T x)) * φ x =
        ∑ β : Fin k → Fin n, affineCoef A α β * (g β (T x) * ψ (T x)) := by
      intro x
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hφψ]
      ring
    simp only [e1]
    rw [integral_finsetSum _ fun β _ => (hint2 β).const_mul _]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [integral_const_mul, integral_comp_affine A b s (fun X => g β X * ψ X)]
  change ∫ x in s, v (T x) * testDeriv φ α x =
    (-1) ^ k * ∫ x in s, (∑ β : Fin k → Fin n, affineCoef A α β * g β (T x)) * φ x
  rw [lhs, rhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  ring

/-- `v ∈ W^{2,q}(T '' s)` implies `v ∘ T ∈ W^{2,q}(s)`, for `s` open and `T x = A x + b`. -/
theorem HasW2q.comp_affine {s : Set (EuclideanSpace ℝ (Fin n))} (hs : IsOpen s)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {q : ℝ} (hv : HasW2q ((fun x => A x + b) '' s) v q) :
    HasW2q s (fun x => v (A x + b)) q := by
  classical
  obtain ⟨D, hD⟩ := hv
  refine ⟨fun k α x => ∑ β : Fin k → Fin n, affineCoef A α β * D k β (A x + b),
    fun k α => ⟨HasWeakDerivOn.comp_affine A b hs (fun β => (hD k β).1) α (hD 0 Fin.elim0).1.1, ?_⟩⟩
  exact memLp_finsetSum _ fun β _ => (MemLp.comp_affine A b (hD k β).2).const_mul _

end MongeAmpere

end
