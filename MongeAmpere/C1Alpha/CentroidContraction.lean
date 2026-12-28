/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.C1Alpha.SectionDefs
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Module

/-!
# Geometry and volume of centroid contractions
-/

public section

namespace MongeAmpere

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

variable {n : ℕ} {S : Set (Space n)}

theorem centroid_mem_closure (hSo : IsOpen S) (hSc : Convex ℝ S)
    (hSne : S.Nonempty) (hSk : IsCompact (closure S)) :
    ((volume S).toReal)⁻¹ • (∫ x in S, x ∂volume) ∈ closure S := by
  have hf : IntegrableOn (fun x ↦ x) S volume :=
    (continuous_id.continuousOn.integrableOn_compact hSk).mono_set subset_closure
  have hfinite : volume S ≠ ∞ := ((measure_mono subset_closure).trans_lt hSk.measure_lt_top).ne
  have hpos : volume S ≠ 0 := (hSo.measure_pos volume hSne).ne'
  simpa only [setAverage_eq, measureReal_def] using
    hSc.set_average_mem_closure hpos hfinite (ae_restrict_mem hSo.measurableSet) hf

theorem centroidHalf_subset (hSo : IsOpen S) (hSc : Convex ℝ S)
    (hSne : S.Nonempty) (hSk : IsCompact (closure S)) :
    centroidContraction S (1 / 2) ⊆ S := by
  let b := ((volume S).toReal)⁻¹ • (∫ x in S, x ∂volume)
  have hb : b ∈ closure S := centroid_mem_closure hSo hSc hSne hSk
  rintro _ ⟨x, hx, rfl⟩
  have hcombo := hSc.combo_closure_interior_mem_interior hb ((hSo.interior_eq.symm ▸ hx))
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have heq : b + (1 / 2 : ℝ) • (x - b) = (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • x := by
    module
  change b + (1 / 2 : ℝ) • (x - b) ∈ S
  rw [heq]
  exact interior_subset hcombo

theorem centroidContraction_eq_image (a : ℝ) :
    centroidContraction S a =
      AffineMap.homothety (((volume S).toReal)⁻¹ • (∫ x in S, x ∂volume)) a '' S := by
  let b := ((volume S).toReal)⁻¹ • (∫ x in S, x ∂volume)
  change (fun x ↦ b + a • (x - b)) '' S = AffineMap.homothety b a '' S
  have heq : (fun x ↦ b + a • (x - b)) = (AffineMap.homothety b a : Space n → Space n) := by
    funext x
    rw [AffineMap.homothety_apply]
    exact add_comm _ _
  rw [heq]

theorem centroidHalf_isOpen (hSo : IsOpen S) : IsOpen (centroidContraction S (1 / 2)) := by
  rw [centroidContraction_eq_image]
  exact AffineMap.homothety_isOpenMap _ _ (by norm_num) S hSo

theorem volume_centroidHalf :
    volume (centroidContraction S (1 / 2)) = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * volume S := by
  rw [centroidContraction_eq_image, Measure.addHaar_image_homothety, finrank_euclideanSpace_fin,
    abs_of_nonneg (by positivity)]

end MongeAmpere
