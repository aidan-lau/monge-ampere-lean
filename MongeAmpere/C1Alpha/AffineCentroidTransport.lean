/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.C1Alpha.CentroidContraction
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Module

/-!
# Affine transport of centroid contractions
-/

public section

namespace MongeAmpere

open Set Function MeasureTheory
open scoped ENNReal

variable {n : ℕ} {S : Set (Space n)}

theorem centroidContraction_affine_transport (B : Space n ≃L[ℝ] Space n)
    (b : Space n) (hS : IsOpen S) (hne : S.Nonempty) (hK : IsCompact (closure S))
    (a : ℝ) :
    centroidContraction ((fun x ↦ B x + b) '' S) a =
      (fun x ↦ B x + b) '' centroidContraction S a := by
  let T : Space n → Space n := fun x ↦ B x + b
  let J := |LinearMap.det (B : Space n →ₗ[ℝ] Space n)|
  have hJ : 0 < J := abs_pos.mpr (B.toLinearEquiv.isUnit_det'.ne_zero)
  have hsub : volume S ≠ ∞ := ((measure_mono subset_closure).trans_lt hK.measure_lt_top).ne
  have hvol : 0 < (volume S).toReal :=
    ENNReal.toReal_pos (hS.measure_pos volume hne).ne' hsub
  have hderiv (x : Space n) : HasFDerivWithinAt T (B : Space n →L[ℝ] Space n) S x :=
    ((B : Space n →L[ℝ] Space n).hasFDerivAt.add_const b).hasFDerivWithinAt
  have hTinj : Injective T := fun _ _ h ↦ B.injective (add_right_cancel h)
  have hvolume : volume (T '' S) = ENNReal.ofReal J * volume S := by
    rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hS.measurableSet
      (fun x _ ↦ hderiv x) hTinj.injOn]
    exact setLIntegral_const _ _
  have hid : IntegrableOn (fun x : Space n ↦ x) S volume :=
    (continuous_id.continuousOn.integrableOn_compact hK).mono_set subset_closure
  have hBint : IntegrableOn (fun x ↦ B x) S volume :=
    (B : Space n →L[ℝ] Space n).integrable_comp hid
  have hbint : IntegrableOn (fun _ : Space n ↦ b) S volume :=
    integrableOn_const hsub
  have hint : (∫ x in T '' S, x ∂volume) =
      J • (B (∫ x in S, x ∂volume) + (volume S).toReal • b) := by
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS.measurableSet
      (fun x _ ↦ hderiv x) hTinj.injOn (fun x ↦ x)]
    change (∫ x in S, J • (B x + b) ∂volume) = _
    rw [integral_smul, integral_add hBint hbint, B.integral_comp_comm, setIntegral_const]
    rfl
  let c := ((volume S).toReal)⁻¹ • (∫ x in S, x ∂volume)
  have hcentroid : ((volume (T '' S)).toReal)⁻¹ • (∫ x in T '' S, x ∂volume) = T c := by
    rw [hvolume, ENNReal.toReal_mul, ENNReal.toReal_ofReal hJ.le, hint]
    dsimp [T, c]
    rw [map_smul, smul_smul]
    have hc : (J * (volume S).toReal)⁻¹ * J = (volume S).toReal⁻¹ := by
      field_simp [hJ.ne', hvol.ne']
    rw [hc, smul_add, smul_smul, inv_mul_cancel₀ hvol.ne', one_smul]
  change (fun x ↦ _ + a • (x - _)) '' (T '' S) = T '' ((fun x ↦ c + a • (x - c)) '' S)
  rw [hcentroid, image_image, image_image]
  apply congrArg (fun f : Space n → Space n ↦ f '' S)
  funext x
  change B c + b + a • (B x + b - (B c + b)) = B (c + a • (x - c)) + b
  simp only [map_add, map_smul, map_sub]
  module

end MongeAmpere
