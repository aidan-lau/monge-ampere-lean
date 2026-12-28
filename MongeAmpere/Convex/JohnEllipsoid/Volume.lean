/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Convex.JohnEllipsoid.ExistsJohnEllipsoid
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Determinant of the John matrix from the volume

`det_bounds_of_ball_image_subset`: if `c + A(B₁) ⊆ S ⊆ c + A(B_d)` with `A` positive definite, then
`|S| / |B_d| ≤ det A ≤ |S| / |B₁|`.
-/

public section

open MeasureTheory Set Metric
open scoped NNReal ENNReal

namespace MongeAmpere

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ
local notation "toE" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)

/-- The volume of the affine image under a positive definite matrix is its
determinant times the volume of the original set. -/
theorem measureReal_image_add_toEuclideanCLM {A : Mat} (hA : A.PosDef)
    (c : E) {U : Set E} (hU : MeasurableSet U) :
    volume.real ((fun z => c + toE A z) '' U) = A.det * volume.real U := by
  have hdet : (toE A).det = A.det := by
    change LinearMap.det (toE A : E →ₗ[ℝ] E) = A.det
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.det_toLin]
  have hfd (z : E) : HasFDerivAt (fun w => c + toE A w) (toE A) z :=
    (toE A).hasFDerivAt.const_add c
  have hinj : Function.Injective (fun z => c + toE A z) :=
    (affineMatrixHomeomorph c hA.det_pos.ne').injective
  have hchange := lintegral_abs_det_fderiv_eq_addHaar_image volume hU
    (fun z _ => (hfd z).hasFDerivWithinAt) hinj.injOn
  rw [measureReal_def, ← hchange, lintegral_const, Measure.restrict_apply_univ,
    hdet, abs_of_pos hA.det_pos, ENNReal.toReal_mul, ENNReal.toReal_ofReal hA.det_pos.le,
    measureReal_def]

/-- The inner and outer John ellipsoids bound the determinant in terms of
the volume of the section. The constants are Euclidean ball volumes. -/
theorem det_bounds_of_ball_image_subset (hd : 0 < d) {S : Set E} {c : E} {A : Mat}
    (hA : A.PosDef) (hSb : Bornology.IsBounded S)
    (h₁ : (fun z => c + toE A z) '' ball 0 1 ⊆ S)
    (h₂ : S ⊆ (fun z => c + toE A z) '' ball 0 (d : ℝ)) :
    volume.real S / volume.real (ball (0 : E) (d : ℝ)) ≤ A.det ∧
      A.det ≤ volume.real S / volume.real (ball (0 : E) 1) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hv (r : ℝ) (hr : 0 < r) : 0 < volume.real (ball (0 : E) r) :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos _ ⟨0, mem_ball_self hr⟩).ne'
      isBounded_ball.measure_lt_top.ne
  have h₂fin : volume ((fun z => c + toE A z) '' ball 0 (d : ℝ)) ≠ ∞ := by
    have hfin : volume (ball c (‖toE A‖ * d + 1)) ≠ ∞ := isBounded_ball.measure_lt_top.ne
    apply ne_top_of_le_ne_top hfin
    apply measure_mono
    rintro _ ⟨z, hz, rfl⟩
    have hz' := mem_ball_zero_iff.mp hz
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact ((toE A).le_opNorm z).trans_lt (by
      have h := mul_le_mul_of_nonneg_left hz'.le (norm_nonneg (toE A))
      linarith)
  constructor
  · refine (div_le_iff₀ (hv _ hd')).2 ?_
    have h := measureReal_mono h₂ h₂fin
    rwa [measureReal_image_add_toEuclideanCLM hA c isOpen_ball.measurableSet] at h
  · refine (le_div_iff₀ (hv _ one_pos)).2 ?_
    have hfin : volume S ≠ ∞ := hSb.measure_lt_top.ne
    have h := measureReal_mono h₁ hfin
    rwa [measureReal_image_add_toEuclideanCLM hA c isOpen_ball.measurableSet] at h

end MongeAmpere
