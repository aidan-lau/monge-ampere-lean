/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.AlexandrovMeasure.MeasureOfContDiff
public import MongeAmpere.Compat.Measure
public import MongeAmpere.Statements.StrictConvexity.DetHessianGE
public import MongeAmpere.Statements.StrictConvexity.DetHessianLE
public import MongeAmpere.Statements.InteriorW2p.DetHessianGEFun
public import MongeAmpere.Statements.InteriorW2p.DetHessianLEFun
public import MongeAmpere.Viscosity.Alexandrov.ViscosityOfAlexandrov
public import MongeAmpere.Viscosity.Alexandrov.ViscosityIffWeak
public import MongeAmpere.Statements.Classical.ExistsUniqueSmoothDirichlet

/-!
# Bridge B5 to the `MongeAmpere` library: classical solutions are viscosity solutions

For `u` convex and `C²` on an open convex set `U`:

* `detHessianFun_of_det_hessianMatrix_eq`: if `det D²u = f` with `f` continuous and positive on
  `U`, then `u` is a viscosity solution `DetHessianGEFun U u f ∧ DetHessianLEFun U u f`;
* `isWeakMASolution_of_det_hessianMatrix_eq`: the weak (Alexandrov) form of the same;
* `mAMeasureGE_of_le_det_hessianMatrix`, `mAMeasureLE_of_det_hessianMatrix_le`: the Alexandrov
  set bounds from pointwise bounds `lam ≤ det D²u ≤ Λ`;
* `detHessianGE_of_le_det_hessianMatrix`, `detHessianLE_of_det_hessianMatrix_le`: the viscosity
  bounds (`MongeAmpere.DetHessianGE`, `MongeAmpere.DetHessianLE`) from the same.

Route: the `C²` mass formula (`MongeAmpere/AlexandrovMeasure/MeasureOfContDiff.lean`), the
measure bridge B4, and the library's Lemma 3(a) (`detHessianGE_of_mAMeasureGE`,
`detHessianLE_of_mAMeasureLE`) and Lemma 3(d) (`detHessianFun_iff_isWeakMASolution`,
whose premise (F7) is the library's proved `existsUnique_smooth_dirichlet`).
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace MongeAmpere.Compat

variable {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℝ}

/-- B5 (weak form): a convex `C²` solution of `det D²u = f` (`f ≥ 0` continuous) on an open convex
set is a weak solution in the library's sense. -/
theorem isWeakMASolution_of_det_hessianMatrix_eq (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hu : ConvexOn ℝ U u) (hu2 : ContDiffOn ℝ 2 u U) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f U) (hf0 : ∀ x ∈ U, 0 ≤ f x)
    (hdet : ∀ x ∈ U, (hessianMatrix u x).det = f x) :
    MongeAmpere.IsWeakMASolution U u f :=
  isMongeAmpereMeasure_withDensity_iff_isWeakMASolution.1
    ((isMongeAmpereMeasure_withDensity_iff hUo hUc hu hu2 hf hf0).2 hdet)

/-- B5: a convex `C²` solution of `det D²u = f` (`f > 0` continuous) on an open convex set is a
viscosity solution in the library's sense ((S1) and (S2) of `w2p:def:visc`). -/
theorem detHessianFun_of_det_hessianMatrix_eq [NeZero d] (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hu : ConvexOn ℝ U u) (hu2 : ContDiffOn ℝ 2 u U) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f U) (hfpos : ∀ x ∈ U, 0 < f x)
    (hdet : ∀ x ∈ U, (hessianMatrix u x).det = f x) :
    MongeAmpere.DetHessianGEFun U u f ∧ MongeAmpere.DetHessianLEFun U u f :=
  (MongeAmpere.detHessianFun_iff_isWeakMASolution
      MongeAmpere.existsUnique_smooth_dirichlet
      hUo hu hf hfpos).2
    (isWeakMASolution_of_det_hessianMatrix_eq hUo hUc hu hu2 hf (fun x hx => (hfpos x hx).le)
      hdet)

/-- B5: pointwise `lam ≤ det D²u` gives the Alexandrov lower bound `MAMeasureGE U u lam`. -/
theorem mAMeasureGE_of_le_det_hessianMatrix (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hu : ConvexOn ℝ U u) (hu2 : ContDiffOn ℝ 2 u U) {lam : ℝ}
    (hlam : ∀ x ∈ U, lam ≤ (hessianMatrix u x).det) :
    MongeAmpere.MAMeasureGE U u lam := by
  refine mAMeasureGE_iff.1 fun A hAU hA => ?_
  rw [volume_subdifferentialImage hUo hUc hu hu2 hAU hA, ← setLIntegral_const]
  exact setLIntegral_mono' hA fun x hx => ENNReal.ofReal_le_ofReal (hlam x (hAU hx))

/-- B5: pointwise `det D²u ≤ Λ` gives the Alexandrov upper bound `MAMeasureLE U u Λ`. -/
theorem mAMeasureLE_of_det_hessianMatrix_le (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hu : ConvexOn ℝ U u) (hu2 : ContDiffOn ℝ 2 u U) {Λ : ℝ}
    (hΛ : ∀ x ∈ U, (hessianMatrix u x).det ≤ Λ) :
    MongeAmpere.MAMeasureLE U u Λ := by
  refine mAMeasureLE_iff.1 fun A hAU hA => ?_
  rw [volume_subdifferentialImage hUo hUc hu hu2 hAU hA, ← setLIntegral_const]
  exact setLIntegral_mono' hA fun x hx => ENNReal.ofReal_le_ofReal (hΛ x (hAU hx))

/-- B5: pointwise `lam ≤ det D²u` (`lam > 0`) gives the viscosity bound `DetHessianGE U u lam`. -/
theorem detHessianGE_of_le_det_hessianMatrix (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hu : ConvexOn ℝ U u) (hu2 : ContDiffOn ℝ 2 u U) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : ∀ x ∈ U, lam ≤ (hessianMatrix u x).det) :
    MongeAmpere.DetHessianGE U u lam :=
  MongeAmpere.detHessianGE_of_mAMeasureGE hUo hu hlam0
    (mAMeasureGE_of_le_det_hessianMatrix hUo hUc hu hu2 hlam)

/-- B5: pointwise `det D²u ≤ Λ` (`Λ > 0`) gives the viscosity bound `DetHessianLE U u Λ`. -/
theorem detHessianLE_of_det_hessianMatrix_le [NeZero d] (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hu : ConvexOn ℝ U u) (hu2 : ContDiffOn ℝ 2 u U) {Λ : ℝ} (hΛ0 : 0 < Λ)
    (hΛ : ∀ x ∈ U, (hessianMatrix u x).det ≤ Λ) :
    MongeAmpere.DetHessianLE U u Λ :=
  MongeAmpere.detHessianLE_of_mAMeasureLE hUo hu hΛ0
    (mAMeasureLE_of_det_hessianMatrix_le hUo hUc hu hu2 hΛ)

end MongeAmpere.Compat

end
