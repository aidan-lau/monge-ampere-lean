/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import MongeAmpere.Defs.IsLocallyHolderOn
public import MongeAmpere.Defs.HessianMatrix
public import MongeAmpere.InteriorC2Alpha.Applications.SchauderBootstrap

/-!
# Proof of `MongeAmpere.contDiffOn_infty_of_det_hessianMatrix_eq_one`

Exports `MongeAmpere.Proofs.contDiffOn_infty_of_det_hessianMatrix_eq_one`, the proof of the public
theorem `MongeAmpere.contDiffOn_infty_of_det_hessianMatrix_eq_one`.
-/

public section

open MeasureTheory Set Filter Metric Matrix
open scoped NNReal ENNReal Topology ContDiff Pointwise

namespace MongeAmpere.Proofs

/-- Gilbarg–Trudinger, Lemma 17.16 (Schauder bootstrap) for `det D²u = 1`, proved from the
`MongeAmpere` library (`InteriorSmoothness.contDiffOn_of_det_hessianMatrix_eq_one`). -/
theorem contDiffOn_infty_of_det_hessianMatrix_eq_one (d : ℕ) (α : ℝ≥0) (hα : α ∈ Ioo (0 : ℝ≥0) 1)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ) (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (huα : IsLocallyHolderOn α Ω (iteratedFDeriv ℝ 2 u))
    (hpos : ∀ x ∈ Ω, (hessianMatrix u x).PosDef) (hdet : ∀ x ∈ Ω, (hessianMatrix u x).det = 1) :
    ContDiffOn ℝ ∞ u Ω :=
  InteriorSmoothness.contDiffOn_of_det_hessianMatrix_eq_one α hα Ω u hΩ hu huα hpos hdet

end MongeAmpere.Proofs

end
