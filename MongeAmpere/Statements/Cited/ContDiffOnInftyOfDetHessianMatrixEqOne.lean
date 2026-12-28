/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import MongeAmpere.Defs.IsLocallyHolderOn
public import MongeAmpere.Defs.HessianMatrix
public import MongeAmpere.Statements.Cited.Proofs.ContDiffOnInftyOfDetHessianMatrixEqOne

/-!
# Schauder bootstrap for `det D²u = 1`

D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Lemma
17.16. Proved in this library: the proof is
`MongeAmpere.Proofs.contDiffOn_infty_of_det_hessianMatrix_eq_one`, in
`Statements/Cited/Proofs/ContDiffOnInftyOfDetHessianMatrixEqOne.lean`.
-/

public section

open MeasureTheory Set Filter Metric Matrix
open scoped NNReal ENNReal Topology ContDiff Pointwise

namespace MongeAmpere

/-- Gilbarg–Trudinger, Lemma 17.16 (Schauder bootstrap), specialized to the Monge–Ampère equation
`det D²u = 1` with `D²u > 0` (where `log det` is smooth, concave and elliptic): a solution
`u ∈ C^{2,α}(Ω)` is `C^∞` in `Ω`. -/
theorem contDiffOn_infty_of_det_hessianMatrix_eq_one (d : ℕ) (α : ℝ≥0) (hα : α ∈ Ioo (0 : ℝ≥0) 1)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ) (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (huα : IsLocallyHolderOn α Ω (iteratedFDeriv ℝ 2 u))
    (hpos : ∀ x ∈ Ω, (hessianMatrix u x).PosDef) (hdet : ∀ x ∈ Ω, (hessianMatrix u x).det = 1) :
    ContDiffOn ℝ ∞ u Ω :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.contDiffOn_infty_of_det_hessianMatrix_eq_one d α hα Ω u hΩ hu huα hpos hdet
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere

end
-- FROZEN_ANCHOR_SUFFIX_END
