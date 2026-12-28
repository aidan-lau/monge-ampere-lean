/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.WithDensity
public import MongeAmpere.Defs.HolderNormLE
public import MongeAmpere.Defs.HessianMatrix
public import MongeAmpere.Defs.IsUniformlyConvexDomain
public import MongeAmpere.Boundary.TrudingerWang.ContDiffBoundaryData
public import MongeAmpere.Boundary.Global.PointwiseBoundaryEstimate

/-!
# Proof of `MongeAmpere.exists_holderNormLE_two_of_contDiffOn_boundaryData`

Exports `MongeAmpere.Proofs.exists_holderNormLE_two_of_contDiffOn_boundaryData`, the proof of the
public theorem `MongeAmpere.exists_holderNormLE_two_of_contDiffOn_boundaryData`. The proof is
`exists_holderNormLE_two_boundaryData_of_pointwiseC2AlphaSep`, with its premise discharged by
`GlobalRegularity.pointwiseC2AlphaSep_holds`.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Matrix

namespace MongeAmpere.Proofs

theorem exists_holderNormLE_two_of_contDiffOn_boundaryData {d : ℕ} (hd : 1 ≤ d) {α : ℝ≥0}
    (hα : α ∈ Ioo (0 : ℝ≥0) 1)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsUniformlyConvexDomain 3 0 Ω)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiffOn ℝ 3 φ (closure Ω))
    {lam : ℝ} (hlam : 0 < lam) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ f u : EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ x ∈ Ω, lam ≤ f x) → HolderNormLE 0 α Ω f K →
      ConvexOn ℝ (closure Ω) u → ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω →
      (∀ x ∈ Ω, (hessianMatrix u x).det = f x) → (∀ x ∈ frontier Ω, u x = φ x) →
      HolderNormLE 2 α Ω u C :=
  MongeAmpere.exists_holderNormLE_two_boundaryData_of_pointwiseC2AlphaSep
    (fun hd2 => GlobalRegularity.pointwiseC2AlphaSep_holds d α hd2 hα) hd hα hΩ hφ hlam K

end MongeAmpere.Proofs
