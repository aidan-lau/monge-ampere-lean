/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.WithDensity
public import MongeAmpere.Defs.HolderNormLE
public import MongeAmpere.Defs.HessianMatrix
public import MongeAmpere.Defs.IsUniformlyConvexDomain
public import MongeAmpere.Statements.Cited.Proofs.ExistsHolderNormLETwoOfContDiffOnBoundaryData

/-!
# Global `C^{2,α}` estimate of Trudinger–Wang

N. S. Trudinger and X.-J. Wang, *Boundary regularity for the Monge–Ampère and affine maximal surface
equations*, Theorem 1.1. Proved in this library: the proof is
`MongeAmpere.Proofs.exists_holderNormLE_two_of_contDiffOn_boundaryData`, in
`Statements/Cited/Proofs/ExistsHolderNormLETwoOfContDiffOnBoundaryData.lean`.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Matrix

namespace MongeAmpere

/-- Trudinger–Wang, Theorem 1.1. Global `C^{2,α}` estimate of Trudinger–Wang: for `Ω` bounded and
uniformly convex with `C³` boundary and boundary data `φ ∈ C³(Ω̄)`, there is `C`, depending only
on `d, α, Ω, φ`, the lower bound `λ` of `f` and the bound `K` of `‖f‖_{C^α(Ω̄)}`, such that the
convex solution of `det D²u = f` in `Ω`, `u = φ` on `∂Ω`, has `‖u‖_{C^{2,α}(Ω̄)} ≤ C`.
Stated for classical solutions. -/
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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.exists_holderNormLE_two_of_contDiffOn_boundaryData hd hα hΩ hφ hlam K
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere

end
-- FROZEN_ANCHOR_SUFFIX_END
