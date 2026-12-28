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
public import MongeAmpere.Defs.IsUniformlyConvexDomain
public import MongeAmpere.Defs.IsConvexDirichletSolution
public import MongeAmpere.Statements.Cited.Proofs.ExistsHolderNormLETwoOfIsConvexDirichletSolution

/-!
# Global `C^{2,α}` regularity with zero boundary data

O. Savin, *Pointwise `C^{2,α}` estimates at the boundary for the Monge–Ampère equation*, Theorem
1.3. Proved in this library: the proof is
`MongeAmpere.Proofs.exists_holderNormLE_two_of_isConvexDirichletSolution`, in
`Statements/Cited/Proofs/ExistsHolderNormLETwoOfIsConvexDirichletSolution.lean`.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Matrix

namespace MongeAmpere

/-- Savin, Theorem 1.3. Global `C^{2,α}` regularity for the Dirichlet problem with zero
boundary data: if `Ω` is bounded and uniformly convex with `C^{2,α}` boundary, `f ∈ C^α(Ω̄)` with
`f ≥ λ > 0`, and `u` is the convex solution of `det D²u = f` in `Ω`, `u = 0` on `∂Ω`, then
`u ∈ C^{2,α}(Ω̄)`. Stated for classical solutions. -/
theorem exists_holderNormLE_two_of_isConvexDirichletSolution {d : ℕ} {α : ℝ≥0}
    (hα : α ∈ Ioo (0 : ℝ≥0) 1)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsUniformlyConvexDomain 2 α Ω)
    {f u : EuclideanSpace ℝ (Fin d) → ℝ} {lam : ℝ} {K : ℝ≥0} (hlam : 0 < lam)
    (hf_lower : ∀ x ∈ Ω, lam ≤ f x) (hf_holder : HolderNormLE 0 α Ω f K)
    (hu : IsConvexDirichletSolution Ω f u) :
    ∃ C : ℝ≥0, HolderNormLE 2 α Ω u C :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.exists_holderNormLE_two_of_isConvexDirichletSolution hα hΩ hlam hf_lower hf_holder hu
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere

end
-- FROZEN_ANCHOR_SUFFIX_END
