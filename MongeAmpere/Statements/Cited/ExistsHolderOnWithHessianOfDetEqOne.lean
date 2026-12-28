/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import MongeAmpere.Defs.HessianMatrix
public import MongeAmpere.Statements.Cited.Proofs.ExistsHolderOnWithHessianOfDetEqOne

/-!
# Evans–Krylov estimate for `det D²u = 1`

D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Section
17.4. Proved in this library: the proof is
`MongeAmpere.Proofs.exists_holderOnWith_hessian_of_det_eq_one`, in
`Statements/Cited/Proofs/ExistsHolderOnWithHessianOfDetEqOne.lean`.
-/

public section

open MeasureTheory Set Filter Metric Matrix
open scoped NNReal ENNReal Topology ContDiff Pointwise

namespace MongeAmpere

/-- Gilbarg–Trudinger, Section 17.4 (Evans–Krylov), specialized to `log det D²u = 0` on
`λ I ≤ D²u ≤ Λ I`: there is an exponent `α = α(d, λ, Λ) ∈ (0,1)` such that for every `ϱ > 0`
there is `C = C(d, λ, Λ, ϱ)` with `[D²u]_{C^α(Ω')} ≤ C` whenever `Ω'` lies at distance `≥ ϱ` from
`∂Ω`, `u ∈ C²(Ω)`, `det D²u = 1` and `λ I ≤ D²u ≤ Λ I` in `Ω` (for `C²` solutions see also
Caffarelli–Cabré, *Fully nonlinear elliptic equations*, Thm. 6.6). -/
theorem exists_holderOnWith_hessian_of_det_eq_one (d : ℕ) (lam Λ : ℝ) (hlam : 0 < lam) :
    ∃ α : ℝ≥0, α ∈ Ioo (0 : ℝ≥0) 1 ∧ ∀ ϱ : ℝ, 0 < ϱ → ∃ C : ℝ≥0,
      ∀ (Ω Ω' : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ),
        IsOpen Ω → (∀ x ∈ Ω', ball x ϱ ⊆ Ω) → ContDiffOn ℝ 2 u Ω →
        (∀ x ∈ Ω, (hessianMatrix u x).det = 1) →
        (∀ x ∈ Ω, ∀ ξ : Fin d → ℝ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (hessianMatrix u x *ᵥ ξ) ∧
          ξ ⬝ᵥ (hessianMatrix u x *ᵥ ξ) ≤ Λ * (ξ ⬝ᵥ ξ)) →
        HolderOnWith C α (iteratedFDeriv ℝ 2 u) Ω' :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.exists_holderOnWith_hessian_of_det_eq_one d lam Λ hlam
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere

end
-- FROZEN_ANCHOR_SUFFIX_END
