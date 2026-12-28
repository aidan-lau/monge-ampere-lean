/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import MongeAmpere.Defs.HolderNormLE
public import MongeAmpere.Defs.IsLocallyHolderOn
public import MongeAmpere.Defs.HessianMatrix
public import MongeAmpere.Statements.Cited.Proofs.ExistsHolderNormLETwoInteriorOfElliptic

/-!
# Interior Schauder estimate

D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Theorem
6.2. Proved in this library: the proof is
`MongeAmpere.Proofs.exists_holderNormLE_two_interior_of_elliptic`, in
`Statements/Cited/Proofs/ExistsHolderNormLETwoInteriorOfElliptic.lean`.
-/

public section

open MeasureTheory Set Filter Metric Matrix
open scoped NNReal ENNReal Topology ContDiff Pointwise

namespace MongeAmpere

/-- Gilbarg–Trudinger, Theorem 6.2 (interior Schauder estimate) for `a^{ij} ∂_{ij} u = f`, in the
form with a subdomain `Ω'` at distance `≥ ϱ` from `∂Ω`:
`‖u‖_{C^{2,α}(Ω')} ≤ C (‖u‖_{L^∞(Ω)} + ‖f‖_{C^α(Ω)})` with `C = C(d, α, λ, Λ, ϱ)`, where `λ` is the
ellipticity constant and `Λ` bounds the `C^α(Ω)` norm of the coefficients. -/
theorem exists_holderNormLE_two_interior_of_elliptic (d : ℕ) (α : ℝ≥0) (hα : α ∈ Ioo (0 : ℝ≥0) 1)
    (lam : ℝ) (Λ : ℝ≥0) (ϱ : ℝ)
    (hlam : 0 < lam) (hϱ : 0 < ϱ) :
    ∃ C : ℝ≥0, ∀ (Ω Ω' : Set (EuclideanSpace ℝ (Fin d)))
      (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
      (u f : EuclideanSpace ℝ (Fin d) → ℝ) (Mu Kf : ℝ≥0),
      IsOpen Ω → (∀ x ∈ Ω', ball x ϱ ⊆ Ω) →
      (∀ x ∈ Ω, ∀ ξ : Fin d → ℝ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (a x *ᵥ ξ)) →
      (∀ i j, ∀ x ∈ Ω, |a x i j| ≤ Λ) → (∀ i j, HolderOnWith Λ α (fun x => a x i j) Ω) →
      ContDiffOn ℝ 2 u Ω → IsLocallyHolderOn α Ω (iteratedFDeriv ℝ 2 u) →
      (∀ x ∈ Ω, |u x| ≤ Mu) → (∀ x ∈ Ω, |f x| ≤ Kf) → HolderOnWith Kf α f Ω →
      (∀ x ∈ Ω, ∑ i, ∑ j, a x i j * hessianMatrix u x i j = f x) →
      HolderNormLE 2 α Ω' u (C * (Mu + Kf)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.exists_holderNormLE_two_interior_of_elliptic d α hα lam Λ ϱ hlam hϱ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere

end
-- FROZEN_ANCHOR_SUFFIX_END
