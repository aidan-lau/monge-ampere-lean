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
public import MongeAmpere.Statements.Cited.Proofs.ExistsHolderNormLETwoHalfBallOfElliptic

/-!
# Boundary Schauder estimate on half balls

D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Section
6.2. Proved in this library: the proof is
`MongeAmpere.Proofs.exists_holderNormLE_two_halfBall_of_elliptic`, in
`Statements/Cited/Proofs/ExistsHolderNormLETwoHalfBallOfElliptic.lean`.
-/

public section

open MeasureTheory Set Filter Metric Matrix
open scoped NNReal ENNReal Topology ContDiff Pointwise

namespace MongeAmpere

/-- Gilbarg–Trudinger, Section 6.2 (boundary Schauder estimate near a flat boundary portion), on
half balls: if `u ∈ C^{2,α}` up to the flat portion `T = B_r ∩ {x_n = 0}`, `u = 0` on `T`, and
`a^{ij}D_{ij}u + b^iD_iu + cu = f` in `B_r⁺ = B_r ∩ {x_n > 0}` with uniformly elliptic
coefficients of `C^α(B_r⁺)` norm `≤ Λ`, then
`‖u‖_{C^{2,α}(B_{r/2}⁺)} ≤ C (‖u‖_{L^∞(B_r⁺)} + ‖f‖_{C^α(B_r⁺)})`, `C = C(d, α, λ, Λ, r)`. -/
theorem exists_holderNormLE_two_halfBall_of_elliptic (d : ℕ) (α : ℝ≥0) (hα : α ∈ Ioo (0 : ℝ≥0) 1)
    (lam : ℝ)
    (Λ : ℝ≥0) (r : ℝ) (hlam : 0 < lam) (hr : 0 < r) :
    ∃ C : ℝ≥0, ∀ (n : Fin d) (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
      (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (c u f : EuclideanSpace ℝ (Fin d) → ℝ) (Mu Kf : ℝ≥0),
      ContDiffOn ℝ 2 u (ball 0 r ∩ {x | 0 ≤ x n}) →
      IsLocallyHolderOn α (ball 0 r ∩ {x | 0 ≤ x n})
        (iteratedFDerivWithin ℝ 2 u (ball 0 r ∩ {x | 0 ≤ x n})) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r, x n = 0 → u x = 0) →
      (∀ x ∈ ball 0 r ∩ {x | 0 < x n}, ∀ ξ : Fin d → ℝ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (a x *ᵥ ξ)) →
      (∀ x ∈ ball 0 r ∩ {x | 0 < x n},
        (∀ i j, |a x i j| ≤ Λ) ∧ (∀ i, |b x i| ≤ Λ) ∧ |c x| ≤ Λ) →
      (∀ i j, HolderOnWith Λ α (fun x => a x i j) (ball 0 r ∩ {x | 0 < x n})) →
      (∀ i, HolderOnWith Λ α (fun x => b x i) (ball 0 r ∩ {x | 0 < x n})) →
      HolderOnWith Λ α c (ball 0 r ∩ {x | 0 < x n}) →
      (∀ x ∈ ball 0 r ∩ {x | 0 < x n}, |u x| ≤ Mu) →
      (∀ x ∈ ball 0 r ∩ {x | 0 < x n}, |f x| ≤ Kf) →
      HolderOnWith Kf α f (ball 0 r ∩ {x | 0 < x n}) →
      (∀ x ∈ ball 0 r ∩ {x | 0 < x n}, ∑ i, ∑ j, a x i j * hessianMatrix u x i j +
        ∑ i, b x i * fderiv ℝ u x (EuclideanSpace.single i 1) + c x * u x = f x) →
      HolderNormLE 2 α (ball 0 (r / 2) ∩ {x | 0 < x n}) u (C * (Mu + Kf)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.exists_holderNormLE_two_halfBall_of_elliptic d α hα lam Λ r hlam hr
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere

end
-- FROZEN_ANCHOR_SUFFIX_END
