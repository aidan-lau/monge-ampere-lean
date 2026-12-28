/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import MongeAmpere.Defs.HolderNormLE
public import MongeAmpere.Defs.IsLocallyHolderOn
public import MongeAmpere.Defs.HessianMatrix
public import MongeAmpere.Elliptic.Schauder.Boundary.HalfBallEstimate

/-!
# Proof of `MongeAmpere.exists_holderNormLE_two_halfBall_of_elliptic`

Exports `MongeAmpere.Proofs.exists_holderNormLE_two_halfBall_of_elliptic`, the proof of the public
theorem `MongeAmpere.exists_holderNormLE_two_halfBall_of_elliptic`.
-/

public section

open MeasureTheory Set Filter Metric Matrix
open scoped NNReal ENNReal Topology ContDiff Pointwise

namespace MongeAmpere.Proofs

/-- Gilbarg–Trudinger, Section 6.2 (boundary Schauder estimate near a flat boundary portion), on
half balls, proved from the `MongeAmpere` library (`BoundarySchauder.boundary_schauder`, via
`exists_hasC2AlphaBound_halfBall_var` and
`exists_hasC2AlphaBound_of_nondivergence_rhs_ball`). -/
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
  BoundarySchauder.boundary_schauder d α hα lam Λ r hlam hr

end MongeAmpere.Proofs

end
