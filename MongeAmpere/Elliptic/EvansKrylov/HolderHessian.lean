/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MongeAmpere.Elliptic.EvansKrylov.InteriorEstimate

/-!
# Proof of `MongeAmpere.exists_holder_hessian_of_concave_elliptic`

This module proves the public statement `MongeAmpere.exists_holder_hessian_of_concave_elliptic`
(stated in `MongeAmpere.Statements.Classical.ExistsHolderHessianOfConcaveElliptic`),
in namespace `MongeAmpere`.
It does not import the statement module.
-/

public section

namespace MongeAmpere

open Set

/-- (F8b) (`w2p:F:evanskrylov`), the Evans–Krylov interior `C^{2,ᾱ}` estimate for classical
solutions of concave uniformly elliptic equations. Proof: `MongeAmpere.holder_hessian_of_concave`
(`MongeAmpere.Elliptic.EvansKrylov.InteriorEstimate`), since
`MongeAmpere.hessian v x = fderiv ℝ (gradient v) x` by definition. -/
theorem Proofs.exists_holder_hessian_of_concave_elliptic {n : ℕ} [NeZero n] {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ αbar C : ℝ, 0 < αbar ∧ αbar < 1 ∧
      ∀ (F : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → ℝ)
        (v : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ),
        ConcaveOn ℝ {A | IsSelfAdjoint A} F →
        (∀ A P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n), IsSelfAdjoint A →
          P.IsPositive → lam * ‖P‖ ≤ F (A + P) - F A ∧ F (A + P) - F A ≤ Lam * ‖P‖) →
        ContDiffOn ℝ 4 v (Metric.ball 0 1) →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          F (fderiv ℝ (gradient v) x) = 0) →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, |v x| ≤ M) →
        ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
          ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
            ‖fderiv ℝ (gradient v) x - fderiv ℝ (gradient v) y‖ ≤
              C * (M + |F 0|) * dist x y ^ αbar := by
  obtain ⟨αbar, C, hα0, hα1, -, h⟩ := MongeAmpere.holder_hessian_of_concave (n := n) hlam hLam
  exact ⟨αbar, C, hα0, hα1, fun F v M hconc hell hv hF hvM x hx y hy =>
    h F v M hconc hell hv hF hvM x hx y hy⟩

end MongeAmpere

end
