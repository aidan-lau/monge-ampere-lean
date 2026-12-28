/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MongeAmpere.Elliptic.EvansKrylov.HolderHessian

/-!
# Evans–Krylov interior `C^{2,ᾱ}` estimate ((F8b))

Proved in this library: the classical result (F8b) (`w2p:F:evanskrylov`) ([CC, Chapter 6]).
-/

public section

namespace MongeAmpere

open Set

/-- (F8b) (`w2p:F:evanskrylov`): let `n ≥ 1` and `0 < lam ≤ Lam`. There are
`ᾱ = ᾱ(n, lam, Lam) ∈ (0, 1)` and `C = C(n, lam, Lam)` such that: if `F` is a real function on the
symmetric (self-adjoint) operators, concave, with `lam ‖P‖ ≤ F(A + P) - F(A) ≤ Lam ‖P‖` for all
symmetric `A` and positive semidefinite `P`, and `v ∈ C⁴(B₁)` satisfies `F(D²v) = 0` in `B₁` and
`|v| ≤ M` in `B₁`, then `‖D²v(x) - D²v(y)‖ ≤ C (M + |F(0)|) |x - y|^ᾱ` for `x, y ∈ B_{1/2}`.
(`M` bounds `sup_{B₁} |v|`; the estimate is stated for every such bound.) -/
theorem exists_holder_hessian_of_concave_elliptic {n : ℕ} [NeZero n] {lam Lam : ℝ}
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
              C * (M + |F 0|) * dist x y ^ αbar :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.exists_holder_hessian_of_concave_elliptic hlam hLam
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere

end
-- FROZEN_ANCHOR_SUFFIX_END
