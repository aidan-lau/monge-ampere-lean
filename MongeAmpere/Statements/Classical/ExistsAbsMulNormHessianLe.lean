/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import MongeAmpere.Statements.InteriorW2p.IsSmoothUniformlyConvexDomain
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.Module.Determinant
public import MongeAmpere.Pogorelov.InteriorHessianBound

/-!
# Pogorelov's interior `C²` estimate ((F8a))

Proved in this library: the classical result (F8a) (`w2p:F:pogorelov`) ([DPF, Theorem 2.12];
Pogorelov [P3]).
-/

public section

namespace MongeAmpere

open Set

/-- (F8a) (`w2p:F:pogorelov`): let `n ≥ 1` and `M ≥ 1`. There is `C_A = C_A(n, M)` such that:
if `U` is a bounded convex domain whose boundary is a `C^∞` hypersurface with all principal
curvatures positive and `v ∈ C⁴(closure U)` is convex with `det D²v = 1` in `U`, `v = 0` on `∂U`
and `|v| + |∇v| ≤ M` in `U`, then `|v(x)| ‖D²v(x)‖ ≤ C_A` for `x ∈ U`. -/
theorem exists_abs_mul_norm_hessian_le {n : ℕ} [NeZero n] {M : ℝ} (hM : 1 ≤ M) :
    ∃ C : ℝ, ∀ (U : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n) → ℝ),
      IsSmoothUniformlyConvexDomain U → ContDiffOn ℝ 4 v (closure U) →
      ConvexOn ℝ (closure U) v → (∀ x ∈ U, (fderiv ℝ (gradient v) x).det = 1) →
      (∀ x ∈ frontier U, v x = 0) → (∀ x ∈ U, |v x| + ‖gradient v x‖ ≤ M) →
      ∀ x ∈ U, |v x| * ‖fderiv ℝ (gradient v) x‖ ≤ C :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.exists_abs_mul_norm_hessian_le hM
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere

end
-- FROZEN_ANCHOR_SUFFIX_END
