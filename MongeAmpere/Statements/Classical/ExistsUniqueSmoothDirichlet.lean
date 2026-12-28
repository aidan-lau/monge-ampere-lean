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
public import MongeAmpere.Dirichlet.Smooth.ExistsUnique

/-!
# Smooth solutions of the Dirichlet problem ((F7), Caffarelli–Nirenberg–Spruck)

Proved in this library: the classical result (F7) (`w2p:F:cns`) ([CNS, Theorem 1]; Krylov [K]).
-/

public section

namespace MongeAmpere

open Set
open scoped ContDiff

/-- (F7) (`w2p:F:cns`): let `n ≥ 1`, `U` a bounded convex domain whose boundary is a `C^∞`
hypersurface with all principal curvatures positive, `Λ > 0` and `g ∈ C^∞(ℝⁿ)`. There is a
unique convex `w ∈ C^∞(closure U)` with `det D²w = Λ` in `U` and `w = g` on `∂U` (unique as a
function on `closure U`). -/
theorem existsUnique_smooth_dirichlet {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsSmoothUniformlyConvexDomain U) {Λ : ℝ} (hΛ : 0 < Λ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w (closure U) ∧
      ConvexOn ℝ (closure U) w ∧ (∀ x ∈ U, (fderiv ℝ (gradient w) x).det = Λ) ∧
      (∀ x ∈ frontier U, w x = g x) ∧
      ∀ w' : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w' (closure U) →
        ConvexOn ℝ (closure U) w' → (∀ x ∈ U, (fderiv ℝ (gradient w') x).det = Λ) →
        (∀ x ∈ frontier U, w' x = g x) → EqOn w' w (closure U) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.existsUnique_smooth_dirichlet hU hΛ hg
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere

end
-- FROZEN_ANCHOR_SUFFIX_END
