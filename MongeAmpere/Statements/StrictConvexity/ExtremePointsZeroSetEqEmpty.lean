/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.Convex.Extreme
public import MongeAmpere.Statements.StrictConvexity.DetHessianGE
public import MongeAmpere.Statements.StrictConvexity.DetHessianLE
public import MongeAmpere.StrictConvexity.LocalizationTheorem

/-!
# The localization theorem

Proved in this library: Theorem 1 (`thm:1`).
-/

public section

namespace MongeAmpere

open Topology Set

/-- Theorem 1 (`thm:1`; Caffarelli 1990): let `Ω` be a convex domain and `u` a nonnegative
convex viscosity solution of `lam₁ ≤ det D²u ≤ lam₂` in `Ω`. If the zero set
`{x ∈ Ω | u x = 0}` is not a single point, then it has no extreme points. -/
theorem extremePoints_zeroSet_eq_empty {n : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam₁ lam₂ : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_conv : Convex ℝ Ω)
    (hu_conv : ConvexOn ℝ Ω u) (hu_nonneg : ∀ x ∈ Ω, 0 ≤ u x)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hu_ge : DetHessianGE Ω u lam₁) (hu_le : DetHessianLE Ω u lam₂)
    (hZ : ∀ x, {x ∈ Ω | u x = 0} ≠ {x}) :
    {x ∈ Ω | u x = 0}.extremePoints ℝ = ∅ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.extremePoints_zeroSet_eq_empty hΩ_open hΩ_ne hΩ_conv hu_conv hu_nonneg hlam₁ hlam₂ hu_ge hu_le hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere

end
-- FROZEN_ANCHOR_SUFFIX_END
