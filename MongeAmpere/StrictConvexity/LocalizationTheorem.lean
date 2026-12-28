/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.StrictConvexity.AffineRatioEstimate
public import MongeAmpere.StrictConvexity.LocalizationOfRatioEstimate

/-!
# Proof of Theorem 1 (`thm:1`)

Proof of the public statement `MongeAmpere.extremePoints_zeroSet_eq_empty` (stated in
`MongeAmpere/Statements/StrictConvexity/ExtremePointsZeroSetEqEmpty.lean`). It combines Lemma K
(`exists_affineRatioEstimate`) with the conditional assembly of Steps 1-4
(`extremePoints_zeroSet_eq_empty_of_affineRatioEstimate`).
-/

public section

namespace MongeAmpere

open Topology Set

/-- Theorem 1 (`thm:1`; Caffarelli 1990), proved as publicly stated: the zero set
of a nonnegative convex viscosity solution of `lam₁ ≤ det D²u ≤ lam₂` on a convex domain is a
single point or has no extreme points. -/
theorem Proofs.extremePoints_zeroSet_eq_empty {n : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam₁ lam₂ : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_conv : Convex ℝ Ω)
    (hu_conv : ConvexOn ℝ Ω u) (hu_nonneg : ∀ x ∈ Ω, 0 ≤ u x)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hu_ge : DetHessianGE Ω u lam₁) (hu_le : DetHessianLE Ω u lam₂)
    (hZ : ∀ x, {x ∈ Ω | u x = 0} ≠ {x}) :
    {x ∈ Ω | u x = 0}.extremePoints ℝ = ∅ := by
  obtain ⟨C, hC, hK⟩ := exists_affineRatioEstimate (n := n) hlam₁ hlam₂
  exact extremePoints_zeroSet_eq_empty_of_affineRatioEstimate (betaN_pos n) hC hK
    hΩ_open hΩ_ne hΩ_conv hu_conv hu_nonneg hlam₁ hlam₂ hu_ge hu_le hZ

end MongeAmpere

end
