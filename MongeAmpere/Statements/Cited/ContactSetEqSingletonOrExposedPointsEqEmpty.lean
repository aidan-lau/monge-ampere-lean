/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.WithDensity
public import MongeAmpere.Defs.SubdifferentialImage
public import MongeAmpere.Statements.Cited.Proofs.ContactSetEqSingletonOrExposedPointsEqEmpty

/-!
# Caffarelli's localization theorem

A. Figalli, *The Monge–Ampère Equation and Its Applications*, Theorem 4.10. Proved in this library:
the proof is `MongeAmpere.Proofs.contactSet_eq_singleton_or_exposedPoints_eq_empty`, in
`Statements/Cited/Proofs/ContactSetEqSingletonOrExposedPointsEqEmpty.lean`.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Matrix

namespace MongeAmpere

/-- Figalli, Theorem 4.10. Caffarelli's localization theorem: let `u` be a convex Aleksandrov
solution of `λ ≤ det D²u ≤ Λ` in a bounded open convex `Ω` (that is, `λ|A| ≤ |∂u(A)| ≤ Λ|A|` for
Borel `A ⊆ Ω`), and `ℓ` a supporting affine function of `u` at a point of `Ω`. Then the contact
set `{x ∈ Ω : u(x) = ℓ(x)}` is a single point or has no exposed points. -/
theorem contactSet_eq_singleton_or_exposedPoints_eq_empty {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_convex : Convex ℝ Ω)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ)
    (hu : ConvexOn ℝ Ω u)
    (hMA : ∀ A ⊆ Ω, MeasurableSet A →
      ENNReal.ofReal lam * volume A ≤ volume (subdifferentialImage Ω u A) ∧
        volume (subdifferentialImage Ω u A) ≤ ENNReal.ofReal Λ * volume A)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ Ω) (ℓ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    (hℓ_le : ∀ y ∈ Ω, ℓ y ≤ u y) (hℓ_eq : ℓ x₀ = u x₀) :
    (∃ z, {y | y ∈ Ω ∧ u y = ℓ y} = {z}) ∨
      Set.exposedPoints ℝ {y | y ∈ Ω ∧ u y = ℓ y} = ∅ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.contactSet_eq_singleton_or_exposedPoints_eq_empty hΩ_open hΩ_bdd hΩ_convex hlam hlamΛ hu hMA hx₀ ℓ hℓ_le hℓ_eq
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere

end
-- FROZEN_ANCHOR_SUFFIX_END
