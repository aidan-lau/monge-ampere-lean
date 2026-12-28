/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.WithDensity
public import MongeAmpere.Defs.SubdifferentialImage
public import MongeAmpere.StrictConvexity.Applications.ContactSetAlternativeOfMeasureBounds

/-!
# Proof of `MongeAmpere.contactSet_eq_singleton_or_exposedPoints_eq_empty`

Exports `MongeAmpere.Proofs.contactSet_eq_singleton_or_exposedPoints_eq_empty`, the proof of the
public theorem `MongeAmpere.contactSet_eq_singleton_or_exposedPoints_eq_empty`.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Matrix

namespace MongeAmpere.Proofs

/-- Figalli, Theorem 4.10 (Caffarelli's localization theorem), proved from the `MongeAmpere`
library (`ContactSetLocalization.contact_set_alternative`). -/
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
  ContactSetLocalization.contact_set_alternative hΩ_open hΩ_bdd hΩ_convex hlam hlamΛ hu hMA hx₀ ℓ hℓ_le
    hℓ_eq

end MongeAmpere.Proofs

end
