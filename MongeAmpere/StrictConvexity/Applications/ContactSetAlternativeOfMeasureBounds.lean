/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import MongeAmpere.Defs.SubdifferentialImage
public import MongeAmpere.Compat.DensityOfMeasureBounds
public import MongeAmpere.Statements.InteriorC1Alpha.ExistsHolderOnWithGradientOfDensityBounds
public import MongeAmpere.Statements.InteriorC1Alpha.HasContactSetAlternativeOfHasSectionDoubling

/-!
# Caffarelli's localization theorem (Figalli, Theorem 4.10) from the `MongeAmpere` library

Adapter for `contactSet_eq_singleton_or_exposedPoints_eq_empty`. For `d ≥ 1`: the set bounds give a
density in `[lam, Λ]` for the Alexandrov measure (`Compat.exists_density_of_set_bounds`), hence
section doubling (`exists_holderOnWith_gradient_of_density_bounds`), hence the contact-set
alternative (`hasContactSetAlternative_of_hasSectionDoubling`: the contact set is `{x₀}` or has no
extreme points); exposed points are extreme points. For `d = 0` the space is a point and the contact
set is `{x₀}`.

* `contact_set_alternative`: the statement of `contactSet_eq_singleton_or_exposedPoints_eq_empty`.
-/

public section

open MeasureTheory Set

namespace MongeAmpere.ContactSetLocalization

variable {d : ℕ}

/-- Figalli, Theorem 4.10 (Caffarelli's localization theorem), the statement of
`contactSet_eq_singleton_or_exposedPoints_eq_empty`. Boundedness and convexity of `Ω` are not used.
-/
theorem contact_set_alternative {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (_hΩ_bdd : Bornology.IsBounded Ω) (_hΩ_convex : Convex ℝ Ω)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ)
    (hu : ConvexOn ℝ Ω u)
    (hMA : ∀ A ⊆ Ω, MeasurableSet A →
      ENNReal.ofReal lam * volume A ≤ volume (subdifferentialImage Ω u A) ∧
        volume (subdifferentialImage Ω u A) ≤ ENNReal.ofReal Λ * volume A)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ Ω) (ℓ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    (hℓ_le : ∀ y ∈ Ω, ℓ y ≤ u y) (hℓ_eq : ℓ x₀ = u x₀) :
    (∃ z, {y | y ∈ Ω ∧ u y = ℓ y} = {z}) ∨
      Set.exposedPoints ℝ {y | y ∈ Ω ∧ u y = ℓ y} = ∅ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine Or.inl ⟨x₀, ?_⟩
    ext y
    have hy : y = x₀ := Subsingleton.elim _ _
    subst hy
    simp only [mem_ofPred_eq, mem_singleton_iff, iff_true]
    exact ⟨hx₀, hℓ_eq.symm⟩
  have : NeZero d := ⟨hd.ne'⟩
  have hne : Ω.Nonempty := ⟨x₀, hx₀⟩
  obtain ⟨f, hfm, hfb, hfA⟩ := Compat.exists_density_of_set_bounds hΩ_open hne hu hMA
  obtain ⟨β, -, hreg⟩ := MongeAmpere.exists_holderOnWith_gradient_of_density_bounds
      (n := d) hlam hlamΛ
  have hdbl := (hreg Ω u f hΩ_open hne hu hfm.aemeasurable hfb hfA).1
  have halt := MongeAmpere.hasContactSetAlternative_of_hasSectionDoubling hΩ_open hne hu hdbl ℓ x₀ hx₀ hℓ_le
    hℓ_eq.symm
  rcases halt with h | h
  · exact Or.inl ⟨x₀, h⟩
  · exact Or.inr (Set.eq_empty_of_subset_empty (h ▸ exposedPoints_subset_extremePoints))

end MongeAmpere.ContactSetLocalization

end
