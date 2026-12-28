/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Compat.Measure
public import MongeAmpere.Statements.InteriorC1Alpha.ExistsUniqueAlexandrovMeasure
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Bridge B4 (density form): two-sided set bounds give a bounded density

For `u` convex on the open nonempty set `Ω` with `lam |A| ≤ |∂u(A)| ≤ Λ |A|` for Borel `A ⊆ Ω`
(the hypothesis of `contactSet_eq_singleton_or_exposedPoints_eq_empty`), the library's Alexandrov
measure of `u` is `(vol|Ω).withDensity f` with `lam ≤ f ≤ Λ` a.e. on `Ω` (Radon–Nikodym), which is
the hypothesis of `exists_holderOnWith_gradient_of_density_bounds`: `exists_density_of_set_bounds`.
-/

public section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace MongeAmpere.Compat

variable {d : ℕ}

/-- B4, density form: two-sided Alexandrov set bounds give a measurable density `f` with
`lam ≤ f ≤ Λ` a.e. on `Ω` such that `(vol|Ω).withDensity f` is the library's Alexandrov measure
of `u` on `Ω`. -/
theorem exists_density_of_set_bounds [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : IsOpen Ω) (hΩne : Ω.Nonempty) (hu : ConvexOn ℝ Ω u)
    {lam Λ : ℝ}
    (hMA : ∀ A ⊆ Ω, MeasurableSet A →
      ENNReal.ofReal lam * volume A ≤ volume (subdifferentialImage Ω u A) ∧
        volume (subdifferentialImage Ω u A) ≤ ENNReal.ofReal Λ * volume A) :
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞, Measurable f ∧
      (∀ᵐ x ∂volume.restrict Ω, ENNReal.ofReal lam ≤ f x ∧ f x ≤ ENNReal.ofReal Λ) ∧
      MongeAmpere.IsAlexandrovMeasure Ω u ((volume.restrict Ω).withDensity f) := by
  obtain ⟨μ, ⟨hμ, -⟩, -⟩ := MongeAmpere.existsUnique_alexandrovMeasure hΩ hΩne hu
  set ν : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Ω with hν
  have hμE : ∀ E, MeasurableSet E → μ E = volume (subdifferentialImage Ω u (E ∩ Ω)) := by
    intro E hE
    rw [hμ E hE, subgradientImage_eq_subdifferentialImage_inter]
  have hνE : ∀ E, MeasurableSet E → ν E = volume (E ∩ Ω) := fun E hE =>
    Measure.restrict_apply hE
  have hsm : ∀ s, (Λ.toNNReal • ν) s = ENNReal.ofReal Λ * ν s := fun s => by
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
    rfl
  have hle : μ ≤ Λ.toNNReal • ν := by
    refine Measure.le_iff.2 fun s hs => ?_
    rw [hsm, hμE s hs, hνE s hs]
    exact (hMA _ inter_subset_right (hs.inter hΩ.measurableSet)).2
  have hge : ∀ s, MeasurableSet s → ENNReal.ofReal lam * ν s ≤ μ s := by
    intro s hs
    rw [hμE s hs, hνE s hs]
    exact (hMA _ inter_subset_right (hs.inter hΩ.measurableSet)).1
  have hac : μ ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => le_antisymm ?_ bot_le
    calc μ s ≤ (Λ.toNNReal • ν) s := hle s
      _ = 0 := by rw [hsm, h0, mul_zero]
  have : SigmaFinite μ := Measure.sigmaFinite_of_le (Λ.toNNReal • ν) hle
  have hwd : ν.withDensity (μ.rnDeriv ν) = μ := Measure.withDensity_rnDeriv_eq μ ν hac
  have hint : ∀ s, MeasurableSet s → ∫⁻ x in s, μ.rnDeriv ν x ∂ν = μ s := by
    intro s hs
    rw [← withDensity_apply _ hs, hwd]
  refine ⟨μ.rnDeriv ν, Measure.measurable_rnDeriv μ ν, ?_, ?_⟩
  · have h1 : (fun _ => ENNReal.ofReal lam) ≤ᵐ[ν] μ.rnDeriv ν := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun s hs _ => ?_
      rw [setLIntegral_const, hint s hs]
      exact hge s hs
    have h2 : μ.rnDeriv ν ≤ᵐ[ν] fun _ => ENNReal.ofReal Λ := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv μ ν)
        fun s hs _ => ?_
      rw [setLIntegral_const, hint s hs]
      have := hle s
      rwa [hsm] at this
    filter_upwards [h1, h2] with x hx1 hx2
    exact ⟨hx1, hx2⟩
  · rw [hwd]
    exact hμ

end MongeAmpere.Compat

end
