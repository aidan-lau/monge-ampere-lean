/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorC1Alpha.IsAlexandrovMeasure
public import MongeAmpere.AlexandrovMeasure.SubgradientImage
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Uniqueness, restriction, and local finiteness of Alexandrov measures
-/

public section

namespace MongeAmpere

open MeasureTheory Set
open scoped ENNReal

variable {n : ℕ} {D U : Set (Space n)} {u : Space n → ℝ}

/-- The subgradient image formula determines the measure uniquely on Borel sets. -/
theorem alexandrovMeasure_unique {μ ν : Measure (Space n)}
    (hμ : IsAlexandrovMeasure D u μ) (hν : IsAlexandrovMeasure D u ν) : μ = ν :=
  Measure.ext fun E hE ↦ (hμ E hE).trans (hν E hE).symm

/-- Restricting the Alexandrov measure agrees with taking subgradients
relative to the open subdomain. -/
theorem IsAlexandrovMeasure.restrict {μ : Measure (Space n)}
    (hμ : IsAlexandrovMeasure D u μ) (hu : ConvexOn ℝ D u)
    (hU : IsOpen U) (hUD : U ⊆ D) : IsAlexandrovMeasure U u (μ.restrict U) := by
  intro E hE
  rw [Measure.restrict_apply hE, hμ (E ∩ U) (hE.inter hU.measurableSet),
    ← subgradientImage_restrict hu hU hUD inter_subset_right]
  congr 1
  ext p
  constructor
  · rintro ⟨x, ⟨⟨hxE, _⟩, hxU⟩, hp⟩
    exact ⟨x, ⟨hxE, hxU⟩, hp⟩
  · rintro ⟨x, ⟨hxE, hxU⟩, hp⟩
    exact ⟨x, ⟨⟨hxE, hxU⟩, hxU⟩, hp⟩

/-- Slopes over a compact subset of the domain lie in a common bounded ball.
A compact thickening supplies both the test radius and an oscillation bound. -/
theorem subgradientImage_subset_closedBall_of_isCompact {K : Set (Space n)}
    (hD : IsOpen D) (hu : ConvexOn ℝ D u) (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ R : ℝ, subgradientImage D u K ⊆ Metric.closedBall 0 R := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, by simp⟩
  obtain ⟨r, hr, hthick⟩ := hK.exists_cthickening_subset_open hD hKD
  have hKthick : K ⊆ Metric.cthickening r K := Metric.self_subset_cthickening K
  have hne := hKne.mono hKthick
  have hcont := (hu.continuousOn hD).mono hthick
  obtain ⟨xmin, hxmin, hmin⟩ := hK.cthickening.exists_isMinOn hne hcont
  obtain ⟨xmax, _, hmax⟩ := hK.cthickening.exists_isMaxOn hne hcont
  refine ⟨(u xmax - u xmin) / r, ?_⟩
  rintro p ⟨x, ⟨hxK, _⟩, hp⟩
  have hball := Metric.closedBall_subset_cthickening hxK r
  rw [Metric.mem_closedBall, dist_zero_right]
  refine norm_support_le_div_of_closedBall hr (sub_nonneg.mpr (hmax hxmin))
    (hball.trans hthick) (fun z hz ↦ ?_) hp
  exact sub_le_sub (hmax (hball hz)) (hmin (hKthick hxK))

/-- The subgradient-image formula is finite on compact subsets of the
open convex domain, even before the associated measure is constructed. -/
theorem volume_subgradientImage_lt_top_of_isCompact {K : Set (Space n)}
    (hD : IsOpen D) (hu : ConvexOn ℝ D u) (hK : IsCompact K) (hKD : K ⊆ D) :
    volume (subgradientImage D u K) < ∞ := by
  obtain ⟨R, hR⟩ := subgradientImage_subset_closedBall_of_isCompact hD hu hK hKD
  exact (measure_mono hR).trans_lt measure_closedBall_lt_top

end MongeAmpere
