/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.AlexandrovMeasure.SubgradientImage
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Compact-domain conjugates

The compact conjugate has a maximizer at every slope and is differentiable
almost everywhere. At differentiability points its gradient is the unique
maximizer.
-/

public section

namespace MongeAmpere

open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal

variable {n : ℕ} {K : Set (Space n)} {u : Space n → ℝ}

/-- The supremum of the affine functions indexed by the points of the compact domain. -/
noncomputable def compactConjugate (K : Set (Space n)) (u : Space n → ℝ)
    (p : Space n) : ℝ :=
  sSup ((fun x ↦ ⟪p, x⟫_ℝ - u x) '' K)

private theorem compactConjugate_eq_of_isMaxOn {p x : Space n} (hx : x ∈ K)
    (hmax : IsMaxOn (fun y ↦ ⟪p, y⟫_ℝ - u y) K x) :
    compactConjugate K u p = ⟪p, x⟫_ℝ - u x := by
  exact IsGreatest.csSup_eq ⟨mem_image_of_mem _ hx, forall_mem_image.mpr hmax⟩

theorem exists_isMaxOn_compactConjugate (hK : IsCompact K) (hne : K.Nonempty)
    (hu : ContinuousOn u K) (p : Space n) :
    ∃ x ∈ K, IsMaxOn (fun y ↦ ⟪p, y⟫_ℝ - u y) K x :=
  hK.exists_isMaxOn hne ((continuous_const.inner continuous_id).continuousOn.sub hu)

private theorem le_compactConjugate (hK : IsCompact K) (hu : ContinuousOn u K)
    {p x : Space n} (hx : x ∈ K) : ⟪p, x⟫_ℝ - u x ≤ compactConjugate K u p := by
  obtain ⟨y, hy, hmax⟩ := exists_isMaxOn_compactConjugate hK ⟨x, hx⟩ hu p
  rw [compactConjugate_eq_of_isMaxOn hy hmax]
  exact hmax hx

private theorem compactConjugate_sub_le (hK : IsCompact K) (hne : K.Nonempty)
    (hu : ContinuousOn u K) {R : ℝ} (hR : ∀ x ∈ K, ‖x‖ ≤ R)
    (p q : Space n) : compactConjugate K u p - compactConjugate K u q ≤ R * ‖p - q‖ := by
  obtain ⟨x, hx, hmax⟩ := exists_isMaxOn_compactConjugate hK hne hu p
  rw [compactConjugate_eq_of_isMaxOn hx hmax]
  calc
    ⟪p, x⟫_ℝ - u x - compactConjugate K u q ≤ ⟪p - q, x⟫_ℝ := by
      rw [inner_sub_left]
      linarith [le_compactConjugate hK hu (p := q) hx]
    _ ≤ ‖p - q‖ * ‖x‖ := real_inner_le_norm _ _
    _ ≤ R * ‖p - q‖ := by
      rw [mul_comm R]
      exact mul_le_mul_of_nonneg_left (hR x hx) (norm_nonneg _)

theorem lipschitzWith_compactConjugate (hK : IsCompact K) (hne : K.Nonempty)
    (hu : ContinuousOn u K) {R : ℝ≥0} (hR : ∀ x ∈ K, ‖x‖ ≤ R) :
    LipschitzWith R (compactConjugate K u) := by
  refine lipschitzWith_iff_norm_sub_le.mpr fun p q ↦ ?_
  rw [Real.norm_eq_abs, abs_sub_le_iff]
  exact ⟨compactConjugate_sub_le hK hne hu hR p q,
    by simpa only [norm_sub_rev] using compactConjugate_sub_le hK hne hu hR q p⟩

/-- Any maximizer is the gradient of the conjugate at a differentiability slope. -/
theorem eq_gradient_compactConjugate_of_isMaxOn (hK : IsCompact K)
    (hu : ContinuousOn u K) {p x : Space n} (hx : x ∈ K)
    (hmax : IsMaxOn (fun y ↦ ⟪p, y⟫_ℝ - u y) K x)
    (hd : DifferentiableAt ℝ (compactConjugate K u) p) :
    x = gradient (compactConjugate K u) p := by
  apply eq_gradient_of_support isOpen_univ (mem_univ p) hd
  intro q _
  rw [compactConjugate_eq_of_isMaxOn hx hmax, inner_sub_right]
  rw [real_inner_comm q x, real_inner_comm p x]
  linarith [le_compactConjugate hK hu (p := q) hx]

theorem ae_differentiableAt_compactConjugate (hK : IsCompact K)
    (hne : K.Nonempty) (hu : ContinuousOn u K) :
    ∀ᵐ p ∂volume, DifferentiableAt ℝ (compactConjugate K u) p := by
  obtain ⟨x₀, _, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
  let R : ℝ≥0 := ⟨‖x₀‖, norm_nonneg _⟩
  have hlip : LipschitzWith R (compactConjugate K u) :=
    lipschitzWith_compactConjugate hK hne hu fun x hx ↦ hmax hx
  exact hlip.ae_differentiableAt

/-- Rademacher's theorem makes the maximizing contact unique almost everywhere. -/
theorem ae_existsUnique_compactConjugate_maximizer (hK : IsCompact K)
    (hne : K.Nonempty) (hu : ContinuousOn u K) :
    ∀ᵐ p ∂volume, ∃! x, x ∈ K ∧ IsMaxOn (fun y ↦ ⟪p, y⟫_ℝ - u y) K x := by
  filter_upwards [ae_differentiableAt_compactConjugate hK hne hu] with p hd
  obtain ⟨x, hx, hxm⟩ := exists_isMaxOn_compactConjugate hK hne hu p
  refine ⟨x, ⟨hx, hxm⟩, ?_⟩
  rintro y ⟨hy, hym⟩
  exact (eq_gradient_compactConjugate_of_isMaxOn hK hu hy hym hd).trans
    (eq_gradient_compactConjugate_of_isMaxOn hK hu hx hxm hd).symm

theorem isMaxOn_of_support {D : Set (Space n)} (hKD : K ⊆ D)
    {p x : Space n} (hp : ∀ z ∈ D, u x + ⟪p, z - x⟫_ℝ ≤ u z) :
    IsMaxOn (fun y ↦ ⟪p, y⟫_ℝ - u y) K x := by
  intro y hy
  have hs := hp y (hKD hy)
  rw [inner_sub_right] at hs
  change ⟪p, y⟫_ℝ - u y ≤ ⟪p, x⟫_ℝ - u x
  linarith

/-- The subgradient image of the contacts in the interior of a compact
test set is almost everywhere an inverse image under its conjugate gradient. -/
theorem subgradientImage_inter_interior_ae_eq {D E : Set (Space n)}
    (hu : ConvexOn ℝ D u) (hK : IsCompact K) (hne : K.Nonempty)
    (hKD : K ⊆ D) (hcont : ContinuousOn u K) :
    subgradientImage D u (E ∩ interior K) =ᵐ[volume]
      (gradient (compactConjugate K u)) ⁻¹' (E ∩ interior K) := by
  filter_upwards [ae_differentiableAt_compactConjugate hK hne hcont] with p hd
  change (p ∈ subgradientImage D u (E ∩ interior K)) ↔
    gradient (compactConjugate K u) p ∈ E ∩ interior K
  constructor
  · rintro ⟨x, ⟨hx, _⟩, hs⟩
    have hmax := isMaxOn_of_support hKD hs
    rwa [← eq_gradient_compactConjugate_of_isMaxOn hK hcont (interior_subset hx.2) hmax hd]
  · intro hg
    obtain ⟨x, hx, hmax⟩ := exists_isMaxOn_compactConjugate hK hne hcont p
    have hxg := eq_gradient_compactConjugate_of_isMaxOn hK hcont hx hmax hd
    rw [← hxg] at hg
    refine ⟨x, ⟨hg, hKD hx⟩, ?_⟩
    apply support_on_domain_of_support_on_open hu isOpen_interior
      (interior_subset.trans hKD) hg.2
    intro z hz
    have hh : ⟪p, z⟫_ℝ - u z ≤ ⟪p, x⟫_ℝ - u x := hmax (interior_subset hz)
    rw [inner_sub_right]
    linarith

/-- A Borel contact set restricted to the interior of a compact test set
has a Lebesgue-measurable subgradient image. -/
theorem nullMeasurableSet_subgradientImage_inter_interior {D E : Set (Space n)}
    (hu : ConvexOn ℝ D u) (hK : IsCompact K) (hne : K.Nonempty)
    (hKD : K ⊆ D) (hcont : ContinuousOn u K) (hE : MeasurableSet E) :
    NullMeasurableSet (subgradientImage D u (E ∩ interior K)) volume := by
  have hg : Measurable (gradient (compactConjugate K u)) :=
    (InnerProductSpace.toDual ℝ (Space n)).symm.continuous.measurable.comp
      (measurable_fderiv ℝ (compactConjugate K u))
  exact (hg (hE.inter isOpen_interior.measurableSet)).nullMeasurableSet.congr
    (subgradientImage_inter_interior_ae_eq hu hK hne hKD hcont).symm

end MongeAmpere
