/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorC1Alpha.SubgradientImage
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Module

/-!
# Subgradient images on open convex domains

The image is taken over contact points in the domain. Restriction to an open
subdomain preserves the supporting slopes at its points.
-/

public section

namespace MongeAmpere

open Set
open scoped InnerProductSpace

variable {n : ℕ} {D U E F : Set (Space n)} {u : Space n → ℝ}

/-- Enlarging the set of contact points enlarges its subgradient image. -/
theorem subgradientImage_mono (hEF : E ⊆ F) :
    subgradientImage D u E ⊆ subgradientImage D u F := by
  rintro p ⟨x, ⟨hxE, hxD⟩, hp⟩
  exact ⟨x, ⟨hEF hxE, hxD⟩, hp⟩

@[simp]
theorem subgradientImage_empty : subgradientImage D u ∅ = ∅ := by
  ext p
  simp [subgradientImage]

/-- Taking the subgradient image commutes with arbitrary indexed unions. -/
theorem subgradientImage_iUnion {ι : Type*} (s : ι → Set (Space n)) :
    subgradientImage D u (⋃ i, s i) = ⋃ i, subgradientImage D u (s i) := by
  ext p
  constructor
  · rintro ⟨x, ⟨hx, hxD⟩, hp⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, x, ⟨hi, hxD⟩, hp⟩
  · intro hp
    obtain ⟨i, x, ⟨hx, hxD⟩, hs⟩ := mem_iUnion.mp hp
    exact ⟨x, ⟨mem_iUnion.mpr ⟨i, hx⟩, hxD⟩, hs⟩

/-- A supporting slope on an open neighborhood of the contact point is
supporting on the entire convex domain. -/
theorem support_on_domain_of_support_on_open (hu : ConvexOn ℝ D u)
    (hU : IsOpen U) (hUD : U ⊆ D) {x p : Space n} (hx : x ∈ U)
    (hp : ∀ z ∈ U, u x + ⟪p, z - x⟫_ℝ ≤ u z) :
    ∀ z ∈ D, u x + ⟪p, z - x⟫_ℝ ≤ u z := by
  intro z hz
  have hxclosure : x ∈ closure (openSegment ℝ x z) :=
    segment_subset_closure_openSegment (left_mem_segment ℝ x z)
  obtain ⟨y, hyU, hy⟩ := mem_closure_iff.mp hxclosure U hU hx
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
  have hconv := hu.2 (hUD hx) hz ha.le hb.le hab
  have hsupp := hp _ hyU
  have ha_eq : a = 1 - b := by linarith
  have hdiff : a • x + b • z - x = b • (z - x) := by
    rw [ha_eq]
    module
  rw [hdiff, inner_smul_right] at hsupp
  have hbound := hsupp.trans hconv
  simp only [smul_eq_mul, ha_eq] at hbound
  have hmul : b * (u x + ⟪p, z - x⟫_ℝ) ≤ b * u z := by
    linarith only [hbound]
  exact (mul_le_mul_iff_right₀ hb).mp hmul

/-- Restriction to an open subdomain preserves the subgradient image of
every set of contact points contained in that subdomain. -/
theorem subgradientImage_restrict (hu : ConvexOn ℝ D u)
    (hU : IsOpen U) (hUD : U ⊆ D) (hEU : E ⊆ U) :
    subgradientImage U u E = subgradientImage D u E := by
  ext p
  constructor
  · rintro ⟨x, ⟨hxE, hxU⟩, hp⟩
    exact ⟨x, ⟨hxE, hUD hxU⟩, support_on_domain_of_support_on_open hu hU hUD hxU hp⟩
  · rintro ⟨x, ⟨hxE, _⟩, hp⟩
    exact ⟨x, ⟨hxE, hEU hxE⟩, fun z hz ↦ hp z (hUD hz)⟩

/-- Subtracting an affine function translates every subgradient slope by
the negative of its linear part. -/
theorem subgradientImage_sub_affine (q : Space n) (c : ℝ) :
    subgradientImage D (fun x ↦ u x - (⟪q, x⟫_ℝ + c)) E =
      (fun p ↦ p - q) '' subgradientImage D u E := by
  ext p
  constructor
  · rintro ⟨x, hx, hp⟩
    refine ⟨p + q, ⟨x, hx, ?_⟩, add_sub_cancel_right p q⟩
    intro z hz
    have hs := hp z hz
    dsimp only at hs
    rw [inner_add_left, inner_sub_right q]
    linarith
  · rintro ⟨p, ⟨x, hx, hp⟩, rfl⟩
    refine ⟨x, hx, fun z hz ↦ ?_⟩
    have hs := hp z hz
    dsimp only
    rw [inner_sub_left, inner_sub_right q]
    linarith

/-- Testing the support in the slope direction bounds its norm by the
one-sided oscillation on a ball divided by the ball radius. -/
theorem norm_support_le_div_of_closedBall {x p : Space n} {r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) (hball : Metric.closedBall x r ⊆ D)
    (hupper : ∀ z ∈ Metric.closedBall x r, u z - u x ≤ M)
    (hp : ∀ z ∈ D, u x + ⟪p, z - x⟫_ℝ ≤ u z) : ‖p‖ ≤ M / r := by
  by_cases hp0 : p = 0
  · simpa [hp0] using div_nonneg hM hr.le
  have hnorm : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  let v := (r / ‖p‖) • p
  have hv : ‖v‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hnorm.le),
      div_mul_cancel₀ _ hnorm.ne']
  have hz : x + v ∈ Metric.closedBall x r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hv]
  have hinner : ⟪p, (x + v) - x⟫_ℝ = r * ‖p‖ := by
    rw [add_sub_cancel_left]
    dsimp only [v]
    rw [inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
      div_mul_cancel₀ _ hnorm.ne']
  have hs := hp (x + v) (hball hz)
  rw [hinner] at hs
  apply (le_div_iff₀ hr).2
  linarith [hupper (x + v) hz]

/-- At a differentiability point of an open domain, a supporting slope
equals the gradient, by applying the local minimum condition to the tilt. -/
theorem eq_gradient_of_support {x p : Space n}
    (hD : IsOpen D) (hx : x ∈ D) (hd : DifferentiableAt ℝ u x)
    (hp : ∀ z ∈ D, u x + ⟪p, z - x⟫_ℝ ≤ u z) : p = gradient u x := by
  let L := InnerProductSpace.toDual ℝ (Space n) p
  have hmin : IsMinOn (fun z ↦ u z - L z) D x := by
    intro z hz
    have hs := hp z hz
    rw [inner_sub_right] at hs
    change u x - ⟪p, x⟫_ℝ ≤ u z - ⟪p, z⟫_ℝ
    linarith
  have hlocal := hmin.isLocalMin (hD.mem_nhds hx)
  have hzero := hlocal.fderiv_eq_zero
  change fderiv ℝ (u - ⇑L) x = 0 at hzero
  rw [(hd.hasFDerivAt.sub L.hasFDerivAt).fderiv] at hzero
  apply (InnerProductSpace.toDual ℝ (Space n)).injective
  rw [toDual_gradient]
  exact (sub_eq_zero.mp hzero).symm

end MongeAmpere
