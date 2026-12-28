/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.AlexandrovMeasure.SupportingSlope
public import MongeAmpere.Statements.InteriorC1Alpha.HasContactSetAlternative
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Tactic.Module

/-!
# Contact-set contradiction for a limiting cone
-/

public section

namespace MongeAmpere

open Set
open scoped InnerProductSpace

variable {n : ℕ} {D : Set (Space n)} {u : Space n → ℝ}

/-- Under the contact-set alternative a nonempty compact set of global
minimizers of value zero must be a singleton. -/
theorem zeroSet_eq_singleton_of_contactAlternative {x : Space n} (hx : x ∈ D)
    (hux : u x = 0) (hu₀ : ∀ y ∈ D, 0 ≤ u y)
    (hK : IsCompact {y ∈ D | u y = 0}) (hcontact : HasContactSetAlternative D u) :
    {y ∈ D | u y = 0} = {x} := by
  rcases hcontact (AffineMap.const ℝ (Space n) (0 : ℝ)) x hx hu₀ hux with heq | hempty
  · exact heq
  · obtain ⟨z, hz⟩ := hK.extremePoints_nonempty ⟨x, hx, hux⟩
    change {y ∈ D | u y = 0}.extremePoints ℝ = ∅ at hempty
    rw [hempty] at hz
    exact (notMem_empty z hz).elim

/-- A limiting cone cannot agree with the linear ray bound at half the
radius when its minimum is interior and its zero set is compact. -/
theorem no_half_ray_equality_of_contactAlternative
    (hD : IsOpen D) (hu : ConvexOn ℝ D u)
    (hu₀ : ∀ y ∈ D, 0 ≤ u y) (hK : IsCompact {y ∈ D | u y = 0})
    (hcontact : HasContactSetAlternative D u)
    {x e : Space n} {R : ℝ} (hx : x ∈ D) (hux : u x = 0)
    (he : ‖e‖ = 1) (hR : 0 < R)
    (hray : ∀ t ∈ Ico (0 : ℝ) R, x + t • e ∈ D ∧ u (x + t • e) ≤ t / R) :
    u (x + (R / 2) • e) < 1 / 2 := by
  have hm := hray (R / 2) ⟨by positivity, by linarith⟩
  have hhalf : R / 2 / R = (1 / 2 : ℝ) := by field_simp [hR.ne']
  rw [hhalf] at hm
  refine lt_of_le_of_ne hm.2 fun heq ↦ ?_
  let m := x + (R / 2) • e
  change u m = (1 / 2 : ℝ) at heq
  have hmD : m ∈ D := hm.1
  obtain ⟨p, hp⟩ := exists_supportingSlope hD hu hmD
  have hinner (t : ℝ) : ⟪p, x + t • e - m⟫_ℝ = (t - R / 2) * ⟪p, e⟫_ℝ := by
    have ht : x + t • e - m = (t - R / 2) • e := by dsimp [m]; module
    rw [ht, inner_smul_right]
  have hslope : ⟪p, e⟫_ℝ = R⁻¹ := by
    have hl : 1 / 2 + (0 - R / 2) * ⟪p, e⟫_ℝ ≤ (0 : ℝ) := by
      have hh := hp (x + (0 : ℝ) • e) (by simpa using hx)
      rw [hinner 0, heq] at hh
      simpa [hux] using hh
    have ht := hray (3 * R / 4) ⟨by positivity, by linarith⟩
    have hh := (hp _ ht.1).trans ht.2
    have hthree : 3 * R / 4 / R = (3 / 4 : ℝ) := by field_simp [hR.ne']
    rw [hinner, heq, hthree] at hh
    have hRinv : R * R⁻¹ = 1 := mul_inv_cancel₀ hR.ne'
    apply le_antisymm
    · apply le_of_mul_le_mul_left _ hR
      nlinarith only [hh, hRinv]
    · apply le_of_mul_le_mul_left _ hR
      nlinarith only [hl, hRinv]
  let L : Space n →ᵃ[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ (Space n) p).toLinearMap.toAffineMap +
      AffineMap.const ℝ (Space n) (u m - ⟪p, m⟫_ℝ)
  have hL (z : Space n) : L z = u m + ⟪p, z - m⟫_ℝ := by
    change ⟪p, z⟫_ℝ + (u m - ⟪p, m⟫_ℝ) = _
    rw [inner_sub_right]
    ring
  have hLx : L x = 0 := by
    have h := hinner 0
    simp only [zero_smul, add_zero] at h
    rw [hL, h, hslope, heq]
    field_simp [hR.ne'] <;> ring
  have hLm : L m = u m := by rw [hL, sub_self, inner_zero_right, add_zero]
  have hxcontact : u x = L x := hux.trans hLx.symm
  let Z := {z ∈ D | u z = L z}
  have hxZ : x ∈ Z := ⟨hx, hxcontact⟩
  have hmZ : m ∈ Z := ⟨hmD, hLm.symm⟩
  have hmne : m ≠ x := by
    intro hh
    have hz : (R / 2) • e = 0 := by simpa [m] using congrArg (fun z ↦ z - x) hh
    have hh' := congrArg norm hz
    simp [norm_smul, he, abs_of_pos hR] at hh'
    linarith
  have hmin := zeroSet_eq_singleton_of_contactAlternative hx hux hu₀ hK hcontact
  have hxext : x ∈ Z.extremePoints ℝ := by
    refine mem_extremePoints_iff_left.2 ⟨hxZ, ?_⟩
    rintro z hz w hw ⟨a, b, ha, hb, hab, heqcomb⟩
    have hz0 : 0 ≤ L z := hz.2 ▸ hu₀ z hz.1
    have hw0 : 0 ≤ L w := hw.2 ▸ hu₀ w hw.1
    have hLf (y : Space n) : L y = L.linear y + L 0 := by simpa using L.map_vadd 0 y
    have hcomb : L x = a * L z + b * L w := by
      calc
        L x = L (a • z + b • w) := congrArg L heqcomb.symm
        _ = a * L z + b * L w := by
          rw [hLf (a • z + b • w), hLf z, hLf w, map_add, map_smul, map_smul]
          simp only [smul_eq_mul]
          have hb_eq : b = 1 - a := by linarith
          rw [hb_eq]
          ring
    have hzux : u z = 0 := by
      rw [hLx] at hcomb
      have hterm : 0 ≤ b * L w := mul_nonneg hb.le hw0
      have hzero : L z = 0 := by nlinarith only [ha, hz0, hterm, hcomb]
      exact hz.2.trans hzero
    have hzz : z ∈ {y ∈ D | u y = 0} := ⟨hz.1, hzux⟩
    rwa [hmin, mem_singleton_iff] at hzz
  have ha := hcontact L x hx (fun z hz ↦ hL z ▸ hp z hz) hxcontact
  change Z = {x} ∨ Z.extremePoints ℝ = ∅ at ha
  rcases ha with heqZ | hempty
  · rw [heqZ, mem_singleton_iff] at hmZ
    exact hmne hmZ
  · rw [hempty] at hxext
    exact notMem_empty x hxext

end MongeAmpere
