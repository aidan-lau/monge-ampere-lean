/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorC1Alpha.SubgradientImage
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Affine transport of supporting slopes

The inverse adjoint is the transformation of slopes under a change of
horizontal coordinates.
-/

public section

namespace MongeAmpere

open Set MeasureTheory
open scoped ENNReal InnerProductSpace

variable {n : ℕ} {D E : Set (Space n)} {u : Space n → ℝ}

/-- The subgradient image under horizontal affine coordinates and positive
vertical rescaling is the image under the scaled inverse adjoint. -/
theorem subgradientImage_affine_transport (B : Space n ≃L[ℝ] Space n)
    (b : Space n) {a : ℝ} (ha : 0 < a) :
    subgradientImage ((fun x ↦ B x + b) '' D)
      (fun y ↦ a * u (B.symm (y - b))) ((fun x ↦ B x + b) '' E) =
    (fun p ↦ a • (B.symm : Space n →L[ℝ] Space n).adjoint p) '' subgradientImage D u E := by
  let C : Space n →L[ℝ] Space n := B
  let F : Space n →L[ℝ] Space n := B.symm
  have hcoord (x : Space n) : B.symm (B x + b - b) = x := by simp
  have hdiff (z x : Space n) : (B z + b) - (B x + b) = B (z - x) := by
    rw [map_sub]
    abel
  have hinv (p : Space n) : F.adjoint (C.adjoint p) = p := by
    apply ext_inner_right ℝ
    intro x
    rw [F.adjoint_inner_left, C.adjoint_inner_left]
    change ⟪p, B (B.symm x)⟫_ℝ = _
    rw [B.apply_symm_apply]
  have hpair (p z : Space n) : ⟪F.adjoint p, B z⟫_ℝ = ⟪p, z⟫_ℝ := by
    rw [F.adjoint_inner_left]
    change ⟪p, B.symm (B z)⟫_ℝ = _
    rw [B.symm_apply_apply]
  ext p
  constructor
  · rintro ⟨y, ⟨⟨x, hxE, rfl⟩, hxD'⟩, hs⟩
    obtain ⟨x', hx'D, heq⟩ := hxD'
    have hxx : x' = x := B.injective (add_right_cancel heq)
    refine ⟨a⁻¹ • C.adjoint p, ⟨x, ⟨hxE, hxx ▸ hx'D⟩, ?_⟩, ?_⟩
    · intro z hz
      have hz' : B z + b ∈ (fun x ↦ B x + b) '' D := mem_image_of_mem _ hz
      have h := hs _ hz'
      simp only [hcoord, hdiff] at h
      rw [real_inner_smul_left, C.adjoint_inner_left]
      change u x + a⁻¹ * ⟪p, B (z - x)⟫_ℝ ≤ u z
      apply (mul_le_mul_iff_right₀ ha).mp
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
      exact h
    · change a • F.adjoint (a⁻¹ • C.adjoint p) = p
      rw [map_smul, hinv, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  · rintro ⟨p, ⟨x, ⟨hxE, hxD⟩, hsup⟩, rfl⟩
    refine ⟨B x + b, ⟨mem_image_of_mem _ hxE, mem_image_of_mem _ hxD⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [hcoord, hcoord, hdiff, real_inner_smul_left]
    change a * u x + a * ⟪F.adjoint p, B (z - x)⟫_ℝ ≤ a * u z
    rw [hpair, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hsup z hz) ha.le

/-- Affine changes multiply every subgradient-image volume by the same
Jacobian factor, expressed as the determinant of the transformed slope map. -/
theorem volume_subgradientImage_affine_transport (B : Space n ≃L[ℝ] Space n)
    (b : Space n) {a : ℝ} (ha : 0 < a) :
    volume (subgradientImage ((fun x ↦ B x + b) '' D)
      (fun y ↦ a * u (B.symm (y - b))) ((fun x ↦ B x + b) '' E)) =
    ENNReal.ofReal |LinearMap.det
      (a • (B.symm : Space n →L[ℝ] Space n).adjoint).toLinearMap| *
      volume (subgradientImage D u E) := by
  rw [subgradientImage_affine_transport B b ha]
  exact Measure.addHaar_image_continuousLinearMap (volume : Measure (Space n))
    (a • (B.symm : Space n →L[ℝ] Space n).adjoint) (subgradientImage D u E)

end MongeAmpere
