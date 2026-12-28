/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Defs.MongeAmpereSection
public import MongeAmpere.Section.Basic
public import MongeAmpere.AlexandrovMeasure.MeasureOfContDiff
public import MongeAmpere.Viscosity.Alexandrov.RelativeSubdifferential
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Bridge B7 to the `MongeAmpere` library: sections and affine maps

* `sectionAffine V x t`: the affine function `ℓ(y) = V x + DV(x)(y - x) + t` as `→ᵃ[ℝ]`, and
  `mongeAmpereSection_eq_sectionAffine`: `S_t(V, x) = {y ∈ G | V y < ℓ y}`;
* `fderiv_apply_eq_inner_gradient`: `DV(x) v = ⟪∇V(x), v⟫`;
* `mongeAmpereSection_eq_sectionAt`, `mongeAmpereSection_eq_sectionOf`: our sections are the
  library's `sectionAt` and `sectionOf` (`w2p:def:section`);
* `AffineMap` and homotheties: `apply_homothety`, `image_homothety_image`.
-/

public section

open Set
open scoped InnerProductSpace Gradient

namespace MongeAmpere.Compat

variable {d : ℕ}

/-- B7: `DV(x) v = ⟪∇V(x), v⟫`. -/
theorem fderiv_apply_eq_inner_gradient (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) : fderiv ℝ V x v = ⟪∇ V x, v⟫_ℝ :=
  (inner_gradient_eq_fderiv x v).symm

/-- B7: the affine function `ℓ(y) = V x + DV(x)(y - x) + t` defining the section `S_t(V, x)`. -/
@[expose] noncomputable def sectionAffine (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
  (fderiv ℝ V x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ).toAffineMap +
    AffineMap.const ℝ (EuclideanSpace ℝ (Fin d)) (V x - fderiv ℝ V x x + t)

theorem sectionAffine_apply (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    sectionAffine V x t y = V x + fderiv ℝ V x (y - x) + t := by
  change fderiv ℝ V x y + (V x - fderiv ℝ V x x + t) = _
  rw [map_sub]
  ring

/-- B7: the linear part of `sectionAffine V x t` is `DV(x)`. -/
theorem sectionAffine_linear (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (t : ℝ) : (sectionAffine V x t).linear = (fderiv ℝ V x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) := by
  simp [sectionAffine]

/-- B7: `S_t(V, x) = {y ∈ G | V y < ℓ y}` with `ℓ = sectionAffine V x t`. -/
theorem mongeAmpereSection_eq_sectionAffine (G : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    mongeAmpereSection G V x t = {y | y ∈ G ∧ V y < sectionAffine V x t y} := by
  ext y
  simp only [mongeAmpereSection, sectionAffine_apply, mem_ofPred_eq]

/-- B7: our section is the library's `sectionAt` (`w2p:def:section`). -/
theorem mongeAmpereSection_eq_sectionAt (G : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    mongeAmpereSection G V x t = MongeAmpere.sectionAt G V x t := by
  ext y
  simp only [mongeAmpereSection, MongeAmpere.sectionAt, mem_ofPred_eq,
    fderiv_apply_eq_inner_gradient]

/-- B7: our section is the library's `sectionOf G V q a` with slope `q = ∇V(x)` and
offset `a = V x - ⟪∇V(x), x⟫ + t`. -/
theorem mongeAmpereSection_eq_sectionOf (G : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    mongeAmpereSection G V x t =
      MongeAmpere.sectionOf G V (∇ V x) (V x - ⟪∇ V x, x⟫_ℝ + t) := by
  ext y
  simp only [mongeAmpereSection, MongeAmpere.sectionOf, mem_ofPred_eq,
    fderiv_apply_eq_inner_gradient, inner_sub_right]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

section Homothety

variable {V₁ P₁ V₂ P₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [AddTorsor V₁ P₁]
  [AddCommGroup V₂] [Module ℝ V₂] [AddTorsor V₂ P₂]

/-- B7: affine maps commute with homotheties: `T (c + r (y - c)) = T c + r (T y - T c)`. -/
theorem apply_homothety (T : P₁ →ᵃ[ℝ] P₂) (c : P₁) (r : ℝ) (y : P₁) :
    T (AffineMap.homothety c r y) = AffineMap.homothety (T c) r (T y) := by
  rw [AffineMap.homothety_eq_lineMap, AffineMap.homothety_eq_lineMap, AffineMap.apply_lineMap]

/-- B7: the image of a homothetic copy under an affine map is the homothetic copy of the image. -/
theorem image_homothety_image (T : P₁ →ᵃ[ℝ] P₂) (c : P₁) (r : ℝ) (S : Set P₁) :
    T '' (AffineMap.homothety c r '' S) = AffineMap.homothety (T c) r '' (T '' S) := by
  rw [image_image, image_image]
  exact image_congr fun y _ => apply_homothety T c r y

end Homothety

end MongeAmpere.Compat

end
