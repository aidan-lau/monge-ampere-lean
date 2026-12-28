/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.C1Alpha.AffineCentroidTransport
public import MongeAmpere.C1Alpha.AffineSlopeTransport
public import MongeAmpere.C1Alpha.SectionInvariance
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Affine invariance of P1
-/

public section

namespace MongeAmpere

open Set MeasureTheory
open scoped ENNReal

variable {n : ℕ} {D : Set (Space n)} {u : Space n → ℝ}

/-- The homeomorphism representing an invertible affine coordinate map. -/
@[expose] def sectionAffineHomeomorph (B : Space n ≃L[ℝ] Space n) (b : Space n) :
    Space n ≃ₜ Space n :=
  B.toHomeomorph.trans (Homeomorph.addRight b)

@[simp] theorem sectionAffineHomeomorph_apply (B : Space n ≃L[ℝ] Space n) (b x : Space n) :
    sectionAffineHomeomorph B b x = B x + b := rfl

@[simp] theorem sectionAffineHomeomorph_symm_apply (B : Space n ≃L[ℝ] Space n) (b x : Space n) :
    (sectionAffineHomeomorph B b).symm x = B.symm (x - b) := by
  change B.symm (x + -b) = _
  rw [sub_eq_add_neg]

theorem isOpen_affine_section (hD : IsOpen D) (hu : ConvexOn ℝ D u)
    (ℓ : Space n →ᵃ[ℝ] ℝ) : IsOpen {x ∈ D | u x < ℓ x} := by
  have hc := (hu.continuousOn hD).sub ℓ.continuous_of_finiteDimensional.continuousOn
  convert hc.isOpen_inter_preimage hD (isOpen_Iio (a := (0 : ℝ))) using 1
  ext x
  simp

/-- Positive vertical rescaling and invertible affine coordinates preserve
section doubling. Affine subtraction is handled by `HasSectionDoubling.sub_affine`. -/
theorem HasSectionDoubling.affine_transport {A : ℝ} (hP : HasSectionDoubling D u A)
    (hD : IsOpen D) (hu : ConvexOn ℝ D u) (B : Space n ≃L[ℝ] Space n)
    (b : Space n) {a : ℝ} (ha : 0 < a) :
    HasSectionDoubling ((fun x ↦ B x + b) '' D) (fun y ↦ a * u (B.symm (y - b))) A := by
  let T := sectionAffineHomeomorph B b
  let f : Space n →ᵃ[ℝ] Space n :=
    B.toLinearEquiv.toLinearMap.toAffineMap + AffineMap.const ℝ (Space n) b
  let v : Space n → ℝ := fun y ↦ a * u (B.symm (y - b))
  have hTf : ∀ x, T x = f x := fun _ ↦ rfl
  have hTv (x : Space n) : v (T x) = a * u x := by simp [T, v]
  change HasSectionDoubling (T '' D) v A
  refine ⟨hP.1, ?_⟩
  intro ℓ
  let L := a⁻¹ • ℓ.comp f
  let S := {x ∈ D | u x < L x}
  let S' := {x ∈ T '' D | v x < ℓ x}
  change S'.Nonempty → IsCompact (closure S') → closure S' ⊆ T '' D → _
  intro hne hK hcl
  have hL (x : Space n) : L x = ℓ (T x) / a := by
    change a⁻¹ * ℓ (f x) = _
    rw [← hTf, div_eq_inv_mul]
  have hEq : S' = T '' S := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hw⟩
      rw [hTv] at hw
      exact ⟨x, ⟨hx, by rw [hL]; exact (lt_div_iff₀ ha).2 (by rwa [mul_comm])⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hw⟩, rfl⟩
      refine ⟨mem_image_of_mem _ hx, ?_⟩
      rw [hTv, mul_comm]
      rw [hL] at hw
      exact (lt_div_iff₀ ha).1 hw
  have hclEq : closure S' = T '' closure S := by rw [hEq, T.image_closure]
  have hSne : S.Nonempty := by rw [hEq] at hne; exact hne.of_image
  have hScomp : IsCompact (closure S) := by
    have hh := hK.image T.symm.continuous
    simpa [hclEq, image_image] using hh
  have hSD : closure S ⊆ D := by
    intro x hx
    have hy := hcl (hclEq.symm ▸ mem_image_of_mem T hx)
    obtain ⟨y, hyD, hxy⟩ := hy
    exact T.injective hxy ▸ hyD
  have hhalf : centroidContraction S' (1 / 2) = T '' centroidContraction S (1 / 2) := by
    rw [hEq]
    exact centroidContraction_affine_transport B b (isOpen_affine_section hD hu L)
      hSne hScomp _
  have hDoub := hP.2 L hSne hScomp hSD
  let J := ENNReal.ofReal |LinearMap.det
    (a • (B.symm : Space n →L[ℝ] Space n).adjoint).toLinearMap|
  have hvol (W : Set (Space n)) :
      volume (subgradientImage (T '' D) v (T '' W)) =
        J * volume (subgradientImage D u W) :=
    volume_subgradientImage_affine_transport B b ha
  change volume (subgradientImage (T '' D) v S') ≤ ENNReal.ofReal A *
    volume (subgradientImage (T '' D) v (centroidContraction S' (1 / 2)))
  rw [hEq, hvol, ← hEq, hhalf, hvol]
  rw [← mul_left_comm J (ENNReal.ofReal A)]
  gcongr

end MongeAmpere
