/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorC1Alpha.HasSectionDoubling
public import MongeAmpere.C1Alpha.CentroidContraction
public import MongeAmpere.AlexandrovMeasure.SubgradientImage
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.Algebra.Group.ContinuousDiv

/-!
# Invariance of compactly contained sections

An affine section of a restricted convex function is the same section in
the ambient domain whenever its closure is contained in the subdomain.
-/

public section

namespace MongeAmpere

open Set MeasureTheory
open scoped ENNReal InnerProductSpace

variable {n : ℕ} {D U : Set (Space n)} {u : Space n → ℝ}

theorem convexOn_sub_affineMap (hu : ConvexOn ℝ D u) (ℓ : Space n →ᵃ[ℝ] ℝ) :
    ConvexOn ℝ D (fun x ↦ u x - ℓ x) := by
  refine ⟨hu.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hℓ (z : Space n) : ℓ z = ℓ.linear z + ℓ 0 := by
    simpa using ℓ.map_vadd 0 z
  have hc := hu.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hc ⊢
  rw [hℓ (a • x + b • y), hℓ x, hℓ y, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  rw [hb_eq] at hc ⊢
  linarith

/-- A nonempty section whose closure stays in the subdomain agrees with
the section defined by the same affine function in the ambient domain. -/
theorem section_eq_of_closure_subset (hD : IsOpen D) (hu : ConvexOn ℝ D u)
    (hU : IsOpen U) (hUD : U ⊆ D) (ℓ : Space n →ᵃ[ℝ] ℝ)
    (hne : {x ∈ U | u x < ℓ x}.Nonempty)
    (hcl : closure {x ∈ U | u x < ℓ x} ⊆ U) :
    {x ∈ U | u x < ℓ x} = {x ∈ D | u x < ℓ x} := by
  let S := {x ∈ U | u x < ℓ x}
  let T := {x ∈ D | u x < ℓ x}
  have hST : S ⊆ T := fun _ hx ↦ ⟨hUD hx.1, hx.2⟩
  have hTconv : Convex ℝ T := by
    simpa only [T, sub_lt_zero] using (convexOn_sub_affineMap hu ℓ).convex_lt 0
  have hTopen : IsOpen T := by
    have hc := (hu.continuousOn hD).sub ℓ.continuous_of_finiteDimensional.continuousOn
    convert hc.isOpen_inter_preimage hD (isOpen_Iio (a := (0 : ℝ))) using 1
    ext x
    simp [T]
  have hSopen : IsOpen S := by
    have hS : S = T ∩ U := by
      ext x
      exact ⟨fun hx ↦ ⟨hST hx, hx.1⟩, fun hx ↦ ⟨hx.2, hx.1.2⟩⟩
    rw [hS]
    exact hTopen.inter hU
  refine Subset.antisymm hST (hTconv.isPreconnected.subset_of_closure_inter_subset
    hSopen (hne.mono fun _ hx ↦ ⟨hST hx, hx⟩) ?_)
  intro x hx
  exact ⟨hcl hx.1, hx.2.2⟩

/-- The section doubling property passes to open subdomains. -/
theorem HasSectionDoubling.restrict {A : ℝ} (hP : HasSectionDoubling D u A)
    (hD : IsOpen D) (hu : ConvexOn ℝ D u) (hU : IsOpen U) (hUD : U ⊆ D) :
    HasSectionDoubling U u A := by
  refine ⟨hP.1, ?_⟩
  intro ℓ
  let S := {x ∈ U | u x < ℓ x}
  change S.Nonempty → IsCompact (closure S) → closure S ⊆ U → _
  intro hne hK hcl
  have hEq := section_eq_of_closure_subset hD hu hU hUD ℓ hne hcl
  change S = {x ∈ D | u x < ℓ x} at hEq
  have hSopen : IsOpen S := by
    have hc := ((hu.continuousOn hD).mono hUD).sub ℓ.continuous_of_finiteDimensional.continuousOn
    convert hc.isOpen_inter_preimage hU (isOpen_Iio (a := (0 : ℝ))) using 1
    ext x
    simp [S]
  have hSconv : Convex ℝ S := by
    simpa only [hEq, sub_lt_zero] using (convexOn_sub_affineMap hu ℓ).convex_lt 0
  have hSU : S ⊆ U := fun _ hx ↦ hx.1
  have hhalf := (MongeAmpere.centroidHalf_subset hSopen hSconv hne hK).trans hSU
  have hmass := hP.2 ℓ (hEq ▸ hne) (hEq ▸ hK) (hEq ▸ hcl.trans hUD)
  change volume (subgradientImage U u S) ≤ _ *
    volume (subgradientImage U u (centroidContraction S (1 / 2)))
  rw [subgradientImage_restrict hu hU hUD hSU, subgradientImage_restrict hu hU hUD hhalf, hEq]
  exact hmass

/-- Subtracting an affine function preserves the slope volume of every contact set. -/
theorem volume_subgradientImage_sub_affine (L : Space n →ᵃ[ℝ] ℝ) (E : Set (Space n)) :
    volume (subgradientImage D (fun x ↦ u x - L x) E) =
      volume (subgradientImage D u E) := by
  let q := (InnerProductSpace.toDual ℝ (Space n)).symm L.linear.toContinuousLinearMap
  have hL (z : Space n) : L z = ⟪q, z⟫_ℝ + L 0 := by
    have hv : L z = L.linear z + L 0 := by simpa using L.map_vadd 0 z
    rw [hv]
    congr 1
    symm
    change (InnerProductSpace.toDual ℝ (Space n))
      ((InnerProductSpace.toDual ℝ (Space n)).symm L.linear.toContinuousLinearMap) z = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  have hw : (fun x ↦ u x - L x) = (fun x ↦ u x - (⟪q, x⟫_ℝ + L 0)) :=
    funext fun x ↦ congrArg (u x - ·) (hL x)
  rw [hw, subgradientImage_sub_affine]
  let T := subgradientImage D u E
  have hf : MeasurableEmbedding (fun p : Space n ↦ p - q) :=
    (Homeomorph.subRight q).toMeasurableEquiv.measurableEmbedding
  calc
    volume ((fun p : Space n ↦ p - q) '' T) =
        Measure.map (fun p : Space n ↦ p - q) volume ((fun p : Space n ↦ p - q) '' T) := by
      rw [map_sub_right_eq_self]
    _ = volume T := by rw [hf.map_apply, Set.preimage_image_eq _ hf.injective]

/-- Subtracting an affine function preserves P1 with the same constant. -/
theorem HasSectionDoubling.sub_affine {A : ℝ} (hP : HasSectionDoubling D u A)
    (L : Space n →ᵃ[ℝ] ℝ) : HasSectionDoubling D (fun x ↦ u x - L x) A := by
  refine ⟨hP.1, ?_⟩
  intro ℓ
  have heq : {x ∈ D | u x - L x < ℓ x} = {x ∈ D | u x < (ℓ + L) x} := by
    ext x
    change (x ∈ D ∧ u x - L x < ℓ x) ↔ (x ∈ D ∧ u x < ℓ x + L x)
    rw [sub_lt_iff_lt_add]
  simp only [heq, volume_subgradientImage_sub_affine]
  exact hP.2 (ℓ + L)

end MongeAmpere
