/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.C1Alpha.AffineSectionTransport
public import MongeAmpere.Statements.InteriorC1Alpha.ExistsVolumeSubgradientImageBoundsOfCentroidMass
import MongeAmpere.Convex.AffineNormalization
import MongeAmpere.Convex.ConvexGeometry
import Mathlib.Analysis.Convex.Continuous

/-!
# The affine-invariant section-width estimate
-/

public section

namespace MongeAmpere

open Set MeasureTheory Metric
open scoped ENNReal InnerProductSpace

variable {n : ℕ}

private theorem affine_real_eq_inner_add (f : Space n →ᵃ[ℝ] ℝ) :
    ∃ g : Space n, ∀ z, f z = ⟪g, z⟫_ℝ + f 0 := by
  let g := (InnerProductSpace.toDual ℝ (Space n)).symm f.linear.toContinuousLinearMap
  refine ⟨g, fun z ↦ ?_⟩
  have hv : f z = f.linear z + f 0 := by simpa using f.map_vadd 0 z
  calc
    f z = f.linear z + f 0 := hv
    _ = ⟪g, z⟫_ℝ + f 0 := by
      congr 1
      symm
      change (InnerProductSpace.toDual ℝ (Space n))
        ((InnerProductSpace.toDual ℝ (Space n)).symm f.linear.toContinuousLinearMap) z = _
      rw [LinearIsometryEquiv.apply_symm_apply]
      rfl

theorem section_width_estimate [NeZero n] {A : ℝ} (hA : 1 ≤ A) :
    ∃ C > 0, ∀ {U : Set (Space n)} {w : Space n → ℝ},
      IsOpen U → ConvexOn ℝ U w → HasSectionDoubling U w A →
      ∀ (ℓ y : Space n →ᵃ[ℝ] ℝ),
      let S := {x ∈ U | w x < ℓ x}
      IsCompact (closure S) → closure S ⊆ U → ∀ {X B T : Space n},
      X ∈ S → B ∈ closure S → IsMaxOn y (closure S) B →
      T ∈ closure S → IsMinOn y (closure S) T → y T < y B →
      ∀ {H : Space n}, H ∈ closure S → IsMaxOn (fun x ↦ ℓ x - w x) (closure S) H →
      (ℓ X - w X) / (ℓ H - w H) ≤ C * ((y B - y X) / (y B - y T)) ^ (1 / (n : ℝ)) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let δ := 1 / (2 * A)
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ < 1 := by dsimp [δ]; rw [div_lt_iff₀ (by positivity)]; linarith
  obtain ⟨_, C, _, hC, hboundary⟩ :=
    exists_volume_subgradientImage_bounds_of_centroid_mass (n := n) (D₀ := 2 * (n : ℝ)) (a := 1 / 2)
        (δ := δ)
      (by norm_num) (by norm_num) hδ hδ1
  refine ⟨C * (2 * (n : ℝ)) ^ (1 / (n : ℝ)), by positivity, ?_⟩
  intro U w hU hw hP ℓ y S hK hcl X B T hX hB hmax hT hmin hwidth H hH hdeep
  have hSo : IsOpen S := isOpen_affine_section hU hw ℓ
  have hSc : Convex ℝ S := by simpa only [S, sub_lt_zero] using
    (convexOn_sub_affineMap hw ℓ).convex_lt 0
  have hSne : S.Nonempty := ⟨X, hX⟩
  have hInt : interior (closure S) = S := by
    rw [hSc.interior_closure_eq_interior_of_nonempty_interior (hSo.interior_eq.symm ▸ hSne),
      hSo.interior_eq]
  obtain ⟨J, b, hin, hout⟩ := MongeAmpere.exists_affine_normalization hK hSc.closure
    (hInt.symm ▸ hSne)
  let F := sectionAffineHomeomorph J b
  let N := F '' S
  let V := F '' U
  let v : Space n → ℝ := fun z ↦ w (F.symm z) - ℓ (F.symm z)
  let M := ℓ H - w H
  have hvF (z : Space n) : v (F z) = w z - ℓ z := by simp [v]
  have hNcl : closure N = F '' closure S := (F.image_closure S).symm
  have hNV : closure N ⊆ V := hNcl ▸ image_mono hcl
  have hNo : IsOpen N := F.isOpenMap _ hSo
  have hVo : IsOpen V := F.isOpenMap _ hU
  let G : Space n →ᵃ[ℝ] Space n :=
    J.symm.toLinearEquiv.toLinearMap.toAffineMap.comp
      (AffineMap.id ℝ (Space n) - AffineMap.const ℝ (Space n) b)
  have hG (z : Space n) : G z = F.symm z := by
    simp [G, F]
  have hGV : G ⁻¹' U = V := by
    ext z
    change G z ∈ U ↔ z ∈ F '' U
    rw [hG, F.image_eq_preimage_symm]
    rfl
  have hvV : ConvexOn ℝ V v := by
    rw [← hGV]
    exact ((convexOn_sub_affineMap hw ℓ).comp_affineMap G).congr
      (fun x _ ↦ by simp only [Function.comp_apply, hG, v])
  have hsec0 : {z ∈ V | v z < 0} = N := by
    ext z
    simp [N, V, S, v, F.image_eq_preimage_symm]
  have hNc : Convex ℝ N := hsec0 ▸ hvV.convex_lt 0
  have hv : ConvexOn ℝ (closure N) v := hvV.subset hNV hNc.closure
  have hvcont := (hvV.continuousOn hVo).mono hNV
  have hKnorm : IsCompact (closure N) := hNcl ▸ hK.image F.continuous
  have hpos : 0 < M := by
    have hh : ℓ X - w X ≤ ℓ H - w H := hdeep (subset_closure hX)
    change X ∈ U ∧ w X < ℓ X at hX
    dsimp [M]
    linarith
  have hzeroOrig (x : Space n) (hx : x ∈ frontier S) : w x = ℓ x := by
    rw [hSo.frontier_eq] at hx
    have hle : w x ≤ ℓ x :=
      le_on_closure (fun z (h : z ∈ S) ↦ h.2.le) ((hw.continuousOn hU).mono hcl)
        ℓ.continuous_of_finiteDimensional.continuousOn hx.1
    exact le_antisymm hle (le_of_not_gt (fun h ↦ hx.2 ⟨hcl hx.1, h⟩))
  have hvzero : EqOn v (fun _ ↦ 0) (frontier N) := by
    rw [← F.image_frontier S]
    rintro _ ⟨z, hz, rfl⟩
    rw [hvF, hzeroOrig z hz, sub_self]
  have hvmin : IsLeast (v '' closure N) (-M) := by
    constructor
    · refine ⟨F H, hNcl ▸ mem_image_of_mem _ hH, ?_⟩
      rw [hvF]
      dsimp [M]
      ring
    · rw [hNcl, image_image]
      rintro _ ⟨z, hz, rfl⟩
      change -M ≤ v (F z)
      rw [hvF]
      have hh : ℓ z - w z ≤ ℓ H - w H := hdeep hz
      dsimp [M]
      linarith
  have hnorm : closure N ⊆ closedBall 0 (n : ℝ) := by
    rw [hNcl]
    exact hout
  have hinN : ball 0 1 ⊆ N := by
    have hh : ball (0 : Space n) 1 ⊆ interior (F '' closure S) :=
      interior_maximal hin isOpen_ball
    rwa [← F.image_interior, hInt] at hh
  have hdiam (x : Space n) (hx : x ∈ N) (z : Space n) (hz : z ∈ N) :
      dist x z ≤ 2 * (n : ℝ) := by
    have h₁ := hnorm (subset_closure hx)
    have h₂ := hnorm (subset_closure hz)
    rw [mem_closedBall] at h₁ h₂
    linarith [dist_triangle x 0 z, dist_comm z 0]
  have hPv0 := (hP.sub_affine ℓ).affine_transport hU (convexOn_sub_affineMap hw ℓ) J b
    (a := 1) zero_lt_one
  have hPv : HasSectionDoubling V v A := by
    change HasSectionDoubling ((fun x ↦ J x + b) '' U) v A
    simpa [F, v] using hPv0
  have hsec : {z ∈ V | v z < (AffineMap.const ℝ (Space n) (0 : ℝ)) z} = N := hsec0
  have hmass0 := hPv.2 (AffineMap.const ℝ (Space n) (0 : ℝ))
    (hsec.symm ▸ hSne.image F) (hsec.symm ▸ hKnorm) (hsec.symm ▸ hNV)
  change volume (subgradientImage V v {z ∈ V | v z < (AffineMap.const ℝ (Space n) (0 : ℝ)) z}) ≤
    _ * volume (subgradientImage V v (centroidContraction
      {z ∈ V | v z < (AffineMap.const ℝ (Space n) (0 : ℝ)) z} (1 / 2))) at hmass0
  rw [hsec] at hmass0
  have hNsub : N ⊆ V := subset_closure.trans hNV
  have hhalf := MongeAmpere.centroidHalf_subset hNo hNc
    (hSne.image F) hKnorm
  rw [← subgradientImage_restrict hvV hNo hNsub (Subset.rfl : N ⊆ N),
    ← subgradientImage_restrict hvV hNo hNsub hhalf] at hmass0
  have hδA : δ * A ≤ 1 := by
    have heq : δ * A = 1 / 2 := by dsimp [δ]; field_simp [hApos.ne']
    rw [heq]
    norm_num
  have hmass : ENNReal.ofReal δ * volume (subgradientImage N v N) ≤
      volume (subgradientImage N v (centroidContraction N (1 / 2))) := by
    calc
      _ ≤ ENNReal.ofReal δ * (ENNReal.ofReal A *
            volume (subgradientImage N v (centroidContraction N (1 / 2)))) := by gcongr
      _ = ENNReal.ofReal (δ * A) *
            volume (subgradientImage N v (centroidContraction N (1 / 2))) := by
        rw [ENNReal.ofReal_mul hδ.le, mul_assoc]
      _ ≤ 1 * volume (subgradientImage N v (centroidContraction N (1 / 2))) := by
        gcongr
        exact ENNReal.ofReal_le_one.mpr hδA
      _ = _ := one_mul _
  have hFX : F X ∈ N := mem_image_of_mem _ hX
  have hbound := (hboundary N v M hNo hNc hv hvcont ⟨0, hinN⟩ hdiam hvzero hpos hvmin
    hmass).2.2 (F X) hFX
  obtain ⟨g, hg⟩ := affine_real_eq_inner_add (y.comp G)
  have hyF (z : Space n) : y z = ⟪g, F z⟫_ℝ + (y.comp G) 0 := by
    simpa [AffineMap.comp_apply, hG] using hg (F z)
  have hg0 : g ≠ 0 := by
    intro hz
    have hleft := hyF T
    have hright := hyF B
    simp [hz] at hleft hright
    linarith
  have hnormg : 0 < ‖g‖ := norm_pos_iff.mpr hg0
  have hsupport : ∀ z ∈ closure N, ⟪g, z⟫_ℝ ≤ ⟪g, F B⟫_ℝ := by
    rw [hNcl]
    rintro _ ⟨z, hz, rfl⟩
    have hh : y z ≤ y B := hmax hz
    rw [hyF z, hyF B] at hh
    linarith
  have hfN : frontier (closure N) = frontier N := by
    rw [isClosed_closure.frontier_eq,
      hNc.interior_closure_eq_interior_of_nonempty_interior
        (hNo.interior_eq.symm ▸ hSne.image F), hNo.interior_eq, hNo.frontier_eq]
  have hiN : F X ∈ interior (closure N) :=
    interior_maximal subset_closure hNo hFX
  have hdist := MongeAmpere.infDist_frontier_le_of_inner_le hKnorm hNc.closure hiN hg0 hsupport
  rw [hfN] at hdist
  have hspan := MongeAmpere.inner_sub_inner_le_of_subset_closedBall hnorm
    (hNcl ▸ mem_image_of_mem F hB) (hNcl ▸ mem_image_of_mem F hT) g
  have hyB := hyF B
  have hyT := hyF T
  have hyX := hyF X
  have hspan' : y B - y T ≤ (2 * (n : ℝ)) * ‖g‖ := by linarith
  have hslack : 0 ≤ y B - y X := sub_nonneg.mpr (hmax (subset_closure hX))
  have hwidthpos := sub_pos.mpr hwidth
  have hscaled : infDist (F X) (frontier N) ≤
      (2 * (n : ℝ)) * ((y B - y X) / (y B - y T)) := by
    refine hdist.trans ?_
    have heq : ⟪g, F B⟫_ℝ - ⟪g, F X⟫_ℝ = y B - y X := by linarith
    rw [heq, ← mul_div_assoc, div_le_div_iff₀ hnormg hwidthpos]
    calc
      _ ≤ (y B - y X) * ((2 * (n : ℝ)) * ‖g‖) :=
        mul_le_mul_of_nonneg_left hspan' hslack
      _ = _ := by ring
  have hpower := Real.rpow_le_rpow (Metric.infDist_nonneg (x := F X) (s := frontier N))
    hscaled (by positivity : 0 ≤ 1 / (n : ℝ))
  rw [Real.mul_rpow (by positivity) (div_nonneg hslack hwidthpos.le)] at hpower
  rw [hvF, abs_of_neg (sub_neg.mpr hX.2), neg_sub] at hbound
  apply (div_le_iff₀ hpos).2
  calc
    _ ≤ C * M * (infDist (F X) (frontier N)) ^ (1 / (n : ℝ)) := hbound
    _ ≤ C * M * ((2 * (n : ℝ)) ^ (1 / (n : ℝ)) *
          ((y B - y X) / (y B - y T)) ^ (1 / (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hpower (by positivity)
    _ = _ := by ring

end MongeAmpere
