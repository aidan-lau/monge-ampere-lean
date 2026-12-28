/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.C1Alpha.SectionDefs
public import MongeAmpere.Statements.InteriorC1Alpha.HasSectionDoubling
import MongeAmpere.Statements.InteriorC1Alpha.ExistsVolumeSubgradientImageBoundsOfCentroidMass
import MongeAmpere.C1Alpha.AffineSectionTransport
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Tactic.Module

/-!
# Ray geometry of normalized sections

The gauge of a translated open convex section identifies its first boundary
point in each nonzero direction.
-/

public section

namespace MongeAmpere

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology InnerProductSpace Pointwise



variable {n : ℕ} {S : Set (Space n)} {u : Space n → ℝ} {x₀ : Space n}

private theorem convex_translate (hS : Convex ℝ S) :
    Convex ℝ ((fun x ↦ x - x₀) '' S) := by
  let L := (AffineMap.id ℝ (Space n)) - AffineMap.const ℝ (Space n) x₀
  exact hS.affine_image L

private theorem gauge_translate_pos {R : ℝ} (hS : IsOpen S)
    (hSR : S ⊆ Metric.ball 0 R) (hx : x₀ ∈ S)
    {w : Space n} (hw : w ≠ 0) : 0 < gauge ((fun x ↦ x - x₀) '' S) w := by
  let T := (fun x ↦ x - x₀) '' S
  have hTo : IsOpen T := (Homeomorph.subRight x₀).isOpenMap S hS
  have hT0 : (0 : Space n) ∈ T := ⟨x₀, hx, sub_self _⟩
  have hR : 0 < R := (dist_nonneg (x := x₀) (y := 0)).trans_lt (hSR hx)
  have hsubset : T ⊆ Metric.ball 0 (2 * R) := by
    rintro v ⟨y, hy, rfl⟩
    have hyR : ‖y‖ < R := by simpa [Metric.mem_ball] using hSR hy
    have hxR : ‖x₀‖ < R := by simpa [Metric.mem_ball] using hSR hx
    rw [Metric.mem_ball, dist_zero_right]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  have hbound := gauge_mono (absorbent_nhds_zero (hTo.mem_nhds hT0)) hsubset w
  rw [gauge_ball (by positivity)] at hbound
  exact (div_pos (norm_pos_iff.mpr hw) (by positivity)).trans_le hbound

/-- The reciprocal of the gauge is the first boundary radius of a ray. -/
theorem ray_endpoint_mem_frontier {R : ℝ} (hS : IsOpen S) (hSc : Convex ℝ S)
    (hSR : S ⊆ Metric.ball 0 R) (hx : x₀ ∈ S) {w : Space n} (hw : w ≠ 0) :
    x₀ + (gauge ((fun x ↦ x - x₀) '' S) w)⁻¹ • w ∈ frontier S := by
  let T := (fun x ↦ x - x₀) '' S
  let e := Homeomorph.subRight x₀
  have hTo : IsOpen T := e.isOpenMap S hS
  have hT0 : (0 : Space n) ∈ T := ⟨x₀, hx, sub_self _⟩
  have hpos : 0 < gauge T w := gauge_translate_pos hS hSR hx hw
  have hg : gauge T ((gauge T w)⁻¹ • w) = 1 := by
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr hpos.le), smul_eq_mul, inv_mul_cancel₀ hpos.ne']
  have hfront : ((gauge T w)⁻¹ • w) ∈ frontier T :=
    (gauge_eq_one_iff_mem_frontier (convex_translate hSc) (hTo.mem_nhds hT0)).mp hg
  change ((gauge T w)⁻¹ • w) ∈ frontier (e '' S) at hfront
  rw [← e.image_frontier] at hfront
  obtain ⟨y, hy, he⟩ := hfront
  change y - x₀ = _ at he
  change x₀ + (gauge T w)⁻¹ • w ∈ frontier S
  rw [← he, add_sub_cancel]
  exact hy

/-- Between the minimum and the boundary the function is bounded above by
the chord joining their values. -/
theorem normalized_value_lt_one {R : ℝ} (hS : IsOpen S) (hSc : Convex ℝ S)
    (hSR : S ⊆ Metric.ball 0 R) (hu : ConvexOn ℝ (closure S) u)
    (hfront : Set.EqOn u (fun _ ↦ 1) (frontier S)) (hx₀ : x₀ ∈ S) (hu₀ : u x₀ = 0) :
    ∀ y ∈ S, u y < 1 := by
  intro y hy
  by_cases h : y = x₀
  · simp [h, hu₀]
  let w := y - x₀
  have hw : w ≠ 0 := sub_ne_zero.mpr h
  let T := (fun x ↦ x - x₀) '' S
  have hTo : IsOpen T := (Homeomorph.subRight x₀).isOpenMap S hS
  have hyT : w ∈ T := ⟨y, hy, rfl⟩
  let g := gauge T w
  have hg : 0 < g := gauge_translate_pos hS hSR hx₀ hw
  have hg1 : g < 1 := gauge_lt_one_of_mem_of_isOpen hTo hyT
  let z := x₀ + g⁻¹ • w
  have hz : z ∈ frontier S := ray_endpoint_mem_frontier hS hSc hSR hx₀ hw
  have huz : u z = 1 := hfront hz
  have hycombo : (1 - g) • x₀ + g • z = y := by
    dsimp [z]
    rw [smul_add, smul_smul, mul_inv_cancel₀ hg.ne', one_smul]
    dsimp [w]
    module
  have hconv := hu.2 (subset_closure hx₀) (frontier_subset_closure hz)
    (sub_nonneg.mpr hg1.le) hg.le (by ring : 1 - g + g = 1)
  rw [hycombo, hu₀, huz] at hconv
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hconv
  exact hconv.trans_lt hg1

private theorem isOpen_lower_section (hS : IsOpen S) (hu : ContinuousOn u (closure S)) (t : ℝ) :
    IsOpen {x ∈ S | u x < t} :=
  (hu.mono subset_closure).isOpen_inter_preimage hS isOpen_Iio

/-- A positive sublevel below boundary height has compact closure in the
domain and the section height on its frontier. -/
theorem lower_section_geometry {R t : ℝ} (ht : t < 1)
    (hS : IsOpen S) (hSc : Convex ℝ S) (hSR : S ⊆ Metric.ball 0 R)
    (hu : ConvexOn ℝ (closure S) u) (hcont : ContinuousOn u (closure S))
    (hfront : Set.EqOn u (fun _ ↦ 1) (frontier S)) :
    let T := {x ∈ S | u x < t}
    IsOpen T ∧ Convex ℝ T ∧ IsCompact (closure T) ∧ closure T ⊆ S ∧
      Set.EqOn u (fun _ ↦ t) (frontier T) := by
  let T := {x ∈ S | u x < t}
  have hTo : IsOpen T := isOpen_lower_section hS hcont t
  have hTc : Convex ℝ T := (hu.subset subset_closure hSc).convex_lt t
  have hTS : T ⊆ S := fun _ hz ↦ hz.1
  have hclS : closure T ⊆ closure S := closure_mono hTS
  have hclb : closure T ⊆ Metric.closedBall 0 R :=
    closure_minimal (hTS.trans (hSR.trans Metric.ball_subset_closedBall)) Metric.isClosed_closedBall
  have hcomp : IsCompact (closure T) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hclb
  have hle : ∀ z ∈ closure T, u z ≤ t := by
    have hclosed : IsClosed (closure S ∩ u ⁻¹' Iic t) :=
      hcont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
    have hsub : T ⊆ closure S ∩ u ⁻¹' Iic t :=
      fun _ hy ↦ ⟨subset_closure hy.1, hy.2.le⟩
    exact fun _ hz ↦ (closure_minimal hsub hclosed hz).2
  have hclsub : closure T ⊆ S := by
    intro z hz
    by_contra hn
    have hzs : z ∈ frontier S := ⟨hclS hz, by simpa only [hS.interior_eq] using hn⟩
    have h := hle z hz
    rw [hfront hzs] at h
    exact (not_le_of_gt ht) h
  refine ⟨hTo, hTc, hcomp, hclsub, ?_⟩
  intro z hz
  apply (hle z hz.1).antisymm
  by_contra hn
  have hzT : z ∈ T := ⟨hclsub hz.1, lt_of_not_ge hn⟩
  exact hz.2 (hTo.interior_eq.symm ▸ hzT)

/-- The normalized function never exceeds the chord from the minimum to
the ray endpoint. -/
theorem normalized_ray_chord_bound {R : ℝ} (hS : IsOpen S) (hSc : Convex ℝ S)
    (hSR : S ⊆ Metric.ball 0 R) (hu : ConvexOn ℝ (closure S) u)
    (hfront : Set.EqOn u (fun _ ↦ 1) (frontier S)) (hx₀ : x₀ ∈ S) (hu₀ : u x₀ = 0)
    {w : Space n} (hw : w ≠ 0) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    u (x₀ + (t * (gauge ((fun x ↦ x - x₀) '' S) w)⁻¹) • w) ≤ t := by
  let g := gauge ((fun x ↦ x - x₀) '' S) w
  let y := x₀ + g⁻¹ • w
  have hy : y ∈ frontier S := ray_endpoint_mem_frontier hS hSc hSR hx₀ hw
  have hbound := hu.2 (subset_closure hx₀) (frontier_subset_closure hy)
    (sub_nonneg.mpr ht₁) ht₀ (by ring : 1 - t + t = 1)
  have harg : (1 - t) • x₀ + t • y = x₀ + (t * g⁻¹) • w := by
    dsimp only [y]
    module
  change u (x₀ + (t * g⁻¹) • w) ≤ t
  rw [harg, hu₀, hfront hy] at hbound
  simpa only [smul_eq_mul, mul_zero, mul_one, zero_add] using hbound

/-- A homothety centered at the minimizer puts the full open section
inside the corresponding reduced sublevel section. -/
theorem homothety_image_subset_lower_section {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ 1)
    (hSc : Convex ℝ S) (hu : ConvexOn ℝ (closure S) u)
    (hupper : ∀ y ∈ S, u y < 1) (hx₀ : x₀ ∈ S) (hu₀ : u x₀ = 0) :
    AffineMap.homothety x₀ t '' S ⊆ {x ∈ S | u x < t} := by
  rintro _ ⟨y, hy, rfl⟩
  rw [AffineMap.homothety_eq_lineMap, AffineMap.lineMap_apply_module]
  have hcoeff : 1 - t + t = 1 := by ring
  have hnon : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
  refine ⟨hSc hx₀ hy hnon ht₀.le hcoeff, ?_⟩
  have h := hu.2 (subset_closure hx₀) (subset_closure hy) hnon ht₀.le hcoeff
  rw [hu₀] at h
  simp only [smul_eq_mul, mul_zero, zero_add] at h
  exact h.trans_lt (by simpa using mul_lt_mul_of_pos_left (hupper y hy) ht₀)

/-- The elementary, nonuniform bound follows already from convexity. -/
theorem sectionCone_le_full {t R : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ 1)
    (hS : IsOpen S) (hSc : Convex ℝ S) (hSR : S ⊆ Metric.ball 0 R)
    (hu : ConvexOn ℝ (closure S) u) (hfront : Set.EqOn u (fun _ ↦ 1) (frontier S))
    (hx₀ : x₀ ∈ S) (hu₀ : u x₀ = 0) (w : Space n) :
    sectionCone S u x₀ t w ≤ sectionCone S u x₀ 1 w := by
  let T := (fun x ↦ x - x₀) '' S
  let U := (fun x ↦ x - x₀) '' {y ∈ S | u y < t}
  have hupper := normalized_value_lt_one hS hSc hSR hu hfront hx₀ hu₀
  have hfull : {y ∈ S | u y < 1} = S :=
    Subset.antisymm (fun _ hy ↦ hy.1) (fun _ hy ↦ ⟨hy, hupper _ hy⟩)
  have hT0 : (0 : Space n) ∈ T := ⟨x₀, hx₀, sub_self _⟩
  have hTo : IsOpen T := (Homeomorph.subRight x₀).isOpenMap S hS
  have hsubset : t • T ⊆ U := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨AffineMap.homothety x₀ t y,
      homothety_image_subset_lower_section ht₀ ht₁ hSc hu hupper hx₀ hu₀ ⟨y, hy, rfl⟩, ?_⟩
    change (t • (y - x₀) + x₀) - x₀ = t • (y - x₀)
    exact add_sub_cancel_right _ _
  have htn : t • T ∈ 𝓝 (0 : Space n) :=
    (set_smul_mem_nhds_zero_iff ht₀.ne').mpr (hTo.mem_nhds hT0)
  have hg := gauge_mono (absorbent_nhds_zero htn) hsubset w
  simp only [gauge_smul_left_of_nonneg ht₀.le, Pi.smul_apply, smul_eq_mul] at hg
  unfold sectionCone
  rw [hfull, one_mul]
  change t * gauge U w ≤ gauge T w
  calc
    _ ≤ t * (t⁻¹ * gauge T w) := mul_le_mul_of_nonneg_left hg ht₀.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ ht₀.ne', one_mul]

/-- The ray endpoint of a lower section has function value equal to its height. -/
theorem lower_section_ray_endpoint {R t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (hS : IsOpen S) (hSc : Convex ℝ S) (hSR : S ⊆ Metric.ball 0 R)
    (hu : ConvexOn ℝ (closure S) u) (hcont : ContinuousOn u (closure S))
    (hfront : Set.EqOn u (fun _ ↦ 1) (frontier S)) (hx₀ : x₀ ∈ S) (hu₀ : u x₀ = 0)
    {w : Space n} (hw : w ≠ 0) :
    let z := x₀ + (t / sectionCone S u x₀ t w) • w
    z ∈ S ∧ u z = t := by
  let T := {x ∈ S | u x < t}
  obtain ⟨hTo, hTc, _, hTcl, hTfront⟩ :=
    lower_section_geometry ht₁ hS hSc hSR hu hcont hfront
  have hxT : x₀ ∈ T := ⟨hx₀, hu₀ ▸ ht₀⟩
  have hTR : T ⊆ Metric.ball (0 : Space n) R := fun _ hy ↦ hSR hy.1
  let g := gauge ((fun x ↦ x - x₀) '' T) w
  have hg : 0 < g := gauge_translate_pos hTo hTR hxT hw
  have heq : t / sectionCone S u x₀ t w = g⁻¹ := by
    change t / (t * g) = g⁻¹
    field_simp
  have hz : x₀ + g⁻¹ • w ∈ frontier T := ray_endpoint_mem_frontier hTo hTc hTR hxT hw
  dsimp only
  rw [heq]
  exact ⟨hTcl (frontier_subset_closure hz), hTfront hz⟩

/-- Following a ray from an interior point to an exterior point gives a
frontier point at no greater distance. -/
theorem exists_frontier_dist_le {R : ℝ} (hS : IsOpen S) (hSc : Convex ℝ S)
    (hSR : S ⊆ Metric.ball 0 R) (hx : x₀ ∈ S) {y : Space n} (hy : y ∉ S) :
    ∃ z ∈ frontier S, dist x₀ z ≤ dist x₀ y := by
  let w := y - x₀
  have hw : w ≠ 0 := sub_ne_zero.mpr (fun he ↦ hy (he.symm ▸ hx))
  let T := (fun v ↦ v - x₀) '' S
  let e := Homeomorph.subRight x₀
  have hwT : w ∉ T := by
    rintro ⟨z, hz, he⟩
    have hEq : e z = e y := he
    exact hy (e.injective hEq ▸ hz)
  have hTo : IsOpen T := e.isOpenMap S hS
  have hT0 : (0 : Space n) ∈ T := ⟨x₀, hx, sub_self _⟩
  let g := gauge T w
  have hg : 1 ≤ g := by
    apply le_of_not_gt
    intro h
    exact hwT (interior_subset ((gauge_lt_one_iff_mem_interior
      (convex_translate hSc) (hTo.mem_nhds hT0)).mp h))
  have hg₀ : 0 < g := zero_lt_one.trans_le hg
  let z := x₀ + g⁻¹ • w
  refine ⟨z, ray_endpoint_mem_frontier hS hSc hSR hx hw, ?_⟩
  rw [dist_comm x₀ z, dist_comm x₀ y, dist_eq_norm, dist_eq_norm]
  change ‖(x₀ + g⁻¹ • w) - x₀‖ ≤ ‖w‖
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hg₀.le)]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hg)

private theorem normalized_boundary_estimate_of_two_ball [NeZero n] {A R : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : Set (Space n)) (u : Space n → ℝ) (x₀ : Space n),
        IsOpen S → Convex ℝ S → Metric.ball 0 2 ⊆ S → S ⊆ Metric.ball 0 R →
        ConvexOn ℝ (closure S) u → ContinuousOn u (closure S) →
        Set.EqOn u (fun _ ↦ 1) (frontier S) →
        x₀ ∈ S → u x₀ = 0 → (∀ x ∈ closure S, 0 ≤ u x) →
        HasSectionDoubling S u A →
        ∀ x ∈ S, ∀ y ∉ S, 1 - u x ≤ C * dist x y ^ (1 / (n : ℝ)) := by
  let δ := 1 / (2 * A)
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ < 1 := by
    dsimp [δ]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨_, C, _, hC, hestimate⟩ :=
      MongeAmpere.exists_volume_subgradientImage_bounds_of_centroid_mass
    (n := n) (D₀ := 2 * R) (a := 1 / 2) (δ := δ)
    (by norm_num) (by norm_num) hδ hδ₁
  refine ⟨C, hC, fun S u x₀ hS hSc hSin hSR hu hcont hfront hx₀ hu₀ hnon hP ↦ ?_⟩
  have hupper := normalized_value_lt_one hS hSc hSR hu hfront hx₀ hu₀
  intro x hx y hy
  let K := C * dist x y ^ (1 / (n : ℝ))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  suffices hh : ∀ t : ℝ, 1 / 2 < t → t < 1 → u x < t → t - u x ≤ K by
    by_contra hne
    have hlt : u x + K < 1 := by linarith [lt_of_not_ge hne]
    let v := max (1 / 2 : ℝ) (u x + K)
    have hv : v < 1 := max_lt (by norm_num) hlt
    let t := (1 + v) / 2
    have ht : v < t := by dsimp [t]; linarith
    have ht₁ : t < 1 := by dsimp [t]; linarith
    have hhalf : 1 / 2 < t := (le_max_left _ _).trans_lt ht
    have hxt : u x < t := (show u x ≤ v from
      (le_add_of_nonneg_right hK).trans (le_max_right _ _)).trans_lt ht
    have htK : u x + K < t := (le_max_right _ _).trans_lt ht
    linarith [hh t hhalf ht₁ hxt]
  intro t ht₀ ht₁ hxt
  have htpos : 0 < t := (by norm_num : (0 : ℝ) < 1 / 2).trans ht₀
  let T := {z ∈ S | u z < t}
  obtain ⟨hTo, hTc, hTcomp, hTcl, hTfront⟩ :=
    lower_section_geometry ht₁ hS hSc hSR hu hcont hfront
  have hxT : x ∈ T := ⟨hx, hxt⟩
  have hx₀T : x₀ ∈ T := ⟨hx₀, hu₀ ▸ htpos⟩
  have hTsub : T ⊆ S := fun _ hz ↦ hz.1
  have hTR : T ⊆ Metric.ball (0 : Space n) R := hTsub.trans hSR
  let L : Space n →ᵃ[ℝ] ℝ := AffineMap.const ℝ (Space n) t
  let v : Space n → ℝ := fun z ↦ u z - t
  have hTv : ConvexOn ℝ (closure T) v :=
    (MongeAmpere.convexOn_sub_affineMap hu L).subset (closure_mono hTsub) hTc.closure
  have hTcont : ContinuousOn v (closure T) :=
    (hcont.mono (closure_mono hTsub)).sub continuousOn_const
  have hTball : ∃ z, Metric.ball z 1 ⊆ T := by
    refine ⟨AffineMap.homothety x₀ t 0, ?_⟩
    have himage := homothety_image_subset_lower_section htpos ht₁.le hSc hu hupper hx₀ hu₀
    have hsmall := (image_mono (f := AffineMap.homothety x₀ t) hSin).trans himage
    rw [Metric.image_homothety_ball _ _ _ htpos.ne', Real.norm_of_nonneg htpos.le] at hsmall
    exact (Metric.ball_subset_ball (by linarith)).trans hsmall
  have hdiam (a : Space n) (ha : a ∈ T) (b : Space n) (hb : b ∈ T) :
      dist a b ≤ 2 * R := by
    have haR : dist a 0 < R := hTR ha
    have hbR : dist 0 b < R := by rw [dist_comm]; exact hTR hb
    linarith [dist_triangle a 0 b]
  have hTvfront : Set.EqOn v (fun _ ↦ 0) (frontier T) := by
    intro z hz
    change u z - t = 0
    rw [hTfront hz, sub_self]
  have hmin : IsLeast (v '' closure T) (-t) := by
    refine ⟨⟨x₀, subset_closure hx₀T, by simp [v, hu₀]⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    change -t ≤ u z - t
    linarith [hnon z (closure_mono hTsub hz)]
  have hne : T.Nonempty := ⟨x₀, hx₀T⟩
  have hhalf : centroidContraction T (1 / 2) ⊆ T :=
    centroidHalf_subset hTo hTc hne hTcomp
  have hmP := hP.2 L hne hTcomp hTcl
  have hvol (W : Set (Space n)) (hW : W ⊆ T) :
      volume (subgradientImage T v W) = volume (subgradientImage S u W) := by
    change volume (subgradientImage T (fun z ↦ u z - L z) W) = _
    rw [MongeAmpere.volume_subgradientImage_sub_affine,
      MongeAmpere.subgradientImage_restrict (hu.subset subset_closure hSc) hTo hTsub hW]
  have hfrac : ENNReal.ofReal δ * volume (subgradientImage T v T) ≤
      volume (subgradientImage T v (centroidContraction T (1 / 2))) := by
    rw [hvol T Subset.rfl, hvol _ hhalf]
    change volume (subgradientImage S u T) ≤
      ENNReal.ofReal A * volume (subgradientImage S u (centroidContraction T (1 / 2))) at hmP
    refine (mul_le_mul_right hmP _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hδ.le]
    have ha : δ * A ≤ 1 := by
      dsimp [δ]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    exact (mul_le_mul_left (by simpa using ENNReal.ofReal_le_ofReal ha) _).trans_eq (one_mul _)
  obtain ⟨_, _, hbound⟩ := hestimate T v t hTo hTc hTv hTcont hTball hdiam hTvfront
    htpos hmin hfrac
  obtain ⟨z, hz, hzy⟩ := exists_frontier_dist_le hTo hTc hTR hxT (fun hyT ↦ hy (hTsub hyT))
  have hdist : Metric.infDist x (frontier T) ≤ dist x y :=
    (Metric.infDist_le_dist_of_mem hz).trans hzy
  have hexp : 0 ≤ 1 / (n : ℝ) := by positivity
  have hval := hbound x hxT
  change |u x - t| ≤ _ at hval
  rw [abs_of_nonpos (sub_nonpos.mpr hxt.le), neg_sub] at hval
  refine hval.trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC.le ht₁.le)
    (Real.rpow_nonneg Metric.infDist_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow Metric.infDist_nonneg hdist hexp) hC.le)

/-- Normalized sections satisfy a common modulus at their boundary.
The estimate holds with distance to any point outside the open section. -/
theorem normalized_boundary_estimate [NeZero n] {A R : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : Set (Space n)) (u : Space n → ℝ) (x₀ : Space n),
        IsOpen S → Convex ℝ S → Metric.ball 0 1 ⊆ S → S ⊆ Metric.ball 0 R →
        ConvexOn ℝ (closure S) u → ContinuousOn u (closure S) →
        Set.EqOn u (fun _ ↦ 1) (frontier S) →
        x₀ ∈ S → u x₀ = 0 → (∀ x ∈ closure S, 0 ≤ u x) →
        HasSectionDoubling S u A →
        ∀ x ∈ S, ∀ y ∉ S, 1 - u x ≤ C * dist x y ^ (1 / (n : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := normalized_boundary_estimate_of_two_ball (n := n) (R := 2 * R) hA
  let p := 1 / (n : ℝ)
  refine ⟨C * (2 : ℝ) ^ p, mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _),
    fun S u x₀ hS hSc hSin hSR hu hcont hfront hx₀ hu₀ hnon hP ↦ ?_⟩
  let B := (LinearEquiv.smulOfNeZero ℝ (Space n) (2 : ℝ) (by norm_num)).toContinuousLinearEquiv
  let e := B.toHomeomorph
  let W := e '' S
  let v : Space n → ℝ := u ∘ e.symm
  have hB (z : Space n) : e z = (2 : ℝ) • z := by rfl
  have heq (z : Space n) : v (e z) = u z := by simp [v]
  have hWo : IsOpen W := e.isOpenMap S hS
  let F := ((B : Space n →L[ℝ] Space n).toLinearMap).toAffineMap
  have hWc : Convex ℝ W := hSc.affine_image F
  have hWball : Metric.ball 0 2 ⊆ W := by
    intro y hy
    have hy' : ‖y‖ < 2 := by simpa [Metric.mem_ball] using hy
    refine ⟨(1 / 2 : ℝ) • y, hSin ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    · rw [hB, smul_smul]
      norm_num
  have hWR : W ⊆ Metric.ball 0 (2 * R) := by
    rintro _ ⟨y, hy, rfl⟩
    have hy' : ‖y‖ < R := by simpa [Metric.mem_ball] using hSR hy
    rw [hB, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hcl : closure W = e '' closure S := e.image_closure S |>.symm
  have hmap : MapsTo e.symm (closure W) (closure S) := by
    rw [hcl]
    rintro _ ⟨z, hz, rfl⟩
    simpa using hz
  let G := ((B.symm : Space n →L[ℝ] Space n).toLinearMap).toAffineMap
  have hconv : ConvexOn ℝ (closure W) v :=
    (hu.comp_affineMap G).subset hmap hWc.closure
  have hcon : ContinuousOn v (closure W) := hcont.comp e.symm.continuous.continuousOn hmap
  have hfr : Set.EqOn v (fun _ ↦ 1) (frontier W) := by
    have hfrontW : frontier W = e '' frontier S := e.image_frontier S |>.symm
    rw [hfrontW]
    rintro _ ⟨z, hz, rfl⟩
    rw [heq]
    exact hfront hz
  have hP' : HasSectionDoubling W v A := by
    change HasSectionDoubling ((fun z ↦ B z) '' S) (fun y ↦ u (B.symm y)) A
    simpa only [add_zero, sub_zero, one_mul] using
      hP.affine_transport hS (hu.subset subset_closure hSc) B 0 (a := 1) zero_lt_one
  intro x hx y hy
  have hyW : e y ∉ W := by
    rintro ⟨w, hw, hwy⟩
    exact hy (e.injective hwy ▸ hw)
  have hdist : dist (e x) (e y) = 2 * dist x y := by
    rw [dist_eq_norm, dist_eq_norm, hB, hB, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
  have h := hbound W v (e x₀) hWo hWc hWball hWR hconv hcon hfr
    (mem_image_of_mem e hx₀) (by rwa [heq]) (fun z hz ↦ hnon _ (hmap hz)) hP'
    (e x) (mem_image_of_mem e hx) (e y) hyW
  rw [heq, hdist, Real.mul_rpow (by norm_num) dist_nonneg, ← mul_assoc] at h
  exact h

/-- A normalized boundary estimate gives a common interior ball at each
point whose value is at most one half. -/
theorem ball_subset_of_normalized_boundary_estimate [NeZero n] {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x ∈ S, ∀ y ∉ S, 1 - u x ≤ C * dist x y ^ (1 / (n : ℝ)))
    {x : Space n} (hx : x ∈ S) (hval : u x ≤ 1 / 2) :
    Metric.ball x (((1 / 2 : ℝ) / C) ^ n) ⊆ S := by
  let r := ((1 / 2 : ℝ) / C) ^ n
  let p := 1 / (n : ℝ)
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hp : 0 < p := div_pos zero_lt_one hn
  have hc : 0 < (1 / 2 : ℝ) / C := by positivity
  have hr : r ^ p = (1 / 2 : ℝ) / C := by
    dsimp [r, p]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le,
      mul_one_div_cancel hn.ne', Real.rpow_one]
  intro y hy
  by_contra hnS
  have hdist : dist x y < r := by rw [dist_comm]; exact hy
  have hpow : dist x y ^ p < r ^ p := Real.rpow_lt_rpow dist_nonneg hdist hp
  have hlt : C * dist x y ^ p < 1 / 2 := by
    refine (mul_lt_mul_of_pos_left hpow hC).trans_eq ?_
    rw [hr, mul_comm C, div_mul_cancel₀ _ hC.ne']
  have h := hbound x hx y hnS
  change 1 - u x ≤ C * dist x y ^ p at h
  linarith

theorem sectionCone_pos {t R : ℝ} (ht : 0 < t) (hS : IsOpen S)
    (hSR : S ⊆ Metric.ball 0 R) (hcont : ContinuousOn u (closure S))
    (hx₀ : x₀ ∈ S) (hu₀ : u x₀ = 0) {w : Space n} (hw : w ≠ 0) :
    0 < sectionCone S u x₀ t w := by
  have hx : x₀ ∈ {x ∈ S | u x < t} := ⟨hx₀, hu₀ ▸ ht⟩
  have hbound : {x ∈ S | u x < t} ⊆ Metric.ball 0 R := fun _ hz ↦ hSR hz.1
  exact mul_pos ht (gauge_translate_pos (isOpen_lower_section hS hcont t) hbound hx hw)

theorem sectionCone_smul_of_nonneg {t a : ℝ} (ha : 0 ≤ a) (w : Space n) :
    sectionCone S u x₀ t (a • w) = a * sectionCone S u x₀ t w := by
  unfold sectionCone
  rw [gauge_smul_of_nonneg ha, smul_eq_mul]
  ring

@[simp] theorem sectionCone_zero (t : ℝ) :
    sectionCone S u x₀ t (0 : Space n) = 0 := by
  simp [sectionCone, gauge_zero]

theorem sectionCone_one_eq_gauge {R : ℝ} (hS : IsOpen S) (hSc : Convex ℝ S)
    (hSR : S ⊆ Metric.ball 0 R) (hu : ConvexOn ℝ (closure S) u)
    (hfront : Set.EqOn u (fun _ ↦ 1) (frontier S)) (hx₀ : x₀ ∈ S) (hu₀ : u x₀ = 0)
    (w : Space n) :
    sectionCone S u x₀ 1 w = gauge ((fun x ↦ x - x₀) '' S) w := by
  have hupper := normalized_value_lt_one hS hSc hSR hu hfront hx₀ hu₀
  have hEq : {x ∈ S | u x < 1} = S :=
    Subset.antisymm (fun _ hx ↦ hx.1) (fun _ hx ↦ ⟨hx, hupper _ hx⟩)
  rw [sectionCone, hEq, one_mul]

end MongeAmpere
