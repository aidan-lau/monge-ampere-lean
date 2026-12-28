/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Defs.IsMongeAmpereMeasure
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Supporting affine functions and the sign of zero-boundary Aleksandrov solutions

Elementary facts used for the interior smoothness of zero-boundary solutions of `det D²Z = 1`
(`InteriorC2Alpha/HigherRegularity/DetOneInteriorSmooth.lean`):

* `ConvexOn.exists_affineMap_le_eq`: a convex function, continuous on an open set `G`, has a
  supporting affine function at every point of `G` (Hahn–Banach separation of the open
  epigraph).
* `exists_pos_add_smul_mem_frontier`: every ray from a point of a bounded open set meets its
  frontier at a positive parameter.
* `nonpos_of_convexOn_closure`: `Z ≤ 0` in `G` for `Z` convex on `Ḡ` with `Z = 0` on `∂G`.
* `neg_of_isMongeAmpereMeasure`: if moreover the Monge–Ampère measure of `Z` in `G` is Lebesgue
  measure, then `Z < 0` in `G` (if `Z(y) = 0` then `Z = 0` near `y`, so `∂Z` maps a ball to `{0}`).
-/

@[expose] public section

open MeasureTheory Set Metric
open scoped RealInnerProductSpace

namespace MongeAmpere

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A convex function, continuous on an open set `G`, has a supporting affine function at every
point of `G`. -/
theorem ConvexOn.exists_affineMap_le_eq {G : Set E} (hGo : IsOpen G) {Z : E → ℝ}
    (hZ : ConvexOn ℝ G Z) (hZc : ContinuousOn Z G) {x : E} (hx : x ∈ G) :
    ∃ ℓ : E →ᵃ[ℝ] ℝ, (∀ y ∈ G, ℓ y ≤ Z y) ∧ ℓ x = Z x := by
  set s : Set (E × ℝ) := {p | p.1 ∈ G ∧ Z p.1 < p.2} with hs_def
  have hs : IsOpen s := by
    have : s = (Prod.fst ⁻¹' G) ∩ (fun p : E × ℝ => p.2 - Z p.1) ⁻¹' Ioi 0 := by
      ext p
      simp [s, sub_pos]
    rw [this]
    exact ContinuousOn.isOpen_inter_preimage
      (continuous_snd.continuousOn.sub (hZc.comp continuous_fst.continuousOn fun p hp => hp))
      (hGo.preimage continuous_fst) isOpen_Ioi
  have hsc : Convex ℝ s := by
    intro p hp q hq a b ha hb hab
    refine ⟨hZ.1 hp.1 hq.1 ha hb hab, ?_⟩
    have h1 : Z (a • p.1 + b • q.1) ≤ a * Z p.1 + b * Z q.1 := hZ.2 hp.1 hq.1 ha hb hab
    change Z (a • p.1 + b • q.1) < a * p.2 + b * q.2
    rcases ha.lt_or_eq with ha' | ha'
    · have t1 := mul_pos ha' (sub_pos.2 hp.2)
      have t2 := mul_nonneg hb (sub_pos.2 hq.2).le
      nlinarith
    · have hb1 : b = 1 := by linarith
      subst ha' hb1
      simpa using hq.2
  have hnot : (x, Z x) ∉ s := fun h => lt_irrefl _ h.2
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hsc hs hnot
  set φ : E →L[ℝ] ℝ := f.comp (ContinuousLinearMap.inl ℝ E ℝ) with hφ
  set k : ℝ := -f ((0 : E), (1 : ℝ)) with hk_def
  have hf_apply : ∀ (y : E) (t : ℝ), f (y, t) = φ y - k * t := by
    intro y t
    have : ((y, t) : E × ℝ) = (y, (0 : ℝ)) + t • ((0 : E), (1 : ℝ)) :=
      Prod.ext (by simp) (by simp)
    rw [this, map_add, map_smul, smul_eq_mul]
    simp [φ, k]
    ring
  have hk : 0 < k := by
    have := hf (x, Z x + 1) ⟨hx, by linarith⟩
    rw [hf_apply, hf_apply] at this
    linarith
  refine ⟨(k⁻¹ • (φ : E →ₗ[ℝ] ℝ)).toAffineMap + AffineMap.const ℝ E (Z x - k⁻¹ * φ x), ?_, ?_⟩
  · intro y hy
    have key : ∀ ε > 0, φ y - k * (Z y + ε) < φ x - k * Z x := fun ε hε => by
      have := hf (y, Z y + ε) ⟨hy, by linarith⟩
      rwa [hf_apply, hf_apply] at this
    have h2 : φ y - k * Z y ≤ φ x - k * Z x := by
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      have := key (ε / k) (div_pos hε hk)
      rw [mul_add, mul_div_cancel₀ _ hk.ne'] at this
      linarith
    have h3 : k⁻¹ * (φ y - φ x) ≤ Z y - Z x := by
      rw [inv_mul_le_iff₀ hk]
      linarith
    change k⁻¹ * φ y + (Z x - k⁻¹ * φ x) ≤ Z y
    linarith
  · change k⁻¹ * φ x + (Z x - k⁻¹ * φ x) = Z x
    ring

/-- Every ray from a point `y` of a bounded open set `G` meets `∂G` at a positive parameter. -/
theorem exists_pos_add_smul_mem_frontier {G : Set E} (hGo : IsOpen G)
    (hGb : Bornology.IsBounded G) {y : E} (hy : y ∈ G) {v : E} (hv : v ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ y + a • v ∈ frontier G := by
  obtain ⟨R, hR⟩ := hGb.subset_closedBall y
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  set R' := max R 0 + 1 with hR'
  have hR'0 : 0 < R' := by have := le_max_right R 0; linarith
  set f : ℝ → E := fun a => y + |a| • v with hf
  have hfc : Continuous f := by fun_prop
  have hne : (f ⁻¹' G).Nonempty := ⟨0, by simpa [f] using hy⟩
  have hnu : f ⁻¹' G ≠ univ := by
    intro h
    have hmem : f (R' / ‖v‖) ∈ G := eq_univ_iff_forall.1 h (R' / ‖v‖)
    have := hR hmem
    rw [mem_closedBall, dist_eq_norm, show f (R' / ‖v‖) - y = |R' / ‖v‖| • v by simp [f],
      norm_smul, Real.norm_eq_abs, abs_abs, abs_of_pos (div_pos hR'0 hv0),
      div_mul_cancel₀ _ hv0.ne'] at this
    have := le_max_left R 0
    linarith
  obtain ⟨a, ha⟩ := nonempty_frontier_iff.2 ⟨hne, hnu⟩
  have hfa : f a ∈ frontier G := hfc.frontier_preimage_subset G ha
  refine ⟨|a|, abs_pos.2 fun h0 => ?_, hfa⟩
  rw [h0] at hfa
  have hfy : f 0 = y := by simp [f]
  rw [hfy, hGo.frontier_eq] at hfa
  exact hfa.2 hy

/-- `E` is nontrivial for `1 ≤ d`. -/
theorem nontrivial_euclideanSpace (hd : 1 ≤ d) : Nontrivial E :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)

/-- A function convex on `Ḡ` (bounded open `G`) and vanishing on `∂G` is `≤ 0` in `G`. -/
theorem nonpos_of_convexOn_closure (hd : 1 ≤ d) {G : Set E} (hGo : IsOpen G)
    (hGb : Bornology.IsBounded G) {Z : E → ℝ} (hZ : ConvexOn ℝ (closure G) Z)
    (hZ0 : ∀ x ∈ frontier G, Z x = 0) : ∀ y ∈ G, Z y ≤ 0 := by
  intro y hy
  have := nontrivial_euclideanSpace hd
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨a, ha, hpa⟩ := exists_pos_add_smul_mem_frontier hGo hGb hy hv
  obtain ⟨b, hb, hpb⟩ := exists_pos_add_smul_mem_frontier hGo hGb hy (neg_ne_zero.2 hv)
  have hab : 0 < a + b := by linarith
  have h1 : b / (a + b) + a / (a + b) = 1 := by
    rw [← add_div, add_comm b a, div_self hab.ne']
  have hcomb : (b / (a + b)) • (y + a • v) + (a / (a + b)) • (y + b • -v) = y := by
    calc _ = (b / (a + b) + a / (a + b)) • y + (b / (a + b) * a - a / (a + b) * b) • v := by
            module
      _ = y := by rw [h1, show b / (a + b) * a - a / (a + b) * b = 0 by ring]; simp
  have hcl : frontier G ⊆ closure G := frontier_subset_closure
  have := hZ.2 (hcl hpa) (hcl hpb) (by positivity) (by positivity) h1
  rw [hcomb, hZ0 _ hpa, hZ0 _ hpb] at this
  simpa using this

/-- If `Z` is convex on `Ḡ`, vanishes on `∂G` and its Monge–Ampère measure in `G` is Lebesgue
measure, then `Z < 0` in `G`. -/
theorem neg_of_isMongeAmpereMeasure (hd : 1 ≤ d) {G : Set E} (hGo : IsOpen G)
    (hGb : Bornology.IsBounded G) {Z : E → ℝ} (hZ : ConvexOn ℝ (closure G) Z)
    (hMA : IsMongeAmpereMeasure G Z volume) (hZ0 : ∀ x ∈ frontier G, Z x = 0) :
    ∀ y ∈ G, Z y < 0 := by
  have hle := nonpos_of_convexOn_closure hd hGo hGb hZ hZ0
  intro y hy
  refine lt_of_le_of_ne (hle y hy) fun hy0 => ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hGo y hy
  have hzero : ∀ x ∈ ball y r, Z x = 0 := by
    intro x hx
    have hx' : (2 : ℝ) • y - x ∈ ball y r := by
      rw [mem_ball, dist_eq_norm, show (2 : ℝ) • y - x - y = y - x by module, ← dist_eq_norm,
        dist_comm]
      exact hx
    have h := hZ.2 (subset_closure (hball hx)) (subset_closure (hball hx'))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hm : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • ((2 : ℝ) • y - x) = y := by module
    rw [hm, hy0, smul_eq_mul, smul_eq_mul] at h
    have := hle _ (hball hx)
    have := hle _ (hball hx')
    linarith
  have hsub : subdifferentialImage G Z (ball y (r / 2)) ⊆ {0} := by
    intro p hp
    obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 hp
    by_contra hp0
    have hpn : 0 < ‖p‖ := norm_pos_iff.2 (by simpa using hp0)
    set t := r / (2 * (‖p‖ + 1)) with ht_def
    have ht : 0 < t := by positivity
    have hx2 : x ∈ ball y r := ball_subset_ball (by linarith) hx
    have hz : x + t • p ∈ ball y r := by
      rw [mem_ball] at hx ⊢
      have htp : t * ‖p‖ ≤ r / 2 := by
        rw [ht_def, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [norm_nonneg p]
      calc dist (x + t • p) y ≤ dist (x + t • p) x + dist x y := dist_triangle _ _ _
        _ < r / 2 + r / 2 := by
          refine add_lt_add_of_le_of_lt ?_ hx
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
          exact htp
        _ = r := by ring
    have hpx' : Z x + ⟪p, x + t • p - x⟫ ≤ Z (x + t • p) := hpx (x + t • p) (hball hz)
    rw [hzero x hx2, hzero _ hz, add_sub_cancel_left, inner_smul_right,
      real_inner_self_eq_norm_sq] at hpx'
    have := mul_pos ht (pow_pos hpn 2)
    linarith
  have := nontrivial_euclideanSpace hd
  have hvol := hMA (ball y (r / 2)) ((ball_subset_ball (by linarith)).trans hball)
    measurableSet_ball
  have h0 : volume (ball y (r / 2)) = 0 := by
    rw [← hvol]
    exact measure_mono_null hsub (measure_singleton 0)
  exact (measure_ball_pos volume y (by positivity)).ne' h0

end MongeAmpere

end
