/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.MetricSpace.Holder
public import MongeAmpere.Defs.IsLocallyHolderOn

/-!
# Gluing local Hölder representatives

If every point of an open set `U ⊆ ℝ^d` has a ball on which `w` agrees a.e. with a
`β`-Hölder function (`β > 0`), then `w` has one representative on `U` that is
`β`-Hölder on every compact subset of `U`.

* `exists_holderOnWith_of_isCompact_of_locally'`: continuity plus local Hölder bounds give a
  Hölder bound on a compact set (Lebesgue number lemma; copy of
  `exists_holderOnWith_of_isCompact_of_locally` of
  `Boundary/HigherRegularity/HolderCompactCover.lean`, whose import closure is not allowed here).
* `exists_isLocallyHolderOn_of_local`: the gluing statement.
-/

public section

open MeasureTheory Set Filter Metric
open scoped NNReal ENNReal Topology

namespace MongeAmpere.HolderGluing

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The converse of `HolderOnWith.dist_le`. -/
theorem holderOnWith_of_forall_dist_le' {Y : Type*} [PseudoMetricSpace Y] {f : E → Y}
    {s : Set E} {K γ : ℝ≥0} (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ K * dist x y ^ (γ : ℝ)) :
    HolderOnWith K γ f s := by
  intro x hx y hy
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg γ.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

/-- A compact set has a uniform Hölder estimate if the function is continuous on it
and has a Hölder estimate on a neighbourhood of every point. -/
theorem exists_holderOnWith_of_isCompact_of_locally' {S : Set E} (hS : IsCompact S) {f : E → ℝ}
    (hf : ContinuousOn f S) {α : ℝ≥0}
    (h : ∀ x ∈ S, ∃ r > (0 : ℝ), ∃ C : ℝ≥0, HolderOnWith C α f (S ∩ ball x r)) :
    ∃ C, HolderOnWith C α f S := by
  classical
  have h' (i : S) := h i i.property
  choose r hr K hK using h'
  have hCover : S ⊆ ⋃ i : S, ball (i : E) (r i) := fun x hx =>
    mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hr ⟨x, hx⟩)⟩
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover (fun i : S => ball (i : E) (r i))
    (fun _ => isOpen_ball) hCover
  let I := {i : S // i ∈ t}
  have hCover' : S ⊆ ⋃ i : I, ball (i.val : E) (r i.val) := by
    intro x hx
    obtain ⟨i, hi, hix⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hix⟩
  obtain ⟨δ, hδ, hLeb⟩ := lebesgue_number_lemma_of_metric hS (fun _ : I => isOpen_ball) hCover'
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hf
  let B' := max 0 B
  let K' : ℝ≥0 := ∑ i ∈ t, K i
  let L := Real.toNNReal (2 * B' / δ ^ (α : ℝ))
  let C := max K' L
  have hB' : 0 ≤ B' := le_max_left _ _
  have hL : (L : ℝ) = 2 * B' / δ ^ (α : ℝ) :=
    Real.coe_toNNReal _ (div_nonneg (by positivity) (Real.rpow_nonneg hδ.le _))
  refine ⟨C, holderOnWith_of_forall_dist_le' fun x hx y hy => ?_⟩
  by_cases hxy : dist x y < δ
  · obtain ⟨i, hi⟩ := hLeb x hx
    have hx' : x ∈ S ∩ ball (i.val : E) (r i.val) := ⟨hx, hi (mem_ball_self hδ)⟩
    have hy' : y ∈ S ∩ ball (i.val : E) (r i.val) := ⟨hy, hi (mem_ball.mpr (by rwa [dist_comm]))⟩
    have hKi : K i.val ≤ C :=
      (Finset.single_le_sum (fun _ _ => zero_le) i.property).trans (le_max_left K' L)
    exact ((hK i.val).mono_const hKi).dist_le hx' hy'
  · have hδ' := Real.rpow_pos_of_pos hδ (α : ℝ)
    have hLC : (L : ℝ) ≤ (C : ℝ) := by exact_mod_cast le_max_right K' L
    rw [dist_eq_norm]
    calc
      _ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
      _ ≤ B' + B' := add_le_add ((hB x hx).trans (le_max_right _ _))
        ((hB y hy).trans (le_max_right _ _))
      _ = (L : ℝ) * δ ^ (α : ℝ) := by rw [hL, div_mul_cancel₀ _ hδ'.ne']; ring
      _ ≤ _ := mul_le_mul hLC (Real.rpow_le_rpow hδ.le (le_of_not_gt hxy) α.coe_nonneg)
        hδ'.le C.coe_nonneg

/-- Local Hölder representatives of `w` on balls around every point of the open set `U` glue
to a single representative that is `β`-Hölder on every compact subset of `U`. -/
theorem exists_isLocallyHolderOn_of_local {U : Set E} (_hU : IsOpen U) {w : E → ℝ}
    {β : ℝ≥0} (hβ : 0 < β)
    (h : ∀ x ∈ U, ∃ r > (0 : ℝ), ball x r ⊆ U ∧ ∃ v : E → ℝ,
      v =ᵐ[volume.restrict (ball x r)] w ∧ ∃ C : ℝ≥0, HolderOnWith C β v (ball x r)) :
    ∃ v : E → ℝ, v =ᵐ[volume.restrict U] w ∧ IsLocallyHolderOn β U v := by
  classical
  choose! r hr hrU v hv C hC using h
  let V : E → ℝ := fun y => if y ∈ U then v y y else w y
  -- `V` agrees with the local representative on each ball
  have hEq : ∀ x ∈ U, EqOn V (v x) (ball x (r x)) := by
    intro x hx y hy
    have hyU : y ∈ U := hrU x hx hy
    simp only [V, hyU, ↓reduceIte]
    set O := ball x (r x) ∩ ball y (r y)
    have hO : IsOpen O := isOpen_ball.inter isOpen_ball
    have hyO : y ∈ O := ⟨hy, mem_ball_self (hr y hyU)⟩
    have h1 : v x =ᵐ[volume.restrict O] w :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hv x hx)
    have h2 : v y =ᵐ[volume.restrict O] w :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hv y hyU)
    have := Measure.eqOn_open_of_ae_eq (h2.trans h1.symm) hO
      (((hC y hyU).continuousOn hβ).mono inter_subset_right)
      (((hC x hx).continuousOn hβ).mono inter_subset_left)
    exact this hyO
  refine ⟨V, ?_, ?_⟩
  · -- a.e. equality through a countable subcover
    obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun i : U => ball (i : E) (r i)) (fun _ => isOpen_ball)
    have hUeq : U = ⋃ i ∈ T, ball ((i : U) : E) (r i) := by
      rw [hT]
      refine Subset.antisymm (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hr y hy)⟩) ?_
      exact iUnion_subset fun i => hrU i i.property
    have : ∀ᵐ y ∂volume.restrict (⋃ i ∈ T, ball ((i : U) : E) (r i)), V y = w y := by
      rw [ae_restrict_biUnion_iff _ hTc]
      intro i _
      filter_upwards [hv i i.property, ae_restrict_mem measurableSet_ball] with y hy hyb
      rw [hEq i i.property hyb, hy]
    rw [← hUeq] at this
    exact this
  · intro K hKU hK
    have hcont : ContinuousOn V U := by
      intro x hx
      have hc : ContinuousAt (v x) x :=
        ((hC x hx).continuousOn hβ).continuousAt (isOpen_ball.mem_nhds (mem_ball_self (hr x hx)))
      have hev : V =ᶠ[𝓝 x] v x :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self (hr x hx))) (hEq x hx)
      exact (hc.congr hev.symm).continuousWithinAt
    refine exists_holderOnWith_of_isCompact_of_locally' hK (hcont.mono hKU) fun x hx => ?_
    refine ⟨r x, hr x (hKU hx), C x, ?_⟩
    intro y hy z hz
    rw [hEq x (hKU hx) hy.2, hEq x (hKU hx) hz.2]
    exact hC x (hKU hx) y hy.2 z hz.2

end MongeAmpere.HolderGluing

end
