/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Alexandrov.DiscreteSolution
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Discrete approximations of Lebesgue measure on `U`

Partition `U` into finitely many pieces `P j ⊆ ball (x j) δ` with nodes `x j ∈ U`, and solve the
discrete problem with weights `|P j|`. The resulting solution has Alexandrov measure between the
Lebesgue measures of an inner and an outer `δ`-approximation of each set.
-/

public section

namespace MongeAmpere

open Filter Function MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

variable {n : ℕ} {U : Set (Space n)}

/-- Approximate solutions with discrete Alexandrov measures of mesh `δ`. -/
theorem exists_approx_alexandrov_solution [NeZero n] (hU_open : IsOpen U)
    (hU_conv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : Space n → ℝ, ContinuousOn u (closure U) ∧ ConvexOn ℝ U u ∧
      (∀ y ∈ frontier U, u y = 0) ∧ (∀ z ∈ closure U, u z ≤ 0) ∧
      (∀ E : Set (Space n), volume {y | y ∈ U ∧ ball y δ ⊆ E} ≤
        volume (subgradientImage U u E)) ∧
      (∀ E : Set (Space n), volume (subgradientImage U u E) ≤ volume (U ∩ thickening δ E)) := by
  classical
  obtain ⟨t, htU, htfin, hcover⟩ :=
    finite_approx_of_totallyBounded (hU_bdd.isCompact_closure.totallyBounded.subset subset_closure)
      δ hδ
  set T := htfin.toFinset
  set e : Fin T.card ≃ T := T.equivFin.symm
  set x : Fin T.card → Space n := fun j ↦ (e j : Space n)
  have hx : Function.Injective x := Subtype.val_injective.comp e.injective
  have hxU (j : Fin T.card) : x j ∈ U := htU (htfin.mem_toFinset.mp (e j).2)
  set P : Fin T.card → Set (Space n) :=
    fun j ↦ (U ∩ ball (x j) δ) \ ⋃ i, ⋃ (_ : i < j), ball (x i) δ
  have hPm (j : Fin T.card) : MeasurableSet (P j) :=
    (hU_open.measurableSet.inter measurableSet_ball).diff
      (MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_ball)
  have hPU (j : Fin T.card) : P j ⊆ U := fun y hy ↦ hy.1.1
  have hPball (j : Fin T.card) : P j ⊆ ball (x j) δ := fun y hy ↦ hy.1.2
  have hPdisj : Pairwise (Disjoint on P) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · refine Set.disjoint_left.mpr fun y hyi hyj ↦ hyj.2 ?_
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hlt, hPball i hyi⟩⟩
    · refine Set.disjoint_left.mpr fun y hyi hyj ↦ hyi.2 ?_
      exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hlt, hPball j hyj⟩⟩
  have hPcover : ∀ y ∈ U, ∃ j, y ∈ P j := by
    intro y hy
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.mp (hcover hy)
    set s := Finset.univ.filter fun j ↦ y ∈ ball (x j) δ
    have hne : s.Nonempty := by
      refine ⟨e.symm ⟨c, htfin.mem_toFinset.mpr hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simp only [x, Equiv.apply_symm_apply]
      exact hyc
    refine ⟨s.min' hne, ⟨hy, (Finset.mem_filter.mp (s.min'_mem hne)).2⟩, fun hmem ↦ ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
    obtain ⟨hlt, hyi⟩ := mem_iUnion.mp hi
    have := s.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi⟩)
    exact absurd hlt (not_lt.mpr this)
  set a : Fin T.card → ℝ≥0∞ := fun j ↦ volume (P j)
  have ha (j : Fin T.card) : a j ≠ ∞ :=
    ne_top_of_le_ne_top (hU_bdd.measure_lt_top (μ := volume)).ne (measure_mono (hPU j))
  obtain ⟨u, hcont, hconv, hfr, hnp, hvol⟩ :=
    exists_discrete_alexandrov_solution hU_open hU_conv hU_bdd hxU hx ha
  have hsum (E : Set (Space n)) : volume (subgradientImage U u E) =
      volume (⋃ j ∈ Finset.univ.filter (fun j ↦ x j ∈ E), P j) := by
    rw [hvol E, measure_biUnion_finset (fun i _ j _ hij ↦ hPdisj hij) (fun j _ ↦ hPm j)]
  refine ⟨u, hcont, hconv, hfr, hnp, fun E ↦ ?_, fun E ↦ ?_⟩
  · rw [hsum E]
    refine measure_mono fun y hy ↦ ?_
    obtain ⟨hyU, hyE⟩ := hy
    obtain ⟨j, hj⟩ := hPcover y hyU
    refine mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyE ?_⟩, hj⟩
    rw [mem_ball, dist_comm]
    exact hPball j hj
  · rw [hsum E]
    refine measure_mono fun y hy ↦ ?_
    obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp hy
    exact ⟨hPU j hyj, mem_thickening_iff.mpr ⟨x j, (Finset.mem_filter.mp hj).2, hPball j hyj⟩⟩

end MongeAmpere
