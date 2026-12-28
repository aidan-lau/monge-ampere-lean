/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.Sequences

/-!
# The Blaschke selection theorem

Fact F8 (`F:blaschke`): every sequence of nonempty compact convex subsets of a closed ball has a
subsequence converging in the Hausdorff metric to a compact convex set.

Convergence "in the Hausdorff metric" is expressed with `Metric.hausdorffDist` on sets:
`Tendsto (fun k => hausdorffDist (K (φ k)) K∞) atTop (𝓝 0)`. All sets involved are nonempty and
bounded, so the Hausdorff extended distance is finite and `hausdorffDist` is the genuine
Hausdorff distance.

## Main results

* `MongeAmpere.convex_of_tendsto_hausdorffDist`: a Hausdorff limit of convex sets is convex.
* `MongeAmpere.isClosed_setOf_convex_nonemptyCompacts`,
  `MongeAmpere.isCompact_setOf_convex_subset`: in `TopologicalSpace.NonemptyCompacts E` the
  convex sets form a closed set, and those contained in a fixed compact set a compact set.
* `MongeAmpere.exists_subseq_tendsto_hausdorffDist_of_subset_isCompact`: Blaschke selection
  inside a compact subset of a real normed space.
* `MongeAmpere.blaschke_selection`: the source form in `EuclideanSpace ℝ (Fin n)`.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology TopologicalSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Hausdorff extended distance of two nonempty bounded sets is finite. -/
theorem hausdorffEDist_ne_top_of_isCompact {α : Type*} [PseudoMetricSpace α] {s t : Set α}
    (hs : s.Nonempty) (hsc : IsCompact s) (ht : t.Nonempty) (htc : IsCompact t) :
    hausdorffEDist s t ≠ ⊤ :=
  hausdorffEDist_ne_top_of_nonempty_of_bounded hs ht hsc.isBounded htc.isBounded

/-- If the convex sets `K k` approximate the closed set `L` in the Hausdorff sense (each point
of `L` is close to `K k`, and each point of `K k` is close to `L`), then `L` is convex. -/
private theorem convex_of_forall_exists_approx {L : Set E} (hL : IsClosed L)
    (h : ∀ ε > 0, ∃ K : Set E, Convex ℝ K ∧ (∀ x ∈ L, ∃ y ∈ K, dist x y < ε) ∧
      ∀ y ∈ K, ∃ x ∈ L, dist y x < ε) : Convex ℝ L := by
  intro x hx y hy a b ha hb hab
  rw [← hL.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨K, hK, h1, h2⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨x', hx', hxx'⟩ := h1 x hx
  obtain ⟨y', hy', hyy'⟩ := h1 y hy
  obtain ⟨z, hz, hzz⟩ := h2 _ (hK hx' hy' ha hb hab)
  refine ⟨z, hz, ?_⟩
  have h3 : dist (a • x + b • y) (a • x' + b • y') < ε / 2 := by
    rw [dist_eq_norm] at hxx' hyy' ⊢
    have e : a • x + b • y - (a • x' + b • y') = a • (x - x') + b • (y - y') := by
      simp only [smul_sub]; abel
    rw [e]
    calc ‖a • (x - x') + b • (y - y')‖ ≤ a * ‖x - x'‖ + b * ‖y - y'‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < a * (ε / 2) + b * (ε / 2) := by
          rcases ha.eq_or_lt with rfl | ha'
          · have hb1 : b = 1 := by linarith
            subst hb1
            simpa using hyy'
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxx' ha')
              (mul_le_mul_of_nonneg_left hyy'.le hb)
      _ = ε / 2 := by rw [← add_mul, hab, one_mul]
  linarith [dist_triangle (a • x + b • y) (a • x' + b • y') z]

/-- **A Hausdorff limit of convex sets is convex.** If the nonempty bounded convex sets `K k`
converge in Hausdorff distance to the nonempty bounded closed set `L`, then `L` is convex
(used with `F:blaschke`). -/
theorem convex_of_tendsto_hausdorffDist {K : ℕ → Set E} {L : Set E}
    (hne : ∀ k, (K k).Nonempty) (hb : ∀ k, Bornology.IsBounded (K k)) (hc : ∀ k, Convex ℝ (K k))
    (hLne : L.Nonempty) (hLb : Bornology.IsBounded L) (hL : IsClosed L)
    (h : Tendsto (fun k => hausdorffDist (K k) L) atTop (𝓝 0)) : Convex ℝ L := by
  refine convex_of_forall_exists_approx hL fun ε hε => ?_
  obtain ⟨k, hk⟩ := ((tendsto_order.1 h).2 ε hε).exists
  have fin : hausdorffEDist (K k) L ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (hne k) hLne (hb k) hLb
  refine ⟨K k, hc k, fun x hx => ?_, fun y hy => exists_dist_lt_of_hausdorffDist_lt hy hk fin⟩
  obtain ⟨y, hy, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt' hx hk fin
  exact ⟨y, hy, by rwa [dist_comm]⟩

/-- In the Hausdorff metric on nonempty compact sets, the convex sets form a closed set. -/
theorem isClosed_setOf_convex_nonemptyCompacts :
    IsClosed {L : NonemptyCompacts E | Convex ℝ (L : Set E)} := by
  refine isClosed_of_closure_subset fun L hL => ?_
  refine convex_of_forall_exists_approx L.isCompact.isClosed fun ε hε => ?_
  obtain ⟨K, hK, hd⟩ := Metric.mem_closure_iff.1 hL ε hε
  rw [TopologicalSpace.NonemptyCompacts.dist_eq] at hd
  have fin : hausdorffEDist (L : Set E) K ≠ ⊤ :=
    hausdorffEDist_ne_top_of_isCompact L.nonempty L.isCompact K.nonempty K.isCompact
  refine ⟨K, hK, fun x hx => exists_dist_lt_of_hausdorffDist_lt hx hd fin, fun y hy => ?_⟩
  obtain ⟨x, hx, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt' hy hd fin
  exact ⟨x, hx, by rwa [dist_comm]⟩

/-- **Blaschke selection, compactness form** (`F:blaschke`). The nonempty compact convex
subsets of a fixed compact set form a compact set for the Hausdorff metric. -/
theorem isCompact_setOf_convex_subset {B : Set E} (hB : IsCompact B) :
    IsCompact {L : NonemptyCompacts E | Convex ℝ (L : Set E) ∧ (L : Set E) ⊆ B} := by
  have h : {L : NonemptyCompacts E | Convex ℝ (L : Set E) ∧ (L : Set E) ⊆ B} =
      {L : NonemptyCompacts E | (L : Set E) ⊆ B} ∩
        {L : NonemptyCompacts E | Convex ℝ (L : Set E)} := by
    ext L; exact and_comm
  rw [h]
  exact (NonemptyCompacts.isCompact_subsets_of_isCompact hB).inter_right
    isClosed_setOf_convex_nonemptyCompacts

/-- **Blaschke selection** (`F:blaschke`) inside a compact set `B` of a real normed space:
every sequence of nonempty compact convex subsets of `B` has a subsequence converging in
Hausdorff distance to a nonempty compact convex subset of `B`. -/
theorem exists_subseq_tendsto_hausdorffDist_of_subset_isCompact {B : Set E} (hB : IsCompact B)
    (K : ℕ → Set E) (hne : ∀ k, (K k).Nonempty) (hK : ∀ k, IsCompact (K k))
    (hc : ∀ k, Convex ℝ (K k)) (hsub : ∀ k, K k ⊆ B) :
    ∃ (L : Set E) (φ : ℕ → ℕ), StrictMono φ ∧ L.Nonempty ∧ IsCompact L ∧ Convex ℝ L ∧ L ⊆ B ∧
      Tendsto (fun k => hausdorffDist (K (φ k)) L) atTop (𝓝 0) := by
  let K' : ℕ → NonemptyCompacts E := fun k => ⟨⟨K k, hK k⟩, hne k⟩
  obtain ⟨L, ⟨hLc, hLB⟩, φ, hφ, hlim⟩ :=
    (isCompact_setOf_convex_subset hB).tendsto_subseq (x := K') fun k => ⟨hc k, hsub k⟩
  refine ⟨L, φ, hφ, L.nonempty, L.isCompact, hLc, hLB, ?_⟩
  have := tendsto_iff_dist_tendsto_zero.1 hlim
  simp only [TopologicalSpace.NonemptyCompacts.dist_eq] at this
  exact this

/-- **Blaschke selection theorem** (`F:blaschke`). Every sequence of nonempty compact convex
subsets of the closed ball `closedBall 0 R` of `ℝⁿ` has a subsequence converging in the
Hausdorff metric to a compact convex set; the limit is nonempty and lies in the same ball. -/
theorem blaschke_selection {n : ℕ} {R : ℝ} (K : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ k, (K k).Nonempty) (hK : ∀ k, IsCompact (K k)) (hc : ∀ k, Convex ℝ (K k))
    (hsub : ∀ k, K k ⊆ closedBall 0 R) :
    ∃ (L : Set (EuclideanSpace ℝ (Fin n))) (φ : ℕ → ℕ), StrictMono φ ∧ L.Nonempty ∧
      IsCompact L ∧ Convex ℝ L ∧ L ⊆ closedBall 0 R ∧
      Tendsto (fun k => hausdorffDist (K (φ k)) L) atTop (𝓝 0) :=
  exists_subseq_tendsto_hausdorffDist_of_subset_isCompact (isCompact_closedBall 0 R) K hne hK hc
    hsub

end MongeAmpere

end
