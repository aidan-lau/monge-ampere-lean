/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Compactness.GraphConvergence
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Truncated upper graphs

Source: O. Savin, JAMS 2013 (arXiv 1101.5436), §2, the Remark after Definition 2.3 ("when we
restrict the Hausdorff distance to the nonempty closed sets of a compact set we obtain a compact
metric space").

Upper graphs are unbounded, so Blaschke selection is applied to their truncations
`trunc H A = A ∩ {x_{n+1} ≤ H}`. For sets that are closed upwards and whose fibres all reach the
height `H` (`IsUpFull H A`), the extended Hausdorff distance is controlled by that of the
truncations (`hausdorffEDist_le_hausdorffEDist_trunc`). A Hausdorff limit `L` of truncations keeps
the vertical structure below `H` (`IsUpBelow`, `isUpBelow_of_tendsto`), and the full limit set is
its upward closure `upClosure L` (`trunc_upClosure`, `tendsto_hausdorffEDist_upClosure`).
-/

public section

open Set Filter Topology Metric
open scoped ENNReal NNReal Pointwise

namespace MongeAmpere.BoundaryViscosity

variable {n : ℕ}

local notation "P" n => EuclideanSpace ℝ (Fin n) × ℝ

/-- Truncation at height `H`: `A ∩ {x_{n+1} ≤ H}`. -/
@[expose] def trunc (H : ℝ) (A : Set (P n)) : Set (P n) := A ∩ {p | p.2 ≤ H}

/-- Upward closure: `{(x, s) : ∃ (x, t) ∈ L, t ≤ s}`. -/
@[expose] def upClosure (L : Set (P n)) : Set (P n) := {p | ∃ q ∈ L, q.1 = p.1 ∧ q.2 ≤ p.2}

/-- `A` is closed upwards and every fibre of `A` reaches the height `H`. -/
@[expose] def IsUpFull (H : ℝ) (A : Set (P n)) : Prop :=
  (∀ p ∈ A, ∀ s : ℝ, p.2 ≤ s → (p.1, s) ∈ A) ∧ ∀ p ∈ A, (p.1, H) ∈ A

/-- `L` lies below `H` and is closed upwards below `H`. -/
@[expose] def IsUpBelow (H : ℝ) (L : Set (P n)) : Prop :=
  ∀ q ∈ L, q.2 ≤ H ∧ ∀ s : ℝ, q.2 ≤ s → s ≤ H → (q.1, s) ∈ L

theorem IsUpFull.isUpBelow_trunc {H : ℝ} {A : Set (P n)} (hA : IsUpFull H A) :
    IsUpBelow H (trunc H A) :=
  fun q hq => ⟨hq.2, fun s hs hsH => ⟨hA.1 q hq.1 s hs, hsH⟩⟩

/-- **Truncation controls the Hausdorff distance** of sets that are closed upwards with fibres
reaching `H`. -/
theorem hausdorffEDist_le_hausdorffEDist_trunc {H : ℝ} {A B : Set (P n)} (hA : IsUpFull H A)
    (hB : IsUpFull H B) : hausdorffEDist A B ≤ hausdorffEDist (trunc H A) (trunc H B) := by
  have side : ∀ {A B : Set (P n)}, IsUpFull H A → IsUpFull H B → ∀ p ∈ A,
      infEDist p B ≤ hausdorffEDist (trunc H A) (trunc H B) := by
    intro A B hA hB p hp
    by_cases hpH : p.2 ≤ H
    · exact (infEDist_anti inter_subset_left).trans
        (infEDist_le_hausdorffEDist_of_mem ⟨hp, hpH⟩)
    · push Not at hpH
      have hp' : (p.1, H) ∈ trunc H A := ⟨hA.2 p hp, le_refl H⟩
      refine le_trans ?_ (infEDist_le_hausdorffEDist_of_mem hp')
      refine le_infEDist.2 fun q hq => ?_
      have hq' : (q.1, q.2 + (p.2 - H)) ∈ B := hB.1 q hq.1 _ (by linarith)
      refine (infEDist_le_edist_of_mem hq').trans (le_of_eq ?_)
      have e : dist p.2 (q.2 + (p.2 - H)) = dist H q.2 := by
        rw [Real.dist_eq, Real.dist_eq]
        congr 1
        ring
      rw [Prod.edist_eq, Prod.edist_eq, edist_dist p.2, edist_dist H, e]
  refine hausdorffEDist_le_of_infEDist (side hA hB) fun p hp => ?_
  rw [hausdorffEDist_comm]
  exact side hB hA p hp

/-- A Hausdorff limit of sets that are closed upwards below `H` is closed upwards below `H`
(the bound `q.2 ≤ H` on the limit is assumed, e.g. from Blaschke's ambient box). -/
theorem isUpBelow_of_tendsto {H : ℝ} {T : ℕ → Set (P n)} {L : Set (P n)}
    (hT : ∀ k, IsUpBelow H (T k)) (hL : IsClosed L) (hLH : ∀ q ∈ L, q.2 ≤ H)
    (h : Tendsto (fun k => hausdorffEDist (T k) L) atTop (𝓝 0)) : IsUpBelow H L := by
  intro q hq
  refine ⟨hLH q hq, fun s hs hsH => ?_⟩
  obtain ⟨p, hpmem, hp⟩ := exists_tendsto_of_tendsto_hausdorffEDist h hq
  have hp1 : Tendsto (fun k => (p k).1) atTop (𝓝 q.1) := (continuous_fst.tendsto _).comp hp
  have hp2 : Tendsto (fun k => (p k).2) atTop (𝓝 q.2) := (continuous_snd.tendsto _).comp hp
  have hsk : Tendsto (fun k => min H (s + ((p k).2 - q.2))) atTop (𝓝 (min H (s + (q.2 - q.2)))) :=
    tendsto_const_nhds.min (tendsto_const_nhds.add (hp2.sub tendsto_const_nhds))
  rw [sub_self, add_zero, min_eq_right hsH] at hsk
  refine mem_of_frequently_of_tendsto_hausdorffEDist hL h (hp1.prodMk_nhds hsk) ?_
  refine (hpmem.mono fun k hk => ?_).frequently
  obtain ⟨hkH, hkup⟩ := hT k (p k) hk
  exact hkup _ (le_min hkH (by linarith)) (min_le_left _ _)

/-- For `L` closed upwards below `H`, truncating the upward closure gives `L` back. -/
theorem trunc_upClosure {H : ℝ} {L : Set (P n)} (hL : IsUpBelow H L) :
    trunc H (upClosure L) = L := by
  ext p
  constructor
  · rintro ⟨⟨q, hq, hq1, hq2⟩, hpH⟩
    have := (hL q hq).2 p.2 hq2 hpH
    rwa [hq1] at this
  · intro hp
    exact ⟨⟨p, hp, rfl, le_rfl⟩, (hL p hp).1⟩

/-- The upward closure of a set closed upwards below `H` is closed upwards with fibres reaching
`H`. -/
theorem isUpFull_upClosure {H : ℝ} {L : Set (P n)} (hL : IsUpBelow H L) :
    IsUpFull H (upClosure L) := by
  refine ⟨fun p ⟨q, hq, hq1, hq2⟩ s hs => ⟨q, hq, hq1, hq2.trans hs⟩, fun p ⟨q, hq, hq1, _⟩ => ?_⟩
  exact ⟨(q.1, H), (hL q hq).2 H (hL q hq).1 le_rfl, hq1, le_rfl⟩

/-- If the truncations converge to `L`, the full sets converge to `upClosure L`. -/
theorem tendsto_hausdorffEDist_upClosure {H : ℝ} {A : ℕ → Set (P n)} {L : Set (P n)}
    (hA : ∀ k, IsUpFull H (A k)) (hL : IsUpBelow H L)
    (h : Tendsto (fun k => hausdorffEDist (trunc H (A k)) L) atTop (𝓝 0)) :
    Tendsto (fun k => hausdorffEDist (A k) (upClosure L)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => (zero_le : (0 : ℝ≥0∞) ≤ _)) fun k => ?_
  have := hausdorffEDist_le_hausdorffEDist_trunc (hA k) (isUpFull_upClosure hL)
  rwa [trunc_upClosure hL] at this

/-- The upward closure of a compact set is closed (`L + ({0} × [0, ∞))`). -/
theorem isClosed_upClosure {L : Set (P n)} (hL : IsCompact L) : IsClosed (upClosure L) := by
  have hV : IsClosed {v : P n | v.1 = 0 ∧ 0 ≤ v.2} :=
    (isClosed_eq continuous_fst continuous_const).inter
      (isClosed_le continuous_const continuous_snd)
  have hcl := hV.vadd_left_of_isCompact hL
  convert hcl using 1
  ext p
  rw [Set.mem_vadd]
  constructor
  · rintro ⟨q, hq, hq1, hq2⟩
    refine ⟨q, hq, (0, p.2 - q.2), ⟨rfl, by linarith⟩, ?_⟩
    rw [vadd_eq_add]
    ext
    · simp [hq1]
    · simp
  · rintro ⟨q, hq, v, ⟨hv1, hv2⟩, hqv⟩
    rw [vadd_eq_add] at hqv
    refine ⟨q, hq, ?_, ?_⟩
    · rw [← hqv]
      simp [hv1]
    · rw [← hqv]
      simp only [Prod.snd_add]
      linarith

/-- Convergence in `NonemptyCompacts` gives convergence in the extended Hausdorff distance. -/
theorem tendsto_hausdorffEDist_of_tendsto_nonemptyCompacts
    {K : ℕ → TopologicalSpace.NonemptyCompacts (P n)} {L : TopologicalSpace.NonemptyCompacts (P n)}
    (h : Tendsto K atTop (𝓝 L)) :
    Tendsto (fun k => hausdorffEDist (K k : Set (P n)) (L : Set (P n))) atTop (𝓝 0) := by
  have h1 := tendsto_iff_dist_tendsto_zero.1 h
  simp only [TopologicalSpace.NonemptyCompacts.dist_eq] at h1
  have h2 := ENNReal.tendsto_ofReal h1
  rw [ENNReal.ofReal_zero] at h2
  refine h2.congr fun k => ?_
  rw [hausdorffDist, ENNReal.ofReal_toReal]
  exact hausdorffEDist_ne_top_of_nonempty_of_bounded (K k).nonempty L.nonempty
    (K k).isCompact.isBounded L.isCompact.isBounded

/-! ### Graphs and data graphs are closed upwards with full fibres -/

/-- The closed upper graph of a function bounded above by `H` is closed upwards with fibres
reaching `H`. -/
theorem isUpFull_closure_upperGraph {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {H : ℝ} (hH : ∀ x ∈ Ω, u x ≤ H) :
    IsUpFull H (closure (upperGraph Ω u)) := by
  have up : ∀ p ∈ closure (upperGraph Ω u), ∀ s : ℝ, p.2 ≤ s →
      (p.1, s) ∈ closure (upperGraph Ω u) := by
    intro p hp s hs
    obtain ⟨x, t⟩ := p
    have := mem_closure_upperGraph_iff.1 hp
    exact mem_closure_upperGraph_iff.2 (this.trans (by exact_mod_cast hs))
  refine ⟨up, fun p hp => ?_⟩
  have hx := fst_mem_closure_of_mem_closure_upperGraph hp
  have hsub : Ω ×ˢ ({H} : Set ℝ) ⊆ upperGraph Ω u := by
    rintro ⟨x, s⟩ ⟨hx, hs⟩
    rw [mem_singleton_iff] at hs
    exact ⟨hx, hs ▸ hH x hx⟩
  have := closure_mono hsub
  rw [closure_prod_eq, closure_singleton] at this
  exact this ⟨hx, rfl⟩

/-- The closure of a data graph with data `≤ H` is closed upwards with fibres reaching `H`. -/
theorem isUpFull_closure_dataGraph {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → EReal} {H : ℝ} (hH : ∀ z ∈ frontier Ω, φ z ≤ H) :
    IsUpFull H (closure (dataGraph Ω φ)) := by
  refine ⟨fun p hp s hs => ?_, fun p hp => ?_⟩
  · set τ : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ :=
      fun q => (q.1, q.2 + (s - p.2)) with hτ
    have hτc : Continuous τ := by fun_prop
    have hτD : MapsTo τ (dataGraph Ω φ) (dataGraph Ω φ) := by
      rintro q ⟨hq1, hq2⟩
      refine ⟨hq1, hq2.trans ?_⟩
      exact_mod_cast (by linarith : q.2 ≤ q.2 + (s - p.2))
    have := map_mem_closure hτc hp hτD
    simp only [hτ, add_sub_cancel] at this
    exact this
  · have h1 : p.1 ∈ frontier Ω := by
      have h2 := image_closure_subset_closure_image continuous_fst (mem_image_of_mem Prod.fst hp)
      have h3 : Prod.fst '' dataGraph Ω φ ⊆ frontier Ω := by
        rintro x ⟨q, hq, rfl⟩
        exact hq.1
      exact (closure_minimal h3 isClosed_frontier) h2
    exact subset_closure ⟨h1, hH p.1 h1⟩

end MongeAmpere.BoundaryViscosity

end
