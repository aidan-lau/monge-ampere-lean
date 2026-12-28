/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Convex geometry used by the localization theorem

PDE-free facts about convex sets and convex functions used by the later modules:

* nearest boundary points of an open set and Lemma E (`lem:E`);
* the frontier of a convex body (`F:body`);
* the distance to the boundary through a supporting half-space and the slab width
  (used in the proof of `lem:K`);
* the maximum principle for convex functions on a compact convex set (`lem:K#nonpositive`);
* a convex function on the interior of a convex body which is continuous on the body is convex
  on the body (`F:body`);
* segments leaving a ball (used in `thm:1`).

Each statement is given under the weakest ambient assumptions under which its proof runs
(a real normed space, or a real inner product space); all of them apply to
`EuclideanSpace ℝ (Fin n)`.
-/

public section

namespace MongeAmpere

open Set Metric
open scoped InnerProductSpace

/-! ### Normed-space facts -/

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bounded set in a nontrivial real normed space is not the whole space. -/
theorem ne_univ_of_isBounded [Nontrivial E] {Ω : Set E} (hb : Bornology.IsBounded Ω) :
    Ω ≠ univ := by
  rintro rfl
  exact NormedSpace.unbounded_univ ℝ E hb

/-- The frontier of an open proper subset containing a point is nonempty. -/
theorem frontier_nonempty_of_ne_univ {Ω : Set E} (hne : Ω ≠ univ) {X : E} (hX : X ∈ Ω) :
    (frontier Ω).Nonempty :=
  nonempty_frontier_iff.2 ⟨⟨X, hX⟩, hne⟩

/-- A point of an open proper subset has positive distance to the frontier. -/
theorem infDist_frontier_pos {Ω : Set E} (hΩ : IsOpen Ω) (hne : Ω ≠ univ) {X : E} (hX : X ∈ Ω) :
    0 < infDist X (frontier Ω) := by
  rw [← isClosed_frontier.notMem_iff_infDist_pos (frontier_nonempty_of_ne_univ hne hX),
    hΩ.frontier_eq]
  exact fun h => h.2 hX

/-- The open ball about a point of an open set whose radius is the distance to the frontier is
contained in the set (`lem:E#ball-inside`). -/
theorem ball_infDist_frontier_subset {Ω : Set E} (hΩ : IsOpen Ω) (hne : Ω ≠ univ) {X : E}
    (hX : X ∈ Ω) : ball X (infDist X (frontier Ω)) ⊆ Ω := by
  refine (convex_ball X _).isPreconnected.subset_left_of_subset_union hΩ
    (isClosed_closure (s := Ω)).isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) ?_
    ⟨X, mem_ball_self (infDist_frontier_pos hΩ hne hX), hX⟩
  intro y hy
  have hy' : y ∉ frontier Ω := ball_infDist_subset_compl hy
  rw [hΩ.frontier_eq] at hy'
  by_cases h : y ∈ Ω
  · exact Or.inl h
  · exact Or.inr fun hc => hy' ⟨hc, h⟩

/-- A nearest frontier point exists (`lem:E`, existence of `p`). -/
theorem exists_mem_frontier_dist_eq_infDist [FiniteDimensional ℝ E] {Ω : Set E}
    (hne : Ω ≠ univ) {X : E} (hX : X ∈ Ω) :
    ∃ p ∈ frontier Ω, dist X p = infDist X (frontier Ω) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨p, hp, h⟩ :=
    isClosed_frontier.exists_infDist_eq_dist (frontier_nonempty_of_ne_univ hne hX) X
  exact ⟨p, hp, h.symm⟩

/-- A convex body with nonempty interior is the closure of its interior (`F:body`). -/
theorem closure_interior_eq_of_convex {K : Set E} (hK : IsClosed K) (hc : Convex ℝ K)
    (hne : (interior K).Nonempty) : closure (interior K) = K := by
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hne, hK.closure_eq]

/-- The interior of a convex body with nonempty interior has the same frontier as the body
(`F:body`). -/
theorem frontier_interior_eq_of_convex {K : Set E} (hK : IsClosed K) (hc : Convex ℝ K)
    (hne : (interior K).Nonempty) : frontier (interior K) = frontier K := by
  rw [frontier, closure_interior_eq_of_convex hK hc hne, interior_interior, hK.frontier_eq]

/-- A compact set in a nontrivial real normed space is not the whole space. -/
theorem ne_univ_of_isCompact [Nontrivial E] {K : Set E} (hK : IsCompact K) : K ≠ univ :=
  ne_univ_of_isBounded hK.isBounded

/-- The interior of a compact set in a nontrivial real normed space is not the whole space. -/
theorem interior_ne_univ_of_isCompact [Nontrivial E] {K : Set E} (hK : IsCompact K) :
    interior K ≠ univ :=
  ne_univ_of_isBounded (hK.isBounded.subset interior_subset)

/-- The frontier facts of a convex body (`F:body`), collected: for `K` compact convex with
nonempty interior, `closure (interior K) = K`, `frontier (interior K) = frontier K`,
`frontier K = K \ interior K`, and `interior K` is open, convex and bounded. -/
theorem convexBody_interior_facts {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K)
    (hne : (interior K).Nonempty) :
    closure (interior K) = K ∧ frontier (interior K) = frontier K ∧
      frontier K = K \ interior K ∧ IsOpen (interior K) ∧ Convex ℝ (interior K) ∧
      Bornology.IsBounded (interior K) :=
  ⟨closure_interior_eq_of_convex hK.isClosed hc hne,
    frontier_interior_eq_of_convex hK.isClosed hc hne, hK.isClosed.frontier_eq,
    isOpen_interior, hc.interior, hK.isBounded.subset interior_subset⟩

/-- From a point `x` of a compact set `K`, the ray in a nonzero direction `v` meets the frontier
of `K`. -/
theorem exists_nonneg_add_smul_mem_frontier {K : Set E} (hK : IsCompact K) {x v : E}
    (hx : x ∈ K) (hv : v ≠ 0) : ∃ t : ℝ, 0 ≤ t ∧ x + t • v ∈ frontier K := by
  have hcont : Continuous fun t : ℝ => x + t • v := by fun_prop
  set S : Set ℝ := (fun t : ℝ => x + t • v) ⁻¹' K with hS
  have hSc : IsClosed S := hK.isClosed.preimage hcont
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall x
  have hSb : S ⊆ closedBall (0 : ℝ) (R / ‖v‖) := by
    intro t ht
    have h1 : dist (x + t • v) x ≤ R := hR ht
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul] at h1
    rw [mem_closedBall, dist_zero_right, le_div_iff₀ (norm_pos_iff.2 hv)]
    exact h1
  have hScomp : IsCompact S :=
    Metric.isCompact_of_isClosed_isBounded hSc (isBounded_closedBall.subset hSb)
  have h0 : (0 : ℝ) ∈ S := by simpa [hS] using hx
  obtain ⟨t, htS, htmax⟩ := hScomp.exists_isGreatest ⟨0, h0⟩
  refine ⟨t, htmax h0, ?_⟩
  rw [hK.isClosed.frontier_eq]
  refine ⟨htS, fun hint => ?_⟩
  have hopen : IsOpen ((fun t : ℝ => x + t • v) ⁻¹' interior K) :=
    isOpen_interior.preimage hcont
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen t hint
  have hmem : t + ε / 2 ∈ ball t ε := by
    rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith
  have hK' : x + (t + ε / 2) • v ∈ K := interior_subset (hball hmem)
  have : t + ε / 2 ≤ t := htmax hK'
  linarith

/-- **Maximum principle for convex functions** (`lem:K#nonpositive`). A convex function on a
compact convex set which is nonpositive on the frontier is nonpositive on the whole set. -/
theorem convexOn_nonpos_of_frontier_nonpos [Nontrivial E] {K : Set E} (hK : IsCompact K)
    {w : E → ℝ} (hw : ConvexOn ℝ K w) (hfr : ∀ x ∈ frontier K, w x ≤ 0) :
    ∀ x ∈ K, w x ≤ 0 := by
  intro x hx
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨t₁, ht₁, h₁⟩ := exists_nonneg_add_smul_mem_frontier hK hx hv
  obtain ⟨t₂, ht₂, h₂⟩ := exists_nonneg_add_smul_mem_frontier hK hx (neg_ne_zero.2 hv)
  have hsub : frontier K ⊆ K := hK.isClosed.frontier_subset
  rcases eq_or_lt_of_le ht₁ with h | hpos
  · have := hfr _ h₁
    rwa [← h, zero_smul, add_zero] at this
  have hsum : 0 < t₁ + t₂ := by linarith
  have hab : t₂ / (t₁ + t₂) + t₁ / (t₁ + t₂) = 1 := by field_simp; ring
  have hmix : t₂ / (t₁ + t₂) * t₁ - t₁ / (t₁ + t₂) * t₂ = 0 := by ring
  have hcomb : (t₂ / (t₁ + t₂)) • (x + t₁ • v) + (t₁ / (t₁ + t₂)) • (x + t₂ • -v) = x := by
    linear_combination (norm := module) hab • x + hmix • v
  have hconv := hw.2 (hsub h₁) (hsub h₂) (div_nonneg ht₂ hsum.le) (div_nonneg ht₁ hsum.le) hab
  rw [hcomb] at hconv
  have e₁ : t₂ / (t₁ + t₂) * w (x + t₁ • v) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg ht₂ hsum.le) (hfr _ h₁)
  have e₂ : t₁ / (t₁ + t₂) * w (x + t₂ • -v) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg ht₁ hsum.le) (hfr _ h₂)
  simp only [smul_eq_mul] at hconv
  linarith

/-- A function convex on a convex set and continuous on its closure is convex on the closure. -/
theorem convexOn_closure_of_continuousOn {s : Set E} {w : E → ℝ} (hw : ConvexOn ℝ s w)
    (hcont : ContinuousOn w (closure s)) : ConvexOn ℝ (closure s) w := by
  refine ⟨hw.1.closure, fun x hx y hy a b ha hb hab => ?_⟩
  have hmem : (x, y) ∈ closure (s ×ˢ s) := by
    rw [closure_prod_eq]
    exact ⟨hx, hy⟩
  have hmaps : MapsTo (fun p : E × E => a • p.1 + b • p.2) (closure (s ×ˢ s)) (closure s) := by
    intro p hp
    rw [closure_prod_eq] at hp
    exact hw.1.closure hp.1 hp.2 ha hb hab
  have hf : ContinuousOn (fun p : E × E => w (a • p.1 + b • p.2)) (closure (s ×ˢ s)) :=
    hcont.comp (by fun_prop) hmaps
  have hg : ContinuousOn (fun p : E × E => a • w p.1 + b • w p.2) (closure (s ×ˢ s)) := by
    have h1 : ContinuousOn (fun p : E × E => w p.1) (closure (s ×ˢ s)) :=
      hcont.comp continuousOn_fst fun p hp => by
        rw [closure_prod_eq] at hp
        exact hp.1
    have h2 : ContinuousOn (fun p : E × E => w p.2) (closure (s ×ˢ s)) :=
      hcont.comp continuousOn_snd fun p hp => by
        rw [closure_prod_eq] at hp
        exact hp.2
    exact (h1.const_smul a).add (h2.const_smul b)
  exact le_on_closure (f := fun p : E × E => w (a • p.1 + b • p.2))
    (g := fun p : E × E => a • w p.1 + b • w p.2)
    (fun p (hp : p ∈ s ×ˢ s) => hw.2 hp.1 hp.2 ha hb hab) hf hg hmem

/-- A function convex on the interior of a convex body and continuous on the body is convex on
the body (`F:body`). -/
theorem convexOn_of_convexOn_interior_of_continuousOn {K : Set E} (hK : IsCompact K)
    (hc : Convex ℝ K) (hne : (interior K).Nonempty) {w : E → ℝ}
    (hw : ConvexOn ℝ (interior K) w) (hcont : ContinuousOn w K) : ConvexOn ℝ K w := by
  have h := closure_interior_eq_of_convex hK.isClosed hc hne
  have := convexOn_closure_of_continuousOn hw (by rwa [h])
  rwa [h] at this

/-- **Segments leaving a ball**, parametrized form: if `e` and `x` lie in a convex set `C`,
`dist e c < r ≤ dist x c`, then some point `e + t • (x - e)` with `t ∈ (0, 1]` lies in `C` at
distance exactly `r` from `c` (used in `thm:1`). -/
theorem exists_add_smul_mem_dist_eq {C : Set E} (hC : Convex ℝ C) {e x c : E} {r : ℝ}
    (he : e ∈ C) (hx : x ∈ C) (her : dist e c < r) (hrx : r ≤ dist x c) :
    ∃ t ∈ Ioc (0 : ℝ) 1, e + t • (x - e) ∈ C ∧ dist (e + t • (x - e)) c = r := by
  have hcont : ContinuousOn (fun t : ℝ => dist (e + t • (x - e)) c) (Icc 0 1) :=
    Continuous.continuousOn (by fun_prop)
  have hr : r ∈ Icc (dist (e + (0 : ℝ) • (x - e)) c) (dist (e + (1 : ℝ) • (x - e)) c) := by
    simp only [zero_smul, add_zero, one_smul, add_sub_cancel]
    exact ⟨her.le, hrx⟩
  obtain ⟨t, ht, htr⟩ := intermediate_value_Icc zero_le_one hcont hr
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp only [zero_smul, add_zero] at htr
    exact her.ne htr
  exact ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩, hC.add_smul_sub_mem he hx ht, htr⟩

/-- **Segments leaving a ball**: if `e` and `x` lie in a convex set `C` and
`dist e c < r ≤ dist x c`, then the segment from `e` to `x` contains a point of `C` at distance
exactly `r` from `c` (used in `thm:1`). -/
theorem exists_mem_segment_dist_eq {C : Set E} (hC : Convex ℝ C) {e x c : E} {r : ℝ}
    (he : e ∈ C) (hx : x ∈ C) (her : dist e c < r) (hrx : r ≤ dist x c) :
    ∃ z ∈ segment ℝ e x, z ∈ C ∧ dist z c = r := by
  obtain ⟨t, ht, hmem, hd⟩ := exists_add_smul_mem_dist_eq hC he hx her hrx
  refine ⟨_, ?_, hmem, hd⟩
  rw [segment_eq_image']
  exact ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩

end Normed

/-! ### Inner-product-space facts -/

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Key step of Lemma E: if an open ball `ball X d` lies in a convex set `Ω`, `p` is at distance
`d` from `X`, and some `x ∈ Ω` has `0 < ⟪x - p, p - X⟫`, then `p ∈ Ω`. -/
private theorem mem_of_ball_subset_of_inner_pos {Ω : Set E} (hc : Convex ℝ Ω) {X p x : E}
    (hball : ball X (dist X p) ⊆ Ω) (hx : x ∈ Ω) (ha : 0 < ⟪x - p, p - X⟫_ℝ) : p ∈ Ω := by
  have hxp : p - x ≠ 0 := by
    intro h
    have : x - p = 0 := by rw [← neg_sub, h, neg_zero]
    rw [this, inner_zero_left] at ha
    exact lt_irrefl _ ha
  have hN : 0 < ‖p - x‖ ^ 2 := by positivity
  set a := ⟪x - p, p - X⟫_ℝ with ha_def
  set s : ℝ := a / ‖p - x‖ ^ 2 with hs_def
  have hs : 0 < s := div_pos ha hN
  set y : E := p + s • (p - x) with hy_def
  have hy : y ∈ Ω := by
    apply hball
    rw [mem_ball, dist_comm X p, dist_eq_norm, dist_eq_norm]
    have h1 : y - X = (p - X) + s • (p - x) := by rw [hy_def]; abel
    have hinner : ⟪p - X, p - x⟫_ℝ = -a := by
      rw [ha_def, ← neg_sub p x, inner_neg_left, neg_neg, real_inner_comm]
    have h2 : ‖y - X‖ ^ 2 = ‖p - X‖ ^ 2 - a ^ 2 / ‖p - x‖ ^ 2 := by
      rw [h1, norm_add_sq_real, inner_smul_right, norm_smul, hinner, Real.norm_of_nonneg hs.le,
        hs_def]
      field_simp
      ring
    have h3 : ‖y - X‖ ^ 2 < ‖p - X‖ ^ 2 := by
      rw [h2]
      have : 0 < a ^ 2 / ‖p - x‖ ^ 2 := by positivity
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h3
  have hp : p = y + (s / (1 + s)) • (x - y) := by
    have h1 : x - y = (1 + s) • (x - p) := by rw [hy_def]; module
    have h2 : s / (1 + s) * (1 + s) = s := by field_simp
    rw [h1, smul_smul, h2, hy_def]
    module
  rw [hp]
  refine hc.add_smul_sub_mem hy hx ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  linarith

/-- **Lemma E** (`lem:E`), stated without dividing by the distance: if `p` is a nearest frontier
point of the open convex set `Ω` to `X ∈ Ω`, then `Ω` lies strictly on the side of the hyperplane
through `p` orthogonal to `p - X` that contains `X`. -/
theorem inner_sub_sub_neg_of_dist_eq_infDist_frontier {Ω : Set E} (hΩ : IsOpen Ω)
    (hc : Convex ℝ Ω) {X p : E} (hX : X ∈ Ω) (hp : p ∈ frontier Ω)
    (hd : dist X p = infDist X (frontier Ω)) : ∀ x ∈ Ω, ⟪x - p, p - X⟫_ℝ < 0 := by
  intro x hx
  by_contra hcon
  rw [not_lt] at hcon
  have hne : Ω ≠ univ := by
    rintro rfl
    simp at hp
  have hpΩ : p ∉ Ω := by
    rw [hΩ.frontier_eq] at hp
    exact hp.2
  have hball : ball X (dist X p) ⊆ Ω := hd ▸ ball_infDist_frontier_subset hΩ hne hX
  have hpX : p - X ≠ 0 := sub_ne_zero.2 fun h => hpΩ (h ▸ hX)
  -- move `x` slightly in the direction `p - X` to make the inner product positive
  have hcont : ContinuousAt (fun ε : ℝ => x + ε • (p - X)) 0 := by fun_prop
  have hmem : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), x + ε • (p - X) ∈ Ω := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds (hcont.eventually ?_)
    simpa using hΩ.mem_nhds hx
  obtain ⟨ε, hεmem, hε⟩ := (hmem.and self_mem_nhdsWithin).exists
  refine hpΩ (mem_of_ball_subset_of_inner_pos hc hball hεmem ?_)
  have : x + ε • (p - X) - p = (x - p) + ε • (p - X) := by abel
  rw [this, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]
  have h1 : 0 < ‖p - X‖ ^ 2 := by positivity
  have h2 : 0 < ε * ‖p - X‖ ^ 2 := mul_pos hε h1
  simpa using add_pos_of_nonneg_of_pos hcon h2

/-- **Slab width** (proof of `lem:K`): a set inside `closedBall 0 R` has width at most
`2 * R * ‖g‖` in the direction `g`. -/
theorem inner_sub_inner_le_of_subset_closedBall {K : Set E} {R : ℝ}
    (hK : K ⊆ closedBall (0 : E) R) {x y : E} (hx : x ∈ K) (hy : y ∈ K) (g : E) :
    ⟪g, x⟫_ℝ - ⟪g, y⟫_ℝ ≤ 2 * R * ‖g‖ := by
  have hx' : ‖x‖ ≤ R := by simpa using hK hx
  have hy' : ‖y‖ ≤ R := by simpa using hK hy
  have h1 : ⟪g, x⟫_ℝ - ⟪g, y⟫_ℝ ≤ ‖g‖ * ‖x - y‖ := by
    rw [← inner_sub_right]
    exact real_inner_le_norm _ _
  have h2 : ‖x - y‖ ≤ 2 * R := (norm_sub_le x y).trans (by linarith)
  nlinarith [norm_nonneg g]

/-- **Distance to the boundary through a supporting half-space** (proof of `lem:K`, use of
`F:body`): if the compact convex set `K` lies in the half-space `{z | ⟪g, z⟫ ≤ β}` with `g ≠ 0`
and `Y ∈ interior K`, then the distance from `Y` to the frontier of `K` is at most
`(β - ⟪g, Y⟫) / ‖g‖`. -/
theorem infDist_frontier_le_of_inner_le {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K)
    {Y : E} (hY : Y ∈ interior K) {g : E} (hg : g ≠ 0) {β : ℝ}
    (hβ : ∀ z ∈ K, ⟪g, z⟫_ℝ ≤ β) :
    infDist Y (frontier K) ≤ (β - ⟪g, Y⟫_ℝ) / ‖g‖ := by
  have : Nontrivial E := nontrivial_of_ne g 0 hg
  have hgpos : 0 < ‖g‖ := norm_pos_iff.2 hg
  have hfr : frontier (interior K) = frontier K :=
    frontier_interior_eq_of_convex hK.isClosed hc ⟨Y, hY⟩
  have hne : interior K ≠ univ := interior_ne_univ_of_isCompact hK
  set d := infDist Y (frontier K) with hd_def
  have hd : 0 < d := by
    have := infDist_frontier_pos isOpen_interior hne hY
    rwa [hfr] at this
  have hball : ball Y d ⊆ K := by
    have := ball_infDist_frontier_subset isOpen_interior hne hY
    rw [hfr] at this
    exact this.trans interior_subset
  have hcball : closedBall Y d ⊆ K := by
    rw [← closure_ball Y hd.ne']
    exact closure_minimal hball hK.isClosed
  have hz : Y + (d / ‖g‖) • g ∈ K := by
    apply hcball
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
      (by positivity), div_mul_cancel₀ _ hgpos.ne']
  have h := hβ _ hz
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at h
  rw [le_div_iff₀ hgpos]
  have : d / ‖g‖ * ‖g‖ ^ 2 = d * ‖g‖ := by field_simp
  linarith

end Inner

end MongeAmpere

end
