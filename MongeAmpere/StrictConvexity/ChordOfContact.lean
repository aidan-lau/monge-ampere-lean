/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Convex.Combination
public import MongeAmpere.Statements.StrictConvexity.StrictConvexAt
public import MongeAmpere.Convex.LipschitzMinkowski
public import MongeAmpere.StrictConvexity.LocalizationTheorem
public import MongeAmpere.Convex.ExposedPointsDense
public import MongeAmpere.StrictConvexity.TouchingSetBelowEnvelope
public import MongeAmpere.Convex.SupportingPlane
public import MongeAmpere.Viscosity.Basic

/-!
# A chord of contact: Lemma M

Lemma M (`lem:M`): if a convex solution `u` of `lam₁ ≤ det D²u ≤ lam₂` in a bounded convex domain
`Ω`, continuous on `closure Ω`, is not strictly convex at some `x₀ ∈ Ω`, then a supporting affine
function `L` at `x₀` coincides with `u` along a chord `[X₁, X₂]` of `Ω` (endpoints on `∂Ω`, open
segment inside `Ω`).

## Main results

* `MongeAmpere.openSegment_subset_interior_of_mem_interior`: an open segment with endpoints in
  the closure of a convex set and one point in its interior lies in the interior (`F:body`).
* `MongeAmpere.exists_chord_of_centerMass_mem`: the induction in the proof of `lem:M`.
* `MongeAmpere.exists_isSupportingAt_chord_of_not_strictConvexAt`: `lem:M`, with the affine
  function `L x = u x₀ + ⟪p, x - x₀⟫` for a `p` supporting `u` at `x₀` (as in the proof).
* `MongeAmpere.exists_affine_chord_of_not_strictConvexAt`: `lem:M` as stated, with the affine
  function `L x = ⟪p, x⟫ + c`.
-/

public section

namespace MongeAmpere

open Set
open scoped InnerProductSpace

section Chord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An open segment whose endpoints lie in the closure of a convex set `s` and which contains
a point of the interior of `s` lies in the interior of `s` (`F:body`, as used in `lem:M`). -/
theorem openSegment_subset_interior_of_mem_interior {s : Set E} (hs : Convex ℝ s) {a b y : E}
    (ha : a ∈ closure s) (hb : b ∈ closure s) (hy : y ∈ openSegment ℝ a b)
    (hyi : y ∈ interior s) : openSegment ℝ a b ⊆ interior s := by
  intro z hz
  have hrange : y ∈ range (AffineMap.lineMap a b : ℝ → E) :=
    image_subset_range _ _ (by rw [← openSegment_eq_image_lineMap]; exact hy)
  rcases openSegment_subset_union a b hrange hz with rfl | h | h
  · exact hyi
  · rw [openSegment_symm] at h
    exact hs.openSegment_interior_closure_subset_interior hyi ha h
  · exact hs.openSegment_interior_closure_subset_interior hyi hb h

/-- The induction in the proof of **Lemma M** (`lem:M`): let `Ω` be an open convex set and `Z`
a convex subset of `closure Ω`. If a point of `Ω` is a combination with positive weights of
finitely many points of `Z ∩ ∂Ω`, then `Z` contains two distinct points `X₁, X₂` of `∂Ω` whose
open segment lies in `Ω`. -/
theorem exists_chord_of_centerMass_mem {Ω Z : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_conv : Convex ℝ Ω) (hZ_conv : Convex ℝ Z) (hZ : Z ⊆ closure Ω) {ι : Type*}
    (s : Finset ι) (w : ι → ℝ) (z : ι → E) (hw : ∀ i ∈ s, 0 < w i)
    (hz : ∀ i ∈ s, z i ∈ Z ∩ frontier Ω) (hs : s.Nonempty) (hy : s.centerMass w z ∈ Ω) :
    ∃ X₁ ∈ Z ∩ frontier Ω, ∃ X₂ ∈ Z ∩ frontier Ω, X₁ ≠ X₂ ∧ openSegment ℝ X₁ X₂ ⊆ Ω := by
  classical
  have hdisj : ∀ x, x ∈ frontier Ω → x ∉ Ω := fun x hx hxΩ => by
    rw [hΩ_open.frontier_eq] at hx
    exact hx.2 hxΩ
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
    have hwa := hw a (Finset.mem_insert_self a t)
    have hza := hz a (Finset.mem_insert_self a t)
    rcases t.eq_empty_or_nonempty with rfl | ht
    · -- `m = 1` is impossible
      rw [insert_empty_eq, Finset.centerMass_singleton _ _ hwa.ne'] at hy
      exact absurd hy (hdisj _ hza.2)
    · have hT : 0 < ∑ j ∈ t, w j :=
        Finset.sum_pos (fun i hi => hw i (Finset.mem_insert_of_mem hi)) ht
      have hpos : 0 < w a + ∑ j ∈ t, w j := add_pos hwa hT
      have hy'Z : t.centerMass w z ∈ Z :=
        hZ_conv.centerMass_mem (fun i hi => (hw i (Finset.mem_insert_of_mem hi)).le) hT
          (fun i hi => (hz i (Finset.mem_insert_of_mem hi)).1)
      rw [Finset.centerMass_insert _ _ _ ha hT.ne'] at hy
      by_cases hy' : t.centerMass w z ∈ Ω
      · -- `y' ∈ Ω`: the induction hypothesis
        exact ih (fun i hi => hw i (Finset.mem_insert_of_mem hi))
          (fun i hi => hz i (Finset.mem_insert_of_mem hi)) ht hy'
      · -- `y' ∈ ∂Ω`: the chord `[p₁, y']`
        have hy'f : t.centerMass w z ∈ frontier Ω := by
          rw [hΩ_open.frontier_eq]
          exact ⟨hZ hy'Z, hy'⟩
        have hmem : (w a / (w a + ∑ j ∈ t, w j)) • z a +
            ((∑ j ∈ t, w j) / (w a + ∑ j ∈ t, w j)) • t.centerMass w z ∈
              openSegment ℝ (z a) (t.centerMass w z) :=
          ⟨_, _, div_pos hwa hpos, div_pos hT hpos,
            by rw [← add_div]; exact div_self hpos.ne', rfl⟩
        refine ⟨z a, hza, _, ⟨hy'Z, hy'f⟩, fun h => ?_, ?_⟩
        · rw [← h] at hmem hy
          rw [openSegment_same] at hmem
          rw [mem_singleton_iff.1 hmem] at hy
          exact hdisj _ hza.2 hy
        · have h := openSegment_subset_interior_of_mem_interior hΩ_conv (hZ hza.1) (hZ hy'Z)
            hmem (hΩ_open.interior_eq.symm ▸ hy)
          rwa [hΩ_open.interior_eq] at h

end Chord

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}

/-- **Lemma M** (`lem:M`), in the form produced by its proof: let `Ω` be a bounded convex domain
and `u`, continuous on `closure Ω`, a convex viscosity solution of `lam₁ ≤ det D²u ≤ lam₂` in
`Ω`. If `u` is not strictly convex at `x₀ ∈ Ω`, then there are a `p` supporting `u` at `x₀` and
points `X₁ ≠ X₂` of `∂Ω` with open segment `(X₁, X₂) ⊆ Ω` such that `u` coincides with the
affine function `L x = u x₀ + ⟪p, x - x₀⟫` on `[X₁, X₂]`. (`L ≤ u` on `closure Ω` is
`IsSupportingAt.le_of_mem_closure`.) -/
theorem exists_isSupportingAt_chord_of_not_strictConvexAt [NeZero n] {lam₁ lam₂ : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hu_cont : ContinuousOn u (closure Ω)) (hu_conv : ConvexOn ℝ Ω u)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hu_ge : DetHessianGE Ω u lam₁) (hu_le : DetHessianLE Ω u lam₂)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) (hns : ¬ StrictConvexAt Ω u x₀) :
    ∃ p, IsSupportingAt Ω u x₀ p ∧ ∃ X₁ ∈ frontier Ω, ∃ X₂ ∈ frontier Ω, X₁ ≠ X₂ ∧
      openSegment ℝ X₁ X₂ ⊆ Ω ∧ ∀ x ∈ segment ℝ X₁ X₂, u x = u x₀ + ⟪p, x - x₀⟫_ℝ := by
  -- a supporting `L` at `x₀` touching `u` at a second point `P ∈ Ω`
  obtain ⟨p, hp, hne⟩ : ∃ p, IsSupportingAt Ω u x₀ p ∧
      {x ∈ Ω | u x = u x₀ + ⟪p, x - x₀⟫_ℝ} ≠ {x₀} := by
    by_contra h
    exact hns fun p hp => by_contra fun hne => h ⟨p, hp, hne⟩
  obtain ⟨P, hPΩ, hPu, hPx₀⟩ : ∃ P ∈ Ω, u P = u x₀ + ⟪p, P - x₀⟫_ℝ ∧ P ≠ x₀ := by
    by_contra h
    refine hne (eq_singleton_iff_unique_mem.2 ⟨⟨hx₀, by simp⟩, fun x hx => ?_⟩)
    by_contra hxx
    exact h ⟨x, hx.1, hx.2, hxx⟩
  refine ⟨p, hp, ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a = u x₀ - ⟪p, x₀⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨w, hw_def⟩ : ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, w = fun x => u x - (⟪p, x⟫_ℝ + a) :=
    ⟨_, rfl⟩
  have hw : ∀ x, w x = u x - (u x₀ + ⟪p, x - x₀⟫_ℝ) := fun x => by
    rw [hw_def, ha, inner_sub_right]
    ring
  have hwx₀ : w x₀ = 0 := by rw [hw]; simp
  have hwP : w P = 0 := by rw [hw, hPu, sub_self]
  have hw_nonneg : ∀ x ∈ closure Ω, 0 ≤ w x := fun x hx => by
    rw [hw]
    linarith [hp.le_of_mem_closure hu_cont hx]
  have hw_cont : ContinuousOn w (closure Ω) := by
    rw [hw_def]
    exact hu_cont.sub (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) =>
      ⟪p, x⟫_ℝ + a).continuousOn
  have hw_conv : ConvexOn ℝ Ω w := hw_def ▸ convexOn_sub_inner_add_const hu_conv p a
  have hw_conv_cl : ConvexOn ℝ (closure Ω) w := convexOn_closure_of_continuousOn hw_conv hw_cont
  -- the touching set `Ẑ`
  obtain ⟨Zh, hZh_def⟩ : ∃ Zh, Zh = {x ∈ closure Ω | w x ≤ 0} := ⟨_, rfl⟩
  have hZh_mem : ∀ x, x ∈ Zh ↔ x ∈ closure Ω ∧ w x ≤ 0 := fun x => by rw [hZh_def]; rfl
  have hZh_conv : Convex ℝ Zh := hZh_def ▸ hw_conv_cl.convex_le 0
  have hZh_sub : Zh ⊆ closure Ω := fun x hx => ((hZh_mem x).1 hx).1
  have hZh_compact : IsCompact Zh :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset
      (hZh_def ▸ isClosed_closure.isClosed_le hw_cont continuousOn_const) hZh_sub
  have hx₀Zh : x₀ ∈ Zh := (hZh_mem x₀).2 ⟨subset_closure hx₀, hwx₀.le⟩
  -- Theorem 1 for `w` on `Ω`: the extreme points of `Ẑ` lie on `∂Ω`
  have hZ : ∀ x, {x ∈ Ω | w x = 0} ≠ {x} := fun x hx => by
    have h1 : x₀ ∈ ({x} : Set (EuclideanSpace ℝ (Fin n))) := hx ▸ ⟨hx₀, hwx₀⟩
    have h2 : P ∈ ({x} : Set (EuclideanSpace ℝ (Fin n))) := hx ▸ ⟨hPΩ, hwP⟩
    exact hPx₀ ((mem_singleton_iff.1 h2).trans (mem_singleton_iff.1 h1).symm)
  have hthm1 : {x ∈ Ω | w x = 0}.extremePoints ℝ = ∅ :=
    Proofs.extremePoints_zeroSet_eq_empty hΩ_open ⟨x₀, hx₀⟩ hΩ_conv hw_conv
      (fun x hx => hw_nonneg x (subset_closure hx)) hlam₁ hlam₂
      (hw_def ▸ hu_ge.sub_affine p a) (hw_def ▸ hu_le.sub_affine p a) hZ
  have hinter : Zh ∩ Ω = {x ∈ Ω | w x = 0} := by
    ext x
    constructor
    · rintro ⟨hx1, hx2⟩
      exact ⟨hx2, le_antisymm ((hZh_mem x).1 hx1).2 (hw_nonneg x (subset_closure hx2))⟩
    · rintro ⟨hx1, hx2⟩
      exact ⟨(hZh_mem x).2 ⟨subset_closure hx1, hx2.le⟩, hx1⟩
  have hext : ∀ e ∈ Zh.extremePoints ℝ, e ∈ Zh ∩ frontier Ω := by
    intro e he
    refine ⟨he.1, ?_⟩
    rw [hΩ_open.frontier_eq]
    refine ⟨hZh_sub he.1, fun heΩ => ?_⟩
    have := mem_extremePoints_inter he heΩ
    rw [hinter, hthm1] at this
    exact this
  -- Minkowski–Carathéodory at `x₀`, and the induction
  obtain ⟨N, θ, pt, -, hθ, hθ1, hpt, hsum⟩ :=
    exists_pos_convex_combination_extremePoints hZh_compact hZh_conv hx₀Zh
  have hNne : (Finset.univ : Finset (Fin N)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sum_empty] at hθ1
    exact zero_ne_one hθ1
  obtain ⟨X₁, hX₁, X₂, hX₂, hX₁₂, hseg⟩ :=
    exists_chord_of_centerMass_mem hΩ_open hΩ_conv hZh_conv hZh_sub Finset.univ θ pt
      (fun i _ => hθ i) (fun i _ => hext (pt i) (hpt i)) hNne
      (by rw [Finset.centerMass_eq_of_sum_1 _ _ hθ1, hsum]; exact hx₀)
  refine ⟨X₁, hX₁.2, X₂, hX₂.2, hX₁₂, hseg, fun x hx => ?_⟩
  have hxZ := (hZh_mem x).1 (hZh_conv.segment_subset hX₁.1 hX₂.1 hx)
  have h0 := le_antisymm hxZ.2 (hw_nonneg x hxZ.1)
  rw [hw] at h0
  linarith

/-- **Lemma M** (`lem:M`): let `Ω` be a bounded convex domain and `u`, continuous on
`closure Ω`, a convex viscosity solution of `lam₁ ≤ det D²u ≤ lam₂` in `Ω`. If `u` is not
strictly convex at some `x₀ ∈ Ω`, then there are an affine function `L x = ⟪p, x⟫ + c` with
`L ≤ u` on `closure Ω` and points `X₁ ≠ X₂` of `∂Ω` with open segment `(X₁, X₂) ⊆ Ω` and
`u = L` on `[X₁, X₂]`. -/
theorem exists_affine_chord_of_not_strictConvexAt [NeZero n] {lam₁ lam₂ : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hu_cont : ContinuousOn u (closure Ω)) (hu_conv : ConvexOn ℝ Ω u)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hu_ge : DetHessianGE Ω u lam₁) (hu_le : DetHessianLE Ω u lam₂)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) (hns : ¬ StrictConvexAt Ω u x₀) :
    ∃ (p : EuclideanSpace ℝ (Fin n)) (c : ℝ), (∀ x ∈ closure Ω, ⟪p, x⟫_ℝ + c ≤ u x) ∧
      ∃ X₁ ∈ frontier Ω, ∃ X₂ ∈ frontier Ω, X₁ ≠ X₂ ∧ openSegment ℝ X₁ X₂ ⊆ Ω ∧
        ∀ x ∈ segment ℝ X₁ X₂, u x = ⟪p, x⟫_ℝ + c := by
  obtain ⟨p, hp, X₁, hX₁, X₂, hX₂, hX₁₂, hseg, heq⟩ :=
    exists_isSupportingAt_chord_of_not_strictConvexAt hΩ_open hΩ_conv hΩ_bdd hu_cont hu_conv
      hlam₁ hlam₂ hu_ge hu_le hx₀ hns
  refine ⟨p, u x₀ - ⟪p, x₀⟫_ℝ, fun x hx => ?_, X₁, hX₁, X₂, hX₂, hX₁₂, hseg, fun x hx => ?_⟩
  · have := hp.le_of_mem_closure hu_cont hx
    rw [inner_sub_right] at this
    linarith
  · rw [heq x hx, inner_sub_right]
    ring

end MongeAmpere

end
