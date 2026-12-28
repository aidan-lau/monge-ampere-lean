/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import MongeAmpere.Convex.StraszewiczHilbert

/-!
# Straszewicz's theorem

Fact F6 (`F:stras`): the exposed points of a compact convex set in a finite-dimensional Euclidean
space are dense in its extreme points.

## Main results

* `MongeAmpere.isCompact_convexHull_of_isCompact`: the convex hull of a compact set in a
  finite-dimensional real normed space is compact (Carathéodory).
* `MongeAmpere.mem_exposedPoints_iff_inner`: `Set.exposedPoints` in inner-product form.
* `MongeAmpere.mem_exposedPoints_of_forall_dist_le`: a farthest point is exposed.
* `MongeAmpere.extremePoints_subset_closure_exposedPoints`: Straszewicz's theorem.
* `MongeAmpere.exists_exposed_unit_normal_near_extremePoint`: the form consumed by the proof
  of Theorem 1 (`thm1:step1`).
* `MongeAmpere.mem_extremePoints_inter`: an extreme point of `K` lying in `B` is extreme in
  `K ∩ B`.
-/

public section

namespace MongeAmpere

open Set Metric
open scoped InnerProductSpace

/-- The convex hull of a compact set in a finite-dimensional real normed space is compact.
This is the Carathéodory half of `F:mink`, used here for `F:stras`. -/
theorem isCompact_convexHull_of_isCompact {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {A : Set F} (hA : IsCompact A) : IsCompact (convexHull ℝ A) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp
  set d := Module.finrank ℝ F with hd
  let Φ : (Fin (d + 1) → ℝ) × (Fin (d + 1) → F) → F := fun p => ∑ i, p.1 i • p.2 i
  have hΦ : Continuous Φ := by fun_prop
  let S : Set (Fin (d + 1) → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hSc : IsCompact S := by
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin (d + 1) => isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_ ?_
    · have h1 : IsClosed {w : Fin (d + 1) → ℝ | ∀ i, 0 ≤ w i} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed {w : Fin (d + 1) → ℝ | ∑ i, w i = 1} :=
        isClosed_eq (by fun_prop) continuous_const
      exact h1.inter h2
    · rintro w ⟨hw0, hw1⟩ i -
      exact ⟨hw0 i, hw1 ▸ Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)⟩
  have hS : IsCompact (S ×ˢ (Set.univ.pi fun _ : Fin (d + 1) => A)) :=
    hSc.prod (isCompact_univ_pi fun _ => hA)
  have himage : convexHull ℝ A =
      Φ '' (S ×ˢ (Set.univ.pi fun _ : Fin (d + 1) => A)) := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨ι, _, z, w, hz, hai, hw, hw1, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hcard : Fintype.card ι ≤ d + 1 := hai.card_le_finrank_succ.trans
        (Nat.succ_le_succ (Submodule.finrank_le _))
      obtain ⟨e⟩ : Nonempty (ι ↪ Fin (d + 1)) :=
        Function.Embedding.nonempty_of_card_le (by simpa using hcard)
      have hw' : ∀ j, j ∉ Set.range e → Function.extend e w 0 j = 0 := fun j hj => by
        rw [Function.extend_apply' _ _ _ (by simpa using hj)]; rfl
      refine ⟨(Function.extend e w 0, Function.extend e z fun _ => a₀),
        ⟨⟨fun j => ?_, ?_⟩, fun j _ => ?_⟩, ?_⟩ <;> dsimp only [Φ]
      · by_cases hj : j ∈ Set.range e
        · obtain ⟨i, rfl⟩ := hj
          rw [e.injective.extend_apply]
          exact (hw i).le
        · rw [hw' j hj]
      · rw [← hw1]
        exact (Fintype.sum_of_injective e e.injective w _ hw'
          fun i => (e.injective.extend_apply _ _ _).symm).symm
      · by_cases hj : j ∈ Set.range e
        · obtain ⟨i, rfl⟩ := hj
          rw [e.injective.extend_apply]
          exact hz ⟨i, rfl⟩
        · rw [Function.extend_apply' _ _ _ (by simpa using hj)]
          exact ha₀
      · refine (Fintype.sum_of_injective e e.injective (fun i => w i • z i) _
          (fun j hj => ?_) fun i => ?_).symm
        · simp only [hw' j hj, zero_smul]
        · simp only [e.injective.extend_apply]
    · rintro _ ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
      exact (convex_convexHull ℝ A).sum_mem (fun i _ => hw.1 i) hw.2
        fun i _ => subset_convexHull ℝ A (hz i (Set.mem_univ i))
  rw [himage]
  exact hS.image hΦ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An extreme point of `K` that lies in `B` is an extreme point of `K ∩ B`
(used in `thm1:step1`; no convexity of `B` is needed). -/
theorem mem_extremePoints_inter {K B : Set E} {x : E} (hx : x ∈ K.extremePoints ℝ)
    (hxB : x ∈ B) : x ∈ (K ∩ B).extremePoints ℝ :=
  inter_extremePoints_subset_extremePoints_of_subset inter_subset_left ⟨⟨hx.1, hxB⟩, hx⟩

/-- A point `e ∈ K` with a vector `ν` such that `⟪ν, y - e⟫ < 0` for every other point `y` of
`K` is an exposed point of `K` in Mathlib's sense (`F:stras`, definition of exposed). -/
theorem mem_exposedPoints_of_inner_neg {K : Set E} {e : E} (he : e ∈ K) (ν : E)
    (h : ∀ y ∈ K, y ≠ e → ⟪ν, y - e⟫_ℝ < 0) : e ∈ K.exposedPoints ℝ := by
  refine ⟨he, innerSL ℝ ν, fun y hy => ?_⟩
  have key : y ≠ e → innerSL ℝ ν y < innerSL ℝ ν e := fun hye => by
    have := h y hy hye
    rw [inner_sub_right] at this
    simpa using this
  refine ⟨?_, fun hle => ?_⟩
  · rcases eq_or_ne y e with rfl | hye
    · exact le_rfl
    · exact (key hye).le
  · by_contra hye
    exact (key hye).not_ge hle

/-- A point of `K` farthest from a given centre is an exposed point of `K`. -/
theorem mem_exposedPoints_of_forall_dist_le {K : Set E} {c e : E} (he : e ∈ K)
    (h : ∀ y ∈ K, dist y c ≤ dist e c) : e ∈ K.exposedPoints ℝ := by
  refine mem_exposedPoints_of_inner_neg he (e - c) fun y hy hye => ?_
  have h1 : ‖y - c‖ ≤ ‖e - c‖ := by simpa [dist_eq_norm] using h y hy
  have h2 : ‖y - c‖ ^ 2 ≤ ‖e - c‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : 0 < ‖(y - c) - (e - c)‖ ^ 2 := by
    have : (y - c) - (e - c) ≠ 0 := by simpa [sub_eq_zero] using hye
    positivity
  rw [norm_sub_sq_real] at h3
  have h4 : ⟪e - c, y - e⟫_ℝ = ⟪y - c, e - c⟫_ℝ - ‖e - c‖ ^ 2 := by
    have : y - e = (y - c) - (e - c) := by abel
    rw [this, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
  rw [h4]
  linarith

variable [FiniteDimensional ℝ E]

/-- Inner-product form of `Set.exposedPoints`: `e` is exposed in `K` iff `e ∈ K` and some
vector `ν` has `⟪ν, y - e⟫ < 0` for every other point `y` of `K` (`F:stras`). -/
theorem mem_exposedPoints_iff_inner {K : Set E} {e : E} :
    e ∈ K.exposedPoints ℝ ↔ e ∈ K ∧ ∃ ν : E, ∀ y ∈ K, y ≠ e → ⟪ν, y - e⟫_ℝ < 0 := by
  refine ⟨fun ⟨he, l, hl⟩ => ⟨he, (InnerProductSpace.toDual ℝ E).symm l, fun y hy hye => ?_⟩,
    fun ⟨he, ν, h⟩ => mem_exposedPoints_of_inner_neg he ν h⟩
  rw [inner_sub_right, InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply,
    sub_neg]
  exact lt_of_not_ge fun hle => hye ((hl y hy).2 hle)

/-- An exposed point of `K` has a unit exposing normal (`F:stras`). The ambient space must be
nontrivial for a unit vector to exist. -/
theorem exists_unit_normal_of_mem_exposedPoints [Nontrivial E] {K : Set E} {e : E}
    (he : e ∈ K.exposedPoints ℝ) :
    ∃ ν : E, ‖ν‖ = 1 ∧ ∀ y ∈ K, y ≠ e → ⟪ν, y - e⟫_ℝ < 0 := by
  obtain ⟨-, ν, hν⟩ := mem_exposedPoints_iff_inner.1 he
  rcases eq_or_ne ν 0 with rfl | hν0
  · obtain ⟨w, hw⟩ := exists_ne (0 : E)
    refine ⟨‖w‖⁻¹ • w, norm_smul_inv_norm hw, fun y hy hye => ?_⟩
    simpa using hν y hy hye
  · refine ⟨‖ν‖⁻¹ • ν, norm_smul_inv_norm hν0, fun y hy hye => ?_⟩
    rw [real_inner_smul_left]
    exact mul_neg_of_pos_of_neg (inv_pos.2 (norm_pos_iff.2 hν0)) (hν y hy hye)

/-- **Straszewicz's theorem** (`F:stras`): the exposed points of a compact convex set in a
finite-dimensional Euclidean space are dense in its extreme points. Derived from the version for
Hilbert spaces, `closure_convexHull_exposedPoints`. -/
theorem extremePoints_subset_closure_exposedPoints {K : Set E} (hK : IsCompact K)
    (hKc : Convex ℝ K) : K.extremePoints ℝ ⊆ closure (K.exposedPoints ℝ) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hcK : closure (K.exposedPoints ℝ) ⊆ K :=
    closure_minimal exposedPoints_subset hK.isClosed
  have hC : IsClosed (convexHull ℝ (closure (K.exposedPoints ℝ))) :=
    (isCompact_convexHull_of_isCompact (hK.of_isClosed_subset isClosed_closure hcK)).isClosed
  have hKeq : convexHull ℝ (closure (K.exposedPoints ℝ)) = K := by
    refine (convexHull_min hcK hKc).antisymm ?_
    calc K = closure (convexHull ℝ (K.exposedPoints ℝ)) :=
          (closure_convexHull_exposedPoints hK hKc).symm
      _ ⊆ convexHull ℝ (closure (K.exposedPoints ℝ)) :=
          closure_minimal (convexHull_mono subset_closure) hC
  intro x hx
  have hx' : x ∈ (convexHull ℝ (closure (K.exposedPoints ℝ))).extremePoints ℝ := by rwa [hKeq]
  exact extremePoints_convexHull_subset hx'

/-- Straszewicz's theorem in pointwise inner-product form (`F:stras`): near every extreme point
of a compact convex set there is a point `e` of the set with a vector `ν` such that
`⟪ν, y - e⟫ < 0` for every other point `y` of the set. -/
theorem exists_exposed_normal_near_extremePoint {K : Set E} (hK : IsCompact K)
    (hKc : Convex ℝ K) {x : E} (hx : x ∈ K.extremePoints ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ e ∈ K, ∃ ν : E, dist e x < ε ∧ ∀ y ∈ K, y ≠ e → ⟪ν, y - e⟫_ℝ < 0 := by
  obtain ⟨e, he, hd⟩ :=
    Metric.mem_closure_iff.1 (extremePoints_subset_closure_exposedPoints hK hKc hx) ε hε
  obtain ⟨heK, ν, hν⟩ := mem_exposedPoints_iff_inner.1 he
  exact ⟨e, heK, ν, by rwa [dist_comm], hν⟩

/-- Straszewicz's theorem in the form used in `thm1:step1` (`F:stras`): near every extreme
point of a compact convex set there is an exposed point `e` with a unit normal `ν`, that is
`⟪ν, y - e⟫ < 0` for every other point `y` of the set. -/
theorem exists_exposed_unit_normal_near_extremePoint [Nontrivial E] {K : Set E}
    (hK : IsCompact K) (hKc : Convex ℝ K) {x : E} (hx : x ∈ K.extremePoints ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ e ∈ K, ∃ ν : E, dist e x < ε ∧ ‖ν‖ = 1 ∧ ∀ y ∈ K, y ≠ e → ⟪ν, y - e⟫_ℝ < 0 := by
  obtain ⟨e, he, hd⟩ :=
    Metric.mem_closure_iff.1 (extremePoints_subset_closure_exposedPoints hK hKc hx) ε hε
  obtain ⟨ν, hν1, hν⟩ := exists_unit_normal_of_mem_exposedPoints he
  exact ⟨e, he.1, ν, by rwa [dist_comm], hν1, hν⟩

/-- Variant of `exists_exposed_unit_normal_near_extremePoint` for a set with at least two
points, as in `thm1:step1`; no `Nontrivial` instance on the ambient space is required. -/
theorem exists_exposed_unit_normal_near_extremePoint_of_nontrivial {K : Set E}
    (hK : IsCompact K) (hKc : Convex ℝ K) (hKn : K.Nontrivial) {x : E}
    (hx : x ∈ K.extremePoints ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ e ∈ K, ∃ ν : E, dist e x < ε ∧ ‖ν‖ = 1 ∧ ∀ y ∈ K, y ≠ e → ⟪ν, y - e⟫_ℝ < 0 := by
  obtain ⟨a, -, b, -, hab⟩ := hKn
  have : Nontrivial E := ⟨a, b, hab⟩
  exact exists_exposed_unit_normal_near_extremePoint hK hKc hx hε

end MongeAmpere

end
