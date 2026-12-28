/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.StrictConvexity.HasC1AlphaBoundary
public import MongeAmpere.Statements.StrictConvexity.IsC1Alpha
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.Convex

/-!
# `C^{1,α}` boundaries and `C^{1,α}` functions: the API used by Corollary 4

API for the public predicates `MongeAmpere.HasC1AlphaBoundary` and `MongeAmpere.IsC1Alpha` of §1.6,
in the form consumed by the proof of Corollary 4 (`cor:4`).

## Main results

* `inner_sub_nonpos_of_mem_closure`: a half-space containing `Ω` contains its closure.
* `inner_sub_nonpos_of_forall_mem_nhds`: the convex-geometric content of the converse part of
  Lemma J(c) (`lem:J`), as cited in `cor4:step1`: a half-space through a point `q` of a convex
  set `K` which contains `K` near `q` contains `K`.
* `eq_of_forall_mem_nhds_inner_sub_nonpos`: hence a unit vector which is a local outward normal
  at a boundary point of a domain with a unique outward normal field is the normal.
* `HasC1AlphaBoundary.exists_normal`: the normal field `ν` with all the properties used in
  `cor4:step1`: unit length, support of the closure, uniqueness, the Hölder estimate, and the
  `C^{1,α}` height bound `-C |z - x| ^ (1 + α) ≤ ⟪ν x, z - x⟫ ≤ 0` for boundary points.
* `IsC1Alpha.exists_taylor_bound`: the first-order Taylor bound
  `|F y - F x - DF(x)(y - x)| ≤ C |y - x| ^ (1 + α)` on bounded sets (`cor4:step2`).
-/

public section

namespace MongeAmpere

open Set Metric Topology
open scoped RealInnerProductSpace

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A closed half-space containing `Ω` contains the closure of `Ω`. -/
theorem inner_sub_nonpos_of_mem_closure {Ω : Set E} {μ x : E}
    (h : ∀ y ∈ Ω, ⟪μ, y - x⟫ ≤ 0) : ∀ y ∈ closure Ω, ⟪μ, y - x⟫ ≤ 0 := by
  have hcl : IsClosed {y : E | ⟪μ, y - x⟫ ≤ 0} :=
    isClosed_le (by fun_prop) continuous_const
  exact fun y hy => closure_minimal (s := Ω) (fun y hy => h y hy) hcl hy

/-- The convex-geometric content of the converse part of Lemma J(c) (`lem:J`), as cited in
`cor4:step1`: if a half-space `{z | ⟪μ, z - q⟫ ≤ 0}` through a point `q` of a convex set `K`
contains `K` in a neighbourhood of `q`, then it contains `K`. (If some `y ∈ K` were strictly on
the other side, points of `[q, y] ⊆ K` arbitrarily close to `q` would be too.) -/
theorem inner_sub_nonpos_of_forall_mem_nhds {K : Set E} (hK : Convex ℝ K) {q μ : E}
    (hq : q ∈ K) {N : Set E} (hN : N ∈ 𝓝 q) (h : ∀ z ∈ K ∩ N, ⟪μ, z - q⟫ ≤ 0) :
    ∀ y ∈ K, ⟪μ, y - q⟫ ≤ 0 := by
  intro y hy
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hN
  have hpos : 0 < ‖y - q‖ + 1 := by positivity
  set t : ℝ := min 1 (δ / (2 * (‖y - q‖ + 1))) with ht
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have hzK : q + t • (y - q) ∈ K := hK.add_smul_sub_mem hq hy ⟨ht0.le, ht1⟩
  have hzN : q + t • (y - q) ∈ N := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht0.le]
    calc t * ‖y - q‖ ≤ δ / (2 * (‖y - q‖ + 1)) * ‖y - q‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      _ < δ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg (y - q)]
  have key := h _ ⟨hzK, hzN⟩
  rw [add_sub_cancel_left, real_inner_smul_right] at key
  by_contra hcon
  exact absurd key (not_le.2 (mul_pos ht0 (not_le.1 hcon)))

/-- Local outward normals are the normal (`cor4:step1`, through the converse part of
Lemma J(c)): if `ν` is the unique outward unit normal field of the convex set `Ω` and the unit
vector `μ` satisfies `⟪μ, z - x⟫ ≤ 0` for the points `z` of the closure of `Ω` near the boundary
point `x`, then `μ = ν x`. -/
theorem eq_of_forall_mem_nhds_inner_sub_nonpos {Ω : Set E} (hΩ : Convex ℝ Ω) {ν : E → E}
    (hν : ∀ x ∈ frontier Ω, ∀ μ : E, (‖μ‖ = 1 ∧ ∀ y ∈ Ω, ⟪μ, y - x⟫ ≤ 0) ↔ μ = ν x)
    {x μ : E} (hx : x ∈ frontier Ω) (hμ : ‖μ‖ = 1) {N : Set E} (hN : N ∈ 𝓝 x)
    (h : ∀ z ∈ closure Ω ∩ N, ⟪μ, z - x⟫ ≤ 0) : μ = ν x :=
  (hν x hx μ).1 ⟨hμ, fun y hy => inner_sub_nonpos_of_forall_mem_nhds hΩ.closure
    (frontier_subset_closure hx) hN h y (subset_closure hy)⟩

end InnerProduct

variable {n : ℕ}

/-- The outward unit normal field of a domain with `C^{1,α}` boundary (§1.6), with the
properties used in `cor4:step1`: it has unit length, its half-spaces support the closure of
`Ω`, it is the only outward unit normal, it is `α`-Hölder with a nonnegative constant, and
boundary points satisfy the `C^{1,α}` height bound
`-C |z - x| ^ (1 + α) ≤ ⟪ν x, z - x⟫ ≤ 0`. -/
theorem HasC1AlphaBoundary.exists_normal {Ω : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ}
    (h : HasC1AlphaBoundary Ω α) (hα : 0 ≤ α) :
    ∃ (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (C : ℝ), 0 ≤ C ∧
      (∀ x ∈ frontier Ω, ‖ν x‖ = 1) ∧
      (∀ x ∈ frontier Ω, ∀ y ∈ closure Ω, ⟪ν x, y - x⟫ ≤ 0) ∧
      (∀ x ∈ frontier Ω, ∀ μ : EuclideanSpace ℝ (Fin n), ‖μ‖ = 1 →
        (∀ y ∈ Ω, ⟪μ, y - x⟫ ≤ 0) → μ = ν x) ∧
      (∀ x ∈ frontier Ω, ∀ z ∈ frontier Ω, ‖ν x - ν z‖ ≤ C * dist x z ^ α) ∧
      (∀ x ∈ frontier Ω, ∀ z ∈ frontier Ω, -(C * dist x z ^ (1 + α)) ≤ ⟪ν x, z - x⟫) := by
  obtain ⟨ν, hν, C, hC⟩ := h
  have h1 : ∀ x ∈ frontier Ω, ‖ν x‖ = 1 ∧ ∀ y ∈ Ω, ⟪ν x, y - x⟫ ≤ 0 :=
    fun x hx => (hν x hx (ν x)).2 rfl
  have hcl : ∀ x ∈ frontier Ω, ∀ y ∈ closure Ω, ⟪ν x, y - x⟫ ≤ 0 :=
    fun x hx => inner_sub_nonpos_of_mem_closure (h1 x hx).2
  have hH : ∀ x ∈ frontier Ω, ∀ z ∈ frontier Ω, ‖ν x - ν z‖ ≤ max C 0 * dist x z ^ α :=
    fun x hx z hz => (hC x hx z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))
  refine ⟨ν, max C 0, le_max_right _ _, fun x hx => (h1 x hx).1, hcl,
    fun x hx μ hμ hs => (hν x hx μ).1 ⟨hμ, hs⟩, hH, fun x hx z hz => ?_⟩
  have h2 : ⟪ν z, x - z⟫ ≤ 0 := hcl z hz x (frontier_subset_closure hx)
  have h3 : -(‖ν x - ν z‖ * ‖z - x‖) ≤ ⟪ν x - ν z, z - x⟫ :=
    (abs_le.1 (abs_real_inner_le_norm (ν x - ν z) (z - x))).1
  have e : ⟪ν x, z - x⟫ = ⟪ν x - ν z, z - x⟫ - ⟪ν z, x - z⟫ := by
    rw [inner_sub_left, ← neg_sub z x, inner_neg_right]
    ring
  have h4 : ‖ν x - ν z‖ * ‖z - x‖ ≤ max C 0 * dist x z ^ α * dist x z := by
    rw [← dist_eq_norm' x z]
    exact mul_le_mul_of_nonneg_right (hH x hx z hz) dist_nonneg
  rw [Real.rpow_one_add' dist_nonneg (by linarith), e]
  linarith

/-- The first-order Taylor bound of a `C^{1,α}` function (§1.6, used in `cor4:step2`): on every
ball, `|F y - F x - DF(x)(y - x)| ≤ C |y - x| ^ (1 + α)` with a nonnegative constant `C`. -/
theorem IsC1Alpha.exists_taylor_bound {F : EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ}
    (hF : IsC1Alpha F α) (hα : 0 ≤ α) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r,
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r,
        |F y - F x - fderiv ℝ F x (y - x)| ≤ C * dist x y ^ (1 + α) := by
  obtain ⟨C, hC⟩ := hF.2 r
  refine ⟨max C 0, le_max_right _ _, fun x hx y hy => ?_⟩
  have hdiff : Differentiable ℝ F := hF.1.differentiable (by simp)
  have hseg : segment ℝ x y ⊆ ball 0 r := (convex_ball 0 r).segment_subset hx hy
  have hder : ∀ z ∈ segment ℝ x y, HasFDerivWithinAt (fun z => F z - fderiv ℝ F x z)
      (fderiv ℝ F z - fderiv ℝ F x) (segment ℝ x y) z := fun z _ =>
    ((hdiff z).hasFDerivAt.sub (fderiv ℝ F x).hasFDerivAt).hasFDerivWithinAt
  have hbound : ∀ z ∈ segment ℝ x y,
      ‖fderiv ℝ F z - fderiv ℝ F x‖ ≤ max C 0 * dist x y ^ α := by
    intro z hz
    have h2 : dist z x ≤ dist x y := by
      rw [dist_eq_norm, dist_eq_norm' x y]
      exact norm_sub_le_of_mem_segment hz
    calc ‖fderiv ℝ F z - fderiv ℝ F x‖ ≤ C * dist z x ^ α := hC z (hseg hz) x hx
      _ ≤ max C 0 * dist z x ^ α :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _)
      _ ≤ max C 0 * dist x y ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg h2 hα) (le_max_right _ _)
  have key := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbound
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have e : F y - F x - fderiv ℝ F x (y - x) =
      (F y - fderiv ℝ F x y) - (F x - fderiv ℝ F x x) := by
    rw [map_sub]
    ring
  rw [Real.rpow_one_add' dist_nonneg (by linarith), e, ← Real.norm_eq_abs]
  calc ‖(F y - fderiv ℝ F x y) - (F x - fderiv ℝ F x x)‖
      ≤ max C 0 * dist x y ^ α * ‖y - x‖ := key
    _ = max C 0 * (dist x y * dist x y ^ α) := by
      rw [dist_eq_norm' x y]
      ring

end MongeAmpere

end
