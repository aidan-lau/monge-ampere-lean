/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Viscosity.Alexandrov.RelativeSubdifferential
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Lemma S: the subdifferential of a sum

Lemma S (`w2p:lem:sum`): if `ψ` is convex on the convex domain `U`, `q` is differentiable at
`x₁ ∈ U` and `ψ + q - ⟪p, ·⟫` has a local minimum at `x₁`, then `p - ∇q(x₁) ∈ ∂ψ(x₁)`; conversely,
if `q` is moreover convex and `p' ∈ ∂ψ(x₁)`, then `p' + ∇q(x₁) ∈ ∂(ψ + q)(x₁)`. The subdifferential
is `relSubdiff U` (`w2p:notation`). The source assumes `q ∈ C¹(U)`; only differentiability at `x₁`
is used.

## Main results

* `sub_gradient_mem_relSubdiff_of_isLocalMin`, `add_gradient_mem_relSubdiff`.
-/

public section

namespace MongeAmpere

open Set Filter Topology
open scoped InnerProductSpace

variable {n : ℕ}

/-- **Lemma S** (`w2p:lem:sum`), first part: if `ψ` is convex on `U`, `q` is differentiable at
`x₁ ∈ U` and `x ↦ ψ x + q x - ⟪p, x⟫` has a local minimum at `x₁`, then `p - ∇q(x₁) ∈ ∂ψ(x₁)`. -/
theorem sub_gradient_mem_relSubdiff_of_isLocalMin {U : Set (EuclideanSpace ℝ (Fin n))}
    {ψ q : EuclideanSpace ℝ (Fin n) → ℝ} {p x₁ : EuclideanSpace ℝ (Fin n)}
    (hψ : ConvexOn ℝ U ψ) (hx₁ : x₁ ∈ U) (hq : DifferentiableAt ℝ q x₁)
    (hmin : IsLocalMin (fun x => ψ x + q x - ⟪p, x⟫_ℝ) x₁) :
    p - gradient q x₁ ∈ relSubdiff U ψ x₁ := by
  intro y hy
  set v := y - x₁ with hv
  have hline : HasDerivAt (fun t : ℝ => q (x₁ + t • v)) ⟪gradient q x₁, v⟫_ℝ 0 := by
    rw [inner_gradient_left]
    have h1 : HasDerivAt (fun t : ℝ => x₁ + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₁
    exact hq.hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp)
  have hslope : Tendsto (fun t : ℝ => (q (x₁ + t • v) - q x₁) / t) (𝓝[>] 0)
      (𝓝 ⟪gradient q x₁, v⟫_ℝ) := by
    have := hline.tendsto_slope_zero_right
    refine this.congr fun t => ?_
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    rw [inv_mul_eq_div]
  have hc : Tendsto (fun t : ℝ => x₁ + t • v) (𝓝 0) (𝓝 x₁) := by
    have : Continuous fun t : ℝ => x₁ + t • v := by fun_prop
    simpa using this.tendsto 0
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      -((q (x₁ + t • v) - q x₁) / t) + ⟪p, v⟫_ℝ ≤ ψ y - ψ x₁ := by
    filter_upwards [nhdsWithin_le_nhds (hc.eventually hmin), Ioo_mem_nhdsGT zero_lt_one]
      with t ht ht01
    have ht0 : 0 < t := ht01.1
    have hconv := hψ.2 hx₁ hy (by linarith [ht01.2] : 0 ≤ 1 - t) ht0.le (by ring)
    have heq : (1 - t) • x₁ + t • y = x₁ + t • v := by rw [hv]; module
    rw [heq, smul_eq_mul, smul_eq_mul] at hconv
    rw [inner_add_right, real_inner_smul_right] at ht
    have h3 : -((q (x₁ + t • v) - q x₁) / t) + ⟪p, v⟫_ℝ =
        (-(q (x₁ + t • v) - q x₁) + t * ⟪p, v⟫_ℝ) / t := by
      field_simp
    rw [h3, div_le_iff₀ ht0]
    nlinarith
  have hlim := le_of_tendsto ((hslope.neg).add_const ⟪p, v⟫_ℝ) hev
  rw [inner_sub_left]
  linarith

private theorem convexOn_gradient_support' {D : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ConvexOn ℝ D u) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ D) (hy : y ∈ D) (hd : DifferentiableAt ℝ u x) :
    u x + ⟪gradient u x, y - x⟫_ℝ ≤ u y := by
  let L := AffineMap.lineMap (k := ℝ) x y
  have hpre : Icc (0 : ℝ) 1 ⊆ L ⁻¹' D :=
    fun _ ht ↦ hu.1.segment_subset hx hy (lineMap_mem_segment ℝ x y ht)
  have hconvex : ConvexOn ℝ (Icc (0 : ℝ) 1) (u ∘ L) :=
    (hu.comp_affineMap L).subset hpre (convex_Icc _ _)
  have hL : HasDerivAt L (y - x) 0 := AffineMap.hasDerivAt_lineMap
  have hderiv : HasDerivAt (u ∘ L) ⟪gradient u x, y - x⟫_ℝ 0 := by
    rw [inner_gradient_left]
    exact hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hL (by simp [L])
  have hs := hconvex.le_slope_of_hasDerivAt
    (x := 0) (y := 1) (by norm_num) (by norm_num) zero_lt_one hderiv
  simp [Function.comp_apply, slope_def_field, L] at hs
  rw [inner_gradient_left, map_sub]
  linarith

/-- **Lemma S** (`w2p:lem:sum`), converse: if `ψ` and `q` are convex on `U`, `q` is
differentiable at `x₁ ∈ U` and `p' ∈ ∂ψ(x₁)`, then `p' + ∇q(x₁) ∈ ∂(ψ + q)(x₁)`. -/
theorem add_gradient_mem_relSubdiff {U : Set (EuclideanSpace ℝ (Fin n))}
    {ψ q : EuclideanSpace ℝ (Fin n) → ℝ} {p' x₁ : EuclideanSpace ℝ (Fin n)}
    (hq : ConvexOn ℝ U q) (hx₁ : x₁ ∈ U) (hqd : DifferentiableAt ℝ q x₁)
    (hp : p' ∈ relSubdiff U ψ x₁) :
    p' + gradient q x₁ ∈ relSubdiff U (fun x => ψ x + q x) x₁ := by
  intro y hy
  have h1 := hp y hy
  have h2 := convexOn_gradient_support' hq hx₁ hy hqd
  simp only
  rw [inner_add_left]
  linarith

end MongeAmpere

end
