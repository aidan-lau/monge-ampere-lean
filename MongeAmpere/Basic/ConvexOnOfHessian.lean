/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Defs.HessianMatrix
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Convexity from the Hessian matrix

* `fderiv_fderiv_apply_eq_dotProduct_hessianMatrix`: `D²u(x)(v, v) = vᵀ (hessianMatrix u x) v`.
* `strictConvexOn_of_posDef_hessianMatrix`: on an open convex set, a `C²` function with positive
  definite Hessian matrix is strictly convex.
* `convexOn_of_posSemidef_hessianMatrix`: the same with positive semidefinite and convex.

Proof: restrict to the segment `t ↦ u (x + t • (y - x))`, whose second derivative is
`D²u(x + t • (y - x))(y - x, y - x)`, and apply `strictConvexOn_of_deriv2_pos` /
`convexOn_of_deriv2_nonneg`.
-/

public section

open Set Filter Matrix
open scoped Topology

namespace MongeAmpere

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- The second derivative as a quadratic form in the coordinates of the Hessian matrix. -/
theorem fderiv_fderiv_apply_eq_dotProduct_hessianMatrix (u : (E d) → ℝ) (x v : E d) :
    fderiv ℝ (fderiv ℝ u) x v v =
      star (WithLp.ofLp v) ⬝ᵥ (hessianMatrix u x *ᵥ WithLp.ofLp v) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v]
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, map_sum, map_smul,
    sum_apply, smul_apply, smul_eq_mul, star_trivial,
    dotProduct, mulVec, hessianMatrix, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Derivatives of `u` along the segment `t ↦ x + t • w`, at a parameter where the segment lies in
the open set on which `u` is `C²`. -/
theorem hasDerivAt_segment_of_contDiffOn {Ω : Set (E d)} {u : (E d) → ℝ} (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (x w : E d) {t : ℝ} (ht : x + t • w ∈ Ω) :
    HasDerivAt (fun s : ℝ => u (x + s • w)) (fderiv ℝ u (x + t • w) w) t ∧
      HasDerivAt (deriv fun s : ℝ => u (x + s • w))
        (fderiv ℝ (fderiv ℝ u) (x + t • w) w w) t := by
  have hγ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • w) w s := fun s => by
    exact (((hasDerivAt_id s).smul_const w).const_add x).congr_deriv (one_smul ℝ w)
  have h1 : ∀ s, x + s • w ∈ Ω →
      HasDerivAt (fun s : ℝ => u (x + s • w)) (fderiv ℝ u (x + s • w) w) s := fun s hs =>
    ((hu.contDiffAt (hΩ.mem_nhds hs)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
      s (hγ s)
  refine ⟨h1 t ht, ?_⟩
  have hev : (deriv fun s : ℝ => u (x + s • w)) =ᶠ[𝓝 t]
      fun s => fderiv ℝ u (x + s • w) w := by
    have hcont : Continuous fun s : ℝ => x + s • w := by fun_prop
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (hΩ.mem_nhds ht)] with s hs
    exact (h1 s hs).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hB : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) (x + t • w)) (x + t • w) :=
    (((hu.contDiffAt (hΩ.mem_nhds ht)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ u (x + s • w))
      (fderiv ℝ (fderiv ℝ u) (x + t • w) w) t := hB.comp_hasDerivAt t (hγ t)
  have h3 := h2.clm_apply (hasDerivAt_const t w)
  simp only [map_zero, add_zero] at h3
  exact h3

/-- On an open convex set, a `C²` function with positive definite Hessian matrix is strictly
convex. -/
theorem strictConvexOn_of_posDef_hessianMatrix {Ω : Set (E d)} {u : (E d) → ℝ}
    (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hpd : ∀ x ∈ Ω, (hessianMatrix u x).PosDef) : StrictConvexOn ℝ Ω u := by
  refine ⟨hconv, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ Ω := fun t ht =>
    hconv.add_smul_sub_mem hx hy ht
  have hg : StrictConvexOn ℝ (Icc (0 : ℝ) 1) fun t => u (x + t • (y - x)) := by
    refine strictConvexOn_of_deriv2_pos (convex_Icc 0 1) ?_ fun t ht => ?_
    · exact hu.continuousOn.comp (by fun_prop) hmem
    · rw [interior_Icc] at ht
      have hd := (hasDerivAt_segment_of_contDiffOn hΩ hu x (y - x)
        (hmem t (Ioo_subset_Icc_self ht))).2
      change 0 < deriv (deriv fun s : ℝ => u (x + s • (y - x))) t
      rw [hd.deriv, fderiv_fderiv_apply_eq_dotProduct_hessianMatrix]
      refine (hpd _ (hmem t (Ioo_subset_Icc_self ht))).dotProduct_mulVec_pos ?_
      intro h0
      apply hxy
      have : y - x = 0 := by
        rw [← WithLp.ofLp_zero 2] at h0
        exact WithLp.ofLp_injective 2 h0
      exact (sub_eq_zero.1 this).symm
  have key := hg.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_ne_one
    ha hb hab
  obtain rfl : a = 1 - b := by linarith
  have hpt : (1 - b) • x + b • y = x + b • (y - x) := by module
  simpa [hpt] using key

/-- On an open convex set, a `C²` function with positive semidefinite Hessian matrix is convex. -/
theorem convexOn_of_posSemidef_hessianMatrix {Ω : Set (E d)} {u : (E d) → ℝ}
    (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hpsd : ∀ x ∈ Ω, (hessianMatrix u x).PosSemidef) : ConvexOn ℝ Ω u := by
  refine ⟨hconv, fun x hx y hy a b ha hb hab => ?_⟩
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ Ω := fun t ht =>
    hconv.add_smul_sub_mem hx hy ht
  have hder : ∀ t ∈ interior (Icc (0 : ℝ) 1), _ := fun t ht => by
    rw [interior_Icc] at ht
    exact hasDerivAt_segment_of_contDiffOn hΩ hu x (y - x) (hmem t (Ioo_subset_Icc_self ht))
  have hg : ConvexOn ℝ (Icc (0 : ℝ) 1) fun t => u (x + t • (y - x)) := by
    refine convexOn_of_deriv2_nonneg (convex_Icc 0 1) ?_ (fun t ht => ?_) (fun t ht => ?_)
      fun t ht => ?_
    · exact hu.continuousOn.comp (by fun_prop) hmem
    · exact (hder t ht).1.differentiableAt.differentiableWithinAt
    · exact (hder t ht).2.differentiableAt.differentiableWithinAt
    · change 0 ≤ deriv (deriv fun s : ℝ => u (x + s • (y - x))) t
      rw [(hder t ht).2.deriv, fderiv_fderiv_apply_eq_dotProduct_hessianMatrix]
      rw [interior_Icc] at ht
      exact (hpsd _ (hmem t (Ioo_subset_Icc_self ht))).dotProduct_mulVec_nonneg _
  have key := hg.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) ha hb hab
  obtain rfl : a = 1 - b := by linarith
  have hpt : (1 - b) • x + b • y = x + b • (y - x) := by module
  simpa [hpt] using key

end MongeAmpere

end
