/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.Order.Compact

/-!
# Straszewicz's theorem

A compact convex `Σ ⊂ ℝ^d` is the closed convex hull of its exposed points
(`closure_convexHull_exposedPoints`, stated in any real Hilbert space).

Proof (farthest points). A point `p ∈ K` farthest from some `c` is exposed, by the functional
`⟪p - c, ·⟫` (`mem_exposedPoints_of_farthest`). If `x ∈ K` lay outside the closed convex hull `C`
of the exposed points, separate: `f < u` on `C` and `u < f x`, `f = ⟪v, ·⟫`. A farthest point `p`
of `K` from `c = x - t v` satisfies `⟪v, p - x⟫ ≥ -R²/(2t)` (`R` bounds `K - x`), so `f p > u`
for `t` large, while `p ∈ C`.
-/

@[expose] public section

open Set Metric
open scoped RealInnerProductSpace

namespace MongeAmpere

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A point of `K` farthest from `c` is an exposed point of `K`. -/
theorem mem_exposedPoints_of_farthest {K : Set F} {c p : F} (hp : p ∈ K)
    (hfar : ∀ y ∈ K, ‖y - c‖ ≤ ‖p - c‖) : p ∈ K.exposedPoints ℝ := by
  refine ⟨hp, innerSL ℝ (p - c), fun y hy => ?_⟩
  simp only [innerSL_apply_apply]
  have hyc := hfar y hy
  have hn : 0 ≤ ‖y - c‖ := norm_nonneg _
  have hsq : ‖y - c‖ ^ 2 ≤ ‖p - c‖ ^ 2 := pow_le_pow_left₀ hn hyc 2
  have hexp : ‖y - p‖ ^ 2 = ‖y - c‖ ^ 2 - 2 * ⟪y - c, p - c⟫ + ‖p - c‖ ^ 2 := by
    rw [show y - p = (y - c) - (p - c) by abel, norm_sub_sq_real]
  have hpp : ⟪p - c, p - c⟫ = ‖p - c‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hy' : ⟪p - c, y⟫ = ⟪p - c, y - c⟫ + ⟪p - c, c⟫ := by
    rw [inner_sub_right]; ring
  have hp' : ⟪p - c, p⟫ = ⟪p - c, p - c⟫ + ⟪p - c, c⟫ := by
    rw [inner_sub_right]; ring
  have hcomm : ⟪y - c, p - c⟫ = ⟪p - c, y - c⟫ := real_inner_comm _ _
  have hnn : 0 ≤ ‖y - p‖ ^ 2 := sq_nonneg _
  refine ⟨by rw [hy', hp']; nlinarith, fun hle => ?_⟩
  rw [hy', hp'] at hle
  have h0 : ‖y - p‖ ^ 2 ≤ 0 := by nlinarith
  have : ‖y - p‖ = 0 := by nlinarith [norm_nonneg (y - p)]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-- *Straszewicz's theorem*: a compact convex set is the closure of the convex hull of its exposed
points. -/
theorem closure_convexHull_exposedPoints [CompleteSpace F] {K : Set F} (hK : IsCompact K)
    (hKc : Convex ℝ K) :
    closure (convexHull ℝ (K.exposedPoints ℝ)) = K := by
  set C := closure (convexHull ℝ (K.exposedPoints ℝ))
  have hCK : C ⊆ K :=
    closure_minimal (convexHull_min exposedPoints_subset hKc) hK.isClosed
  refine hCK.antisymm fun x hx => ?_
  by_contra hxC
  obtain ⟨f, u, hfC, hux⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _).closure isClosed_closure hxC
  set v : F := (InnerProductSpace.toDual ℝ F).symm f
  have hfv : ∀ y, f y = ⟪v, y⟫ := fun y =>
    (InnerProductSpace.toDual_symm_apply (x := y) (y := f)).symm
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall x
  have hR0 : 0 ≤ R := (dist_nonneg).trans (mem_closedBall.1 (hR hx))
  have hgap : 0 < f x - u := by linarith
  set t : ℝ := (R ^ 2 + 1) / (f x - u)
  have ht : 0 < t := by positivity
  set c : F := x - t • v
  obtain ⟨p, hpK, hpmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩
    (continuous_id.sub continuous_const).norm.continuousOn (f := fun y => ‖y - c‖)
  have hfar : ∀ y ∈ K, ‖y - c‖ ≤ ‖p - c‖ := fun y hy => hpmax hy
  have hpexp := mem_exposedPoints_of_farthest hpK hfar
  have hpC : p ∈ C := subset_closure (subset_convexHull ℝ _ hpexp)
  have hfp : f p < u := hfC p hpC
  -- `⟪v, p - x⟫ ≥ -R²/(2t)` from `‖p - c‖ ≥ ‖x - c‖`
  have hxc : ‖x - c‖ ≤ ‖p - c‖ := hfar x hx
  have hsq : ‖x - c‖ ^ 2 ≤ ‖p - c‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxc 2
  have hx2 : ‖x - c‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by
    rw [show x - c = t • v by simp [c], norm_smul, Real.norm_eq_abs, abs_of_pos ht]; ring
  have hp2 : ‖p - c‖ ^ 2 = ‖p - x‖ ^ 2 + 2 * t * ⟪p - x, v⟫ + t ^ 2 * ‖v‖ ^ 2 := by
    rw [show p - c = (p - x) + t • v by simp [c]; abel, norm_add_sq_real, inner_smul_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    ring
  have hpx : ‖p - x‖ ≤ R := by
    have := mem_closedBall.1 (hR hpK); rwa [dist_eq_norm] at this
  have hpx2 : ‖p - x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpx 2
  have hin : ⟪p - x, v⟫ = f p - f x := by
    rw [hfv, hfv, real_inner_comm, inner_sub_right]
  -- `2 t (f p - f x) ≥ -R²`, while `t (f x - u) = R² + 1`
  have hkey : -(R ^ 2) ≤ 2 * t * (f p - f x) := by rw [← hin]; nlinarith
  have htu : t * (f x - u) = R ^ 2 + 1 := by
    simp only [t]; field_simp
  nlinarith

end MongeAmpere

end
