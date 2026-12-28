/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Interpolation of the gradient

Step B3 of the global `C^{2,α}` estimate along the continuity path.

`norm_fderiv_le_of_osc`: if `|v| ≤ M` on `B̄_s(x)` and `‖Dv(y) - Dv(x)‖ ≤ K` there, then
`‖Dv(x)‖ ≤ 2 M / s + K`. With `K = [Dv]_{β} s^β` this is the interpolation inequality used to
turn the boundary Taylor expansion of B1 into a pointwise Hölder bound for the gradient.
-/

public section

namespace MongeAmpere

open Metric

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **B3** (interpolation): `‖Dv(x)‖ ≤ 2 sup_{B̄_s(x)} |v| / s + osc_{B̄_s(x)} Dv`. -/
theorem norm_fderiv_le_of_osc {v : E → ℝ} {x : E} {s M K : ℝ} (hs : 0 < s)
    (hv : ∀ y ∈ closedBall x s, DifferentiableAt ℝ v y) (hM : ∀ y ∈ closedBall x s, |v y| ≤ M)
    (hK : ∀ y ∈ closedBall x s, ‖fderiv ℝ v y - fderiv ℝ v x‖ ≤ K) :
    ‖fderiv ℝ v x‖ ≤ 2 * M / s + K := by
  have hx : x ∈ closedBall x s := mem_closedBall_self hs.le
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x hx)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK x hx)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
  set c : ℝ := s / ‖u‖ with hc
  have hc0 : 0 < c := by positivity
  set y : E := x + c • u with hy
  have hyx : y - x = c • u := by rw [hy, add_sub_cancel_left]
  have hnyx : ‖y - x‖ = s := by
    rw [hyx, norm_smul, Real.norm_eq_abs, abs_of_pos hc0, hc, div_mul_cancel₀ _ hun.ne']
  have hyB : y ∈ closedBall x s := by rw [mem_closedBall, dist_eq_norm, hnyx]
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := v)
    (φ := fderiv ℝ v x) hv hK (convex_closedBall x s) hx hyB
  rw [hnyx, hyx, map_smul, smul_eq_mul, Real.norm_eq_abs] at hmvt
  have h1 := hM y hyB
  have h2 := hM x hx
  have h3 : c * |fderiv ℝ v x u| ≤ 2 * M + K * s := by
    rw [← abs_of_pos hc0, ← abs_mul]
    have := abs_sub_abs_le_abs_sub (c * fderiv ℝ v x u) (-(v y - v x - c * fderiv ℝ v x u))
    have e1 : c * fderiv ℝ v x u - -(v y - v x - c * fderiv ℝ v x u) = v y - v x := by ring
    rw [e1, abs_neg] at this
    have := abs_sub (v y) (v x)
    linarith
  rw [Real.norm_eq_abs]
  have h4 : |fderiv ℝ v x u| ≤ (2 * M + K * s) / c := by
    rw [le_div_iff₀ hc0, mul_comm]; exact h3
  calc |fderiv ℝ v x u| ≤ (2 * M + K * s) / c := h4
    _ = (2 * M / s + K) * ‖u‖ := by rw [hc]; field_simp

end MongeAmpere

end
