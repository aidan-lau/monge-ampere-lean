/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.Perron.MaximumPrincipleNonposZeroOrder
public import MongeAmpere.Elliptic.LinearDirichlet.BallExistence

/-!
# Global `C^{2,α}` estimate on the unit ball with `c ≤ 0`

Part of the proof of `existsUnique_dirichlet_of_elliptic`. For `linOp a b u + c u = h` in
`B = B₁(0)`, `u = 0` on `∂B`, with the `MongeAmpere` library's hypotheses on `a, b`
(`exists_hasC2AlphaBound_ball_global`) and `c ≤ 0`, `‖c‖_{C^α(B)} ≤ θ⁻¹`:
`‖u‖_{C^{2,α}(B)} ≤ C ‖h‖_{C^α(B)}`, `C = C(d, α, θ)` ([GT, Thm 6.6] on the ball).

Proof: `|u|₀ ≤ C₀ ‖h‖₀` by the maximum principle with `c ≤ 0` (`abs_le_of_abs_ellOp_le`); the
library's estimate (operator without `c`) applied with right-hand side `h - c u`, where
`‖c u‖_{C^α} ≤ 2θ⁻¹ (|u|₀ + 2‖Du‖₀)` and `‖Du‖₀ ≤ ε [D²u]_α + C_ε |u|₀` (interpolation,
`exists_interp_convex`); the `ε`-term is absorbed by `hasC2AlphaBound_of_contract`.

## Main results

* `cAlphaBound_of_fderiv_le_ball`: `‖w‖_{C^α(B)} ≤ |w|₀ + 2 ‖Dw‖₀`.
* `cAlphaBound_of_hasC2AlphaBound_ball`: `‖w‖_{C^α(B)} ≤ 2 ‖w‖_{C^{2,α}(B)}`.
* `exists_hasC2AlphaBound_ball_global_c`: the estimate.
-/

@[expose] public section

open Set Metric Filter Topology
open MongeAmpere

namespace MongeAmpere.LinearDirichlet

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- `‖w‖_{C^α(B)} ≤ |w|₀ + 2 ‖Dw‖₀` on the unit ball, for `w ∈ C²(B)`. -/
theorem cAlphaBound_of_fderiv_le_ball {α M L A : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {w : (E d) → ℝ} (hw : MongeAmpere.HasC2AlphaBound (ball (0 : E d) 1) w α A)
    (hM0 : 0 ≤ M) (hL0 : 0 ≤ L) (hM : ∀ x ∈ ball (0 : E d) 1, |w x| ≤ M)
    (hL : ∀ x ∈ ball (0 : E d) 1, ‖fderiv ℝ w x‖ ≤ L) :
    CAlphaBound (ball (0 : E d) 1) w α (M + 2 * L) := by
  have hdiff : ∀ x ∈ ball (0 : E d) 1, DifferentiableAt ℝ w x := fun x hx =>
    (hw.2.1.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds hx)
  refine (CAlphaBound.of_fderiv_le hα₀ hα₁ hL0 (convex_ball 0 1) hdiff hM hL
    (fun x hx y hy => dist_le_two_of_mem_ball le_rfl hx hy)).mono ?_
  have h2 : (2 : ℝ) ^ (1 - α) ≤ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : 1 - α ≤ 1)
    rwa [Real.rpow_one] at this
  refine max_le (by linarith) ?_
  have := mul_le_mul_of_nonneg_left h2 hL0
  linarith

/-- `‖w‖_{C^α(B)} ≤ 2 ‖w‖_{C^{2,α}(B)}` on the unit ball. -/
theorem cAlphaBound_of_hasC2AlphaBound_ball {α A : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {w : (E d) → ℝ} (hw : MongeAmpere.HasC2AlphaBound (ball (0 : E d) 1) w α A) :
    CAlphaBound (ball (0 : E d) 1) w α (3 * A) := by
  have h0 : (0 : E d) ∈ ball (0 : E d) 1 := mem_ball_self one_pos
  have hA : 0 ≤ A := (abs_nonneg _).trans (hw.2.2 0 h0 0 h0).1
  refine (cAlphaBound_of_fderiv_le_ball hα₀ hα₁ hw hA hA (fun x hx => (hw.2.2 x hx x hx).1)
    (fun x hx => (hw.2.2 x hx x hx).2.1)).mono (le_of_eq (by ring))

/-- **Global estimate on the unit ball with `c ≤ 0`**: for `a` symmetric, `θ`-elliptic,
`a, b ∈ C^α(B̄)` with constant `θ⁻¹`, `c ≤ 0` with `‖c‖_{C^α(B)} ≤ θ⁻¹`, a solution
`u ∈ C^{2,α}(B) ∩ C(B̄)` of `linOp a b u + c u = h` in `B`, `u = 0` on `∂B`, has
`‖u‖_{C^{2,α}(B)} ≤ C ‖h‖_{C^α(B)}`. -/
theorem exists_hasC2AlphaBound_ball_global_c [NeZero d] {α θ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hθ : 0 < θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : (E d) → Matrix (Fin d) (Fin d) ℝ) (b : (E d) → E d)
      (c u h : (E d) → ℝ) (K : ℝ),
      (∀ x ∈ closedBall (0 : E d) 1, (a x).IsSymm) →
      (∀ x ∈ closedBall (0 : E d) 1, ∀ ξ : E d, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
      (∀ i j, CAlphaBound (closedBall (0 : E d) 1) (fun x => a x i j) α θ⁻¹) →
      (∀ i, CAlphaBound (closedBall (0 : E d) 1) (fun x => b x i) α θ⁻¹) →
      CAlphaBound (ball (0 : E d) 1) c α θ⁻¹ → (∀ x ∈ ball (0 : E d) 1, c x ≤ 0) →
      (∃ A : ℝ, MongeAmpere.HasC2AlphaBound (ball (0 : E d) 1) u α A) →
      ContinuousOn u (closedBall (0 : E d) 1) → (∀ x : E d, ‖x‖ = 1 → u x = 0) →
      (∀ x ∈ ball (0 : E d) 1, linOp a b u x + c x * u x = h x) →
      CAlphaBound (ball (0 : E d) 1) h α K →
      MongeAmpere.HasC2AlphaBound (ball (0 : E d) 1) u α (C * K) := by
  obtain ⟨Cg, hCg0, hCg⟩ := exists_hasC2AlphaBound_ball_global (n := d) hα₀ hα₁ hθ
  set C₀ := θ⁻¹ * Real.exp (2 * (|θ⁻¹| / θ + 1) * 1) with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  set ε := θ / (8 * (Cg + 1)) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨Cε, hCε0, hCε⟩ := exists_interp_convex (n := d) (r := 1) (R := 1) (β := α) one_pos
    zero_le_one hα₀ hε0
  set D' := Cg * (1 + 2 * θ⁻¹ * (1 + 2 * Cε) * C₀) with hD'
  have hD'0 : 0 ≤ D' := by positivity
  refine ⟨2 * D', by positivity, fun a b c u h K hsym hell ha hb hc hc0 hA₀ huc hu0 hL hh => ?_⟩
  obtain ⟨A₀, hA₀⟩ := hA₀
  have h0 : (0 : E d) ∈ ball (0 : E d) 1 := mem_ball_self one_pos
  have hK : 0 ≤ K := hh.nonneg h0
  have hBc : ball (0 : E d) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hcl : closure (ball (0 : E d) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  -- the sup bound from the maximum principle
  have hsup : ∀ x ∈ ball (0 : E d) 1, |u x| ≤ C₀ * K := by
    have hmp := abs_le_of_abs_ellOp_le (U := ball (0 : E d) 1) (B := θ⁻¹) (M := 0) (F := K)
      (R := 1) (c₀ := 0) (a := a) (b := b) (c := c) (u := u) isOpen_ball hθ hK le_rfl
      ball_subset_closedBall (fun x hx => hell x (hBc hx))
      (fun x hx i => (hb i).abs_le (hBc hx)) hc0 (by rw [hcl]; exact huc) hA₀.2.1
      (fun x hx => by rw [ellOp_eq_linOp, hL x hx]; exact hh.abs_le hx)
      (fun x hx => by
        rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm] at hx
        rw [hu0 x hx, abs_zero])
    intro x hx
    have := hmp x (subset_closure hx)
    calc |u x| ≤ 0 + K / θ * Real.exp (2 * (|θ⁻¹| / θ + 1) * 1) := this
      _ = C₀ * K := by rw [hC₀, zero_add, div_eq_mul_inv]; ring
  -- absorption
  refine hasC2AlphaBound_mono_const (hasC2AlphaBound_of_contract (D := D' * K)
    (mul_nonneg hD'0 hK) hA₀ fun A hA => ?_) (le_of_eq (by ring))
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA.2.2 0 h0 0 h0).1
  set L := ε * A + Cε * (C₀ * K) with hLdef
  have hL0 : 0 ≤ L := by positivity
  have hgrad : ∀ x ∈ ball (0 : E d) 1, ‖fderiv ℝ u x‖ ≤ L := fun x hx =>
    (hCε (ball (0 : E d) 1) 0 u (C₀ * K) A isOpen_ball (convex_ball 0 1) le_rfl
      (fun y hy => by rw [sub_zero]; exact (mem_ball_zero_iff.1 hy).le) hA.2.1 hA0 hsup
      (fun p hp q hq => by rw [← dist_eq_norm p q]; exact (hA.2.2 p hp q hq).2.2.2) x hx).2
  have huα := cAlphaBound_of_fderiv_le_ball hα₀ hα₁.le hA (by positivity) hL0 hsup hgrad
  have hrhs := hh.sub (hc.mul huα)
  have hbd := hCg a b u (fun x => h x - c x * u x) _ hsym hell ha hb ⟨A, hA⟩ huc hu0
    (fun x hx => by rw [← hL x hx]; ring) hrhs
  refine hasC2AlphaBound_mono_const hbd ?_
  have hε' : 4 * Cg * θ⁻¹ * ε ≤ 1 / 2 := by
    have e : 4 * Cg * θ⁻¹ * ε = Cg / (2 * (Cg + 1)) := by
      rw [hε]; field_simp; ring
    rw [e, div_le_iff₀ (by positivity)]
    linarith
  have h1 := mul_le_mul_of_nonneg_right hε' hA0
  have e : Cg * (K + 2 * (θ⁻¹ * (C₀ * K + 2 * L))) = D' * K + 4 * Cg * θ⁻¹ * ε * A := by
    rw [hD', hLdef]; ring
  rw [e]
  linarith

end MongeAmpere.LinearDirichlet

end
