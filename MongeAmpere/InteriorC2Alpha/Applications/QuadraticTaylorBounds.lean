/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Basic.ConvexOnOfHessian
public import MongeAmpere.AlexandrovMeasure.MeasureOfContDiff
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Quadratic Taylor bounds from two-sided Hessian bounds

For the Evans–Krylov adapter:

* `half_le_sub_sub_of_deriv2_ge` / `sub_sub_le_half_of_deriv2_le`: on `[0, 1]`, `a ≤ φ''` gives
  `a / 2 ≤ φ 1 - φ 0 - φ' 0`, and `φ'' ≤ b` gives `φ 1 - φ 0 - φ' 0 ≤ b / 2`;
* `dotProduct_self_eq_norm_sq`: `ξ ⬝ᵥ ξ = ‖ξ‖²` for `ξ = ofLp v`;
* `quadratic_bounds`: if `lam |ξ|² ≤ ξ ⬝ D²u ξ ≤ Λ |ξ|²` on `B_ϱ(x)` and `u ∈ C²`, then
  `lam |y - x|²/2 ≤ u y - u x - Du(x)(y - x) ≤ Λ |y - x|²/2` on `B_ϱ(x)`;
* `posDef_hessianMatrix_of_lower`: the lower bound with `lam > 0` makes `D²u` positive definite.
-/

public section

open Set Metric Matrix

namespace MongeAmpere.DetOneEvansKrylov

/-- One-dimensional lower Taylor bound. -/
theorem half_le_sub_sub_of_deriv2_ge {φ φ' φ'' : ℝ → ℝ} {a : ℝ}
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (h2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, a ≤ φ'' t) : a / 2 ≤ φ 1 - φ 0 - φ' 0 := by
  have hint : ∀ t ∈ interior (Icc (0 : ℝ) 1), t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    interior_subset ht
  have hχ : MonotoneOn (fun t => φ' t - a * t) (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => φ'' t - a) (convex_Icc 0 1)
      ?_ (fun t ht => ?_) (fun t ht => ?_)
    · intro t ht
      exact ((h2 t ht).continuousAt.sub (continuousAt_const.mul continuousAt_id))
        |>.continuousWithinAt
    · have h := (h2 t (hint t ht)).sub ((hasDerivAt_id t).const_mul a)
      simp only [mul_one] at h
      exact h.hasDerivWithinAt
    · linarith [ha t (hint t ht)]
  have hψ : MonotoneOn (fun t => φ t - φ' 0 * t - a / 2 * t ^ 2) (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => φ' t - φ' 0 - a * t)
      (convex_Icc 0 1) ?_ (fun t ht => ?_) (fun t ht => ?_)
    · intro t ht
      exact ((h1 t ht).continuousAt.sub (continuousAt_const.mul continuousAt_id)).sub
        (continuousAt_const.mul (continuousAt_id.pow 2)) |>.continuousWithinAt
    · have h := ((h1 t (hint t ht)).sub ((hasDerivAt_id t).const_mul (φ' 0))).sub
        ((hasDerivAt_pow 2 t).const_mul (a / 2))
      convert h.hasDerivWithinAt using 1
      · funext s
        simp only [Pi.sub_apply, id]
      · push_cast
        ring
    · have h := hχ (left_mem_Icc.2 zero_le_one) (hint t ht) (hint t ht).1
      simp only [mul_zero, sub_zero] at h
      linarith
  have h := hψ (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [mul_zero, sub_zero, mul_one, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at h
  linarith

/-- One-dimensional upper Taylor bound. -/
theorem sub_sub_le_half_of_deriv2_le {φ φ' φ'' : ℝ → ℝ} {b : ℝ}
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (h2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, φ'' t ≤ b) : φ 1 - φ 0 - φ' 0 ≤ b / 2 := by
  have h := half_le_sub_sub_of_deriv2_ge (φ := fun t => -φ t) (φ' := fun t => -φ' t)
    (φ'' := fun t => -φ'' t) (a := -b) (fun t ht => (h1 t ht).neg) (fun t ht => (h2 t ht).neg)
    (fun t ht => neg_le_neg (hb t ht))
  linarith

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem dotProduct_self_eq_norm_sq (v : E) :
    WithLp.ofLp v ⬝ᵥ WithLp.ofLp v = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

/-- **Quadratic bounds** from two-sided Hessian bounds on a ball. -/
theorem quadratic_bounds {u : E → ℝ} {x : E} {ϱ lam Λ : ℝ}
    (hu : ContDiffOn ℝ 2 u (ball x ϱ))
    (hb : ∀ y ∈ ball x ϱ, ∀ ξ : Fin d → ℝ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (hessianMatrix u y *ᵥ ξ) ∧
      ξ ⬝ᵥ (hessianMatrix u y *ᵥ ξ) ≤ Λ * (ξ ⬝ᵥ ξ))
    {y : E} (hy : y ∈ ball x ϱ) :
    lam * ‖y - x‖ ^ 2 / 2 ≤ u y - u x - fderiv ℝ u x (y - x) ∧
      u y - u x - fderiv ℝ u x (y - x) ≤ Λ * ‖y - x‖ ^ 2 / 2 := by
  set v := y - x
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ ball x ϱ := fun t ht =>
    (convex_ball x ϱ).add_smul_sub_mem (mem_ball_self (pos_of_mem_ball hy)) hy ht
  have hd := fun t (ht : t ∈ Icc (0 : ℝ) 1) =>
    hasDerivAt_segment_of_contDiffOn isOpen_ball hu x v (hmem t ht)
  set φ : ℝ → ℝ := fun s => u (x + s • v)
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (deriv φ t) t := fun t ht =>
    (hd t ht).1.differentiableAt.hasDerivAt
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (deriv φ)
      (fderiv ℝ (fderiv ℝ u) (x + t • v) v v) t := fun t ht => (hd t ht).2
  have hq : ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℝ (fderiv ℝ u) (x + t • v) v v =
      WithLp.ofLp v ⬝ᵥ (hessianMatrix u (x + t • v) *ᵥ WithLp.ofLp v) := fun t _ => by
    rw [fderiv_fderiv_apply_eq_dotProduct_hessianMatrix]
    simp
  have hφ0 : φ 0 = u x := by simp [φ]
  have hφ1 : φ 1 = u y := by simp [φ, v]
  have hφ'0 : deriv φ 0 = fderiv ℝ u x v := by
    rw [(hd 0 (left_mem_Icc.2 zero_le_one)).1.deriv]
    simp
  have hn := dotProduct_self_eq_norm_sq v
  constructor
  · have := half_le_sub_sub_of_deriv2_ge h1 h2 (a := lam * ‖v‖ ^ 2) fun t ht => by
      rw [hq t ht, ← hn]; exact (hb _ (hmem t ht) _).1
    rw [hφ0, hφ1, hφ'0] at this
    linarith
  · have := sub_sub_le_half_of_deriv2_le h1 h2 (b := Λ * ‖v‖ ^ 2) fun t ht => by
      rw [hq t ht, ← hn]; exact (hb _ (hmem t ht) _).2
    rw [hφ0, hφ1, hφ'0] at this
    linarith

/-- A uniform positive lower bound on the Hessian quadratic form gives positive definiteness. -/
theorem posDef_hessianMatrix_of_lower {Ω : Set E} {u : E → ℝ} (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 2 u Ω) {lam : ℝ} (hlam : 0 < lam) {y : E} (hy : y ∈ Ω)
    (hb : ∀ ξ : Fin d → ℝ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (hessianMatrix u y *ᵥ ξ)) :
    (hessianMatrix u y).PosDef := by
  refine posDef_iff_dotProduct_mulVec.2 ⟨IsHermitian.ext fun i j => ?_, fun ξ hξ => ?_⟩
  · simp only [hessianMatrix, star_trivial]
    exact fderiv_fderiv_comm_of_contDiffOn hΩ hu hy _ _
  · have hpos : 0 < ξ ⬝ᵥ ξ := by
      have h := (dotProduct_self_eq_norm_sq (WithLp.toLp 2 ξ : E))
      rw [h]
      refine pow_pos (norm_pos_iff.2 fun h0 => hξ ?_) 2
      simpa using congrArg (WithLp.ofLp) h0
    simpa using (mul_pos hlam hpos).trans_le (hb ξ)

end MongeAmpere.DetOneEvansKrylov

end
