/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.Schauder.Interior.LineCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Interpolation inequalities for the Schauder estimate

Infrastructure for the interior Schauder estimate (F9) (`w2p:F:schauder`): for `u ∈ C²` near
`B̄_t(x)` with `|u| ≤ M` there,

* `norm_hess_le_interp`: `‖D²u(x)‖ ≤ 2 (4M/t² + 2K t^β)` when
  `‖D²u(q) - D²u(x)‖ ≤ K |q - x|^β` on `B̄_t(x)`;
* `norm_fderiv_le_interp`: `‖Du(x)‖ ≤ M/t + S t` when `‖D²u‖ ≤ S` on `B̄_t(x)`;
* `isSymm_hess`: symmetry of the Hessian of a `C²` function.
-/

public section

namespace MongeAmpere

open Set Metric

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

theorem isSymm_hess {u : (E n) → ℝ} {U : Set (E n)} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    {x : E n} (hx : x ∈ U) (v w : E n) :
    fderiv ℝ (fderiv ℝ u) x v w = fderiv ℝ (fderiv ℝ u) x w v :=
  (hu.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by simp) v w

theorem abs_apply_apply_le' (A : (E n) →L[ℝ] (E n) →L[ℝ] ℝ) (h : E n) :
    |A h h| ≤ ‖A‖ * ‖h‖ ^ 2 := by
  rw [← Real.norm_eq_abs]
  calc ‖A h h‖ ≤ ‖A h‖ * ‖h‖ := (A h).le_opNorm h
    _ ≤ (‖A‖ * ‖h‖) * ‖h‖ := mul_le_mul_of_nonneg_right (A.le_opNorm h) (norm_nonneg _)
    _ = ‖A‖ * ‖h‖ ^ 2 := by ring

/-- **Interpolation for the Hessian.** -/
theorem norm_hess_le_interp {u : (E n) → ℝ} {U : Set (E n)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) {x : E n} {t M K β : ℝ} (ht : 0 < t) (hβ : 0 ≤ β)
    (hK0 : 0 ≤ K) (hB : closedBall x t ⊆ U) (hM : ∀ p ∈ closedBall x t, |u p| ≤ M)
    (hK : ∀ q ∈ closedBall x t,
      ‖fderiv ℝ (fderiv ℝ u) q - fderiv ℝ (fderiv ℝ u) x‖ ≤ K * ‖q - x‖ ^ β) :
    ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 2 * (4 * M / t ^ 2 + 2 * K * t ^ β) := by
  have hx : x ∈ closedBall x t := mem_closedBall_self ht.le
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x hx)
  refine norm_le_two_mul_of_isSymm (isSymm_hess hU hu (hB hx)) (by positivity) fun e he => ?_
  set h : E n := t • e with hhdef
  have hh : ‖h‖ = t := by rw [hhdef, norm_smul, he, mul_one, Real.norm_of_nonneg ht.le]
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, x + s • h ∈ closedBall x t ∧ x - s • h ∈ closedBall x t := by
    intro s hs
    have : ‖s • h‖ ≤ t := by
      rw [norm_smul, Real.norm_of_nonneg hs.1, hh]; exact mul_le_of_le_one_left ht.le hs.2
    constructor
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact this
    · rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact this
  have key := abs_symmDiff_sub_le hU hu (p := x) (h := h)
    (fun s hs => ⟨hB (hmem s hs).1, hB (hmem s hs).2⟩) (K := 2 * (K * t ^ β) * t ^ 2)
    (fun s hs => by
      have b1 := hK _ (hmem s hs).1
      have b2 := hK _ (hmem s hs).2
      have n1 : ‖x + s • h - x‖ ≤ t := by rw [← dist_eq_norm]; exact (hmem s hs).1
      have n2 : ‖x - s • h - x‖ ≤ t := by rw [← dist_eq_norm]; exact (hmem s hs).2
      have c1 := b1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) n1 hβ) hK0)
      have c2 := b2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) n2 hβ) hK0)
      have a1 := abs_apply_apply_le' (fderiv ℝ (fderiv ℝ u) (x + s • h) - fderiv ℝ (fderiv ℝ u) x) h
      have a2 := abs_apply_apply_le' (fderiv ℝ (fderiv ℝ u) (x - s • h) - fderiv ℝ (fderiv ℝ u) x) h
      simp only [sub_apply] at a1 a2
      rw [hh] at a1 a2
      have d1 := mul_le_mul_of_nonneg_right c1 (sq_nonneg t)
      have d2 := mul_le_mul_of_nonneg_right c2 (sq_nonneg t)
      calc _ = |(fderiv ℝ (fderiv ℝ u) (x + s • h) h h - fderiv ℝ (fderiv ℝ u) x h h) +
            (fderiv ℝ (fderiv ℝ u) (x - s • h) h h - fderiv ℝ (fderiv ℝ u) x h h)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := by linarith)
  have hval : fderiv ℝ (fderiv ℝ u) x h h = t ^ 2 * fderiv ℝ (fderiv ℝ u) x e e := by
    simp only [hhdef, map_smul, smul_apply, smul_eq_mul]; ring
  have m1 := hM _ (by have := (hmem 1 ⟨zero_le_one, le_rfl⟩).1; rwa [one_smul] at this)
  have m2 := hM _ (by have := (hmem 1 ⟨zero_le_one, le_rfl⟩).2; rwa [one_smul] at this)
  have m3 := hM x hx
  rw [hval] at key
  have ht2 : 0 < t ^ 2 := by positivity
  have h1 : t ^ 2 * |fderiv ℝ (fderiv ℝ u) x e e| ≤ 4 * M + 2 * (K * t ^ β) * t ^ 2 := by
    rw [← abs_of_pos ht2, ← abs_mul, abs_of_pos ht2]
    have := abs_le.1 key
    rw [abs_le] at m1 m2 m3 ⊢
    constructor <;> nlinarith
  rw [← mul_le_mul_iff_of_pos_left ht2]
  calc t ^ 2 * |fderiv ℝ (fderiv ℝ u) x e e| ≤ 4 * M + 2 * (K * t ^ β) * t ^ 2 := h1
    _ = t ^ 2 * (4 * M / t ^ 2 + 2 * K * t ^ β) := by field_simp

/-- **Interpolation for the gradient.** -/
theorem norm_fderiv_le_interp {u : (E n) → ℝ} {U : Set (E n)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) {x : E n} {t M S : ℝ} (ht : 0 < t)
    (hB : closedBall x t ⊆ U) (hM : ∀ p ∈ closedBall x t, |u p| ≤ M)
    (hS : ∀ q ∈ closedBall x t, ‖fderiv ℝ (fderiv ℝ u) q‖ ≤ S) :
    ‖fderiv ℝ u x‖ ≤ M / t + S * t := by
  have hx : x ∈ closedBall x t := mem_closedBall_self ht.le
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x hx)
  have hS0 : 0 ≤ S := (norm_nonneg (fderiv ℝ (fderiv ℝ u) x)).trans (hS x hx)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun e he => ?_
  set h : E n := t • e with hhdef
  have hh : ‖h‖ = t := by rw [hhdef, norm_smul, he, mul_one, Real.norm_of_nonneg ht.le]
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, x + s • h ∈ closedBall x t ∧ x - s • h ∈ closedBall x t := by
    intro s hs
    have : ‖s • h‖ ≤ t := by
      rw [norm_smul, Real.norm_of_nonneg hs.1, hh]; exact mul_le_of_le_one_left ht.le hs.2
    constructor
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact this
    · rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact this
  have key := abs_antiDiff_sub_le hU hu (p := x) (h := h)
    (fun s hs => ⟨hB (hmem s hs).1, hB (hmem s hs).2⟩) (K := 2 * (S * t ^ 2))
    (fun s hs => by
      have a1 := (abs_apply_apply_le' (fderiv ℝ (fderiv ℝ u) (x + s • h)) h).trans
        (mul_le_mul_of_nonneg_right (hS _ (hmem s hs).1) (sq_nonneg _))
      have a2 := (abs_apply_apply_le' (fderiv ℝ (fderiv ℝ u) (x - s • h)) h).trans
        (mul_le_mul_of_nonneg_right (hS _ (hmem s hs).2) (sq_nonneg _))
      rw [hh] at a1 a2
      exact (abs_sub _ _).trans (by linarith))
  have hval : fderiv ℝ u x h = t * fderiv ℝ u x e := by
    simp only [hhdef, map_smul, smul_eq_mul]
  have m1 := hM _ (by have := (hmem 1 ⟨zero_le_one, le_rfl⟩).1; rwa [one_smul] at this)
  have m2 := hM _ (by have := (hmem 1 ⟨zero_le_one, le_rfl⟩).2; rwa [one_smul] at this)
  rw [hval] at key
  rw [Real.norm_eq_abs, ← mul_le_mul_iff_of_pos_left (by positivity : (0 : ℝ) < 2 * t)]
  have h1 : 2 * t * |fderiv ℝ u x e| ≤ 2 * M + 2 * (S * t ^ 2) := by
    rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 * t), ← abs_mul]
    have := abs_le.1 key
    rw [abs_le] at m1 m2 ⊢
    constructor <;> nlinarith
  calc 2 * t * |fderiv ℝ u x e| ≤ 2 * M + 2 * (S * t ^ 2) := h1
    _ = 2 * t * (M / t + S * t) := by field_simp

end MongeAmpere

end
