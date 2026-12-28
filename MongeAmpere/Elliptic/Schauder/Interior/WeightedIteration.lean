/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.Schauder.Interior.AbsorptionStep
public import MongeAmpere.Statements.InteriorW2p.HasC2AlphaBound
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Assembly of the weighted Schauder iteration

Infrastructure for the interior Schauder estimate (F9) (`w2p:F:schauder`).

## Main results

* `weightedHolder_init`: the qualitative `C^{2,β}` bound on `B_{5/8}` gives some weighted bound.
* `weightedHolder_of_step`: iterating `Φ ↦ Φ / 2 + C₅ M` gives the bound `Φ = 2 C₅ M`.
* `hasC2AlphaBound_of_weighted`: a weighted bound gives the `C^{2,β}` bound on `B_{1/2}`.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- Iterating the absorption step. -/
theorem weightedHolder_of_step {g : (E n) → ℝ} {β C₅ M Φ₀ : ℝ} (hC₅ : 0 ≤ C₅) (hM : 0 ≤ M)
    (hΦ₀ : 0 ≤ Φ₀) (h0 : WeightedHolder g β Φ₀)
    (hstep : ∀ Φ, 0 ≤ Φ → WeightedHolder g β Φ → WeightedHolder g β (Φ / 2 + C₅ * M)) :
    WeightedHolder g β (2 * C₅ * M) := by
  have hk : ∀ k : ℕ, WeightedHolder g β (2 * C₅ * M + Φ₀ / 2 ^ k) := by
    intro k
    induction k with
    | zero =>
      intro x hx y hy
      refine (h0 x hx y hy).trans (mul_le_mul_of_nonneg_right ?_
        (Real.rpow_nonneg (norm_nonneg _) _))
      have : 0 ≤ 2 * C₅ * M := by positivity
      simp only [pow_zero, div_one]; linarith
    | succ k ih =>
      have := hstep _ (by positivity) ih
      have e : (2 * C₅ * M + Φ₀ / 2 ^ k) / 2 + C₅ * M = 2 * C₅ * M + Φ₀ / 2 ^ (k + 1) := by
        rw [pow_succ]; ring
      rwa [e] at this
  intro x hx y hy
  set L := schDist x ^ 2 * schDist x ^ β *
    ‖fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ g) x‖
  set δ := ‖y - x‖ ^ β
  have hδ : 0 ≤ δ := Real.rpow_nonneg (norm_nonneg _) _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨k, hk'⟩ := exists_pow_lt_of_lt_one (show 0 < ε / ((Φ₀ + 1) * (δ + 1)) by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have h1 := hk k x hx y hy
  have e1 : Φ₀ / 2 ^ k = Φ₀ * (1 / 2) ^ k := by rw [one_div_pow, div_eq_mul_one_div]
  rw [e1] at h1
  have hpk : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
  have h2 : Φ₀ * (1 / 2) ^ k * δ ≤ ε := by
    rw [lt_div_iff₀ (by positivity)] at hk'
    have : Φ₀ * δ ≤ (Φ₀ + 1) * (δ + 1) := by nlinarith
    nlinarith
  have : (2 * C₅ * M + Φ₀ * (1 / 2) ^ k) * δ = 2 * C₅ * M * δ + Φ₀ * (1 / 2) ^ k * δ := by ring
  linarith

/-- The qualitative `C^{2,β}` bound on `B_{5/8}` gives a weighted Hölder bound. -/
theorem weightedHolder_init {g : (E n) → ℝ} {β C' : ℝ} (hβ0 : 0 < β)
    (hC : MongeAmpere.HasC2AlphaBound (ball (0 : E n) (5 / 8)) g β C') :
    WeightedHolder g β (max C' 0) := by
  intro x hx y hy
  have hd0 : 0 < schDist x := schDist_pos hx
  have hd1 : schDist x ≤ 1 := schDist_le.trans (by norm_num)
  have hy5 : y ∈ ball (0 : E n) (5 / 8) := closedBall_subset_of_lt (x := x) (t := ‖y - x‖)
    (by linarith) (by rw [mem_closedBall, dist_eq_norm])
  have h := ((hC.2.2 y hy5 x hx).2.2.2).trans (mul_le_mul_of_nonneg_right (le_max_left C' 0)
    (Real.rpow_nonneg dist_nonneg _))
  rw [dist_eq_norm] at h
  have hw : schDist x ^ 2 * schDist x ^ β ≤ 1 :=
    (mul_le_mul (pow_le_one₀ hd0.le hd1) (Real.rpow_le_one hd0.le hd1 hβ0.le) (by positivity)
      zero_le_one).trans_eq (one_mul 1)
  have hn := norm_nonneg (fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ g) x)
  calc _ ≤ 1 * ‖fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ g) x‖ :=
        mul_le_mul_of_nonneg_right hw hn
    _ ≤ _ := by rw [one_mul]; exact h

/-- **Unweighting.** From the weighted bound, the `C^{2,β}` bound on `B_{1/2}`. -/
theorem hasC2AlphaBound_of_weighted {g : (E n) → ℝ} {β M Φ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hg : ContDiffOn ℝ 2 g (ball (0 : E n) (5 / 8)))
    (hM : ∀ x ∈ ball (0 : E n) (5 / 8), |g x| ≤ M) (hΦ : 0 ≤ Φ) (hP : WeightedHolder g β Φ) :
    MongeAmpere.HasC2AlphaBound (ball (0 : E n) (1 / 2)) g β
      (M + (16 * M + 256 * (128 * M + 4 * Φ) / 16) + 256 * (128 * M + 4 * Φ) +
        512 * Φ + 32 * (256 * (128 * M + 4 * Φ))) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (mem_ball_self (by norm_num)))
  set S := 256 * (128 * M + 4 * Φ) with hSdef
  have hS0 : 0 ≤ S := by positivity
  -- Hessian bound on `B_{9/16}`
  have hS : ∀ p : E n, ‖p‖ < 9 / 16 → ‖fderiv ℝ (fderiv ℝ g) p‖ ≤ S := by
    intro p hp
    have hp5 : p ∈ ball (0 : E n) (5 / 8) := by rw [mem_ball, dist_zero_right]; linarith
    have h := hess_weighted_le hβ0 hg hM hΦ hP (τ := 1 / 2) (by norm_num) le_rfl hp5
    have hdp : 1 / 16 ≤ schDist p := by unfold schDist; linarith
    have e1 : 32 * M / (1 / 2) ^ 2 + 4 * (1 / 2 : ℝ) ^ β * Φ ≤ 128 * M + 4 * Φ := by
      have : (1 / 2 : ℝ) ^ β ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hβ0.le
      have : 4 * (1 / 2 : ℝ) ^ β * Φ ≤ 4 * Φ := by nlinarith
      norm_num; linarith
    have e2 : (1 / 16 : ℝ) ^ 2 ≤ schDist p ^ 2 := pow_le_pow_left₀ (by norm_num) hdp 2
    have hn := norm_nonneg (fderiv ℝ (fderiv ℝ g) p)
    rw [hSdef]
    nlinarith
  have hsub : ball (0 : E n) (1 / 2) ⊆ ball (0 : E n) (5 / 8) := ball_subset_ball (by norm_num)
  refine ⟨isOpen_ball, hg.mono hsub, fun x hx y hy => ?_⟩
  have hxn : ‖x‖ < 1 / 2 := by rwa [mem_ball, dist_zero_right] at hx
  have hyn : ‖y‖ < 1 / 2 := by rwa [mem_ball, dist_zero_right] at hy
  have hx5 := hsub hx
  have hSx := hS x (by linarith)
  have hSy := hS y (by linarith)
  have hP0 : 0 ≤ 512 * Φ := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := hM x hx5; linarith
  · have hB : closedBall x (1 / 16) ⊆ ball (0 : E n) (5 / 8) := by
      intro q hq
      rw [mem_closedBall, dist_eq_norm] at hq
      rw [mem_ball, dist_zero_right]
      have := norm_le_norm_add_norm_sub' q x
      linarith
    have h := norm_fderiv_le_interp isOpen_ball hg (by norm_num : (0 : ℝ) < 1 / 16) hB
      (fun p hp => hM p (hB hp)) (S := S) (fun q hq => hS q (by
        rw [mem_closedBall, dist_eq_norm] at hq
        have := norm_le_norm_add_norm_sub' q x
        linarith))
    have e : M / (1 / 16) + S * (1 / 16) = 16 * M + S / 16 := by ring
    rw [e] at h
    linarith
  · linarith
  · rw [dist_eq_norm]
    have hδ0 : 0 ≤ ‖x - y‖ ^ β := Real.rpow_nonneg (norm_nonneg _) _
    set C := M + (16 * M + S / 16) + S + 512 * Φ + 32 * S with hCdef
    by_cases hnear : ‖x - y‖ < 1 / 16
    · have hdy : 1 / 8 < schDist y := by unfold schDist; linarith
      have h := hP y (hsub hy) x (by linarith)
      have hw : (1 / 8 : ℝ) ^ 3 ≤ schDist y ^ 2 * schDist y ^ β := by
        have e1 : (1 / 8 : ℝ) ^ 2 ≤ schDist y ^ 2 := pow_le_pow_left₀ (by norm_num) hdy.le 2
        have e2 : (1 / 8 : ℝ) ≤ schDist y ^ β := by
          calc (1 / 8 : ℝ) = (1 / 8) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (1 / 8) ^ β := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hβ1
            _ ≤ schDist y ^ β := Real.rpow_le_rpow (by norm_num) hdy.le hβ0.le
        calc (1 / 8 : ℝ) ^ 3 = (1 / 8) ^ 2 * (1 / 8) := by ring
          _ ≤ _ := mul_le_mul e1 e2 (by norm_num) (by positivity)
      have hn := norm_nonneg (fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g) y)
      have h2 : ‖fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g) y‖ ≤ 512 * Φ * ‖x - y‖ ^ β := by
        have : (1 / 8 : ℝ) ^ 3 * ‖fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g) y‖ ≤
            Φ * ‖x - y‖ ^ β := (mul_le_mul_of_nonneg_right hw hn).trans h
        norm_num at this ⊢
        linarith
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ hδ0)
      rw [hCdef]; linarith
    · push Not at hnear
      have hδ : 1 / 16 ≤ ‖x - y‖ ^ β := by
        calc (1 / 16 : ℝ) = (1 / 16) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 / 16) ^ β := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hβ1
          _ ≤ ‖x - y‖ ^ β := Real.rpow_le_rpow (by norm_num) hnear hβ0.le
      have h2 : ‖fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g) y‖ ≤ 2 * S :=
        (norm_sub_le (fderiv ℝ (fderiv ℝ g) x) (fderiv ℝ (fderiv ℝ g) y)).trans (by linarith)
      have h3 : 2 * S ≤ 32 * S * ‖x - y‖ ^ β := by nlinarith
      refine h2.trans (h3.trans (mul_le_mul_of_nonneg_right ?_ hδ0))
      rw [hCdef]; linarith

end MongeAmpere

end
