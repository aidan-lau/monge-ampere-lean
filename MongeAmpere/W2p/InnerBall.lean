/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.StrictConvexity.Barrier
import MongeAmpere.Convex.ConvexGeometry
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Lemma 8 of the `W^{2,p}` estimates: an inner ball

Lemma 8 (`w2p:lem:8`): a convex function `v` on a convex domain `0 ∈ Ω ⊆ B_R` with `det D²v ≤ C₂` in
the viscosity sense, `v(0) = 0` and `v = 1` on `∂Ω` forces `B_r ⊆ Ω` with
`r = (C_{β_n} R^{2 - β_n} C₂^{1/n})^{-1/β_n}`.

The proof is the 1990 Lemma 1B (`ext:1990:lem:1B`, `MongeAmpere.neg_barrierConst_mul_rpow_le`)
applied to `v - 1`.
-/

public section

namespace MongeAmpere

open Set Metric

variable {n : ℕ}

/-- **Lemma 8** (`w2p:lem:8`). Let `Ω ⊆ ℝⁿ` be a convex domain with `0 ∈ Ω ⊆ B_R`, and let `v` be
continuous on `closure Ω` and convex on `Ω`, with `det D²v ≤ C₂` in `Ω` in the viscosity sense
(`0 < C₂`, the standing assumption of Definition 0.1), `v ≥ 0`, `v(0) = 0` and `v = 1` on `∂Ω`.
Then `B_r ⊆ Ω` with `r = (C_{β_n} R^{2 - β_n} C₂^{1/n})^{-1/β_n}`. The constants `β_n` and
`C_{β_n}` are those of the 1990 Lemma 1A (`betaN`, `holderBarrierConst`). Graph dependency:
`ext:1990:lem:1B`. The hypotheses `v` convex and `v ≥ 0` are not used by the proof. -/
theorem ball_subset_of_detHessianLE_of_eq_one_on_frontier {R C₂ : ℝ} (hC₂ : 0 < C₂)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (h0 : 0 ∈ Ω)
    (hΩR : Ω ⊆ ball 0 R) {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContinuousOn v (closure Ω))
    (_hvc : ConvexOn ℝ Ω v) (hLE : DetHessianLE Ω v C₂) (_hv_nonneg : ∀ x ∈ closure Ω, 0 ≤ v x)
    (hv0 : v 0 = 0) (hv1 : ∀ x ∈ frontier Ω, v x = 1) :
    ball 0 ((holderBarrierConst n (betaN n) * R ^ (2 - betaN n) * C₂ ^ (1 / (n : ℝ))) ^
      (-1 / betaN n)) ⊆ Ω := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- in dimension zero every nonempty set is the whole space
    intro x _
    rwa [Subsingleton.elim x 0]
  have : NeZero n := ⟨hn.ne'⟩
  have hR : 0 < R := by simpa using hΩR h0
  have hne : Ω ≠ univ := ne_univ_of_isBounded (isBounded_ball.subset hΩR)
  -- Lemma 1B applied to `v - 1`
  have hLE' : DetHessianLE Ω (fun x => v x - 1) C₂ := by
    intro x₀ hx₀ φ hφ hconv hmin
    have hgr : gradient (fun y => φ y + 1) = gradient φ := by
      ext1 y
      simp only [gradient, fderiv_add_const]
    rw [← hgr]
    refine hLE x₀ hx₀ (fun y => φ y + 1) (hφ.add contDiffAt_const) ?_ ?_
    · obtain ⟨s, hs, hc⟩ := hconv
      exact ⟨s, hs, hc.add_const 1⟩
    · have hfun : (v - fun y => φ y + 1) = ((fun x => v x - 1) - φ) := by
        ext y; simp only [Pi.sub_apply]; ring
      rw [hfun]; exact hmin
  have key := neg_barrierConst_mul_rpow_le hR hC₂ hΩo hΩc hΩR (u := fun x => v x - 1)
    (hv.sub continuousOn_const) hLE' (fun x hx => by simp [hv1 x hx]) 0 h0
  simp only [hv0, zero_sub] at key
  set K := holderBarrierConst n (betaN n) * R ^ (2 - betaN n) * C₂ ^ (1 / (n : ℝ)) with hK_def
  set d := infDist (0 : EuclideanSpace ℝ (Fin n)) (frontier Ω) with hd_def
  set β := betaN n
  have hβ : 0 < β := betaN_pos n
  have hK : 0 < K := by
    have := four_lt_barrierConst n hβ (betaN_lt_one n)
    positivity
  have hd : 0 ≤ d := infDist_nonneg
  -- `1 ≤ K d^β`, hence `K^{-1/β} ≤ d`
  have h1 : 1 ≤ K * d ^ β := by linarith
  have hr : K ^ (-1 / β) ≤ d := by
    have hdβ : K⁻¹ ≤ d ^ β := by
      rw [inv_le_iff_one_le_mul₀ hK, mul_comm]; exact h1
    have := Real.rpow_le_rpow (by positivity) hdβ (inv_pos.2 hβ).le
    rw [← Real.rpow_mul hd, mul_inv_cancel₀ hβ.ne', Real.rpow_one, Real.inv_rpow hK.le,
      ← Real.rpow_neg hK.le] at this
    rwa [neg_div, one_div]
  exact (ball_subset_ball hr).trans (ball_infDist_frontier_subset hΩo hne h0)

end MongeAmpere

end
