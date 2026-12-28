/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.EvansKrylov.OscillationDecay
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Evans–Krylov: iteration and assembly

Following [CC, Thm 6.6] and [GT, Thm 17.14], we prove the
interior `C^{2,ᾱ}` estimate `‖D²v(x) - D²v(y)‖ ≤ C (M + |F 0|) |x - y|^ᾱ` on `B_{1/2}` for
classical solutions `v ∈ C⁴(B₁)` of a concave uniformly elliptic equation `F(D²v) = 0` with
`|v| ≤ M` (`holder_hessian_of_concave`).

Proof: the directions `eₖ` of `exists_directions` turn the concavity inequality of
`exists_coeff_linearized` into the structure hypothesis of the oscillation decay `osc_decay` for
`wₖ = ⟪D²v eₖ, eₖ⟫`, which are subsolutions. Starting from the `C^{1,1}` bound
`norm_hessian_le_of_concave` on `B̄_{1/8}(x) ⊆ B_{3/4}`, `osc_decay` iterated on the radii
`Rⱼ = 9^{-j}/8` gives `Σₖ osc_{B̄_{Rⱼ}(x)} wₖ ≤ θ'ʲ C (M + |F 0|)`, hence
`‖D²v(y) - D²v(x)‖ ≤ C θ'ʲ (M + |F 0|)` on `B̄_{Rⱼ}(x)` (second part of `exists_directions`), and
`θ' ≤ 9^{-ᾱ}`. For `|x - y| > 1/8` the bound follows from the `C^{1,1}` bound directly.

## Main results

* `holder_hessian_of_concave`: the interior `C^{2,ᾱ}` estimate.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

variable {n : ℕ}

local notation "Eu" => EuclideanSpace ℝ (Fin n)

/-- A Hölder exponent adapted to a contraction factor: for `θ < 1` there is
`ᾱ ∈ (0, 1)` with `max θ (1/2) ≤ (1/9)^ᾱ`. -/
theorem exists_holder_exponent {θ : ℝ} (hθ1 : θ < 1) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ max θ (1 / 2) ≤ (1 / 9 : ℝ) ^ α := by
  set θ' := max θ (1 / 2) with hθ'
  have hθ'0 : 0 < θ' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hθ'1 : θ' < 1 := max_lt hθ1 (by norm_num)
  have hlog : Real.log θ' < 0 := Real.log_neg hθ'0 hθ'1
  have hlog9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
  set α : ℝ := min (1 / 2) (-Real.log θ' / Real.log 9) with hα
  have hα0 : 0 < α := lt_min (by norm_num) (div_pos (by linarith) hlog9)
  refine ⟨α, hα0, lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
  have h1 : α * Real.log 9 ≤ -Real.log θ' := by
    have := min_le_right (1 / 2 : ℝ) (-Real.log θ' / Real.log 9)
    rw [← hα, le_div_iff₀ hlog9] at this
    exact this
  rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_log hθ'0]
  refine Real.exp_le_exp.2 ?_
  rw [one_div, Real.log_inv]
  linarith

section Concave

variable {lam Lam : ℝ} {F : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → ℝ}

/-- **Evans–Krylov interior `C^{2,ᾱ}` estimate**. -/
theorem holder_hessian_of_concave [NeZero n] (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ αbar C : ℝ, 0 < αbar ∧ αbar < 1 ∧ 0 ≤ C ∧
      ∀ (F : (Eu →L[ℝ] Eu) → ℝ) (v : Eu → ℝ) (M : ℝ),
        ConcaveOn ℝ {A | IsSelfAdjoint A} F →
        (∀ A P : Eu →L[ℝ] Eu, IsSelfAdjoint A → P.IsPositive →
          lam * ‖P‖ ≤ F (A + P) - F A ∧ F (A + P) - F A ≤ Lam * ‖P‖) →
        ContDiffOn ℝ 4 v (ball 0 1) → (∀ x ∈ ball (0 : Eu) 1, F (hessian v x) = 0) →
        (∀ x ∈ ball (0 : Eu) 1, |v x| ≤ M) →
        ∀ x ∈ ball (0 : Eu) (1 / 2), ∀ y ∈ ball (0 : Eu) (1 / 2),
          ‖hessian v x - hessian v y‖ ≤ C * (M + |F 0|) * dist x y ^ αbar := by
  obtain ⟨N, e, lam', Lam', Cd, hlam', hCd, hdec, hnorm⟩ := exists_directions (n := n) hlam hLam
  obtain ⟨θ, hθ0, hθ1, hosc⟩ := osc_decay (n := n) (Lam := Lam) hlam N (Lam' := Lam') hlam'
  obtain ⟨C1, hC1, hC1b⟩ := norm_hessian_le_of_concave (n := n) hlam hLam
  obtain ⟨α, hα0, hα1, hθα⟩ := exists_holder_exponent hθ1
  set θ' : ℝ := max θ (1 / 2) with hθ'
  have hθ'0 : 0 ≤ θ' := le_trans (by norm_num) (le_max_right _ _)
  have hθθ' : θ ≤ θ' := le_max_left _ _
  set E2 : ℝ := ∑ k, ‖e k‖ ^ 2 with hE2
  have hE20 : 0 ≤ E2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  set S0 : ℝ := 2 * C1 * E2 with hS0
  have hS00 : 0 ≤ S0 := by positivity
  set C : ℝ := 72 * (Cd * (N * S0)) + 16 * C1 with hC
  have hLam0 : 0 ≤ Lam := hlam.le.trans hLam
  refine ⟨α, C, hα0, hα1, by positivity, ?_⟩
  intro F v M hconc hell hv hF hvM x hx y hy
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hvM 0 (mem_ball_self one_pos))
  set D : ℝ := M + |F 0| with hD
  have hD0 : 0 ≤ D := by positivity
  have hbound : ∀ z ∈ ball (0 : Eu) (3 / 4), ‖hessian v z‖ ≤ C1 * D :=
    hC1b F v M hconc hell hv hF hvM
  have hv2 : ContDiffOn ℝ 2 v (ball 0 1) := hv.of_le (by norm_num)
  have hsa : ∀ z ∈ ball (0 : Eu) 1, IsSelfAdjoint (hessian v z) := fun z hz =>
    isSelfAdjoint_hessian (hv2.contDiffAt (isOpen_ball.mem_nhds hz))
  have hsad : ∀ z ∈ ball (0 : Eu) 1, ∀ z' ∈ ball (0 : Eu) 1,
      IsSelfAdjoint (hessian v z - hessian v z') := fun z hz z' hz' =>
    IsSelfAdjoint.sub (R := Eu →L[ℝ] Eu) (hsa z hz) (hsa z' hz')
  set w : Fin N → Eu → ℝ := fun k z => ⟪hessian v z (e k), e k⟫ with hw
  have hwc : ∀ k, ContDiffOn ℝ 2 (w k) (ball 0 1) := fun k =>
    contDiffOn_inner_hessian isOpen_ball hv (e k)
  have hwsub : ∀ k, ∀ z ∈ ball (0 : Eu) 1, PucciSub lam Lam (hessian (w k) z) 0 := by
    intro k z hz
    obtain ⟨a, ha, -, hsub⟩ := exists_coeff_linearized hlam.le hLam0 hconc hell isOpen_ball hv hF hz
    exact ⟨a, ha, hsub (e k)⟩
  have hstruct : ∀ y ∈ ball (0 : Eu) 1, ∃ β : Fin N → ℝ, (∀ k, lam' ≤ β k ∧ β k ≤ Lam') ∧
      ∀ x ∈ ball (0 : Eu) 1, 0 ≤ ∑ k, β k * (w k x - w k y) := by
    intro y hy
    obtain ⟨a, ha, hpart, -⟩ :=
      exists_coeff_linearized hlam.le hLam0 hconc hell isOpen_ball hv hF hy
    obtain ⟨β, hβ, htr⟩ := hdec a ha
    refine ⟨β, hβ, fun x hx => ?_⟩
    have h := hpart x hx
    rw [htr _ (hsad x hx y hy)] at h
    refine h.trans_eq (Finset.sum_congr rfl fun k _ => ?_)
    rw [sub_apply, inner_sub_left]
  -- radii
  set R : ℕ → ℝ := fun j => 1 / 8 * (1 / 9) ^ j with hR
  have hRpos : ∀ j, 0 < R j := fun j => by positivity
  have hRs : ∀ j, R j = 9 * R (j + 1) := fun j => by simp only [hR, pow_succ]; ring
  have hR0 : R 0 = 1 / 8 := by simp [hR]
  have hball : ∀ j, closedBall x (R j) ⊆ ball (0 : Eu) (3 / 4) := by
    intro j z hz
    have hRj : R j ≤ 1 / 8 := by
      simp only [hR]
      have : (1 / 9 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball_zero_iff] at hx ⊢
    calc ‖z‖ = ‖(z - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
      _ < 3 / 4 := by linarith
  have hball1 : ∀ j, closedBall x (R j) ⊆ ball (0 : Eu) 1 := fun j =>
    (hball j).trans (ball_subset_ball (by norm_num))
  -- iteration
  have hiter : ∀ j : ℕ, ∃ A a : Fin N → ℝ,
      (∀ k, ∀ z ∈ closedBall x (R j), a k ≤ w k z ∧ w k z ≤ A k) ∧
      ∑ k, (A k - a k) ≤ θ' ^ j * (S0 * D) := by
    intro j
    induction j with
    | zero =>
      refine ⟨fun k => C1 * D * ‖e k‖ ^ 2, fun k => -(C1 * D * ‖e k‖ ^ 2), fun k z hz => ?_, ?_⟩
      · have h1 : |w k z| ≤ C1 * D * ‖e k‖ ^ 2 := by
          calc |w k z| ≤ ‖hessian v z (e k)‖ * ‖e k‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖hessian v z‖ * ‖e k‖ * ‖e k‖ := by gcongr; exact (hessian v z).le_opNorm _
            _ ≤ C1 * D * ‖e k‖ * ‖e k‖ := by gcongr; exact hbound z (hball 0 hz)
            _ = C1 * D * ‖e k‖ ^ 2 := by ring
        exact ⟨by linarith [neg_abs_le (w k z)], (le_abs_self _).trans h1⟩
      · have hsumeq : ∑ k, (C1 * D * ‖e k‖ ^ 2 - -(C1 * D * ‖e k‖ ^ 2)) =
            2 * C1 * D * ∑ k, ‖e k‖ ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
        rw [pow_zero, one_mul, hS0, hE2, hsumeq]
        linarith
    | succ j ih =>
      obtain ⟨A, a, hAa, hsum⟩ := ih
      have hAa' : ∀ k, ∀ z ∈ closedBall x (9 * R (j + 1)), a k ≤ w k z ∧ w k z ≤ A k := by
        rw [← hRs j]; exact hAa
      obtain ⟨B, b, hBb, hsumB⟩ := hosc x (R (j + 1)) (hRpos _) (ball 0 1) isOpen_ball
        (by rw [← hRs j]; exact hball1 j) w hwc hwsub hstruct A a hAa'
      refine ⟨B, b, hBb, ?_⟩
      have hX0 : 0 ≤ ∑ k, (A k - a k) := Finset.sum_nonneg fun k _ => by
        have := hAa k x (mem_closedBall_self (hRpos j).le)
        linarith [this.1, this.2]
      calc ∑ k, (B k - b k) ≤ θ * ∑ k, (A k - a k) := hsumB
        _ ≤ θ' * ∑ k, (A k - a k) := mul_le_mul_of_nonneg_right hθθ' hX0
        _ ≤ θ' * (θ' ^ j * (S0 * D)) := mul_le_mul_of_nonneg_left hsum hθ'0
        _ = θ' ^ (j + 1) * (S0 * D) := by ring
  have hdiff : ∀ j : ℕ, ∀ z ∈ closedBall x (R j),
      ‖hessian v z - hessian v x‖ ≤ Cd * (N * (θ' ^ j * (S0 * D))) := by
    intro j z hz
    obtain ⟨A, a, hAa, hsum⟩ := hiter j
    have hx1 : x ∈ closedBall x (R j) := mem_closedBall_self (hRpos j).le
    refine (hnorm _ (hsad z (hball1 j hz) x (hball1 j hx1))).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hCd
    calc ∑ k, |⟪(hessian v z - hessian v x) (e k), e k⟫|
        ≤ ∑ _k : Fin N, θ' ^ j * (S0 * D) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [sub_apply, inner_sub_left]
          have h1 := hAa k z hz
          have h2 := hAa k x hx1
          have h3 : A k - a k ≤ ∑ k, (A k - a k) :=
            Finset.single_le_sum (f := fun k => A k - a k)
              (fun j _ => by have := hAa j x hx1; linarith [this.1, this.2]) (Finset.mem_univ k)
          rw [abs_le]
          constructor
          · have : -(A k - a k) ≤ w k z - w k x := by linarith [h1.1, h2.2]
            simp only [hw] at this; linarith
          · have : w k z - w k x ≤ A k - a k := by linarith [h1.2, h2.1]
            simp only [hw] at this; linarith
      _ = N * (θ' ^ j * (S0 * D)) := by simp
  -- the final estimate
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, norm_zero, dist_self, Real.zero_rpow hα0.ne', mul_zero, le_refl]
  set t : ℝ := dist x y with ht
  have ht0 : 0 < t := dist_pos.2 hxy
  have hy1 : y ∈ ball (0 : Eu) (3 / 4) := ball_subset_ball (by norm_num) hy
  have hx1 : x ∈ ball (0 : Eu) (3 / 4) := ball_subset_ball (by norm_num) hx
  by_cases hsmall : t ≤ R 0
  · have hex : ∃ j, R (j + 1) < t := by
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < 8 * t by positivity)
        (show (1 / 9 : ℝ) < 1 by norm_num)
      refine ⟨m, ?_⟩
      have : (1 / 9 : ℝ) ^ (m + 1) ≤ (1 / 9) ^ m :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m)
      simp only [hR]
      linarith
    classical
    set j := Nat.find hex with hj
    have hj1 : R (j + 1) < t := Nat.find_spec hex
    have hj2 : t ≤ R j := by
      rcases Nat.eq_zero_or_eq_succ_pred j with h0 | hjs
      · rw [h0]; exact hsmall
      · have := Nat.find_min hex (show j.pred < j by omega)
        have hj' : j.pred + 1 = j := by omega
        rw [hj'] at this
        exact not_lt.1 this
    have hyj : y ∈ closedBall x (R j) := by
      rw [mem_closedBall, dist_comm]; exact hj2
    have h1 := hdiff j y hyj
    rw [norm_sub_rev] at h1
    have hθj : θ' ^ j ≤ 72 * t ^ α := by
      calc θ' ^ j ≤ ((1 / 9 : ℝ) ^ α) ^ j := pow_le_pow_left₀ hθ'0 hθα j
        _ = ((1 / 9 : ℝ) ^ j) ^ α := Real.rpow_pow_comm (by norm_num) α j
        _ = (72 * R (j + 1)) ^ α := by
            congr 1; simp only [hR, pow_succ]; ring
        _ ≤ (72 * t) ^ α := Real.rpow_le_rpow (by positivity) (by linarith) hα0.le
        _ = 72 ^ α * t ^ α := Real.mul_rpow (by norm_num) ht0.le
        _ ≤ 72 * t ^ α := by
            gcongr
            calc (72 : ℝ) ^ α ≤ 72 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1.le
              _ = 72 := Real.rpow_one _
    have htα : 0 ≤ t ^ α := Real.rpow_nonneg ht0.le _
    calc ‖hessian v x - hessian v y‖ ≤ Cd * (N * (θ' ^ j * (S0 * D))) := h1
      _ ≤ Cd * (N * ((72 * t ^ α) * (S0 * D))) := by gcongr
      _ = 72 * (Cd * (N * S0)) * D * t ^ α := by ring
      _ ≤ C * D * t ^ α := by
          gcongr
          rw [hC]; nlinarith
  · push Not at hsmall
    rw [hR0] at hsmall
    have htα : 1 / 8 ≤ t ^ α := by
      calc (1 / 8 : ℝ) = (1 / 8) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 / 8) ^ α :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hα1.le
        _ ≤ t ^ α := Real.rpow_le_rpow (by norm_num) hsmall.le hα0.le
    calc ‖hessian v x - hessian v y‖ ≤ ‖hessian v x‖ + ‖hessian v y‖ := norm_sub_le _ _
      _ ≤ C1 * D + C1 * D := add_le_add (hbound x hx1) (hbound y hy1)
      _ = 16 * C1 * D * (1 / 8) := by ring
      _ ≤ 16 * C1 * D * t ^ α := by gcongr
      _ ≤ C * D * t ^ α := by
          gcongr
          rw [hC]
          have : 0 ≤ 72 * (Cd * (N * S0)) := by positivity
          linarith

end Concave

end MongeAmpere

end
