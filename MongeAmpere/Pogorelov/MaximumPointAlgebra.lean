/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Pogorelov's estimate: the algebraic core

At an interior maximum `x₀` of `log(-v - δ) + log v_{11} + |∇v|²/2`, in an orthonormal eigenbasis
`b₀ = e₁, b₁, …` of `D²v(x₀) = diag(λ)`, the first-order conditions (`h1`), the second-order
conditions weighted by `λ_i⁻¹` (`h2`) and the once- and twice-differentiated equation
`log det D²v = 0` (`h3`, `h4`) combine into `a λ₀ ≤ n + 2M² + M`, where `a = -v(x₀) - δ` and
`|∇v(x₀)| ≤ M` (De Philippis–Figalli, Theorem 2.12; Pogorelov).

## Main result

* `pogorelov_algebra`.
-/

public section

namespace MongeAmpere

open Finset

/-- A real `X ≥ 0` with `X² ≤ c X + M²`, `c, M ≥ 0`, satisfies `X ≤ c + M`. -/
theorem le_add_of_sq_le {X c M : ℝ} (hc : 0 ≤ c) (hM : 0 ≤ M) (h : X ^ 2 ≤ c * X + M ^ 2) :
    X ≤ c + M := by
  by_contra hlt
  push Not at hlt
  have hX : 0 ≤ X := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hlt.le hX]

/-- Per-direction cancellation: if `q / λ₀ = p / a - λ p`, then
`-p² / (a² λ) + q² / (λ₀² λ) ≥ -2 p² / a`. -/
theorem neg_sq_div_add_sq_div_ge {a l l0 p q : ℝ} (ha : 0 < a) (hl : 0 < l) (hl0 : 0 < l0)
    (h : -p / a + q / l0 + l * p = 0) :
    -(2 * p ^ 2 / a) ≤ -(p ^ 2 / (a ^ 2 * l)) + q ^ 2 / (l0 ^ 2 * l) := by
  have hq : q = l0 * (p / a - l * p) := by
    field_simp at h ⊢
    linarith
  subst hq
  have key : -(p ^ 2 / (a ^ 2 * l)) + (l0 * (p / a - l * p)) ^ 2 / (l0 ^ 2 * l) =
      -(2 * p ^ 2 / a) + l * p ^ 2 := by
    field_simp
    ring
  rw [key]
  nlinarith [sq_nonneg p]

/-- **Algebraic core of Pogorelov's estimate.** -/
theorem pogorelov_algebra {n : ℕ} [NeZero n] {M a : ℝ} (hM : 0 ≤ M) (ha : 0 < a)
    (lam p q Q r : Fin n → ℝ) (T : Fin n → Fin n → ℝ) (hlam : ∀ i, 0 < lam i)
    (h1 : ∀ i, -p i / a + q i / lam 0 + lam i * p i = 0)
    (h2 : ∀ i, -lam i / a - p i ^ 2 / a ^ 2 + Q i / lam 0 - q i ^ 2 / lam 0 ^ 2 + lam i ^ 2
      + r i ≤ 0)
    (h3 : ∑ i, r i / lam i = 0)
    (h4 : ∑ i, Q i / lam i = ∑ i, ∑ j, T i j ^ 2 / (lam i * lam j))
    (h5 : ∀ j, T 0 j = q j) (h6 : ∀ i, T i 0 = q i)
    (hp : ∑ i, p i ^ 2 ≤ M ^ 2) :
    a * lam 0 ≤ n + 2 * M ^ 2 + M := by
  have hl0 := hlam 0
  set s := (univ : Finset (Fin n)).erase 0 with hs
  have h0mem : (0 : Fin n) ∈ (univ : Finset (Fin n)) := mem_univ _
  -- Step 1: the weighted sum of the second-order conditions.
  have hsum : ∑ i, (-(1 / a) - p i ^ 2 / (a ^ 2 * lam i) + Q i / lam i / lam 0
      - q i ^ 2 / (lam 0 ^ 2 * lam i) + lam i + r i / lam i) ≤ 0 := by
    refine sum_nonpos fun i _ => ?_
    have hli := hlam i
    have h := div_nonpos_of_nonpos_of_nonneg (h2 i) hli.le
    have e : (-lam i / a - p i ^ 2 / a ^ 2 + Q i / lam 0 - q i ^ 2 / lam 0 ^ 2 + lam i ^ 2
        + r i) / lam i = -(1 / a) - p i ^ 2 / (a ^ 2 * lam i) + Q i / lam i / lam 0
        - q i ^ 2 / (lam 0 ^ 2 * lam i) + lam i + r i / lam i := by
      field_simp
    rwa [e] at h
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_div, h3] at hsum
  -- Step 2: lower bound for the double sum.
  have hT : ∑ i, q i ^ 2 / (lam 0 * lam i) + ∑ i ∈ s, q i ^ 2 / (lam i * lam 0) ≤
      ∑ i, ∑ j, T i j ^ 2 / (lam i * lam j) := by
    rw [← add_sum_erase univ (fun i => ∑ j, T i j ^ 2 / (lam i * lam j)) h0mem]
    have hA : ∑ j, T 0 j ^ 2 / (lam 0 * lam j) = ∑ i, q i ^ 2 / (lam 0 * lam i) :=
      sum_congr rfl fun j _ => by rw [h5 j]
    have hB : ∑ i ∈ s, q i ^ 2 / (lam i * lam 0) ≤
        ∑ i ∈ s, ∑ j, T i j ^ 2 / (lam i * lam j) := by
      refine sum_le_sum fun i _ => ?_
      rw [← add_sum_erase _ _ h0mem, h6 i]
      have : 0 ≤ ∑ j ∈ s, T i j ^ 2 / (lam i * lam j) :=
        sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (mul_pos (hlam i) (hlam j)).le
      linarith
    linarith
  have hT' : ∑ i, q i ^ 2 / (lam 0 ^ 2 * lam i) + ∑ i ∈ s, q i ^ 2 / (lam 0 ^ 2 * lam i) ≤
      (∑ i, Q i / lam i) / lam 0 := by
    rw [h4]
    have e1 : ∑ i, q i ^ 2 / (lam 0 ^ 2 * lam i) = (∑ i, q i ^ 2 / (lam 0 * lam i)) / lam 0 := by
      rw [sum_div]
      refine sum_congr rfl fun i _ => ?_
      have := hlam i
      field_simp
    have e2 : ∑ i ∈ s, q i ^ 2 / (lam 0 ^ 2 * lam i) =
        (∑ i ∈ s, q i ^ 2 / (lam i * lam 0)) / lam 0 := by
      rw [sum_div]
      refine sum_congr rfl fun i _ => ?_
      have := hlam i
      field_simp
    rw [e1, e2, ← add_div]
    exact div_le_div_of_nonneg_right hT hl0.le
  -- Step 3: the per-direction cancellation for `i ≠ 0`.
  have hcanc : ∑ i ∈ s, -(2 * p i ^ 2 / a) ≤
      ∑ i ∈ s, (-(p i ^ 2 / (a ^ 2 * lam i)) + q i ^ 2 / (lam 0 ^ 2 * lam i)) :=
    sum_le_sum fun i _ => neg_sq_div_add_sq_div_ge ha (hlam i) hl0 (h1 i)
  rw [sum_add_distrib, sum_neg_distrib, sum_neg_distrib, ← sum_div, ← mul_sum] at hcanc
  -- Step 4: collect.
  have hp0 : (-(1 / a) - p 0 ^ 2 / (a ^ 2 * lam 0)) + ∑ i ∈ s, (-(1 / a) - p i ^ 2 /
      (a ^ 2 * lam i)) = ∑ i, (-(1 / a) - p i ^ 2 / (a ^ 2 * lam i)) :=
    add_sum_erase univ (fun i => -(1 / a) - p i ^ 2 / (a ^ 2 * lam i)) h0mem
  rw [sum_sub_distrib, sum_sub_distrib] at hp0
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hp0 hsum
  have hcard : (s.card : ℝ) = n - 1 := by
    rw [hs, card_erase_of_mem h0mem, card_univ, Fintype.card_fin, Nat.cast_sub NeZero.one_le,
      Nat.cast_one]
  rw [hcard] at hp0
  have hlsum : lam 0 ≤ ∑ i, lam i := by
    rw [← add_sum_erase _ _ h0mem]
    have : 0 ≤ ∑ i ∈ s, lam i := sum_nonneg fun i _ => (hlam i).le
    linarith
  have hps : p 0 ^ 2 + ∑ i ∈ s, p i ^ 2 ≤ M ^ 2 := by
    rwa [add_sum_erase univ (fun i => p i ^ 2) h0mem]
  have hps0 : 0 ≤ ∑ i ∈ s, p i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hp0M : p 0 ^ 2 ≤ M ^ 2 := by linarith
  have hpsM : ∑ i ∈ s, p i ^ 2 ≤ M ^ 2 := by linarith [sq_nonneg (p 0)]
  -- `λ₀ ≤ n/a + p₀²/(a² λ₀) + 2 ∑_{i ≠ 0} p_i² / a`
  have hmain : lam 0 ≤ n / a + p 0 ^ 2 / (a ^ 2 * lam 0) + 2 * (∑ i ∈ s, p i ^ 2) / a := by
    have e : (n : ℝ) * (1 / a) = n / a := by ring
    have e' : ((n : ℝ) - 1) * (1 / a) = (n - 1) / a := by ring
    nlinarith [hsum, hT', hcanc, hp0, hlsum]
  -- multiply out
  have hX : (a * lam 0) ^ 2 ≤ (n + 2 * M ^ 2) * (a * lam 0) + M ^ 2 := by
    have hpos : 0 < a ^ 2 * lam 0 := by positivity
    have h' := mul_le_mul_of_nonneg_left hmain hpos.le
    have e : a ^ 2 * lam 0 * (n / a + p 0 ^ 2 / (a ^ 2 * lam 0) + 2 * (∑ i ∈ s, p i ^ 2) / a)
        = n * (a * lam 0) + p 0 ^ 2 + 2 * (∑ i ∈ s, p i ^ 2) * (a * lam 0) := by
      field_simp
    rw [e] at h'
    have hal : 0 ≤ a * lam 0 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hpsM hal]
  exact le_add_of_sq_le (by positivity) hM hX

end MongeAmpere

end
