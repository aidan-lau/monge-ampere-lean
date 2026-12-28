/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Smallness of the level sections

No premises. Steps (A) and (B) of the shrinking-sections route for [Le] (N. Q. Le,
arXiv:1603.04763) Thm 5.3:

* `lt_pow_mul_of_forall_lt` (A, abstract form): for a monotone family of sets `sec s`
  (`= S(x, s)`) with `q^d |sec s| ≤ |sec (q s)|` (the ring property F1), `1 - δ < q^d`, and the
  critical-density implication on every `sec s`, `s ≤ T`, a point `z ∈ sec (q T)` with
  `v z ≤ 1` forces every `sec t`, `t ≤ T`, on which `v > M^n` to have `t < q^{n+1} T`;
* `exists_ring_factor`: `q ∈ [1/2, 1)` with `1 - δ < q^d`;
* `exists_shrinking_radii` (B): radii `ρ_k ≥ 1/2`, `ρ_k ≤ 1` for `k ≥ k₀`, with
  `c₀ (ρ_k - ρ_{k+1})^{p₁} = θ q^k`.
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace MongeAmpere.LinearizedHarnack

/-- **Smallness of the level sections** ([Le] Thm 5.3, step (A) of the shrinking-sections
route): see the module docstring. Induction: if `v > M^{n+1}` on `sec t` with `t < qT`, then
`sec t = sec (q t')`, `t' = t/q`, fills more than `(1 - δ)` of `sec t'`, so `v > M^n` on
`sec t'`. -/
theorem lt_pow_mul_of_forall_lt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {sec : ℝ → Set α} {v : α → ℝ} {δ M q T : ℝ} {m : ℕ}
    (hM : 1 < M) (hq0 : 0 < q) (hq1 : q < 1)
    (hmono : ∀ s s', s ≤ s' → sec s ⊆ sec s')
    (hpos : ∀ s, 0 < s → s ≤ T → μ (sec s) ≠ 0)
    (hfin : ∀ s, 0 < s → s ≤ T → μ (sec s) ≠ ∞)
    (hring : ∀ s, 0 < s → s ≤ T → ENNReal.ofReal (q ^ m) * μ (sec s) ≤ μ (sec (q * s)))
    (hδq : 1 - δ < q ^ m)
    (hcrit : ∀ s, 0 < s → s ≤ T → ∀ k : ℕ, ENNReal.ofReal (1 - δ) * μ (sec s) <
        μ {y | y ∈ sec s ∧ M ^ (k + 1) < v y} → ∀ y ∈ sec s, M ^ k < v y)
    {z : α} (hz : z ∈ sec (q * T)) (hvz : v z ≤ 1) :
    ∀ (n : ℕ) (t : ℝ), 0 < t → t ≤ T → (∀ y ∈ sec t, M ^ n < v y) → t < q ^ (n + 1) * T := by
  have key : ∀ n : ℕ, ∀ t, q ^ (n + 1) * T ≤ t → t ≤ T → (∀ y ∈ sec t, M ^ n < v y) →
      ∀ y ∈ sec (q * T), 1 < v y := by
    intro n
    induction n with
    | zero =>
      intro t ht _ hv y hy
      simpa using hv y (hmono _ _ (by simpa [mul_comm] using ht) hy)
    | succ n ih =>
      intro t ht htT hv
      by_cases hqt : q * T ≤ t
      · intro y hy
        exact lt_of_le_of_lt (one_le_pow₀ hM.le) (hv y (hmono _ _ hqt hy))
      · push Not at hqt
        have hT0 : 0 < T := by
          by_contra hT
          push Not at hT
          have : q * T ≤ q ^ (n + 1 + 1) * T := by
            have hpow : q ^ (n + 1 + 1) ≤ q := by
              calc q ^ (n + 1 + 1) ≤ q ^ 1 := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
                _ = q := pow_one q
            nlinarith
          linarith
        have hqn : 0 < q ^ (n + 1 + 1) * T := by positivity
        have ht0 : 0 < t := lt_of_lt_of_le hqn ht
        set t' := t / q with ht'
        have ht'0 : 0 < t' := by positivity
        have ht'T : t' ≤ T := by rw [ht', div_le_iff₀ hq0]; linarith
        have hqt' : q * t' = t := by rw [ht']; field_simp
        have htt' : t ≤ t' := by rw [ht', le_div_iff₀ hq0]; nlinarith
        refine ih t' ?_ ht'T ?_
        · rw [ht', le_div_iff₀ hq0]
          calc q ^ (n + 1) * T * q = q ^ (n + 1 + 1) * T := by ring
            _ ≤ t := ht
        · refine hcrit t' ht'0 ht'T n ?_
          have hlt : ENNReal.ofReal (1 - δ) < ENNReal.ofReal (q ^ m) :=
            (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hδq
          calc ENNReal.ofReal (1 - δ) * μ (sec t')
              < ENNReal.ofReal (q ^ m) * μ (sec t') :=
                ENNReal.mul_lt_mul_left (hpos t' ht'0 ht'T) (hfin t' ht'0 ht'T) hlt
            _ ≤ μ (sec (q * t')) := hring t' ht'0 ht'T
            _ = μ (sec t) := by rw [hqt']
            _ ≤ μ {y | y ∈ sec t' ∧ M ^ (n + 1) < v y} :=
                measure_mono fun y hy => ⟨hmono _ _ htt' hy, hv y hy⟩
  intro n t ht htT hv
  by_contra hlt
  push Not at hlt
  exact absurd hvz (not_le.2 (key n t hlt htT hv z hz))

/-- A ring factor `q ∈ [1/2, 1)` with `1 - δ < q^m` (`0 < δ ≤ 1`, `m ≥ 1`). -/
theorem exists_ring_factor {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {m : ℕ} (hm : m ≠ 0) :
    ∃ q : ℝ, 1 / 2 ≤ q ∧ q < 1 ∧ 1 - δ < q ^ m := by
  set a : ℝ := 1 - δ / 2 with ha
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have ha1 : a < 1 := by rw [ha]; linarith
  set q : ℝ := a ^ ((m : ℝ)⁻¹) with hq
  have hqm : q ^ m = a := Real.rpow_inv_natCast_pow ha0 hm
  have hq1 : q < 1 := Real.rpow_lt_one ha0 ha1 (by positivity)
  have hq0 : 0 ≤ q := Real.rpow_nonneg ha0 _
  have hqa : a ≤ q := by
    rw [← hqm]
    calc q ^ m ≤ q ^ 1 := pow_le_pow_of_le_one hq0 hq1.le (Nat.one_le_iff_ne_zero.2 hm)
      _ = q := pow_one q
  exact ⟨q, by rw [ha] at hqa; linarith, hq1, by rw [hqm, ha]; linarith⟩

/-- **The shrinking radii** ([Le] Thm 5.3, step (B) of the shrinking-sections route): for
`θ, c₀, p₁ > 0` and `q ∈ (0, 1)` there are `k₀` and `ρ : ℕ → ℝ` with `ρ_k ≥ 1/2`,
`ρ_{k+1} < ρ_k`, `ρ_k ≤ 1` for `k ≥ k₀`, and `c₀ (ρ_k - ρ_{k+1})^{p₁} = θ q^k`
(`ρ_k = 1/2 + A r^k / (1 - r)`, `r = q^{1/p₁}`, `A = (θ/c₀)^{1/p₁}`). -/
theorem exists_shrinking_radii {θ c₀ p₁ q : ℝ} (hθ : 0 < θ) (hc₀ : 0 < c₀) (hp₁ : 0 < p₁)
    (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ (k₀ : ℕ) (ρ : ℕ → ℝ), (∀ k, 1 / 2 ≤ ρ k) ∧ (∀ k, ρ (k + 1) < ρ k) ∧
      (∀ k, k₀ ≤ k → ρ k ≤ 1) ∧ ∀ k, c₀ * (ρ k - ρ (k + 1)) ^ p₁ = θ * q ^ k := by
  set r : ℝ := q ^ p₁⁻¹ with hr
  set A : ℝ := (θ / c₀) ^ p₁⁻¹ with hA
  have hr0 : 0 < r := Real.rpow_pos_of_pos hq0 _
  have hr1 : r < 1 := Real.rpow_lt_one hq0.le hq1 (inv_pos.2 hp₁)
  have hA0 : 0 < A := Real.rpow_pos_of_pos (by positivity) _
  have h1r : 0 < 1 - r := by linarith
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one (show 0 < (1 - r) / (2 * A) by positivity) hr1
  refine ⟨k₀, fun k => 1 / 2 + A * r ^ k / (1 - r), fun k => ?_, fun k => ?_,
    fun k hk => ?_, fun k => ?_⟩
  · have : 0 ≤ A * r ^ k / (1 - r) := by positivity
    linarith
  · have : A * r ^ (k + 1) / (1 - r) < A * r ^ k / (1 - r) := by
      rw [div_lt_div_iff_of_pos_right h1r, pow_succ]
      have : 0 < A * r ^ k := by positivity
      nlinarith
    linarith
  · have hle : r ^ k ≤ r ^ k₀ := pow_le_pow_of_le_one hr0.le hr1.le hk
    have : A * r ^ k / (1 - r) ≤ 1 / 2 := by
      rw [div_le_iff₀ h1r]
      have h2 : A * r ^ k₀ < (1 - r) / 2 := by
        have := mul_lt_mul_of_pos_left hk₀ hA0
        calc A * r ^ k₀ < A * ((1 - r) / (2 * A)) := this
          _ = (1 - r) / 2 := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left hle hA0.le]
    linarith
  · have hdiff : (1 / 2 + A * r ^ k / (1 - r)) - (1 / 2 + A * r ^ (k + 1) / (1 - r)) =
        A * r ^ k := by
      field_simp
      ring
    rw [hdiff, Real.mul_rpow hA0.le (pow_nonneg hr0.le k), hA,
      Real.rpow_inv_rpow (by positivity) hp₁.ne', hr,
      ← Real.rpow_pow_comm (Real.rpow_nonneg hq0.le _),
      Real.rpow_inv_rpow hq0.le hp₁.ne']
    field_simp

end MongeAmpere.LinearizedHarnack

end
