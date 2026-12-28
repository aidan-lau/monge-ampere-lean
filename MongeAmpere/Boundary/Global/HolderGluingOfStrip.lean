/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Gluing the strip and the deep interior ([S] p. 37)

A purely metric lemma: a map `F` on `Ω` (the Hessian `D²u`) which
* near `∂Ω` (distance `t ≤ t_s`) is `C_s t^α`-close to `G(z)` (the Hessian of the boundary
  polynomial at a nearest boundary point `z`) and `C_s`-Hölder on `B_{t/2}`,
* is `C_b`-Hölder along `∂Ω` through `G`,
* is `C_I`-Hölder between points at distance `≥ t_s/4` from `∂Ω`, at distances `< R`,
* is bounded by `M`,

is globally `α`-Hölder on `Ω`.
-/

public section

open Set Metric
open scoped NNReal

namespace MongeAmpere.GlobalRegularity

variable {X : Type*} [NormedAddCommGroup X] {Y : Type*} [NormedAddCommGroup Y]

/-- `(k s)^α ≤ k s^α` for `k ≥ 1`, `0 ≤ α ≤ 1`. -/
theorem mul_rpow_le_mul {k s α : ℝ} (hk : 1 ≤ k) (hs : 0 ≤ s) (_hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (k * s) ^ α ≤ k * s ^ α := by
  rw [Real.mul_rpow (by linarith) hs]
  have : k ^ α ≤ k := by
    calc k ^ α ≤ k ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk hα1
      _ = k := Real.rpow_one k
  exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hs _)

/-- The ordered case `t(y₂) ≤ t(y₁)` of the gluing lemma, for close points. -/
theorem norm_sub_le_of_ordered {Ω : Set X} {F G : X → Y} {α ts Cs Cb CI R : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hCs : 0 ≤ Cs) (hCb : 0 ≤ Cb) (hCI : 0 ≤ CI)
    (hRt : R ≤ ts / 4)
    (hS : ∀ x ∈ Ω, infDist x (frontier Ω) ≤ ts → ∃ z ∈ frontier Ω,
      dist x z = infDist x (frontier Ω) ∧
      ‖F x - G z‖ ≤ Cs * infDist x (frontier Ω) ^ α ∧
      ∀ x' ∈ ball x (infDist x (frontier Ω) / 2), ‖F x - F x'‖ ≤ Cs * ‖x - x'‖ ^ α)
    (hB : ∀ z₁ ∈ frontier Ω, ∀ z₂ ∈ frontier Ω, ∀ τ : ℝ, 0 < τ → τ ≤ 5 / 4 * ts →
      ‖z₁ - z₂‖ ≤ τ → ‖G z₁ - G z₂‖ ≤ Cb * τ ^ α)
    (hI : ∀ y ∈ Ω, ts / 4 ≤ infDist y (frontier Ω) → ∀ z ∈ Ω, ts / 4 ≤ infDist z (frontier Ω) →
      ‖y - z‖ < R → ‖F y - F z‖ ≤ CI * ‖y - z‖ ^ α)
    {y₁ y₂ : X} (hy₁ : y₁ ∈ Ω) (hy₂ : y₂ ∈ Ω)
    (ht : infDist y₂ (frontier Ω) ≤ infDist y₁ (frontier Ω)) (hs : ‖y₁ - y₂‖ < R) :
    ‖F y₁ - F y₂‖ ≤ (CI + 4 * Cs + 5 * Cb) * ‖y₁ - y₂‖ ^ α := by
  set s := ‖y₁ - y₂‖ with hsdef
  set t₁ := infDist y₁ (frontier Ω)
  set t₂ := infDist y₂ (frontier Ω)
  have hs0 : 0 ≤ s := norm_nonneg _
  have hsα : 0 ≤ s ^ α := Real.rpow_nonneg hs0 _
  have hCsα : 0 ≤ Cs * s ^ α := mul_nonneg hCs hsα
  have hCbα : 0 ≤ Cb * s ^ α := mul_nonneg hCb hsα
  have hCIα : 0 ≤ CI * s ^ α := mul_nonneg hCI hsα
  have e : (CI + 4 * Cs + 5 * Cb) * s ^ α = CI * s ^ α + 4 * (Cs * s ^ α) + 5 * (Cb * s ^ α) := by
    ring
  rw [e]
  rcases le_or_gt (ts / 4) t₂ with h2 | h2
  · -- both points deep
    have := hI y₁ hy₁ (h2.trans ht) y₂ hy₂ h2 hs
    linarith
  -- `y₂` (hence `y₁`) in the strip
  have ht₁ : t₁ ≤ t₂ + s := by
    have := infDist_le_infDist_add_dist (x := y₁) (y := y₂) (s := frontier Ω)
    rw [dist_eq_norm] at this; exact this
  have ht₁s : t₁ ≤ ts := by linarith
  obtain ⟨z₁, hz₁, hd₁, hF₁, hH₁⟩ := hS y₁ hy₁ ht₁s
  rcases lt_or_ge s (t₁ / 2) with hst | hst
  · -- `y₂` in the half ball around `y₁`
    have := hH₁ y₂ (by rw [mem_ball, dist_comm, dist_eq_norm]; exact hst)
    linarith
  -- far apart relative to the distances to `∂Ω`
  obtain ⟨z₂, hz₂, hd₂, hF₂, -⟩ := hS y₂ hy₂ (by linarith)
  have ht₁0 : 0 ≤ t₁ := infDist_nonneg
  have ht₂0 : 0 ≤ t₂ := infDist_nonneg
  have hpow : ∀ t : ℝ, 0 ≤ t → t ≤ 2 * s → Cs * t ^ α ≤ 2 * (Cs * s ^ α) := by
    intro t ht0 hts
    have h1 : t ^ α ≤ (2 * s) ^ α := Real.rpow_le_rpow ht0 hts hα0
    have h2 := mul_rpow_le_mul (by norm_num : (1 : ℝ) ≤ 2) hs0 hα0 hα1
    nlinarith [mul_le_mul_of_nonneg_left (h1.trans h2) hCs]
  have hF₁' := hF₁.trans (hpow t₁ ht₁0 (by linarith))
  have hF₂' := hF₂.trans (hpow t₂ ht₂0 (by linarith))
  rcases eq_or_lt_of_le hs0 with hs00 | hspos
  · rw [← hs00] at hst
    -- then `t₁ = 0`, so both distances vanish and `y₁ = y₂`
    have hyy : y₁ = y₂ := by rw [← sub_eq_zero, ← norm_eq_zero]; exact hs00.symm
    rw [hyy, sub_self, norm_zero]; linarith
  have hzz : ‖z₁ - z₂‖ ≤ 5 * s := by
    have e2 : z₁ - z₂ = (z₁ - y₁) + (y₁ - y₂) + (y₂ - z₂) := by abel
    rw [e2]
    have n1 : ‖z₁ - y₁‖ = t₁ := by rw [← dist_eq_norm, dist_comm]; exact hd₁
    have n2 : ‖y₂ - z₂‖ = t₂ := by rw [← dist_eq_norm]; exact hd₂
    calc ‖(z₁ - y₁) + (y₁ - y₂) + (y₂ - z₂)‖
        ≤ ‖z₁ - y₁‖ + ‖y₁ - y₂‖ + ‖y₂ - z₂‖ := norm_add₃_le
      _ ≤ 5 * s := by rw [n1, n2]; linarith
  have hGB := hB z₁ hz₁ z₂ hz₂ (5 * s) (by linarith) (by linarith) hzz
  have h5 := mul_rpow_le_mul (by norm_num : (1 : ℝ) ≤ 5) hs0 hα0 hα1
  have hGB' : ‖G z₁ - G z₂‖ ≤ 5 * (Cb * s ^ α) := by
    nlinarith [mul_le_mul_of_nonneg_left h5 hCb]
  have e3 : F y₁ - F y₂ = (F y₁ - G z₁) + (G z₁ - G z₂) - (F y₂ - G z₂) := by abel
  rw [e3]
  have := norm_sub_le ((F y₁ - G z₁) + (G z₁ - G z₂)) (F y₂ - G z₂)
  have := norm_add_le (F y₁ - G z₁) (G z₁ - G z₂)
  linarith

/-- **Gluing lemma**: global `α`-Hölder bound. -/
theorem norm_sub_le_global {Ω : Set X} {F G : X → Y} {α ts Cs Cb CI R M : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hCs : 0 ≤ Cs) (hCb : 0 ≤ Cb) (hCI : 0 ≤ CI)
    (hR : 0 < R) (hRt : R ≤ ts / 4)
    (hS : ∀ x ∈ Ω, infDist x (frontier Ω) ≤ ts → ∃ z ∈ frontier Ω,
      dist x z = infDist x (frontier Ω) ∧
      ‖F x - G z‖ ≤ Cs * infDist x (frontier Ω) ^ α ∧
      ∀ x' ∈ ball x (infDist x (frontier Ω) / 2), ‖F x - F x'‖ ≤ Cs * ‖x - x'‖ ^ α)
    (hB : ∀ z₁ ∈ frontier Ω, ∀ z₂ ∈ frontier Ω, ∀ τ : ℝ, 0 < τ → τ ≤ 5 / 4 * ts →
      ‖z₁ - z₂‖ ≤ τ → ‖G z₁ - G z₂‖ ≤ Cb * τ ^ α)
    (hI : ∀ y ∈ Ω, ts / 4 ≤ infDist y (frontier Ω) → ∀ z ∈ Ω, ts / 4 ≤ infDist z (frontier Ω) →
      ‖y - z‖ < R → ‖F y - F z‖ ≤ CI * ‖y - z‖ ^ α)
    (hM : ∀ y ∈ Ω, ‖F y‖ ≤ M) :
    ∀ y₁ ∈ Ω, ∀ y₂ ∈ Ω, ‖F y₁ - F y₂‖ ≤
      (CI + 4 * Cs + 5 * Cb + 2 * M / R ^ α) * ‖y₁ - y₂‖ ^ α := by
  intro y₁ hy₁ y₂ hy₂
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM y₁ hy₁)
  have hRα : 0 < R ^ α := Real.rpow_pos_of_pos hR _
  have hsα : 0 ≤ ‖y₁ - y₂‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
  have hextra : 0 ≤ 2 * M / R ^ α * ‖y₁ - y₂‖ ^ α := by positivity
  have e : (CI + 4 * Cs + 5 * Cb + 2 * M / R ^ α) * ‖y₁ - y₂‖ ^ α =
      (CI + 4 * Cs + 5 * Cb) * ‖y₁ - y₂‖ ^ α + 2 * M / R ^ α * ‖y₁ - y₂‖ ^ α := by ring
  rw [e]
  rcases lt_or_ge ‖y₁ - y₂‖ R with hs | hs
  · rcases le_total (infDist y₂ (frontier Ω)) (infDist y₁ (frontier Ω)) with ht | ht
    · have := norm_sub_le_of_ordered hα0 hα1 hCs hCb hCI hRt hS hB hI hy₁ hy₂ ht hs
      linarith
    · have := norm_sub_le_of_ordered hα0 hα1 hCs hCb hCI hRt hS hB hI hy₂ hy₁ ht
        (by rwa [norm_sub_rev])
      rw [norm_sub_rev (F y₂), norm_sub_rev y₂] at this
      linarith
  · have h1 : R ^ α ≤ ‖y₁ - y₂‖ ^ α := Real.rpow_le_rpow hR.le hs hα0
    have h2 : 2 * M ≤ 2 * M / R ^ α * ‖y₁ - y₂‖ ^ α := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hRα]
      exact mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 := norm_sub_le (F y₁) (F y₂)
    have := hM y₁ hy₁
    have := hM y₂ hy₂
    have : 0 ≤ (CI + 4 * Cs + 5 * Cb) * ‖y₁ - y₂‖ ^ α := by positivity
    linarith

end MongeAmpere.GlobalRegularity

end
