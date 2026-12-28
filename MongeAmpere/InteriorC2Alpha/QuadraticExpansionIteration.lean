/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.InteriorC2Alpha.RescaledNearParaboloid
public import MongeAmpere.InteriorC2Alpha.HessianOfPointwiseExpansion
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import MongeAmpere.Basic.Hessian
import MongeAmpere.ModelSolution.DerivativeConvergence

/-!
# Lemma I: the iteration giving a `C^{2,α}` expansion at `0`

Lemma I (`w2p:lem:I`), with its steps `w2p:lemI:step1`, `w2p:lemI:step2`, `w2p:lemI:step3`.

Formalization notes.

* The constant of the class at step `k` is `ε_k' = E_T μ^{kα/2} ∈ (0, 1/2]` (it bounds
  `sup_{Ω_k} |f_k - 1|`), instead of `ε_k = sup |f_k - 1|`, which may vanish.
* `μ = s²` with `s = μ^{1/2}`; `q = s^α = μ^{α/2}`; `δ_k = δ_T q^k`.
* The maps `L_k` are tracked through the two-sided bounds
  `|L_k y|² ≤ μ^k Γ_k |y|²`, `μ^k |y|² ≤ Γ_k |L_k y|²` with
  `Γ_k = exp(2 C_T δ_T Σ_{j<k} q^j) ≤ C_Π²`, `C_Π = exp(C_T δ_T / (1 - q))`; this is an upper
  bound for the source's product `Π_j (1 - C_T δ_T μ^{jα/2})^{-1/2}` (the statement only uses
  an upper bound for the partial products).
* Step 1 produces, for every `k`, a quadratic polynomial `Q_k = ℓ^{(k)} + ½ x·H_k x` with
  `|u₀ - Q_k| ≤ δ_T μ^{k(1+α/2)}` on `B_{μ^{k/2}/C_Π} ⊆ L_k(B₁)` (display (uk)).
  Step 2 compares `Q_k` and `Q_{k+1}` on `B_{μ^{(k+1)/2}/C_Π}` with the equivalence of norms on
  quadratic polynomials (`quad_coeff_bound`, as in Lemma Q), which gives the geometric bounds on
  `ℓ^{(k+1)} - ℓ^{(k)}` and `H_{k+1} - H_k` of the source.

## Main results

* `lemI_limits` (`w2p:lemI:step2`, `w2p:lemI:step3`).
* `exists_quadratic_expansion_at_zero` (`w2p:lem:I`, with `w2p:lemI:step1` in its proof).
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology InnerProductSpace MeasureTheory
open scoped InnerProductSpace ContDiff

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- `‖x‖²/2` is the quadratic polynomial with coefficients `0, 0, I`. -/
theorem quadPoly_zero_zero_one (x : E n) :
    quadPoly 0 0 (1 : (E n) →L[ℝ] (E n)) x = ‖x‖ ^ 2 / 2 := by
  simp [quadPoly]

/-- **Lemma I, Steps 2 and 3** (`w2p:lemI:step2`, `w2p:lemI:step3`). Let `0 < s < 1`,
`0 < α < 1`, `q = s^α`, `C_Π ≥ 1`, `D ≥ 0`, and let `Q_k = a_k + b_k·x + ½ x·H_k x` be
quadratic polynomials with `|u₀ - Q_k| ≤ D (s² q)^k` on `B_{s^k/C_Π}`, and
`|u₀ - |x|²/2| ≤ D` on `B_{1/C_Π}`. Then the coefficients converge to those of a quadratic
`P_∞` with `|u₀(y) - P_∞(y)| ≤ C_I |y|^{2+α}` for `|y| < 1/C_Π` and
`|a_∞| + |b_∞| + ‖H_∞‖ ≤ C_I`, where `C_I = (1 + 76 D C_Π² / (s² (1 - q))) (C_Π/s)^{2+α}`. -/
theorem lemI_limits {u₀ : (E n) → ℝ} {s α CPi D : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hα0 : 0 < α)
    (hCPi : 1 ≤ CPi) (hD : 0 ≤ D) (a : ℕ → ℝ) (b : ℕ → E n) (H : ℕ → (E n) →L[ℝ] (E n))
    (hH : ∀ k v w, ⟪H k v, w⟫_ℝ = ⟪v, H k w⟫_ℝ)
    (hk : ∀ k (x : E n), ‖x‖ < s ^ k / CPi →
      |u₀ x - quadPoly (a k) (b k) (H k) x| ≤ D * (s ^ 2 * s ^ α) ^ k)
    (h0 : ∀ x : E n, ‖x‖ < 1 / CPi → |u₀ x - ‖x‖ ^ 2 / 2| ≤ D) :
    ∃ (a' : ℝ) (b' : E n) (H' : (E n) →L[ℝ] (E n)), (∀ v w, ⟪H' v, w⟫_ℝ = ⟪v, H' w⟫_ℝ) ∧
      (∀ y : E n, ‖y‖ < 1 / CPi → |u₀ y - quadPoly a' b' H' y| ≤
        (1 + 76 * D * CPi ^ 2 / (s ^ 2 * (1 - s ^ α))) * (CPi / s) ^ (2 + α) * ‖y‖ ^ (2 + α)) ∧
      |a'| + ‖b'‖ + ‖H'‖ ≤
        (1 + 76 * D * CPi ^ 2 / (s ^ 2 * (1 - s ^ α))) * (CPi / s) ^ (2 + α) := by
  set q := s ^ α with hqdef
  have hq0 : 0 < q := Real.rpow_pos_of_pos hs0 α
  have hq1 : q < 1 := Real.rpow_lt_one hs0.le hs1 hα0
  have hCPi0 : 0 < CPi := by linarith
  set t := s ^ 2 * q with ht
  have ht0 : 0 < t := by positivity
  have hsq : s * q < 1 := by nlinarith
  have ht1 : t < 1 := by rw [ht]; nlinarith
  have htq : t ≤ q := by
    rw [ht]; exact mul_le_of_le_one_left hq0.le (by nlinarith)
  have hsqq : s * q ≤ q := mul_le_of_le_one_left hq0.le hs1.le
  set G := 1 / (s ^ 2 * (1 - q)) with hG
  have hG1 : 1 ≤ G := by
    rw [hG, le_div_iff₀ (by nlinarith)]; nlinarith
  have hG0 : 0 < G := by linarith
  -- powers
  have htk : ∀ k : ℕ, t ^ k = (s ^ k) ^ 2 * q ^ k := fun k => by
    rw [ht, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 k]
  -- Step 2: comparison of `Q_k` and `Q_{k+1}`
  have hcmp : ∀ k : ℕ, |a k - a (k + 1)| ≤ 2 * D * t ^ k ∧
      ‖b k - b (k + 1)‖ ≤ 4 * D * CPi / s * (s * q) ^ k ∧
      ‖H k - H (k + 1)‖ ≤ 32 * D * CPi ^ 2 / s ^ 2 * q ^ k := by
    intro k
    have hd : 0 < s ^ (k + 1) / CPi := by positivity
    have hsym : ∀ v w, ⟪(H k - H (k + 1)) v, w⟫_ℝ = ⟪v, (H k - H (k + 1)) w⟫_ℝ := fun v w => by
      rw [sub_apply, sub_apply, inner_sub_left,
        inner_sub_right, hH, hH]
    have hK : ∀ h : E n, ‖h‖ < s ^ (k + 1) / CPi →
        |(a k - a (k + 1)) + ⟪b k - b (k + 1), h⟫_ℝ + ⟪(H k - H (k + 1)) h, h⟫_ℝ / 2| ≤
          2 * D * t ^ k := by
      intro h hh
      have hle : s ^ (k + 1) / CPi ≤ s ^ k / CPi :=
        div_le_div_of_nonneg_right (pow_le_pow_of_le_one hs0.le hs1.le (Nat.le_succ k)) hCPi0.le
      have e1 := hk k h (hh.trans_le hle)
      have e2 := hk (k + 1) h hh
      have htk1 : t ^ (k + 1) ≤ t ^ k := pow_le_pow_of_le_one ht0.le ht1.le (Nat.le_succ k)
      have heq : (a k - a (k + 1)) + ⟪b k - b (k + 1), h⟫_ℝ + ⟪(H k - H (k + 1)) h, h⟫_ℝ / 2 =
          (u₀ h - quadPoly (a (k + 1)) (b (k + 1)) (H (k + 1)) h) -
            (u₀ h - quadPoly (a k) (b k) (H k) h) := by
        simp only [quadPoly, inner_sub_left, sub_apply]; ring
      rw [heq]
      calc _ ≤ |u₀ h - quadPoly (a (k + 1)) (b (k + 1)) (H (k + 1)) h| +
            |u₀ h - quadPoly (a k) (b k) (H k) h| := abs_sub _ _
        _ ≤ D * t ^ (k + 1) + D * t ^ k := add_le_add e2 e1
        _ ≤ D * t ^ k + D * t ^ k := by gcongr
        _ = 2 * D * t ^ k := by ring
    obtain ⟨hb, hH'⟩ := quad_coeff_bound hsym hd hK
    refine ⟨?_, hb.trans (le_of_eq ?_), hH'.trans (le_of_eq ?_)⟩
    · simpa using hK 0 (by simpa using hd)
    · rw [htk, mul_pow]; field_simp; ring
    · rw [htk]; field_simp; ring
  -- limits
  have hca : CauchySeq a := cauchySeq_of_le_geometric t (2 * D) ht1 fun k => by
    rw [Real.dist_eq]; exact (hcmp k).1
  have hcb : CauchySeq b := cauchySeq_of_le_geometric (s * q) (4 * D * CPi / s) hsq fun k => by
    rw [dist_eq_norm]; exact (hcmp k).2.1
  have hcH : CauchySeq H := cauchySeq_of_le_geometric q (32 * D * CPi ^ 2 / s ^ 2) hq1
    fun k => by rw [dist_eq_norm]; exact (hcmp k).2.2
  obtain ⟨a', ha'⟩ := cauchySeq_tendsto_of_complete hca
  obtain ⟨b', hb'⟩ := cauchySeq_tendsto_of_complete hcb
  obtain ⟨H', hH'⟩ := cauchySeq_tendsto_of_complete hcH
  have hTa : ∀ k, |a k - a'| ≤ 2 * D * t ^ k / (1 - q) := fun k => by
    have := dist_le_of_le_geometric_of_tendsto (C := 2 * D) (r := t) ht1
      (fun k => by rw [Real.dist_eq]; exact (hcmp k).1) ha' k
    rw [Real.dist_eq] at this
    refine this.trans ?_
    gcongr
  have hTb : ∀ k, ‖b k - b'‖ ≤ 4 * D * CPi / s * (s * q) ^ k / (1 - q) := fun k => by
    have := dist_le_of_le_geometric_of_tendsto (C := 4 * D * CPi / s) (r := s * q) hsq
      (fun k => by rw [dist_eq_norm]; exact (hcmp k).2.1) hb' k
    rw [dist_eq_norm] at this
    refine this.trans ?_
    gcongr
  have hTH : ∀ k, ‖H k - H'‖ ≤ 32 * D * CPi ^ 2 / s ^ 2 * q ^ k / (1 - q) := fun k => by
    have := dist_le_of_le_geometric_of_tendsto (C := 32 * D * CPi ^ 2 / s ^ 2) (r := q) hq1
      (fun k => by rw [dist_eq_norm]; exact (hcmp k).2.2) hH' k
    rwa [dist_eq_norm] at this
  -- symmetry of the limit
  have hsymm : ∀ v w, ⟪H' v, w⟫_ℝ = ⟪v, H' w⟫_ℝ := by
    intro v w
    have hv : Tendsto (fun k => H k v) atTop (𝓝 (H' v)) :=
      ((ContinuousLinearMap.apply ℝ (E n) v).continuous.tendsto H').comp hH'
    have hw : Tendsto (fun k => H k w) atTop (𝓝 (H' w)) :=
      ((ContinuousLinearMap.apply ℝ (E n) w).continuous.tendsto H').comp hH'
    have h1 : Tendsto (fun k => ⟪H k v, w⟫_ℝ) atTop (𝓝 ⟪H' v, w⟫_ℝ) :=
      hv.inner tendsto_const_nhds
    have h2 : Tendsto (fun k => ⟪H k v, w⟫_ℝ) atTop (𝓝 ⟪v, H' w⟫_ℝ) := by
      simp_rw [hH]; exact tendsto_const_nhds.inner hw
    exact tendsto_nhds_unique h1 h2
  -- the uniform bound on `B_{s^k/C_Π}`
  have hfin : ∀ k (x : E n), ‖x‖ < s ^ k / CPi →
      |u₀ x - quadPoly a' b' H' x| ≤ 23 * D * G * t ^ k := by
    intro k x hx
    have hxn : ‖x‖ ≤ s ^ k / CPi := hx.le
    have hsk : 0 < s ^ k := pow_pos hs0 k
    have heq : u₀ x - quadPoly a' b' H' x = (u₀ x - quadPoly (a k) (b k) (H k) x) +
        ((a k - a') + ⟪b k - b', x⟫_ℝ + ⟪(H k - H') x, x⟫_ℝ / 2) := by
      simp only [quadPoly, inner_sub_left, sub_apply]; ring
    have hbx : |⟪b k - b', x⟫_ℝ| ≤ 4 * D * CPi / s * (s * q) ^ k / (1 - q) * (s ^ k / CPi) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (hTb k) hxn (norm_nonneg _)
        (by have := hTb k; positivity))
    have hHx : |⟪(H k - H') x, x⟫_ℝ| ≤
        32 * D * CPi ^ 2 / s ^ 2 * q ^ k / (1 - q) * (s ^ k / CPi) ^ 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      calc ‖(H k - H') x‖ * ‖x‖ ≤ ‖H k - H'‖ * ‖x‖ * ‖x‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ 32 * D * CPi ^ 2 / s ^ 2 * q ^ k / (1 - q) * (s ^ k / CPi) * (s ^ k / CPi) := by
            gcongr; exact hTH k
        _ = _ := by ring
    have h1q : 0 < 1 - q := by linarith
    -- the four constants are at most `G`
    have g1 : D * t ^ k ≤ D * G * t ^ k := by
      have : D * t ^ k * 1 ≤ D * t ^ k * G := by gcongr
      linarith
    have g2 : 2 * D * t ^ k / (1 - q) ≤ 2 * D * G * t ^ k := by
      rw [div_le_iff₀ h1q, hG]
      have : 0 ≤ D * t ^ k := by positivity
      field_simp
      nlinarith [sq_nonneg s, mul_nonneg this (sq_nonneg s)]
    have g3 : 4 * D * CPi / s * (s * q) ^ k / (1 - q) * (s ^ k / CPi) ≤ 4 * D * G * t ^ k := by
      rw [htk, mul_pow, hG]
      field_simp
      have : 0 ≤ D * (s ^ k) ^ 2 * q ^ k := by positivity
      nlinarith [mul_nonneg this hs0.le, mul_nonneg this h1q.le]
    have g4 : 32 * D * CPi ^ 2 / s ^ 2 * q ^ k / (1 - q) * (s ^ k / CPi) ^ 2 / 2 =
        16 * D * G * t ^ k := by
      rw [htk, hG]; field_simp; ring
    rw [heq]
    calc |u₀ x - quadPoly (a k) (b k) (H k) x +
          (a k - a' + ⟪b k - b', x⟫_ℝ + ⟪(H k - H') x, x⟫_ℝ / 2)|
        ≤ |u₀ x - quadPoly (a k) (b k) (H k) x| + (|a k - a'| + |⟪b k - b', x⟫_ℝ| +
            |⟪(H k - H') x, x⟫_ℝ| / 2) := by
          refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans le_rfl) ?_)
          rw [abs_div, abs_two]
      _ ≤ D * t ^ k + (2 * D * t ^ k / (1 - q) +
            4 * D * CPi / s * (s * q) ^ k / (1 - q) * (s ^ k / CPi) +
            32 * D * CPi ^ 2 / s ^ 2 * q ^ k / (1 - q) * (s ^ k / CPi) ^ 2 / 2) := by
          gcongr
          · exact (hk k x hx).trans (le_of_eq (by rw [ht]))
          · exact hTa k
      _ ≤ D * G * t ^ k + (2 * D * G * t ^ k + 4 * D * G * t ^ k + 16 * D * G * t ^ k) := by
          rw [g4]; gcongr
      _ = 23 * D * G * t ^ k := by ring
  set CI := (1 + 76 * D * CPi ^ 2 / (s ^ 2 * (1 - q))) * (CPi / s) ^ (2 + α) with hCI
  have hCs : 1 ≤ CPi / s := by rw [le_div_iff₀ hs0]; linarith
  have hCsα : 1 ≤ (CPi / s) ^ (2 + α) := Real.one_le_rpow hCs (by positivity)
  have hGCI : 23 * D * G * (CPi / s) ^ (2 + α) ≤ CI := by
    rw [hCI]
    gcongr
    rw [show 76 * D * CPi ^ 2 / (s ^ 2 * (1 - q)) = 76 * D * CPi ^ 2 * G by
      rw [hG]; ring]
    have : 23 * D * G ≤ 76 * D * CPi ^ 2 * G := by
      have : 1 ≤ CPi ^ 2 := one_le_pow₀ hCPi
      have : 0 ≤ D * G := by positivity
      nlinarith
    linarith
  refine ⟨a', b', H', hsymm, fun y hy => ?_, ?_⟩
  · rcases eq_or_ne y 0 with rfl | hy0
    · -- at `0`, the bound tends to `0`
      rw [norm_zero, Real.zero_rpow (by positivity), mul_zero]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨k, hkε⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (23 * D * G + 1) by positivity) ht1
      have := hfin k 0 (by simpa using div_pos (pow_pos hs0 k) hCPi0)
      have h23 : 23 * D * G * t ^ k ≤ ε := by
        have hpos : 0 < 23 * D * G + 1 := by positivity
        rw [lt_div_iff₀ hpos] at hkε
        nlinarith [pow_pos ht0 k]
      linarith
    · have hy0' : 0 < ‖y‖ := norm_pos_iff.2 hy0
      have hex : ∃ m : ℕ, s ^ m / CPi ≤ ‖y‖ := by
        obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < ‖y‖ * CPi by positivity) hs1
        exact ⟨m, by rw [div_le_iff₀ hCPi0]; exact hm.le⟩
      classical
      set m := Nat.find hex with hm
      have hmspec : s ^ m / CPi ≤ ‖y‖ := Nat.find_spec hex
      have hm0 : m ≠ 0 := by
        intro h0'
        rw [h0', pow_zero] at hmspec
        linarith
      obtain ⟨k, hmk⟩ : ∃ k, m = k + 1 := Nat.exists_eq_succ_of_ne_zero hm0
      have hkmin : ¬ s ^ k / CPi ≤ ‖y‖ := Nat.find_min hex (by omega)
      rw [hmk] at hmspec
      push Not at hkmin
      have hb := hfin k y hkmin
      -- `t^k ≤ (C_Π |y| / s)^{2+α}`
      have hsk : s ^ k ≤ CPi * ‖y‖ / s := by
        rw [le_div_iff₀ hs0, ← pow_succ]
        rw [div_le_iff₀ hCPi0] at hmspec
        linarith
      have hc : (s ^ α) ^ k = (s ^ k) ^ α := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le,
          ← Real.rpow_mul hs0.le, mul_comm]
      have htk' : t ^ k = (s ^ k) ^ (2 + α) := by
        rw [htk, rpow_two_add (by positivity) hα0.le, hqdef, hc]
      have hpow : t ^ k ≤ (CPi / s) ^ (2 + α) * ‖y‖ ^ (2 + α) := by
        rw [htk', ← Real.mul_rpow (by positivity) (norm_nonneg _)]
        refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        rw [div_mul_eq_mul_div]; exact hsk
      calc |u₀ y - quadPoly a' b' H' y| ≤ 23 * D * G * t ^ k := hb
        _ ≤ 23 * D * G * ((CPi / s) ^ (2 + α) * ‖y‖ ^ (2 + α)) := by gcongr
        _ = 23 * D * G * (CPi / s) ^ (2 + α) * ‖y‖ ^ (2 + α) := by ring
        _ ≤ CI * ‖y‖ ^ (2 + α) := by gcongr
  · -- coefficient bounds, from the comparison of `Q₀` with `|x|²/2`
    have hd : 0 < 1 / CPi := by positivity
    have hsym0 : ∀ v w, ⟪(H 0 - 1) v, w⟫_ℝ = ⟪v, (H 0 - 1) w⟫_ℝ := fun v w => by
      rw [sub_apply, sub_apply, inner_sub_left,
        inner_sub_right, hH, one_apply_eq_self,
        one_apply_eq_self, real_inner_comm]
    have hK0 : ∀ h : E n, ‖h‖ < 1 / CPi →
        |a 0 + ⟪b 0, h⟫_ℝ + ⟪(H 0 - 1) h, h⟫_ℝ / 2| ≤ 2 * D := by
      intro h hh
      have e1 := hk 0 h (by simpa using hh)
      have e2 := h0 h hh
      have heq : a 0 + ⟪b 0, h⟫_ℝ + ⟪(H 0 - 1) h, h⟫_ℝ / 2 =
          (u₀ h - ‖h‖ ^ 2 / 2) - (u₀ h - quadPoly (a 0) (b 0) (H 0) h) := by
        simp only [quadPoly, sub_apply, inner_sub_left,
          one_apply_eq_self, real_inner_self_eq_norm_sq]; ring
      rw [heq]
      calc _ ≤ |u₀ h - ‖h‖ ^ 2 / 2| + |u₀ h - quadPoly (a 0) (b 0) (H 0) h| := abs_sub _ _
        _ ≤ D + D * (s ^ 2 * s ^ α) ^ 0 := add_le_add e2 e1
        _ = 2 * D := by ring
    obtain ⟨hb0, hH0⟩ := quad_coeff_bound hsym0 hd hK0
    have ha0 : |a 0| ≤ 2 * D := by simpa using hK0 0 (by simpa using hd)
    have h1q : 0 < 1 - q := by linarith
    have hA : |a'| ≤ 2 * D + 2 * D / (1 - q) := by
      have := hTa 0
      rw [pow_zero, mul_one] at this
      calc |a'| = |a 0 - (a 0 - a')| := by ring_nf
        _ ≤ |a 0| + |a 0 - a'| := abs_sub _ _
        _ ≤ _ := add_le_add ha0 this
    have hB : ‖b'‖ ≤ 4 * D * CPi + 4 * D * CPi / s / (1 - q) := by
      have := hTb 0
      rw [pow_zero, mul_one] at this
      have hb0' : ‖b 0‖ ≤ 4 * D * CPi := hb0.trans (le_of_eq (by field_simp; ring))
      calc ‖b'‖ = ‖b 0 - (b 0 - b')‖ := by rw [sub_sub_cancel]
        _ ≤ ‖b 0‖ + ‖b 0 - b'‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add hb0' this
    have hHH : ‖H'‖ ≤ 1 + 32 * D * CPi ^ 2 + 32 * D * CPi ^ 2 / s ^ 2 / (1 - q) := by
      have := hTH 0
      rw [pow_zero, mul_one] at this
      have hH0' : ‖H 0 - 1‖ ≤ 32 * D * CPi ^ 2 := hH0.trans (le_of_eq (by field_simp; ring))
      calc ‖H'‖ = ‖1 + (H 0 - 1) - (H 0 - H')‖ := by congr 1; abel
        _ ≤ ‖(1 : (E n) →L[ℝ] (E n))‖ + ‖H 0 - 1‖ + ‖H 0 - H'‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ 1 + 32 * D * CPi ^ 2 + 32 * D * CPi ^ 2 / s ^ 2 / (1 - q) := by
            gcongr
            exact ContinuousLinearMap.norm_id_le
    have hsum : |a'| + ‖b'‖ + ‖H'‖ ≤ 1 + 76 * D * CPi ^ 2 / (s ^ 2 * (1 - q)) := by
      have hC2 : 1 ≤ CPi ^ 2 := one_le_pow₀ hCPi
      have hCC : CPi ≤ CPi ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hCPi
      have hGe : 76 * D * CPi ^ 2 / (s ^ 2 * (1 - q)) = 76 * D * CPi ^ 2 * G := by
        rw [hG]; ring
      have k1 : 2 * D ≤ 2 * D * CPi ^ 2 * G := by
        calc 2 * D = 2 * D * 1 * 1 := by ring
          _ ≤ 2 * D * CPi ^ 2 * G := by gcongr
      have hss : s ^ 2 ≤ s := by rw [sq]; exact mul_le_of_le_one_left hs0.le hs1.le
      have hs2 : s ^ 2 ≤ 1 := hss.trans hs1.le
      have hinv1 : 1 / (1 - q) ≤ G := by
        rw [hG]
        exact one_div_le_one_div_of_le (by positivity) (mul_le_of_le_one_left h1q.le hs2)
      have hinv2 : 1 / (s * (1 - q)) ≤ G := by
        rw [hG]
        exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hss h1q.le)
      have k2 : 2 * D / (1 - q) ≤ 2 * D * CPi ^ 2 * G := by
        rw [div_eq_mul_one_div]
        calc 2 * D * (1 / (1 - q)) ≤ 2 * D * G := by gcongr
          _ = 2 * D * 1 * G := by ring
          _ ≤ 2 * D * CPi ^ 2 * G := by gcongr
      have k3 : 4 * D * CPi ≤ 4 * D * CPi ^ 2 * G := by
        calc 4 * D * CPi = 4 * D * CPi * 1 := by ring
          _ ≤ 4 * D * CPi ^ 2 * G := by gcongr
      have k4 : 4 * D * CPi / s / (1 - q) ≤ 4 * D * CPi ^ 2 * G := by
        rw [div_div, div_eq_mul_one_div]
        gcongr
      have k5 : 32 * D * CPi ^ 2 ≤ 32 * D * CPi ^ 2 * G :=
        le_mul_of_one_le_right (by positivity) hG1
      have k6 : 32 * D * CPi ^ 2 / s ^ 2 / (1 - q) = 32 * D * CPi ^ 2 * G := by
        rw [hG, div_div, div_eq_mul_one_div]
      rw [hGe]
      linarith
    calc |a'| + ‖b'‖ + ‖H'‖ ≤ 1 + 76 * D * CPi ^ 2 / (s ^ 2 * (1 - q)) := hsum
      _ = (1 + 76 * D * CPi ^ 2 / (s ^ 2 * (1 - q))) * 1 := by ring
      _ ≤ CI := by rw [hCI]; gcongr

/-- The choice of `μ = μ_T(n, α) = s² ∈ (0, 1/36]` with `13 C_T μ^{β/2} ≤ ½ μ^{α/2}`,
`β = (1 + α)/2` (`w2p:lem:I`, L2563). -/
theorem lemI_mu {CT α : ℝ} (hCT : 0 < CT) (hα1 : α < 1) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ s ^ 2 ≤ 1 / 36 ∧
      13 * CT * (s ^ 2) ^ ((1 + α) / 2 / 2) ≤ 1 / 2 * s ^ α := by
  set m := (26 * CT) ^ (-(2 / (1 - α))) with hm
  have hm0 : 0 < m := Real.rpow_pos_of_pos (by positivity) _
  set s := min (1 / 6) m with hs
  have hs0 : 0 < s := lt_min (by norm_num) hm0
  have hs6 : s ≤ 1 / 6 := min_le_left _ _
  have h1α : 0 < 1 - α := by linarith
  refine ⟨s, hs0, by linarith, by nlinarith, ?_⟩
  have e1 : (s ^ 2) ^ ((1 + α) / 2 / 2) = s ^ α * s ^ ((1 - α) / 2) := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs0.le, ← Real.rpow_add hs0]
    congr 1; push_cast; ring
  have e2 : s ^ ((1 - α) / 2) ≤ (26 * CT)⁻¹ := by
    calc s ^ ((1 - α) / 2) ≤ m ^ ((1 - α) / 2) :=
          Real.rpow_le_rpow hs0.le (min_le_right _ _) (by positivity)
      _ = (26 * CT)⁻¹ := by
          rw [hm, ← Real.rpow_mul (by positivity), ← Real.rpow_neg_one]
          congr 1; field_simp
  have hsα : 0 ≤ s ^ α := Real.rpow_nonneg hs0.le α
  rw [e1]
  calc 13 * CT * (s ^ α * s ^ ((1 - α) / 2)) ≤ 13 * CT * (s ^ α * (26 * CT)⁻¹) := by gcongr
    _ = 1 / 2 * s ^ α := by field_simp; ring

/-- Membership in `𝒩(δ', ε')` from `𝒩(δ, ε)` for `δ ≤ δ' ≤ 1/4` and new determinant bounds with
`ε' ∈ (0, 1/2]` (Lemma A(d) and the monotonicity of the class in `δ`). -/
theorem IsNearParaboloid.of_le {δ ε δ' ε' : ℝ} {Ω : Set (E n)} {u : (E n) → ℝ}
    (h : IsNearParaboloid δ ε Ω u)
    (hδ : δ ≤ δ') (hδ' : δ' ≤ 1 / 4) (hε0 : 0 < ε') (hε1 : ε' ≤ 1 / 2)
    (hGE : DetHessianGE Ω u (1 - ε')) (hLE : DetHessianLE Ω u (1 + ε')) :
    IsNearParaboloid δ' ε' Ω u := by
  obtain ⟨hn, hδ0, -, -, -, h1, h2, h3, h4, h5, h6, h7, -, -, h8⟩ := h
  exact ⟨hn, hδ0.trans_le hδ, hδ', hε0, hε1, h1, h2, h3, h4, h5, h6, h7, hGE, hLE,
    fun x hx => (h8 x hx).trans hδ⟩

/-- Lemma A(d): a lower bound for `f` turns `det D²u ≥ f` into `det D²u ≥ λ`. -/
theorem detHessianGE_of_fun {U : Set (E n)} {u f : (E n) → ℝ} {c : ℝ}
    (h : MongeAmpere.DetHessianGEFun U u f) (hf : ∀ x ∈ U, c ≤ f x) : DetHessianGE U u c :=
  fun x₀ hx₀ φ hφ hmax => (hf x₀ hx₀).trans (h x₀ hx₀ φ hφ hmax)

/-- Lemma A(d): an upper bound for `f` turns `det D²u ≤ f` into `det D²u ≤ Λ`. -/
theorem detHessianLE_of_fun {U : Set (E n)} {u f : (E n) → ℝ} {c : ℝ}
    (h : MongeAmpere.DetHessianLEFun U u f) (hf : ∀ x ∈ U, f x ≤ c) : DetHessianLE U u c :=
  fun x₀ hx₀ φ hφ hcv hmin => (h x₀ hx₀ φ hφ hcv hmin).trans (hf x₀ hx₀)

/-- `Ω ⊆ B₂` for `(Ω, u) ∈ 𝒩(δ, ε)` (from `w2p:eq:Nballs`). -/
theorem IsNearParaboloid.subset_ball_two {δ ε : ℝ} {Ω : Set (E n)} {u : (E n) → ℝ}
    (h : IsNearParaboloid δ ε Ω u) : Ω ⊆ ball 0 2 := by
  refine h.subset_ball.trans (ball_subset_ball ?_)
  have hδ : δ ≤ 1 / 4 := h.2.2.1
  rw [Real.sqrt_le_left (by norm_num)]
  linarith

/-- `(s^α)^k = (s^k)^α`. -/
theorem rpow_pow_comm' {s α : ℝ} (hs : 0 ≤ s) (k : ℕ) : (s ^ α) ^ k = (s ^ k) ^ α := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hs, ← Real.rpow_mul hs, mul_comm]

/-- `1 ≤ e^{2x} (1 - x)` and `1 + x ≤ e^{2x}` for `0 ≤ x ≤ 1/2`. -/
theorem exp_two_mul_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    1 ≤ Real.exp (2 * x) * (1 - x) ∧ 1 + x ≤ Real.exp (2 * x) := by
  have h := Real.add_one_le_exp (2 * x)
  constructor
  · nlinarith
  · linarith

/-- The geometric partial sums are at most `1/(1 - q)`. -/
theorem geom_sum_le_inv {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    ∑ j ∈ Finset.range k, q ^ j ≤ 1 / (1 - q) := by
  rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
  have := pow_nonneg hq0 k
  linarith

/-- The factor `Γ_k = exp(2 C_T δ_T Σ_{j<k} q^j)` bounding the distortion of `L_k`
(`w2p:lemI:step1`, display (Lk)). -/
noncomputable def lemIGam (CT δT q : ℝ) (k : ℕ) : ℝ :=
  Real.exp (2 * CT * δT * ∑ j ∈ Finset.range k, q ^ j)

/-- `Γ_{k+1} = Γ_k e^{2 C_T δ_T q^k}`. -/
theorem lemIGam_succ (CT δT q : ℝ) (k : ℕ) :
    lemIGam CT δT q (k + 1) = lemIGam CT δT q k * Real.exp (2 * (CT * (δT * q ^ k))) := by
  simp only [lemIGam, Finset.sum_range_succ, ← Real.exp_add]
  congr 1; ring

/-- The invariants of step `k` of Lemma I (`w2p:lemI:step1`): `(Ω_k, u_k) ∈ 𝒩(δ_k, ε_k')`,
`det D²u_k = f₀ ∘ L_k` in the viscosity sense, the distortion bounds for `L_k`,
`L_k(Ω_k) ⊆ Ω₀`, and `u_k(y) = μ^{-k}[u₀(L_k y) - Q_k(L_k y)] + |y|²/2` with
`Q_k = ℓ^{(k)} + ½ x·H_k x` (`H_k` symmetric). -/
def ExpansionStage (μ δT ET q CT : ℝ) (Ω₀ : Set (E n)) (u₀ f₀ : (E n) → ℝ) (k : ℕ)
    (Ω : Set (E n)) (u : (E n) → ℝ) (L : (E n) ≃L[ℝ] (E n)) (a : ℝ) (b : E n)
    (H : (E n) →L[ℝ] (E n)) : Prop :=
  IsNearParaboloid (δT * q ^ k) (ET * q ^ k) Ω u ∧ MongeAmpere.DetHessianGEFun Ω u
      (fun y => f₀ (L y)) ∧
    MongeAmpere.DetHessianLEFun Ω u (fun y => f₀ (L y)) ∧
    (∀ y, ‖L y‖ ^ 2 ≤ μ ^ k * lemIGam CT δT q k * ‖y‖ ^ 2) ∧
    (∀ y, μ ^ k * ‖y‖ ^ 2 ≤ lemIGam CT δT q k * ‖L y‖ ^ 2) ∧
    (∀ y ∈ Ω, L y ∈ Ω₀) ∧ (∀ v w, ⟪H v, w⟫_ℝ = ⟪v, H w⟫_ℝ) ∧
    ∀ y ∈ Ω, u y = (μ ^ k)⁻¹ * (u₀ (L y) - quadPoly a b H (L y)) + ‖y‖ ^ 2 / 2

/-- The inner product with the updated Hessian `H + c A^*(M - I)A`. -/
theorem inner_add_smul_adjoint (H M A : (E n) →L[ℝ] (E n)) (c : ℝ) (v v' : E n) :
    ⟪(H + c • (ContinuousLinearMap.adjoint A ∘L (M - 1) ∘L A)) v, v'⟫_ℝ =
      ⟪H v, v'⟫_ℝ + c * (⟪M (A v), A v'⟫_ℝ - ⟪A v, A v'⟫_ℝ) := by
  rw [add_apply, inner_add_left, smul_apply,
    real_inner_smul_left, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left, sub_apply, one_apply_eq_self, inner_sub_left]

/-- **Lemma I, Step 1, the induction step** (`w2p:lemI:step1`): from the invariants at step `k`
and the output `(Ω', u')` of Lemma T′ (with `S = M_k^{-1/2}`, `δ' ≤ δ_{k+1}`), the invariants
hold at step `k + 1` with `L_{k+1} = L_k ∘ (μ^{1/2} S)` and
`Q_{k+1}(x) = Q_k(x) + μ^k (a_k + b_k·L_k^{-1}x + ½ L_k^{-1}x·(M_k - I)L_k^{-1}x)`. -/
theorem expansionStage_succ {μ δT ET q CT δ' a₀ : ℝ} {Ω₀ : Set (E n)} {u₀ f₀ : (E n) → ℝ} {k : ℕ}
    {Ω Ω' : Set (E n)} {u u' : (E n) → ℝ} {L : (E n) ≃L[ℝ] (E n)} {a : ℝ} {b g : E n}
    {H M S : (E n) →L[ℝ] (E n)} (hst : ExpansionStage μ δT ET q CT Ω₀ u₀ f₀ k Ω u L a b H)
    (hμ0 : 0 < μ) (hET0 : 0 < ET * q ^ (k + 1)) (hET : ET * q ^ (k + 1) ≤ 1 / 2)
    (hMs : ∀ v v', ⟪M v, v'⟫_ℝ = ⟪v, M v'⟫_ℝ)
    (hquad : ∀ v, |⟪M v, v⟫_ℝ - ‖v‖ ^ 2| ≤ CT * (δT * q ^ k) * ‖v‖ ^ 2)
    (hx0 : 0 ≤ CT * (δT * q ^ k)) (hx4 : CT * (δT * q ^ k) ≤ 1 / 4)
    (hSs : ∀ v v', ⟪S v, v'⟫_ℝ = ⟪v, S v'⟫_ℝ) (hSMS : S * M * S = 1)
    (hu' : ∀ y, u' y = μ⁻¹ * (u (Real.sqrt μ • S y) - a₀ - Real.sqrt μ * ⟪g, S y⟫_ℝ))
    (hΩ'2 : Ω' ⊆ ball 0 2) (hcl' : IsNearParaboloid δ' (ET * q ^ k) Ω' u')
    (hδ' : δ' ≤ δT * q ^ (k + 1)) (hδ'4 : δT * q ^ (k + 1) ≤ 1 / 4)
    (hGE' : ∀ f : (E n) → ℝ, MongeAmpere.DetHessianGEFun Ω u f →
      MongeAmpere.DetHessianGEFun Ω' u' (fun y => f (Real.sqrt μ • S y)))
    (hLE' : ∀ f : (E n) → ℝ, MongeAmpere.DetHessianLEFun Ω u f →
      MongeAmpere.DetHessianLEFun Ω' u' (fun y => f (Real.sqrt μ • S y)))
    (hx12 : ∀ y : E n, ‖y‖ ≤ 2 → ‖Real.sqrt μ • S y‖ ≤ 1 / 2)
    (hfk : ∀ (V : Set (E n)) (L' : (E n) ≃L[ℝ] (E n)), V ⊆ ball 0 2 →
      (∀ y, ‖L' y‖ ^ 2 ≤ μ ^ (k + 1) * lemIGam CT δT q (k + 1) * ‖y‖ ^ 2) →
      (∀ y ∈ V, L' y ∈ Ω₀) → ∀ y ∈ V, |f₀ (L' y) - 1| ≤ ET * q ^ (k + 1)) :
    ∃ (L' : (E n) ≃L[ℝ] (E n)) (a' : ℝ) (b' : E n) (H' : (E n) →L[ℝ] (E n)),
      ExpansionStage μ δT ET q CT Ω₀ u₀ f₀ (k + 1) Ω' u' L' a' b' H' := by
  obtain ⟨hcl, hGE, hLE, hLup, hLlo, hmap, hHs, hform⟩ := hst
  obtain ⟨-, -, ⟨-, -, hΩB1, -⟩, -, -⟩ := isNearParaboloid_domain_inclusions hcl
  obtain ⟨h1S, h2S, hMS⟩ := lemTprime_SMS hSs hSMS
  set x := CT * (δT * q ^ k) with hx
  set r := Real.sqrt μ with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hμ0
  have hrr : r ^ 2 = μ := Real.sq_sqrt hμ0.le
  -- the new map `L_{k+1} = L_k ∘ (μ^{1/2} S)`
  set Sμ : (E n) ≃L[ℝ] (E n) := ContinuousLinearEquiv.equivOfInverse (r • S) (r⁻¹ • (M * S))
    (fun y => by
      simp only [smul_apply, mul_apply_eq_comp, map_smul, smul_smul, mul_inv_cancel₀ hr0.ne',
        one_smul, h2S])
    (fun y => by
      simp only [smul_apply, mul_apply_eq_comp, map_smul, smul_smul, inv_mul_cancel₀ hr0.ne',
        one_smul, h1S]) with hSμ
  set L' : (E n) ≃L[ℝ] (E n) := Sμ.trans L with hL'
  have hL'app : ∀ y, L' y = L (r • S y) := fun y => rfl
  set A : (E n) →L[ℝ] (E n) := (L.symm : (E n) →L[ℝ] (E n)) with hA
  have hAL : ∀ z, A (L z) = z := fun z => L.symm_apply_apply z
  set H' := H + μ ^ k • (ContinuousLinearMap.adjoint A ∘L (M - 1) ∘L A) with hH'
  have hmap' : ∀ y ∈ Ω', r • S y ∈ Ω := fun y hy =>
    hΩB1 (mem_ball_zero_iff.2 ((hx12 y (mem_ball_zero_iff.1 (hΩ'2 hy)).le).trans_lt
      (by norm_num)))
  have hexp := exp_two_mul_bounds hx0 (by linarith)
  have hSy : ∀ y, ‖S y‖ ^ 2 ≤ Real.exp (2 * x) * ‖y‖ ^ 2 := fun y => by
    have h1 : (1 - x) * ‖S y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [← hMS y]; linarith [(abs_le.1 (hquad (S y))).1]
    have h2 : 0 ≤ ‖S y‖ ^ 2 := by positivity
    calc ‖S y‖ ^ 2 ≤ Real.exp (2 * x) * (1 - x) * ‖S y‖ ^ 2 := le_mul_of_one_le_left h2 hexp.1
      _ = Real.exp (2 * x) * ((1 - x) * ‖S y‖ ^ 2) := by ring
      _ ≤ Real.exp (2 * x) * ‖y‖ ^ 2 := by gcongr
  have hySy : ∀ y, ‖y‖ ^ 2 ≤ Real.exp (2 * x) * ‖S y‖ ^ 2 := fun y => by
    have h1 : ‖y‖ ^ 2 ≤ (1 + x) * ‖S y‖ ^ 2 := by
      rw [← hMS y]; linarith [(abs_le.1 (hquad (S y))).2]
    calc ‖y‖ ^ 2 ≤ (1 + x) * ‖S y‖ ^ 2 := h1
      _ ≤ Real.exp (2 * x) * ‖S y‖ ^ 2 := by gcongr; exact hexp.2
  have hrS : ∀ y, ‖r • S y‖ ^ 2 = μ * ‖S y‖ ^ 2 := fun y => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, mul_pow, hrr]
  have hLup' : ∀ y, ‖L' y‖ ^ 2 ≤ μ ^ (k + 1) * lemIGam CT δT q (k + 1) * ‖y‖ ^ 2 := fun y => by
    rw [hL'app, lemIGam_succ, ← hx, pow_succ]
    calc ‖L (r • S y)‖ ^ 2 ≤ μ ^ k * lemIGam CT δT q k * ‖r • S y‖ ^ 2 := hLup _
      _ = μ ^ k * lemIGam CT δT q k * μ * ‖S y‖ ^ 2 := by rw [hrS]; ring
      _ ≤ μ ^ k * lemIGam CT δT q k * μ * (Real.exp (2 * x) * ‖y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hSy y) (by unfold lemIGam; positivity)
      _ = _ := by ring
  have hLlo' : ∀ y, μ ^ (k + 1) * ‖y‖ ^ 2 ≤ lemIGam CT δT q (k + 1) * ‖L' y‖ ^ 2 := fun y => by
    rw [hL'app, lemIGam_succ, ← hx, pow_succ]
    calc μ ^ k * μ * ‖y‖ ^ 2 ≤ μ ^ k * μ * (Real.exp (2 * x) * ‖S y‖ ^ 2) := by
          gcongr; exact hySy y
      _ = Real.exp (2 * x) * (μ ^ k * ‖r • S y‖ ^ 2) := by rw [hrS]; ring
      _ ≤ Real.exp (2 * x) * (lemIGam CT δT q k * ‖L (r • S y)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hLlo _) (Real.exp_pos _).le
      _ = _ := by ring
  have hmap'' : ∀ y ∈ Ω', L' y ∈ Ω₀ := fun y hy => hmap _ (hmap' y hy)
  have hf := hfk Ω' L' hΩ'2 hLup' hmap''
  refine ⟨L', a + μ ^ k * a₀, b + μ ^ k • ContinuousLinearMap.adjoint A g, H', ?_, hGE' _ hGE,
    hLE' _ hLE, hLup', hLlo', hmap'', fun v v' => ?_, fun y hy => ?_⟩
  · refine hcl'.of_le hδ' hδ'4 hET0 hET
      (detHessianGE_of_fun (hGE' _ hGE) fun y hy => ?_)
      (detHessianLE_of_fun (hLE' _ hLE) fun y hy => ?_)
    · change 1 - ET * q ^ (k + 1) ≤ f₀ (L' y)
      linarith [(abs_le.1 (hf y hy)).1]
    · change f₀ (L' y) ≤ 1 + ET * q ^ (k + 1)
      linarith [(abs_le.1 (hf y hy)).2]
  · rw [hH', inner_add_smul_adjoint, real_inner_comm _ v, inner_add_smul_adjoint, hHs,
      hMs, real_inner_comm (A v) (A v'), real_inner_comm (H v') v, real_inner_comm (A v)]
  · -- the formula for `u_{k+1}`
    set z := r • S y with hz
    have hzΩ : z ∈ Ω := hmap' y hy
    have hMz : ⟪M z, z⟫_ℝ = μ * ‖y‖ ^ 2 := by
      rw [hz, map_smul, real_inner_smul_left, real_inner_smul_right, hMS, ← hrr]; ring
    have hgz : ⟪g, z⟫_ℝ = r * ⟪g, S y⟫_ℝ := by rw [hz, real_inner_smul_right]
    have hQ : quadPoly (a + μ ^ k * a₀) (b + μ ^ k • ContinuousLinearMap.adjoint A g) H' (L z) =
        quadPoly a b H (L z) +
          μ ^ k * (a₀ + r * ⟪g, S y⟫_ℝ + (μ * ‖y‖ ^ 2 - ‖z‖ ^ 2) / 2) := by
      simp only [quadPoly]
      rw [hH', inner_add_smul_adjoint, hAL, hMz, inner_add_left, real_inner_smul_left,
        ContinuousLinearMap.adjoint_inner_left, hAL, hgz, real_inner_self_eq_norm_sq]
      ring
    rw [hu', hL'app, hQ, hform z hzΩ, pow_succ]
    have hμk0 : 0 < μ ^ k := pow_pos hμ0 k
    field_simp
    ring

/-- **Lemma I** (`w2p:lem:I`). Let `n ≥ 2` and `0 < α < 1`. There are constants `δ_T`
(of Lemma T), `E_T`, `C_Π ≥ 1` and `C_I`, depending only on `n` and `α`, such that: if
`(Ω₀, u₀) ∈ 𝒩(δ_T, 1/2)` and `u₀` is a viscosity solution of `det D²u₀ = f₀` in `Ω₀`
(`(S1)` and `(S2)` with `f₀`), where `f₀` is continuous and `|f₀(y) - 1| ≤ E₀ |y|^α` on `Ω₀`
with `E₀ (2 C_Π)^α ≤ E_T`, then there is a quadratic polynomial
`P_∞(y) = a_∞ + b_∞·y + ½ y·H_∞ y` (`H_∞` symmetric) with
`|u₀(y) - P_∞(y)| ≤ C_I |y|^{2+α}` for `|y| < 1/C_Π` and `|a_∞| + |b_∞| + ‖H_∞‖ ≤ C_I`.
In the proof, `μ = μ_T(n, α)`, `E_T = ¼ μ^{1+α/2} δ_T`, and `C_Π = exp(C_T δ_T / (1 - μ^{α/2}))`
bounds the partial products of the source. Step 1 (`w2p:lemI:step1`) is the induction below,
with `ε_k' = E_T μ^{kα/2}` in place of `ε_k`; Steps 2–3 are `lemI_limits`.
`hF7`, …, `hF9` are the public statements of (F7), (F8a), (F8b), (F8c), (F9), verbatim. Graph
dependencies: `w2p:lem:T`, `w2p:lem:Tprime`, `w2p:lem:A.b`, `w2p:lem:A.d`, `w2p:eq:Nballs`,
`w2p:def:N`, `w2p:def:visc.S1`, `w2p:def:visc.S2`. -/
theorem exists_quadratic_expansion_at_zero
    (hF7 : ∀ {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))},
      MongeAmpere.IsSmoothUniformlyConvexDomain U → ∀ {Λ : ℝ}, 0 < Λ →
      ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ ∞ g →
      ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w (closure U) ∧
        ConvexOn ℝ (closure U) w ∧ (∀ x ∈ U, (fderiv ℝ (gradient w) x).det = Λ) ∧
        (∀ x ∈ frontier U, w x = g x) ∧
        ∀ w' : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w' (closure U) →
          ConvexOn ℝ (closure U) w' → (∀ x ∈ U, (fderiv ℝ (gradient w') x).det = Λ) →
          (∀ x ∈ frontier U, w' x = g x) → EqOn w' w (closure U))
    (hF8a : ∀ {n : ℕ} [NeZero n] {M : ℝ}, 1 ≤ M →
      ∃ C : ℝ, ∀ (U : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n) → ℝ),
        MongeAmpere.IsSmoothUniformlyConvexDomain U → ContDiffOn ℝ 4 v (closure U) →
        ConvexOn ℝ (closure U) v → (∀ x ∈ U, (fderiv ℝ (gradient v) x).det = 1) →
        (∀ x ∈ frontier U, v x = 0) → (∀ x ∈ U, |v x| + ‖gradient v x‖ ≤ M) →
        ∀ x ∈ U, |v x| * ‖fderiv ℝ (gradient v) x‖ ≤ C)
    (hF8b : ∀ {n : ℕ} [NeZero n] {lam Lam : ℝ}, 0 < lam → lam ≤ Lam →
      ∃ αbar C : ℝ, 0 < αbar ∧ αbar < 1 ∧
        ∀ (F : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → ℝ)
          (v : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ),
          ConcaveOn ℝ {A | IsSelfAdjoint A} F →
          (∀ A P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n), IsSelfAdjoint A →
            P.IsPositive → lam * ‖P‖ ≤ F (A + P) - F A ∧ F (A + P) - F A ≤ Lam * ‖P‖) →
          ContDiffOn ℝ 4 v (Metric.ball 0 1) →
          (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
            F (fderiv ℝ (gradient v) x) = 0) →
          (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, |v x| ≤ M) →
          ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
            ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
              ‖fderiv ℝ (gradient v) x - fderiv ℝ (gradient v) y‖ ≤
                C * (M + |F 0|) * dist x y ^ αbar)
    (hF8c : ∀ {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}, IsOpen U →
      U.Nonempty → Convex ℝ U → Bornology.IsBounded U →
      ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn w (closure U) ∧ ConvexOn ℝ U w ∧
        MongeAmpere.IsAlexandrovMeasure U w (volume.restrict U) ∧
          (∀ x ∈ frontier U, w x = 0) ∧
        ∀ w' : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn w' (closure U) → ConvexOn ℝ U w' →
          MongeAmpere.IsAlexandrovMeasure U w' (volume.restrict U) →
            (∀ x ∈ frontier U, w' x = 0) → EqOn w' w (closure U))
    (hF9 : ∀ {n : ℕ} [NeZero n] {β θ : ℝ}, 0 < β → β < 1 → 0 < θ →
      ∃ C : ℝ, ∀ (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
        (g : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ),
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4), (a x).IsSymm) →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
          ∀ ξ : EuclideanSpace ℝ (Fin n),
            θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j ∧
              ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ θ⁻¹ * ‖ξ‖ ^ 2) →
        (∀ i j, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
          ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
            ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
              |a x i j| + |a y i j - a z i j| / dist y z ^ β ≤ θ⁻¹) →
        (∀ r : ℝ, r < 3 / 4 → ∃ C' : ℝ, MongeAmpere.HasC2AlphaBound (Metric.ball 0 r) g β C') →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
          ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) = 0) →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4), |g x| ≤ M) →
        MongeAmpere.HasC2AlphaBound (Metric.ball 0 (1 / 2)) g β (C * M))
    (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ δT ET CPi CI : ℝ, 0 < δT ∧ δT ≤ 1 / 64 ∧ 0 < ET ∧ ET ≤ 1 / 2 ∧ 1 ≤ CPi ∧ 0 < CI ∧
      ∀ (Ω₀ : Set (E n)) (u₀ f₀ : (E n) → ℝ) (E₀ : ℝ), IsNearParaboloid δT (1 / 2) Ω₀ u₀ →
        MongeAmpere.DetHessianGEFun Ω₀ u₀ f₀ → MongeAmpere.DetHessianLEFun Ω₀ u₀ f₀ →
            ContinuousOn f₀ Ω₀ →
        (∀ y ∈ Ω₀, |f₀ y - 1| ≤ E₀ * ‖y‖ ^ α) → E₀ * (2 * CPi) ^ α ≤ ET →
        ∃ (a : ℝ) (b : E n) (H : (E n) →L[ℝ] (E n)), (∀ v w, ⟪H v, w⟫_ℝ = ⟪v, H w⟫_ℝ) ∧
          (∀ y : E n, ‖y‖ < 1 / CPi →
            |u₀ y - (a + ⟪b, y⟫_ℝ + ⟪H y, y⟫_ℝ / 2)| ≤ CI * ‖y‖ ^ (2 + α)) ∧
          |a| + ‖b‖ + ‖H‖ ≤ CI := by
  obtain ⟨δT, CT, hδT0, hδT, hCT1, hCTδT, hTp⟩ :=
      rescaled_isNearParaboloid hF7 hF8a hF8b hF8c hF9 hn hα0 hα1
  obtain ⟨CP, -, hfam⟩ := exists_model_bounds hF7 hF8a hF8b hF8c hF9 hn
  obtain ⟨s, hs0, hs1, hs36, hsCT⟩ := lemI_mu (by linarith : 0 < CT) hα1
  set μ := s ^ 2 with hμ
  have hμ0 : 0 < μ := by positivity
  have hrs : Real.sqrt μ = s := by rw [hμ, Real.sqrt_sq hs0.le]
  set q := s ^ α with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hs0 α
  have hq1 : q < 1 := Real.rpow_lt_one hs0.le hs1 hα0
  have h1q : 0 < 1 - q := by linarith
  have hμ1 : μ ≤ 1 := by linarith
  set ET := 1 / 4 * μ * q * δT with hET
  have hET0 : 0 < ET := by positivity
  set CPi := Real.exp (CT * δT / (1 - q)) with hCPi
  have hCPi1 : 1 ≤ CPi := Real.one_le_exp (by positivity)
  have hCPi0 : 0 < CPi := by linarith
  have hCI0 : 0 < (1 + 76 * δT * CPi ^ 2 / (s ^ 2 * (1 - s ^ α))) * (CPi / s) ^ (2 + α) := by
    have : 0 < 1 - s ^ α := h1q
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  have hETh : ET ≤ 1 / 2 := by
    have h1 : μ * q ≤ 1 := by nlinarith
    have h2 : μ * q * δT ≤ 1 := by nlinarith [mul_nonneg hμ0.le hq0.le]
    linarith
  refine ⟨δT, ET, CPi, _, hδT0, hδT, hET0, hETh, hCPi1, hCI0, ?_⟩
  intro Ω₀ u₀ f₀ E₀ h0 hGE0 hLE0 _hf0c hf0 hE0
  -- `E₀ ≥ 0`
  have hB1 : ball (0 : E n) 1 ⊆ Ω₀ := (isNearParaboloid_domain_inclusions h0).2.2.1.2.2.1
  have hE00 : 0 ≤ E₀ := by
    obtain ⟨e, he⟩ := exists_unit_vector (n := n) (by omega)
    have hy : (1 / 2 : ℝ) • e ∈ Ω₀ := hB1 (by
      rw [mem_ball_zero_iff, norm_smul, he]; norm_num)
    have h1 := (abs_nonneg _).trans (hf0 _ hy)
    have h2 : 0 < ‖(1 / 2 : ℝ) • e‖ ^ α := by
      rw [norm_smul, he]; exact Real.rpow_pos_of_pos (by norm_num) _
    by_contra hneg
    push Not at hneg
    linarith [mul_neg_of_neg_of_pos hneg h2]
  -- the factors `Γ_k ≤ C_Π²`
  have hGamC : ∀ k, lemIGam CT δT q k ≤ CPi ^ 2 := fun k => by
    rw [lemIGam, hCPi, sq, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := geom_sum_le_inv hq0.le hq1 k
    have hc : 0 ≤ 2 * CT * δT := by positivity
    calc 2 * CT * δT * ∑ j ∈ Finset.range k, q ^ j ≤ 2 * CT * δT * (1 / (1 - q)) := by gcongr
      _ = CT * δT / (1 - q) + CT * δT / (1 - q) := by ring
  have hμk : ∀ k : ℕ, μ ^ k = (s ^ k) ^ 2 := fun k => by
    rw [hμ, ← pow_mul, ← pow_mul, mul_comm]
  have hETle : ∀ k : ℕ, ET * q ^ k ≤ 1 / 2 := fun k => by
    have : ET * q ^ k ≤ ET := mul_le_of_le_one_right hET0.le (pow_le_one₀ hq0.le hq1.le)
    linarith
  -- the bound `|f₀ ∘ L - 1| ≤ ε_k'` (Lemma A(d) input)
  have hfk : ∀ (k : ℕ) (Ω : Set (E n)) (L : (E n) ≃L[ℝ] (E n)), Ω ⊆ ball 0 2 →
      (∀ y, ‖L y‖ ^ 2 ≤ μ ^ k * lemIGam CT δT q k * ‖y‖ ^ 2) → (∀ y ∈ Ω, L y ∈ Ω₀) →
      ∀ y ∈ Ω, |f₀ (L y) - 1| ≤ ET * q ^ k := by
    intro k Ω L hΩ2 hLup hmap y hy
    have hy2 : ‖y‖ < 2 := mem_ball_zero_iff.1 (hΩ2 hy)
    have hLy : ‖L y‖ ≤ 2 * CPi * s ^ k := by
      have h1 : ‖L y‖ ^ 2 ≤ (2 * CPi * s ^ k) ^ 2 := by
        calc ‖L y‖ ^ 2 ≤ μ ^ k * lemIGam CT δT q k * ‖y‖ ^ 2 := hLup y
          _ ≤ (s ^ k) ^ 2 * CPi ^ 2 * 2 ^ 2 := by
              rw [hμk]
              exact mul_le_mul (mul_le_mul_of_nonneg_left (hGamC k) (by positivity))
                (pow_le_pow_left₀ (norm_nonneg _) hy2.le 2) (by positivity) (by positivity)
          _ = (2 * CPi * s ^ k) ^ 2 := by ring
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1
    calc |f₀ (L y) - 1| ≤ E₀ * ‖L y‖ ^ α := hf0 _ (hmap y hy)
      _ ≤ E₀ * (2 * CPi * s ^ k) ^ α := by gcongr
      _ = E₀ * (2 * CPi) ^ α * q ^ k := by
          rw [Real.mul_rpow (by positivity) (by positivity), hq, rpow_pow_comm' hs0.le]; ring
      _ ≤ ET * q ^ k := by gcongr
  -- Step 1: the sequence
  have hseq : ∀ k : ℕ, ∃ (Ω : Set (E n)) (u : (E n) → ℝ) (L : (E n) ≃L[ℝ] (E n)) (a : ℝ)
      (b : E n) (H : (E n) →L[ℝ] (E n)), ExpansionStage μ δT ET q CT Ω₀ u₀ f₀ k Ω u L a b H := by
    intro k
    induction k with
    | zero =>
      have hG0 : lemIGam CT δT q 0 = 1 := by simp [lemIGam]
      have hf : ∀ y ∈ Ω₀, |f₀ y - 1| ≤ ET := fun y hy => by
        simpa using hfk 0 Ω₀ (ContinuousLinearEquiv.refl ℝ (E n)) h0.subset_ball_two
          (fun y => by simp [hG0]) (fun y hy => hy) y hy
      refine ⟨Ω₀, u₀, ContinuousLinearEquiv.refl ℝ (E n), 0, 0, 1, ?_, hGE0, hLE0,
        fun y => by simp [hG0], fun y => by simp [hG0], fun y hy => hy, fun v w => ?_,
        fun y _ => ?_⟩
      · simp only [pow_zero, mul_one]
        exact h0.of_le le_rfl (by linarith) hET0 (by simpa using hETle 0)
          (detHessianGE_of_fun hGE0 fun y hy => by linarith [(abs_le.1 (hf y hy)).1])
          (detHessianLE_of_fun hLE0 fun y hy => by linarith [(abs_le.1 (hf y hy)).2])
      · simp
      · simp only [ContinuousLinearEquiv.refl_apply, quadPoly_zero_zero_one, pow_zero, inv_one,
          one_mul]
        ring
    | succ k ih =>
      obtain ⟨Ω, u, L, a, b, H, hst⟩ := ih
      have hcl := hst.1
      have hqk : q ^ k ≤ 1 := pow_le_one₀ hq0.le hq1.le
      have hδk : δT * q ^ k ≤ δT := mul_le_of_le_one_right hδT0.le hqk
      obtain ⟨-, -, ⟨hΩo, hΩc, hΩB1, hΩBn⟩, -, -⟩ := isNearParaboloid_domain_inclusions hcl
      have h0Ω : (0 : E n) ∈ Ω := hcl.2.2.2.2.2.2.2.2.1
      obtain ⟨⟨w, hw⟩, -⟩ := hfam Ω hΩo hΩc hΩB1 hΩBn
      obtain ⟨hTw, hT'w⟩ := hTp (δT * q ^ k) (ET * q ^ k) Ω u hcl hδk w hw
      obtain ⟨-, -, -, -, hM, -⟩ := hTw
      have hW2 : ContDiffAt ℝ 2 (fun x => 1 + w x) 0 :=
        (ContDiffAt.add contDiffAt_const (hw.2.1.contDiffAt (hΩo.mem_nhds h0Ω))).of_le
          (by norm_num)
      have hMs := hessian_inner_symm hW2
      have hx0 : 0 ≤ CT * (δT * q ^ k) := by positivity
      have hx4 : CT * (δT * q ^ k) ≤ 1 / 4 :=
        (mul_le_mul_of_nonneg_left hδk (by linarith)).trans hCTδT
      have hquad : ∀ v, |⟪fderiv ℝ (gradient fun x => 1 + w x) 0 v, v⟫_ℝ - ‖v‖ ^ 2| ≤
          CT * (δT * q ^ k) * ‖v‖ ^ 2 := fun v => by
        rw [show ⟪fderiv ℝ (gradient fun x => 1 + w x) 0 v, v⟫_ℝ - ‖v‖ ^ 2 =
            ⟪(fderiv ℝ (gradient fun x => 1 + w x) 0 - 1) v, v⟫_ℝ by
          rw [sub_apply, inner_sub_left, one_apply_eq_self, real_inner_self_eq_norm_sq]]
        refine (abs_real_inner_le_norm _ _).trans ?_
        calc ‖(fderiv ℝ (gradient fun x => 1 + w x) 0 - 1) v‖ * ‖v‖ ≤
            ‖fderiv ℝ (gradient fun x => 1 + w x) 0 - 1‖ * ‖v‖ * ‖v‖ := by
              gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ CT * (δT * q ^ k) * ‖v‖ * ‖v‖ := by gcongr
          _ = CT * (δT * q ^ k) * ‖v‖ ^ 2 := by ring
      have hMpos : ∀ v, v ≠ 0 → 0 < ⟪fderiv ℝ (gradient fun x => 1 + w x) 0 v, v⟫_ℝ :=
        fun v hv => by
          have := (abs_le.1 (hquad v)).1
          have : 0 < ‖v‖ ^ 2 := by positivity
          nlinarith
      obtain ⟨S, hSs, hSn, hSMS⟩ := exists_invSqrt hMs hMpos
      -- `δ' ≤ δ_{k+1}`
      have hδ' : 2 * (ET * q ^ k) / μ + 13 * CT * (δT * q ^ k) * μ ^ ((1 + α) / 2 / 2) ≤
          δT * q ^ (k + 1) := by
        have e1 : 2 * (ET * q ^ k) / μ = 1 / 2 * q * (δT * q ^ k) := by
          rw [hET]; field_simp; ring
        have e2 : 13 * CT * (δT * q ^ k) * μ ^ ((1 + α) / 2 / 2) ≤
            (δT * q ^ k) * (1 / 2 * q) := by
          calc 13 * CT * (δT * q ^ k) * μ ^ ((1 + α) / 2 / 2) =
              (δT * q ^ k) * (13 * CT * (s ^ 2) ^ ((1 + α) / 2 / 2)) := by rw [hμ]; ring
            _ ≤ (δT * q ^ k) * (1 / 2 * q) := by gcongr
        rw [e1, pow_succ]
        linarith
      have hδ'4 : δT * q ^ (k + 1) ≤ 1 / 4 := by
        have : δT * q ^ (k + 1) ≤ δT :=
          mul_le_of_le_one_right hδT0.le (pow_le_one₀ hq0.le hq1.le)
        linarith
      obtain ⟨hcl', hGE', hLE', hx12⟩ :=
        hT'w μ hμ0 (by linarith) (hδ'.trans hδ'4) S hSs hSn hSMS
      obtain ⟨L', a', b', H', hst'⟩ := expansionStage_succ hst hμ0
          (by positivity) (hETle (k + 1)) hMs
        hquad hx0 hx4 hSs hSMS (fun y => rfl) (sep_subset _ _) hcl' hδ' hδ'4 hGE' hLE' hx12
        (hfk (k + 1))
      exact ⟨_, _, L', a', b', H', hst'⟩
  -- Steps 2 and 3
  choose Ωs us Ls as bs Hs hgood using hseq
  have hk' : ∀ (k : ℕ) (x : E n), ‖x‖ < s ^ k / CPi →
      |u₀ x - quadPoly (as k) (bs k) (Hs k) x| ≤ δT * (s ^ 2 * s ^ α) ^ k := by
    intro k x hx
    obtain ⟨hcl, -, -, -, hLlo, -, -, hform⟩ := hgood k
    set y := (Ls k).symm x with hy
    have hLy : Ls k y = x := (Ls k).apply_symm_apply x
    have hy1 : ‖y‖ < 1 := by
      have h1 := hLlo y
      rw [hLy] at h1
      have hx2 : ‖x‖ ^ 2 < (s ^ k / CPi) ^ 2 := pow_lt_pow_left₀ hx (norm_nonneg _) two_ne_zero
      have h2 : μ ^ k * ‖y‖ ^ 2 < μ ^ k * 1 := by
        calc μ ^ k * ‖y‖ ^ 2 ≤ lemIGam CT δT q k * ‖x‖ ^ 2 := h1
          _ ≤ CPi ^ 2 * ‖x‖ ^ 2 := by gcongr; exact hGamC k
          _ < CPi ^ 2 * (s ^ k / CPi) ^ 2 := by gcongr
          _ = μ ^ k * 1 := by rw [hμk]; field_simp
      have h3 : ‖y‖ ^ 2 < 1 := lt_of_mul_lt_mul_left (by linarith) (pow_pos hμ0 k).le
      nlinarith [norm_nonneg y]
    have hyΩ : y ∈ Ωs k := (isNearParaboloid_domain_inclusions hcl).2.2.1.2.2.1
        (mem_ball_zero_iff.2 hy1)
    have hP := hcl.2.2.2.2.2.2.2.2.2.2.2.2.2.2 y (subset_closure hyΩ)
    rw [hform y hyΩ, hLy] at hP
    have hμk0 : 0 < μ ^ k := pow_pos hμ0 k
    have heq : u₀ x - quadPoly (as k) (bs k) (Hs k) x =
        μ ^ k * ((μ ^ k)⁻¹ * (u₀ x - quadPoly (as k) (bs k) (Hs k) x) + ‖y‖ ^ 2 / 2 -
          ‖y‖ ^ 2 / 2) := by field_simp; ring
    rw [heq, abs_mul, abs_of_pos hμk0]
    calc μ ^ k * |(μ ^ k)⁻¹ * (u₀ x - quadPoly (as k) (bs k) (Hs k) x) + ‖y‖ ^ 2 / 2 -
          ‖y‖ ^ 2 / 2| ≤ μ ^ k * (δT * q ^ k) := by gcongr
      _ = δT * (s ^ 2 * s ^ α) ^ k := by rw [mul_pow, hμ, hq]; ring
  have h0' : ∀ x : E n, ‖x‖ < 1 / CPi → |u₀ x - ‖x‖ ^ 2 / 2| ≤ δT := fun x hx => by
    have hx1 : ‖x‖ < 1 := hx.trans_le (by rw [div_le_one hCPi0]; exact hCPi1)
    exact h0.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x (subset_closure (hB1 (mem_ball_zero_iff.2 hx1)))
  exact lemI_limits hs0 hs1 hα0 hCPi1 hδT0.le as bs Hs (fun k => (hgood k).2.2.2.2.2.2.1) hk' h0'

end MongeAmpere

end
