/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.W2p.Decay.MeasureDecay
public import MongeAmpere.W2p.Decay.UpperParaboloid
public import MongeAmpere.W2p.InnerParallelSet

/-!
# Theorem 1(a), Steps 1–2: the opening function and its `L^q` bound

Steps 1 and 2 of the proof of Theorem 1(a) (`w2p:thm1a:step1`, `w2p:thm1a:step2`).

Let `p = 2γ_n q + 1`, `ε(n, q) = ε₃(n, p)`, `Λ_k = λ₀ M₁^k` and `s_k = C_U Λ_k^{2γ_n}`. The
source takes `Θ(x) = sup_{0<|z|<ρ/2} (u(x+z) - ℓ_x(x+z))/|z|²` and shows, by Lemma U,
`{Θ > s_k} ⊆ A_{Λ_k}`. We use instead the step function
`Θ(x) = inf {s_k : x ∈ D_{Λ_k}}` (`= ∞` if `x` lies in no `D_{Λ_k}`), which dominates the source's
`Θ` pointwise on `Ω_ρ` by Lemma U and is measurable because each `D_λ` is relatively closed in `Ω`
(Lemma D(b)); Step 2's level-set computation then applies to it verbatim. Lemma W only needs some
measurable `Θ ∈ L^q` with the paraboloid bound, so this is a harmless simplification.

## Main results

* `openingFunction`: the step function `Θ`.
* `openingFunction_measurable_and_taylor_bound`: `Θ` is measurable and dominates the opening of `u`
  on `Ω_ρ`.
* `lintegral_openingFunction_rpow_le`: `∫_{Ω_ρ} Θ^q ≤ |B_n| (s_0^q + C' Σ M₁^{-k})`.
* `exists_opening_bound`: Steps 1–2 packaged, with `ε₀ ≤ 1/2` depending only on `n, q` and the
  bound depending only on `n, q, ρ`.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric

variable {n : ℕ}

open Classical in
/-- The step function of Theorem 1(a), Step 1: `Θ(x) = inf {s_k : x ∈ D_{Λ_k}}`, with
`Λ_k = lam₀ M₁^k`, `s_k = C_U Λ_k^{2γ}`. -/
noncomputable def openingFunction (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (lam₀ M₁ CU γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ENNReal :=
  ⨅ k : ℕ, if x ∈ setD Ω u (lam₀ * M₁ ^ k) then
    ENNReal.ofReal (CU * (lam₀ * M₁ ^ k) ^ (2 * γ)) else ⊤

end MongeAmpere

end

public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal ContDiff

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- `D_λ` is measurable: it is relatively closed in the open set `Ω` (Lemma D(b)). -/
theorem measurableSet_setD {ε : ℝ} {Ω : Set (E n)} {u : (E n) → ℝ} (hH : IsNearUnitSolution ε Ω u)
    (lam : ℝ) : MeasurableSet (setD Ω u lam) := by
  have h1 : setD Ω u lam = closure (setD Ω u lam) ∩ Ω :=
    Subset.antisymm (fun x hx => ⟨subset_closure hx, hx.1⟩)
        ((setD_mono_closed_and_mem_iff hH).2.1 lam).1
  rw [h1]
  exact isClosed_closure.measurableSet.inter hH.2.2.2.1.measurableSet

/-- `Dv(x) z = ∇v(x) · z`. -/
theorem fderiv_eq_inner_gradient_apply (v : (E n) → ℝ) (x z : E n) :
    fderiv ℝ v x z = ⟪gradient v x, z⟫ := by
  rw [gradient, InnerProductSpace.toDual_symm_apply]

theorem upperParaboloidConst_pos (n : ℕ) (h : ℝ) : 0 < upperParaboloidConst n h := by
  have hC := holderBarrierConst_pos n (betaN_pos n) (betaN_lt_one n)
  unfold upperParaboloidConst
  exact mul_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) (Real.rpow_pos_of_pos (by positivity) _)

/-- **Theorem 1(a), Step 1** (`w2p:thm1a:step1`): `Θ` is measurable and, for `x ∈ Ω_ρ` and
`|z| < ρ/2`, `|u(x + z) - u(x) - Du(x) z| ≤ Θ(x) |z|²`. This is Lemma U at the levels
`Λ_k ≥ 1` (`D_{Λ_k} ∩ Ω_ρ` is where `Θ ≤ s_k`). Graph dependencies: `w2p:lem:U`, `w2p:def:D`,
`w2p:lem:N.a` (through Lemma U and Lemma D). -/
theorem openingFunction_measurable_and_taylor_bound (hn : 2 ≤ n) {ρ h : ℝ} (hρ : 0 < ρ)
    (hρ2 : ρ ≤ 1 / 2)
    (hh : IsSectionScale n ρ h) {lam₀ M₁ : ℝ} (hlam₀ : 1 ≤ lam₀) (hM₁ : 1 ≤ M₁)
    {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ} (hH : IsNearUnitSolution ε Ω u) :
    Measurable (openingFunction Ω u lam₀ M₁ (upperParaboloidConst n h) (1 / betaN n - 1 / 2)) ∧
    ∀ x ∈ {x ∈ Ω | ρ < infDist x (frontier Ω)}, ∀ z : E n, ‖z‖ < ρ / 2 →
      ENNReal.ofReal |u (x + z) - u x - fderiv ℝ u x z| ≤
        openingFunction Ω u lam₀ M₁ (upperParaboloidConst n h) (1 / betaN n - 1 / 2) x *
          ENNReal.ofReal (‖z‖ ^ 2) := by
  refine ⟨Measurable.iInf fun k => Measurable.ite (measurableSet_setD hH _) measurable_const
    measurable_const, fun x hx z hz => ?_⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  have hc0 : ENNReal.ofReal (‖z‖ ^ 2) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  unfold openingFunction
  rw [ENNReal.iInf_mul_of_ne hc0 ENNReal.ofReal_ne_top]
  refine le_iInf fun k => ?_
  split_ifs with hk
  · have hlam : 1 ≤ lam₀ * M₁ ^ k := one_le_mul_of_one_le_of_one_le hlam₀ (one_le_pow₀ hM₁)
    obtain ⟨h0, h1⟩ := sub_support_le_upperParaboloidConst_mul hn hρ hρ2 hh hlam hH ⟨hk, hx⟩ z hz
    rw [add_sub_cancel_left] at h0 h1
    rw [fderiv_eq_inner_gradient_apply, show u (x + z) - u x - ⟪gradient u x, z⟫ =
      u (x + z) - (u x + ⟪gradient u x, z⟫) by ring, abs_of_nonneg h0,
      ← ENNReal.ofReal_mul (by
        have := upperParaboloidConst_pos n h
        positivity)]
    exact ENNReal.ofReal_le_ofReal h1
  · rw [ENNReal.top_mul hc0]
    exact le_top

/-- The level-set decomposition of Step 2, pointwise: on `Ω`,
`Θ^q ≤ s_0^q + Σ_k s_{k+1}^q 1_{A_{Λ_k}}`. -/
theorem thm1aTheta_rpow_le {Ω : Set (E n)} {u : (E n) → ℝ} {lam₀ M₁ CU γ q : ℝ} (hq : 0 < q)
    (hCU : 0 < CU) (hlam₀ : 1 ≤ lam₀) (hM₁ : 1 ≤ M₁) (hγ : 0 ≤ γ) {x : E n} (hx : x ∈ Ω) :
    openingFunction Ω u lam₀ M₁ CU γ x ^ q ≤
      ENNReal.ofReal (CU * lam₀ ^ (2 * γ)) ^ q +
        ∑' k : ℕ, (setA Ω u (lam₀ * M₁ ^ k)).indicator
          (fun _ => ENNReal.ofReal (CU * (lam₀ * M₁ ^ (k + 1)) ^ (2 * γ)) ^ q) x := by
  classical
  set s : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (CU * (lam₀ * M₁ ^ k) ^ (2 * γ)) with hs
  have hle : ∀ k, x ∈ setD Ω u (lam₀ * M₁ ^ k) → openingFunction Ω u lam₀ M₁ CU γ x ≤ s k :=
    fun k hk => iInf_le_of_le k (by simp [hk, hs])
  by_cases h0 : x ∈ setD Ω u (lam₀ * M₁ ^ 0)
  · refine le_trans ?_ le_self_add
    have := hle 0 h0
    simp only [hs, pow_zero, mul_one] at this
    exact ENNReal.rpow_le_rpow this hq.le
  by_cases hex : ∃ k, x ∈ setD Ω u (lam₀ * M₁ ^ k)
  · set k := Nat.find hex with hk
    have hkD : x ∈ setD Ω u (lam₀ * M₁ ^ k) := Nat.find_spec hex
    obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := by
      rcases Nat.exists_eq_succ_of_ne_zero (fun h => h0 (by rw [← h]; exact hkD)) with ⟨j, hj⟩
      exact ⟨j, hj⟩
    have hjA : x ∈ setA Ω u (lam₀ * M₁ ^ j) :=
      ⟨hx, Nat.find_min hex (by omega : j < k)⟩
    refine le_trans ?_ le_add_self
    refine le_trans ?_ (le_tsum _ j)
    rw [indicator_of_mem hjA]
    have := hle k hkD
    rw [hj] at this
    exact ENNReal.rpow_le_rpow this hq.le
  · push Not at hex
    have hpos : ∀ k : ℕ, ENNReal.ofReal CU ^ q ≤
        (setA Ω u (lam₀ * M₁ ^ k)).indicator
          (fun _ => ENNReal.ofReal (CU * (lam₀ * M₁ ^ (k + 1)) ^ (2 * γ)) ^ q) x := by
      intro k
      rw [indicator_of_mem (show x ∈ setA Ω u (lam₀ * M₁ ^ k) from ⟨hx, hex k⟩)]
      refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hq.le
      refine le_mul_of_one_le_right hCU.le (Real.one_le_rpow ?_ (by positivity))
      exact one_le_mul_of_one_le_of_one_le hlam₀ (one_le_pow₀ hM₁)
    have htop : ∑' k : ℕ, (setA Ω u (lam₀ * M₁ ^ k)).indicator
        (fun _ => ENNReal.ofReal (CU * (lam₀ * M₁ ^ (k + 1)) ^ (2 * γ)) ^ q) x = ⊤ := by
      refine top_le_iff.1 (le_trans ?_ (tsum_le_tsum hpos))
      rw [ENNReal.tsum_const_eq_top_of_ne_zero]
      exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hCU) ENNReal.ofReal_ne_top).ne'
    rw [htop, add_top]
    exact le_top

/-- The real identity behind Step 2: `s_{k+1}^q M₁^{-pk} = (C_U λ₀^{2γ})^q M₁^{2γq} M₁^{-k}` for
`p = 2γq + 1`. -/
theorem thm1a_term_eq {lam₀ M₁ CU γ q p : ℝ} (hCU : 0 ≤ CU) (hlam₀ : 0 ≤ lam₀) (hM₁ : 0 < M₁)
    (hp : p = 2 * γ * q + 1) (k : ℕ) :
    (CU * (lam₀ * M₁ ^ (k + 1)) ^ (2 * γ)) ^ q * M₁ ^ (-(p * k)) =
      (CU * lam₀ ^ (2 * γ)) ^ q * M₁ ^ (2 * γ * q) * (M₁⁻¹) ^ k := by
  have h1 : (lam₀ * M₁ ^ (k + 1)) ^ (2 * γ) = lam₀ ^ (2 * γ) * M₁ ^ (((k : ℝ) + 1) * (2 * γ)) := by
    rw [Real.mul_rpow hlam₀ (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hM₁.le]
    push_cast; rfl
  have h2 : (CU * (lam₀ ^ (2 * γ) * M₁ ^ (((k : ℝ) + 1) * (2 * γ)))) ^ q =
      (CU * lam₀ ^ (2 * γ)) ^ q * M₁ ^ (((k : ℝ) + 1) * (2 * γ) * q) := by
    rw [← mul_assoc, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hM₁.le]
  rw [h1, h2, mul_assoc, ← Real.rpow_add hM₁]
  conv_rhs => rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hM₁.le, mul_assoc,
    ← Real.rpow_add hM₁]
  rw [hp]
  congr 2
  ring

/-- **Theorem 1(a), Step 2** (`w2p:thm1a:step2`): from the decay lemma's particular case
`|A_{Λ_k} ∩ V| ≤ |B_n| M₁^{-pk}` (`p = 2γq + 1`) and `|V| ≤ |B_n|`,
`∫_V Θ^q ≤ |B_n| (C_U λ₀^{2γ})^q (1 + M₁^{2γq} (1 - M₁^{-1})^{-1})`. Graph dependencies:
`w2p:thm1a:step1` (the definition of `Θ`), `w2p:lem:decay` (as the hypothesis `hdec`). -/
theorem lintegral_openingFunction_rpow_le {ε : ℝ} {Ω : Set (E n)} {u : (E n) → ℝ}
    (hH : IsNearUnitSolution ε Ω u)
    {V : Set (E n)} (hVΩ : V ⊆ Ω) (hVm : MeasurableSet V)
    (hV : volume V ≤ volume (ball (0 : E n) n)) {lam₀ M₁ CU γ q p : ℝ} (hq : 0 < q)
    (hp : p = 2 * γ * q + 1) (hCU : 0 < CU) (hlam₀ : 1 ≤ lam₀) (hM₁ : 1 < M₁) (hγ : 0 ≤ γ)
    (hdec : ∀ k : ℕ, volume (setA Ω u (lam₀ * M₁ ^ k) ∩ V) ≤
      volume (ball (0 : E n) n) * ENNReal.ofReal (M₁ ^ (-(p * k)))) :
    ∫⁻ x in V, openingFunction Ω u lam₀ M₁ CU γ x ^ q ≤
      volume (ball (0 : E n) n) * ENNReal.ofReal ((CU * lam₀ ^ (2 * γ)) ^ q *
        (1 + M₁ ^ (2 * γ * q) * (1 - M₁⁻¹)⁻¹)) := by
  set B := volume (ball (0 : E n) n) with hB
  set a := (CU * lam₀ ^ (2 * γ)) ^ q with ha
  have ha0 : 0 ≤ a := by positivity
  set c₁ := a * M₁ ^ (2 * γ * q) with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hr0 : 0 ≤ M₁⁻¹ := by positivity
  have hr1 : M₁⁻¹ < 1 := inv_lt_one_of_one_lt₀ hM₁
  have hAm : ∀ k : ℕ, MeasurableSet (setA Ω u (lam₀ * M₁ ^ k)) :=
    fun k => ((setD_mono_closed_and_mem_iff hH).2.1 _).2.measurableSet
  have hpt : ∀ x ∈ V, openingFunction Ω u lam₀ M₁ CU γ x ^ q ≤
      ENNReal.ofReal (CU * lam₀ ^ (2 * γ)) ^ q +
        ∑' k : ℕ, (setA Ω u (lam₀ * M₁ ^ k)).indicator
          (fun _ => ENNReal.ofReal (CU * (lam₀ * M₁ ^ (k + 1)) ^ (2 * γ)) ^ q) x :=
    fun x hx => thm1aTheta_rpow_le hq hCU hlam₀ hM₁.le hγ (hVΩ hx)
  have hterm : ∀ k : ℕ, ENNReal.ofReal (CU * (lam₀ * M₁ ^ (k + 1)) ^ (2 * γ)) ^ q *
      volume (setA Ω u (lam₀ * M₁ ^ k) ∩ V) ≤ B * ENNReal.ofReal (c₁ * (M₁⁻¹) ^ k) := by
    intro k
    calc ENNReal.ofReal (CU * (lam₀ * M₁ ^ (k + 1)) ^ (2 * γ)) ^ q *
          volume (setA Ω u (lam₀ * M₁ ^ k) ∩ V)
        ≤ ENNReal.ofReal (CU * (lam₀ * M₁ ^ (k + 1)) ^ (2 * γ)) ^ q *
          (B * ENNReal.ofReal (M₁ ^ (-(p * k)))) := mul_le_mul_right (hdec k) _
      _ = B * ENNReal.ofReal ((CU * (lam₀ * M₁ ^ (k + 1)) ^ (2 * γ)) ^ q *
          M₁ ^ (-(p * k))) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le,
          ENNReal.ofReal_mul (by positivity)]
        ring
      _ = B * ENNReal.ofReal (c₁ * (M₁⁻¹) ^ k) := by
        rw [thm1a_term_eq hCU.le (by linarith) (by linarith) hp k]
  have hsum : Summable fun k : ℕ => c₁ * (M₁⁻¹) ^ k :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left c₁
  calc ∫⁻ x in V, openingFunction Ω u lam₀ M₁ CU γ x ^ q
      ≤ ∫⁻ x in V, (ENNReal.ofReal (CU * lam₀ ^ (2 * γ)) ^ q +
          ∑' k : ℕ, (setA Ω u (lam₀ * M₁ ^ k)).indicator
            (fun _ => ENNReal.ofReal (CU * (lam₀ * M₁ ^ (k + 1)) ^ (2 * γ)) ^ q) x) :=
        setLIntegral_mono' hVm hpt
    _ = ENNReal.ofReal (CU * lam₀ ^ (2 * γ)) ^ q * volume V +
          ∑' k : ℕ, ENNReal.ofReal (CU * (lam₀ * M₁ ^ (k + 1)) ^ (2 * γ)) ^ q *
            volume (setA Ω u (lam₀ * M₁ ^ k) ∩ V) := by
        rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
          lintegral_tsum fun k => (measurable_const.indicator (hAm k)).aemeasurable]
        congr 1
        refine tsum_congr fun k => ?_
        rw [lintegral_indicator_const (hAm k), Measure.restrict_apply (hAm k)]
    _ ≤ ENNReal.ofReal a * B + ∑' k : ℕ, B * ENNReal.ofReal (c₁ * (M₁⁻¹) ^ k) := by
        refine add_le_add ?_ (tsum_le_tsum hterm)
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le]
        exact mul_le_mul_right hV _
    _ = B * ENNReal.ofReal (a * (1 + M₁ ^ (2 * γ * q) * (1 - M₁⁻¹)⁻¹)) := by
        rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg
          (fun k => by positivity) hsum, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1,
          mul_comm (ENNReal.ofReal a), ← mul_add, ← ENNReal.ofReal_add ha0 (by
            have : 0 < 1 - M₁⁻¹ := by linarith
            positivity)]
        congr 2
        rw [hc₁]
        ring

/-- `ε₃(n, p) > 0`. -/
theorem decayε₃_pos (hn : 2 ≤ n) {CP : ℝ → ℝ} (hCP : IsModelFamily CP n) {p : ℝ} :
    0 < decayε₃ CP n p := by
  have : NeZero n := ⟨by omega⟩
  have hC₆0 : 0 < lem6Const CP n (sectRho₂ n) := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    unfold lem6Const; positivity
  have hCd0 : 0 < decayCd CP n := by
    have hK₁ := decayK₁_pos CP n
    have := cor3bK_pos CP n
    have : 0 < sectM₂ n := sectM₂_pos (by omega)
    have := sectM₁_pos n
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    unfold decayCd; positivity
  have hM := decayM₁_pos CP n
  unfold decayε₃
  exact lt_min (cor3bε₁_pos hn hCP) (by positivity)

/-- **Theorem 1(a), Steps 1–2** (`w2p:thm1a:step1`, `w2p:thm1a:step2`), packaged. For `n ≥ 2`,
`1 < q < ∞` and the model family `C_P` of Lemma M, there is `ε₀ = min {ε₃(n, 2γ_n q + 1), 1/2}`
such that for every `ρ ∈ (0, 1/2]` there is `K = K(n, q, ρ) < ∞` with: if `(Ω, u)` satisfies
`(H_ε)` with `ε ≤ ε₀`, there is a measurable `Θ` with `∫_{Ω_ρ} Θ^q ≤ K` and
`|u(x + z) - u(x) - Du(x) z| ≤ Θ(x) |z|²` for `x ∈ Ω_ρ`, `|z| < ρ/2`. `hF3`, `hF7` are the
proved (F3)(ii), (F7), verbatim (consumed by the decay lemma). Graph dependencies:
`w2p:thm1a:step1`, `w2p:thm1a:step2` (with `w2p:lem:U`, `w2p:lem:decay`, `w2p:lem:N.c`). -/
theorem exists_opening_bound
    (hF3 : ∀ {n : ℕ} {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ≥0},
      LipschitzWith L Φ → ∀ {F : Set (EuclideanSpace ℝ (Fin n))}, NullMeasurableSet F volume →
        NullMeasurableSet (Φ '' F) volume ∧
          volume (Φ '' F) ≤ ∫⁻ q in F, ENNReal.ofReal |(fderiv ℝ Φ q).det|)
    (hF7 : ∀ {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))},
      MongeAmpere.IsSmoothUniformlyConvexDomain U → ∀ {Λ : ℝ}, 0 < Λ →
      ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ ∞ g →
      ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w (closure U) ∧
        ConvexOn ℝ (closure U) w ∧ (∀ x ∈ U, (fderiv ℝ (gradient w) x).det = Λ) ∧
        (∀ x ∈ frontier U, w x = g x) ∧
        ∀ w' : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w' (closure U) →
          ConvexOn ℝ (closure U) w' → (∀ x ∈ U, (fderiv ℝ (gradient w') x).det = Λ) →
          (∀ x ∈ frontier U, w' x = g x) → EqOn w' w (closure U))
    (hn : 2 ≤ n) {CP : ℝ → ℝ} (hCP : IsModelFamily CP n) {q : ℝ} (hq : 1 < q) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
      ∀ (Ω : Set (E n)) (u : (E n) → ℝ) (ε : ℝ), IsNearUnitSolution ε Ω u → ε ≤ ε₀ →
        ∃ Θ : (E n) → ℝ≥0∞, Measurable Θ ∧
          ∫⁻ x in {x ∈ Ω | ρ < infDist x (frontier Ω)}, Θ x ^ q ≤ K ∧
          ∀ x ∈ {x ∈ Ω | ρ < infDist x (frontier Ω)}, ∀ z : E n, ‖z‖ < ρ / 2 →
            ENNReal.ofReal |u (x + z) - u x - fderiv ℝ u x z| ≤
              Θ x * ENNReal.ofReal (‖z‖ ^ 2) := by
  set γ : ℝ := 1 / betaN n - 1 / 2 with hγdef
  have hγ : 0 ≤ γ := by
    have h1 : 1 < 1 / betaN n := by
      rw [lt_div_iff₀ (betaN_pos n), one_mul]; exact betaN_lt_one n
    rw [hγdef]; linarith
  have hq0 : 0 < q := by linarith
  set p : ℝ := 2 * γ * q + 1 with hpdef
  have hp0 : 0 < p := by positivity
  refine ⟨min (decayε₃ CP n p) (1 / 2), lt_min (decayε₃_pos hn hCP) (by norm_num),
    min_le_right _ _, fun ρ hρ hρ2 => ?_⟩
  obtain ⟨h, hh⟩ := exists_isSectionScale hn (by positivity : 0 < ρ / 2) (by linarith)
  obtain ⟨h', hh'⟩ := exists_isSectionScale hn hρ hρ2
  set lam₀ := decayLam₀ CP n h with hlam₀
  set M₁ := decayM₁ CP n with hM₁
  set CU := upperParaboloidConst n h' with hCU
  refine ⟨volume (ball (0 : E n) n) * ENNReal.ofReal ((CU * lam₀ ^ (2 * γ)) ^ q *
    (1 + M₁ ^ (2 * γ * q) * (1 - M₁⁻¹)⁻¹)),
    ENNReal.mul_ne_top measure_ball_lt_top.ne ENNReal.ofReal_ne_top,
    fun Ω u ε hH hε => ?_⟩
  obtain ⟨hstep1m, hstep1⟩ := openingFunction_measurable_and_taylor_bound hn hρ hρ2 hh'
      (one_le_decayLam₀ CP n h)
    (one_lt_decayM₁ CP n).le hH
  refine ⟨_, hstep1m, ?_, hstep1⟩
  have hVΩ : {x ∈ Ω | ρ < infDist x (frontier Ω)} ⊆ Ω := fun x hx => hx.1
  exact lintegral_openingFunction_rpow_le hH hVΩ (isOpen_innerParallel hH.2.2.2.1 ρ).measurableSet
    (measure_mono (hVΩ.trans hH.2.2.2.2.2.2.1)) hq0 rfl (upperParaboloidConst_pos n h')
    (one_le_decayLam₀ CP n h) (one_lt_decayM₁ CP n) hγ
    (volume_setA_le_rpow_neg hF3 hF7 hn hCP hρ hρ2 hh hH hp0 (hε.trans (min_le_left _ _))).1

end MongeAmpere

end
