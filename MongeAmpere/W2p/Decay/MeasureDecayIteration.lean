/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.W2p.Decay.DensityEstimate
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# The decay of `A_λ`: Steps 1–3

The decay lemma (`w2p:lem:decay`), Steps 1–3. With `h = h_{ρ/2}`, `b = sectExpB n` (Lemma N (e)),
`l₀ = max {1, 8n²K³/h, (4n²/h)(1 - M₁^{-b})^{-1/b}}`, `Λ_k = l₀ M₁^k`, `d_k = (ρ/2)(4n²/(Λ_k h))^b`,
`ρ₀ = ρ/2`, `ρ_{k+1} = ρ_k + d_k` and `a_k = |A_{Λ_k} ∩ Ω_{ρ_k}|`: `a_{k+1} ≤ C_d δ₂(ε) a_k`.

Step 2 (the selection of a disjoint subfamily) uses the abstract Vitali selection of Mathlib
(`Vitali.exists_disjoint_subfamily_covering_enlargement`, with `τ = 2`), which produces the
disjoint subfamily `S^{x_j}` and the property used by the source (`S^x ∩ S^{x_j} ≠ ∅` and
`t̄(x) ≤ 2 t̄(x_j)`); the subfamily is countable since the `S^{x_j}` are disjoint open sets.

## Main results

* `decay_step1` (`w2p:decay:step1`), `decay_step2` (`w2p:decay:step2`),
  `volume_setA_succ_le` (`w2p:decay:step3`).
-/

@[expose] public section

namespace MongeAmpere

/-- `l₀ = max {1, 8n²K³/h, (4n²/h)(1 - M₁^{-b})^{-1/b}}` of the decay lemma, for a given value `h`
of `h_{ρ/2}`. -/
noncomputable def decayLam₀ (CP : ℝ → ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  max (max 1 (8 * (n : ℝ) ^ 2 * cor3bK CP n ^ 3 / h))
    (4 * (n : ℝ) ^ 2 / h * (1 - decayM₁ CP n ^ (-sectExpB n)) ^ (-1 / sectExpB n))

/-- `Λ_k = l₀ M₁^k`. -/
noncomputable def decayΛ (CP : ℝ → ℝ) (n : ℕ) (h : ℝ) (k : ℕ) : ℝ :=
  decayLam₀ CP n h * decayM₁ CP n ^ k

/-- `d_k = (ρ/2)(4n²/(Λ_k h))^b`. -/
noncomputable def decayd (CP : ℝ → ℝ) (n : ℕ) (ρ h : ℝ) (k : ℕ) : ℝ :=
  ρ / 2 * (4 * (n : ℝ) ^ 2 / (decayΛ CP n h k * h)) ^ sectExpB n

/-- `ρ_k = ρ/2 + d_0 + ⋯ + d_{k-1}`. -/
noncomputable def decayρ (CP : ℝ → ℝ) (n : ℕ) (ρ h : ℝ) (k : ℕ) : ℝ :=
  ρ / 2 + ∑ i ∈ Finset.range k, decayd CP n ρ h i

end MongeAmpere

end

public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace NNReal ContDiff

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-! ### Elementary facts -/

theorem one_le_decayLam₀ (CP : ℝ → ℝ) (n : ℕ) (h : ℝ) : 1 ≤ decayLam₀ CP n h :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem le_decayLam₀ (CP : ℝ → ℝ) (n : ℕ) (h : ℝ) :
    8 * (n : ℝ) ^ 2 * cor3bK CP n ^ 3 / h ≤ decayLam₀ CP n h :=
  (le_max_right _ _).trans (le_max_left _ _)

theorem decayΛ_pos (CP : ℝ → ℝ) (n : ℕ) (h : ℝ) (k : ℕ) : 0 < decayΛ CP n h k := by
  have := one_le_decayLam₀ CP n h
  have := decayM₁_pos CP n
  unfold decayΛ; positivity

theorem decayLam₀_le_decayΛ (CP : ℝ → ℝ) (n : ℕ) (h : ℝ) (k : ℕ) :
    decayLam₀ CP n h ≤ decayΛ CP n h k := by
  unfold decayΛ
  have := one_le_decayLam₀ CP n h
  exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ (one_lt_decayM₁ CP n).le)

theorem decayΛ_succ (CP : ℝ → ℝ) (n : ℕ) (h : ℝ) (k : ℕ) :
    decayM CP n * (8 * cor3bK CP n * decayΛ CP n h k) = decayΛ CP n h (k + 1) := by
  unfold decayΛ decayM₁; ring

/-- `Σ_{i<k} d_i ≤ ρ/2` (the third term of `l₀`). -/
theorem sum_decayd_le (hn : 2 ≤ n) (CP : ℝ → ℝ) {ρ h : ℝ} (hρ : 0 < ρ) (hh : 0 < h) (k : ℕ) :
    ∑ i ∈ Finset.range k, decayd CP n ρ h i ≤ ρ / 2 := by
  have : NeZero n := ⟨by omega⟩
  set b := sectExpB n with hb
  have hb0 : 0 < b := sectExpB_pos n
  set M₁ := decayM₁ CP n with hM₁
  have hM₁1 : 1 < M₁ := one_lt_decayM₁ CP n
  set q := M₁ ^ (-b) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hM₁1 (by linarith)
  set l₀ := decayLam₀ CP n h with hl₀
  have hl₀1 : 1 ≤ l₀ := one_le_decayLam₀ CP n h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set D := (4 * (n : ℝ) ^ 2 / (l₀ * h)) ^ b with hD
  have hdi : ∀ i, decayd CP n ρ h i = ρ / 2 * D * q ^ i := by
    intro i
    unfold decayd decayΛ
    rw [← hl₀, ← hM₁, ← hb]
    have : 4 * (n : ℝ) ^ 2 / (l₀ * M₁ ^ i * h) = 4 * (n : ℝ) ^ 2 / (l₀ * h) * (M₁ ^ i)⁻¹ := by
      field_simp
    have hM0 : 0 < M₁ := by linarith
    have hMi : ((M₁ ^ i) ^ b)⁻¹ = q ^ i := by
      rw [← Real.rpow_natCast M₁ i, ← Real.rpow_mul hM0.le, hq,
        ← Real.rpow_natCast (M₁ ^ (-b)) i, ← Real.rpow_mul hM0.le, ← Real.rpow_neg hM0.le]
      congr 1; ring
    rw [this, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity), hMi,
      hD]
    ring
  -- `D ≤ 1 - q`
  have hDq : D ≤ 1 - q := by
    have h3 : 4 * (n : ℝ) ^ 2 / h * (1 - q) ^ (-1 / b) ≤ l₀ := le_max_right _ _
    have h1q : 0 < 1 - q := by linarith
    have h4 : 4 * (n : ℝ) ^ 2 / (l₀ * h) ≤ (1 - q) ^ (1 / b) := by
      rw [div_le_iff₀ (by positivity)]
      have h5 : (1 - q) ^ (1 / b) * (1 - q) ^ (-1 / b) = 1 := by
        rw [← Real.rpow_add h1q, show 1 / b + -1 / b = 0 by ring, Real.rpow_zero]
      have h6 : 4 * (n : ℝ) ^ 2 = (1 - q) ^ (1 / b) * (4 * (n : ℝ) ^ 2 / h * (1 - q) ^ (-1 / b)) * h
          := by
        rw [show (1 - q) ^ (1 / b) * (4 * (n : ℝ) ^ 2 / h * (1 - q) ^ (-1 / b)) * h =
          ((1 - q) ^ (1 / b) * (1 - q) ^ (-1 / b)) * (4 * (n : ℝ) ^ 2 / h * h) by ring, h5,
          one_mul, div_mul_cancel₀ _ hh.ne']
      rw [h6]
      have : 0 ≤ (1 - q) ^ (1 / b) := by positivity
      calc (1 - q) ^ (1 / b) * (4 * (n : ℝ) ^ 2 / h * (1 - q) ^ (-1 / b)) * h
          ≤ (1 - q) ^ (1 / b) * l₀ * h := by gcongr
        _ = (1 - q) ^ (1 / b) * (l₀ * h) := by ring
    calc D ≤ ((1 - q) ^ (1 / b)) ^ b := Real.rpow_le_rpow (by positivity) h4 hb0.le
      _ = 1 - q := by rw [← Real.rpow_mul h1q.le, one_div_mul_cancel hb0.ne', Real.rpow_one]
  have hgeo : (∑ i ∈ Finset.range k, q ^ i) * (1 - q) ≤ 1 := by
    have := geom_sum_mul q k
    have hqk : 0 ≤ q ^ k := by positivity
    nlinarith
  rw [Finset.sum_congr rfl fun i _ => hdi i, ← Finset.mul_sum]
  have hS0 : 0 ≤ ∑ i ∈ Finset.range k, q ^ i := Finset.sum_nonneg fun i _ => by positivity
  have hD0 : 0 ≤ D := by positivity
  calc ρ / 2 * D * ∑ i ∈ Finset.range k, q ^ i ≤ ρ / 2 * (1 - q) * ∑ i ∈ Finset.range k, q ^ i :=
        by gcongr
    _ = ρ / 2 * ((∑ i ∈ Finset.range k, q ^ i) * (1 - q)) := by ring
    _ ≤ ρ / 2 * 1 := by gcongr
    _ = ρ / 2 := mul_one _

theorem decayρ_bounds (hn : 2 ≤ n) (CP : ℝ → ℝ) {ρ h : ℝ} (hρ : 0 < ρ) (hh : 0 < h) (k : ℕ) :
    ρ / 2 ≤ decayρ CP n ρ h k ∧ decayρ CP n ρ h k ≤ ρ := by
  have h1 := sum_decayd_le hn CP hρ hh k
  have h0 : 0 ≤ ∑ i ∈ Finset.range k, decayd CP n ρ h i :=
    Finset.sum_nonneg fun i _ => by unfold decayd; have := decayΛ_pos CP n h i; positivity
  unfold decayρ
  constructor <;> linarith

/-! ### Step 1 -/

/-- **Decay lemma, Step 1** (`w2p:decay:step1`). Let `n ≥ 2`, `C_P` satisfy the conclusion of
Lemma M, `ρ ∈ (0, 1/2]`, `h = h_{ρ/2}` (`IsSectionScale n (ρ/2) h`), `(Ω, u)` satisfy `(H_ε)` with
`ε ≤ ε₁`, and fix `k`. Then `ρ/2 ≤ ρ_k ≤ ρ`, and with `λ = 8KΛ_k`, for every
`x ∈ 𝒜 = A_{Λ_{k+1}} ∩ Ω_{ρ_{k+1}}`: `t̄(x) ≤ 4n²/λ ≤ h/(2K³)` and
`S^x = S_{t̄(x)}(x) ⊆ A_{Λ_k} ∩ Ω_{ρ_k}`. Graph dependencies: `w2p:lem:P` (with `ρ' = ρ/2`),
`w2p:lem:N.e` (`IsSectionScale.sectionRadius_le`), `w2p:lem:D` (part (a)). -/
theorem decay_step1 (hn : 2 ≤ n) {CP : ℝ → ℝ} (hCP : IsModelFamily CP n) {ρ h : ℝ}
    (hρ : 0 < ρ) (_hρ2 : ρ ≤ 1 / 2) (hh : IsSectionScale n (ρ / 2) h) {Ω : Set (E n)}
    {u : (E n) → ℝ} {ε : ℝ} (hH : IsNearUnitSolution ε Ω u) (hε : ε ≤ cor3bε₁ CP n) (k : ℕ) :
    (ρ / 2 ≤ decayρ CP n ρ h k ∧ decayρ CP n ρ h k ≤ ρ) ∧
    ∀ x ∈ setA Ω u (decayΛ CP n h (k + 1)) ∩
        {x ∈ Ω | decayρ CP n ρ h (k + 1) < infDist x (frontier Ω)},
      stopHeight Ω u (8 * cor3bK CP n * decayΛ CP n h k) x ≤
          4 * n ^ 2 / (8 * cor3bK CP n * decayΛ CP n h k) ∧
        4 * n ^ 2 / (8 * cor3bK CP n * decayΛ CP n h k) ≤ h / (2 * cor3bK CP n ^ 3) ∧
        sectionAt Ω u x (stopHeight Ω u (8 * cor3bK CP n * decayΛ CP n h k) x) ⊆
          setA Ω u (decayΛ CP n h k) ∩
            {x ∈ Ω | decayρ CP n ρ h k < infDist x (frontier Ω)} := by
  have hS := hH.sectHyp
  have hh0 := hh.1
  have hK4 := four_le_cor3bK CP n
  have hK0 : 0 < cor3bK CP n := by linarith
  have hΛ0 := decayΛ_pos CP n h k
  have hb := decayρ_bounds hn CP hρ hh0
  refine ⟨hb k, ?_⟩
  set lam := 8 * cor3bK CP n * decayΛ CP n h k with hlamdef
  have hlam0 : 0 < lam := by positivity
  have hΛlam : decayΛ CP n h k ≤ lam := by
    rw [hlamdef]; nlinarith
  have hlam : 8 * n ^ 2 * cor3bK CP n ^ 3 / h ≤ lam :=
    ((le_decayLam₀ CP n h).trans (decayLam₀_le_decayΛ CP n h k)).trans hΛlam
  intro x hx
  have hxA : x ∈ setA Ω u lam ∩ {x ∈ Ω | ρ / 2 < infDist x (frontier Ω)} := by
    refine ⟨setA_anti hlam0 ?_ (by rw [← decayΛ_succ] at hx; exact hx.1), hx.2.1, ?_⟩
    · have := one_le_decayM CP n; nlinarith
    · linarith [(hb (k + 1)).1, hx.2.2]
  obtain ⟨ht0, ht1, ht2, -⟩ := stoppingHeight_bounds hn CP hh hlam hH hxA
  refine ⟨ht1, ht2, fun y hy => ?_⟩
  have hii := section_stoppingHeight_subset_setA hn hCP hh hlam hH hε hxA hy
  have h8 : lam / (8 * cor3bK CP n) = decayΛ CP n h k := by rw [hlamdef]; field_simp
  rw [h8] at hii
  refine ⟨hii, hii.1, ?_⟩
  -- `|y - x| ≤ R_{t̄}(x) ≤ (ρ/2)(t̄/h)^b ≤ d_k`
  set tb := stopHeight Ω u lam x
  have htbh : tb ≤ h := by
    have hK3 : (1 : ℝ) ≤ 2 * cor3bK CP n ^ 3 := by
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hK4 3]
    have : h / (2 * cor3bK CP n ^ 3) ≤ h := div_le_self hh0.le hK3
    linarith
  have hR := hh.sectionRadius_le hn (by positivity) hH hxA.2 ht0 htbh
  have hyx := norm_sub_le_sectionRadius (hS.sectionAt_isBounded x tb) hy
  have hd : ρ / 2 * (tb / h) ^ sectExpB n ≤ decayd CP n ρ h k := by
    unfold decayd
    have hb0 : 0 < sectExpB n := by have : NeZero n := ⟨by omega⟩; exact sectExpB_pos n
    have hin : tb / h ≤ 4 * (n : ℝ) ^ 2 / (decayΛ CP n h k * h) := by
      have : tb ≤ 4 * n ^ 2 / decayΛ CP n h k :=
        ht1.trans (div_le_div_of_nonneg_left (by positivity) hΛ0 hΛlam)
      rw [div_le_div_iff₀ hh0 (by positivity)]
      rw [le_div_iff₀ hΛ0] at this
      nlinarith
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg ht0.le hh0.le) hin hb0.le)
      (by positivity)
  have hdist := infDist_le_infDist_add_dist (x := x) (y := y) (s := frontier Ω)
  rw [dist_comm, dist_eq_norm] at hdist
  have hρk : decayρ CP n ρ h (k + 1) = decayρ CP n ρ h k + decayd CP n ρ h k := by
    unfold decayρ; rw [Finset.sum_range_succ]; ring
  linarith [hx.2.2]

/-! ### Step 2 -/

/-- **Decay lemma, Step 2** (`w2p:decay:step2`). In the situation of Step 1 (`λ = 8KΛ_k`,
`𝒜 = A_{Λ_{k+1}} ∩ Ω_{ρ_{k+1}}`), there is a countable `J ⊆ 𝒜` such that the sections
`S^{x_j} = S_{t̄(x_j)}(x_j)`, `x_j ∈ J`, are pairwise disjoint and
`𝒜 ⊆ ⋃_{x_j ∈ J} S_{K₁ t̄(x_j)}(x_j)`. Graph dependencies: `w2p:decay:step1`, `w2p:cor:3b`
(the engulfing consequence), `w2p:lem:N.c` (through `IsSectionScale`); `w2p:lem:N.d` is not
needed (the selection is the Vitali selection of Mathlib). -/
theorem decay_step2 (hn : 2 ≤ n) {CP : ℝ → ℝ} (hCP : IsModelFamily CP n) {ρ h : ℝ}
    (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) (hh : IsSectionScale n (ρ / 2) h) {Ω : Set (E n)}
    {u : (E n) → ℝ} {ε : ℝ} (hH : IsNearUnitSolution ε Ω u) (hε : ε ≤ cor3bε₁ CP n) (k : ℕ) :
    ∃ J ⊆ setA Ω u (decayΛ CP n h (k + 1)) ∩
        {x ∈ Ω | decayρ CP n ρ h (k + 1) < infDist x (frontier Ω)},
      J.Countable ∧
      J.PairwiseDisjoint (fun x => sectionAt Ω u x
        (stopHeight Ω u (8 * cor3bK CP n * decayΛ CP n h k) x)) ∧
      setA Ω u (decayΛ CP n h (k + 1)) ∩
          {x ∈ Ω | decayρ CP n ρ h (k + 1) < infDist x (frontier Ω)} ⊆
        ⋃ x ∈ J, sectionAt Ω u x
          (decayK₁ CP n * stopHeight Ω u (8 * cor3bK CP n * decayΛ CP n h k) x) := by
  have hS := hH.sectHyp
  have hh0 := hh.1
  have hK4 := four_le_cor3bK CP n
  set K := cor3bK CP n with hKdef
  set lam := 8 * K * decayΛ CP n h k with hlamdef
  set 𝒜 := setA Ω u (decayΛ CP n h (k + 1)) ∩
    {x ∈ Ω | decayρ CP n ρ h (k + 1) < infDist x (frontier Ω)} with h𝒜
  have hlam0 : 0 < lam := by have := decayΛ_pos CP n h k; positivity
  have hΛlam : decayΛ CP n h k ≤ lam := by
    have := decayΛ_pos CP n h k; rw [hlamdef]; nlinarith
  have hlam : 8 * n ^ 2 * K ^ 3 / h ≤ lam :=
    ((le_decayLam₀ CP n h).trans (decayLam₀_le_decayΛ CP n h k)).trans hΛlam
  have hb := decayρ_bounds hn CP hρ hh0
  have hmem : ∀ x ∈ 𝒜, x ∈ setA Ω u lam ∩ {x ∈ Ω | ρ / 2 < infDist x (frontier Ω)} := by
    intro x hx
    have hAM' : decayM CP n * lam = decayΛ CP n h (k + 1) := decayΛ_succ CP n h k
    refine ⟨setA_anti hlam0 ?_ (show x ∈ setA Ω u (decayM CP n * lam) by rw [hAM']; exact hx.1),
      hx.2.1, ?_⟩
    · have := one_le_decayM CP n; nlinarith
    · linarith [(hb (k + 1)).1, hx.2.2]
  have hfacts : ∀ x ∈ 𝒜, 0 < stopHeight Ω u lam x ∧ stopHeight Ω u lam x ≤ h / (2 * K ^ 3) :=
    fun x hx => by
      obtain ⟨h0, h1, h2, -⟩ := stoppingHeight_bounds hn CP hh hlam hH (hmem x hx)
      exact ⟨h0, h1.trans h2⟩
  set B : (E n) → Set (E n) := fun x => sectionAt Ω u x (stopHeight Ω u lam x) with hB
  obtain ⟨J, hJ𝒜, hJd, hJc⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement B 𝒜
    (fun x => stopHeight Ω u lam x) 2 one_lt_two (fun x hx => (hfacts x hx).1.le) h
    (fun x hx => (hfacts x hx).2.trans (div_le_self hh0.le
      (by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hK4 3])))
    (fun x hx => ⟨x, mem_sectionAt_self (hmem x hx).1.1 (hfacts x hx).1⟩)
  have hJcount : J.Countable := by
    refine hJd.countable_of_isOpen (fun x hx => ?_) (fun x hx => ⟨x, mem_sectionAt_self
      (hmem x (hJ𝒜 hx)).1.1 (hfacts x (hJ𝒜 hx)).1⟩)
    rw [hB]; simp only
    rw [sectionAt_eq_sectionOf]
    exact isOpen_sectionOf hS.isOpen hS.convexOn _ _
  refine ⟨J, hJ𝒜, hJcount, hJd, fun x hx => ?_⟩
  obtain ⟨x', hx'J, hne, hle⟩ := hJc x hx
  have hx'𝒜 := hJ𝒜 hx'J
  have hxm := hmem x hx
  have hx'm := hmem x' hx'𝒜
  obtain ⟨ht'0, ht'h⟩ := hfacts x' hx'𝒜
  set t' := stopHeight Ω u lam x' with ht'
  have hK0 : 0 < K := by linarith
  have h2K2 : 2 * K ^ 2 * t' ≤ h := by
    rw [le_div_iff₀ (by positivity)] at ht'h
    nlinarith
  have h2K : 2 * K * t' ≤ h := by nlinarith
  have hcl1 := (hh.2.2 Ω u ε hH x hxm.2 (2 * K * t') (by positivity) h2K).2.1
  have hcl2 := (hh.2.2 Ω u ε hH x' hx'm.2 (2 * K ^ 2 * t') (by positivity) h2K2).2.1
  have := (sections_engulf_of_isModelFamily hn hCP hS hε).2 x hxm.2.1 x' hx'm.2.1
      (stopHeight Ω u lam x) t'
    (hfacts x hx).1 hle hne hcl1 hcl2
  refine mem_biUnion hx'J ?_
  have hK₁ : decayK₁ CP n = 2 * K ^ 2 := rfl
  rw [hK₁]
  exact this

/-! ### Step 3 -/

/-- **Decay lemma, Step 3** (`w2p:decay:step3`). In the situation of Step 1, with `C_P` satisfying
the conclusion of Lemma M: `a_{k+1} ≤ C_d δ₂(ε) a_k`, `a_k = |A_{Λ_k} ∩ Ω_{ρ_k}|`; hence
`|A_{l₀ M₁^k} ∩ Ω_ρ| ≤ |B_n| (C_d δ₂(ε))^k` for every `k`. `hF3`, `hF7` are the proved (F3)(ii),
(F7), verbatim. Graph dependencies: `w2p:decay:step2`, `w2p:decay:step1`, `w2p:lem:P` (part
(iii) at each `x_j`), `w2p:lem:D` (part (b): `A_λ` is open, so measurable). -/
theorem volume_setA_succ_le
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
    (hn : 2 ≤ n) {CP : ℝ → ℝ} (hCP : IsModelFamily CP n) {ρ h : ℝ}
    (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) (hh : IsSectionScale n (ρ / 2) h) {Ω : Set (E n)}
    {u : (E n) → ℝ} {ε : ℝ} (hH : IsNearUnitSolution ε Ω u) (hε : ε ≤ cor3bε₁ CP n) :
    (∀ k : ℕ, volume (setA Ω u (decayΛ CP n h (k + 1)) ∩
        {x ∈ Ω | decayρ CP n ρ h (k + 1) < infDist x (frontier Ω)}) ≤
      ENNReal.ofReal (decayCd CP n * decayδ₂ CP n ε) *
        volume (setA Ω u (decayΛ CP n h k) ∩
          {x ∈ Ω | decayρ CP n ρ h k < infDist x (frontier Ω)})) ∧
    ∀ k : ℕ, volume (setA Ω u (decayLam₀ CP n h * decayM₁ CP n ^ k) ∩
        {x ∈ Ω | ρ < infDist x (frontier Ω)}) ≤
      volume (ball (0 : E n) n) * ENNReal.ofReal ((decayCd CP n * decayδ₂ CP n ε) ^ k) := by
  have hS := hH.sectHyp
  have hh0 := hh.1
  have hK4 := four_le_cor3bK CP n
  set c := decayCd CP n * decayδ₂ CP n ε with hc
  have hb := decayρ_bounds hn CP hρ hh0
  have hrec : ∀ k : ℕ, volume (setA Ω u (decayΛ CP n h (k + 1)) ∩
        {x ∈ Ω | decayρ CP n ρ h (k + 1) < infDist x (frontier Ω)}) ≤
      ENNReal.ofReal c * volume (setA Ω u (decayΛ CP n h k) ∩
          {x ∈ Ω | decayρ CP n ρ h k < infDist x (frontier Ω)}) := by
    intro k
    set K := cor3bK CP n with hKdef
    set lam := 8 * K * decayΛ CP n h k with hlamdef
    have hlam0 : 0 < lam := by have := decayΛ_pos CP n h k; positivity
    have hΛlam : decayΛ CP n h k ≤ lam := by
      have := decayΛ_pos CP n h k; rw [hlamdef]; nlinarith
    have hlam : 8 * n ^ 2 * K ^ 3 / h ≤ lam :=
      ((le_decayLam₀ CP n h).trans (decayLam₀_le_decayΛ CP n h k)).trans hΛlam
    set 𝒜 := setA Ω u (decayΛ CP n h (k + 1)) ∩
      {x ∈ Ω | decayρ CP n ρ h (k + 1) < infDist x (frontier Ω)} with h𝒜
    have hmem : ∀ x ∈ 𝒜, x ∈ setA Ω u lam ∩ {x ∈ Ω | ρ / 2 < infDist x (frontier Ω)} := by
      intro x hx
      have hAM' : decayM CP n * lam = decayΛ CP n h (k + 1) := decayΛ_succ CP n h k
      refine ⟨setA_anti hlam0 ?_ (show x ∈ setA Ω u (decayM CP n * lam) by rw [hAM']; exact hx.1),
      hx.2.1, ?_⟩
      · have := one_le_decayM CP n; nlinarith
      · linarith [(hb (k + 1)).1, hx.2.2]
    obtain ⟨J, hJ𝒜, hJc, hJd, hcov⟩ := decay_step2 hn hCP hρ hρ2 hh hH hε k
    have hst1 := (decay_step1 hn hCP hρ hρ2 hh hH hε k).2
    set B : (E n) → Set (E n) := fun x => sectionAt Ω u x (stopHeight Ω u lam x) with hB
    have hAM : decayM CP n * lam = decayΛ CP n h (k + 1) := decayΛ_succ CP n h k
    -- the cover by `S_{K₁ t̄}(x_j) ∩ A_{Mλ}`
    have hcov' : 𝒜 ⊆ ⋃ x ∈ J, (sectionAt Ω u x (decayK₁ CP n * stopHeight Ω u lam x) ∩
        setA Ω u (decayM CP n * lam)) := by
      intro y hy
      obtain ⟨x, hxJ, hyx⟩ := mem_iUnion₂.1 (hcov hy)
      exact mem_iUnion₂.2 ⟨x, hxJ, hyx, by rw [hAM]; exact hy.1⟩
    have hmeas : ∀ x ∈ J, MeasurableSet (B x) := fun x _ => by
      rw [hB]; simp only
      rw [sectionAt_eq_sectionOf]
      exact (isOpen_sectionOf hS.isOpen hS.convexOn _ _).measurableSet
    have hunion : (⋃ x ∈ J, B x) ⊆ setA Ω u (decayΛ CP n h k) ∩
        {x ∈ Ω | decayρ CP n ρ h k < infDist x (frontier Ω)} := by
      refine iUnion₂_subset fun x hx => ?_
      exact (hst1 x (hJ𝒜 hx)).2.2
    calc volume 𝒜 ≤ volume (⋃ x ∈ J, (sectionAt Ω u x (decayK₁ CP n * stopHeight Ω u lam x) ∩
          setA Ω u (decayM CP n * lam))) := measure_mono hcov'
      _ ≤ ∑' x : J, volume (sectionAt Ω u x (decayK₁ CP n * stopHeight Ω u lam x) ∩
          setA Ω u (decayM CP n * lam)) := measure_biUnion_le volume hJc _
      _ ≤ ∑' x : J, ENNReal.ofReal c * volume (B x) := by
          refine tsum_le_tsum fun x => ?_
          exact (volume_section_inter_setA_le_of_isModelFamily hF3 hF7 hn hCP hh hlam hH hε
              (hmem x (hJ𝒜 x.2))).2.2.2.2.2
      _ = ENNReal.ofReal c * volume (⋃ x ∈ J, B x) := by
          rw [ENNReal.tsum_mul_left, measure_biUnion hJc hJd hmeas]
      _ ≤ ENNReal.ofReal c * volume (setA Ω u (decayΛ CP n h k) ∩
          {x ∈ Ω | decayρ CP n ρ h k < infDist x (frontier Ω)}) := by
          gcongr
  refine ⟨hrec, fun k => ?_⟩
  -- `a_k ≤ |B_n| c^k`
  have hak : ∀ k : ℕ, volume (setA Ω u (decayΛ CP n h k) ∩
      {x ∈ Ω | decayρ CP n ρ h k < infDist x (frontier Ω)}) ≤
      volume (ball (0 : E n) n) * ENNReal.ofReal c ^ k := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, mul_one]
      exact measure_mono fun x hx => hS.subset_ball hx.1.1
    | succ k ih =>
      calc _ ≤ ENNReal.ofReal c * volume (setA Ω u (decayΛ CP n h k) ∩
            {x ∈ Ω | decayρ CP n ρ h k < infDist x (frontier Ω)}) := hrec k
        _ ≤ ENNReal.ofReal c * (volume (ball (0 : E n) n) * ENNReal.ofReal c ^ k) := by gcongr
        _ = _ := by ring
  have hc0 : 0 ≤ c := by
    have : NeZero n := ⟨by omega⟩
    rw [hc]
    have := unifConvConst_pos (n := n) (hCP.1 (sectRho₂ n) (sectRho₂_pos n))
    unfold decayCd decayδ₂ lem6Const
    have hK₁ := decayK₁_pos CP n
    have : 0 < sectM₂ n := sectM₂_pos (by omega)
    have := sectM₁_pos n
    positivity
  rw [ENNReal.ofReal_pow hc0]
  refine le_trans (measure_mono ?_) (hak k)
  rintro x ⟨hxA, hxΩ, hxd⟩
  exact ⟨hxA, hxΩ, lt_of_le_of_lt (hb k).2 hxd⟩

end MongeAmpere

end
