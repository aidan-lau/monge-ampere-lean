/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Compactness tools for Corollary 2(b)

Two analytic tools used in the proof of Corollary 2(b) (`cor2:b`).

## Main results

* `MongeAmpere.exists_subseq_tendstoUniformlyOn`: the Arzelà–Ascoli and diagonal argument of
  `cor2b:step2`. A sequence of real functions which, on every compact subset `F` of an open set
  `D` of a proper metric space, is eventually uniformly bounded and uniformly Lipschitz, has a
  subsequence converging uniformly on every compact subset of `D`. The functions need not be
  defined, bounded or continuous on `F` for the first finitely many indices (which depend on
  `F`); this is the situation of `cor2b:step2`, where the domains `Ω_k` vary with `k`.
* `MongeAmpere.exists_pos_lt_mul_rpow_add_lt`: the choice of a small parameter `t` with
  `C (t ^ (1/2) + t ^ (1/n)) + B t < ε` (`cor2b:step1`, choice of `d₀`; `cor2b:step4`,
  `t ↓ 0`).
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology TopologicalSpace
open scoped NNReal

/-- **Arzelà–Ascoli with a diagonal argument** (`cor2b:step2`). Let `D` be an open subset of a
proper metric space and `w k` real functions such that for every compact `F ⊆ D` there is a
constant `Λ` with `w k` `Λ`-Lipschitz on `F` and `|w k| ≤ C` on `F` for all large `k`. Then a
subsequence of `w` converges uniformly on every compact subset of `D`. -/
theorem exists_subseq_tendstoUniformlyOn {E : Type*} [MetricSpace E] [ProperSpace E]
    [Nonempty E] {D : Set E} (hD : IsOpen D) {w : ℕ → E → ℝ} {C : ℝ}
    (h : ∀ F ⊆ D, IsCompact F → ∃ Λ : ℝ≥0, ∀ᶠ k in atTop,
      LipschitzOnWith Λ (w k) F ∧ ∀ x ∈ F, |w k x| ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ wlim : E → ℝ, ∀ F ⊆ D, IsCompact F →
      TendstoUniformlyOn (fun k => w (φ k)) wlim atTop F := by
  classical
  obtain ⟨d, hd⟩ : ∃ d : ℕ → E, DenseRange d := ⟨denseSeq E, denseRange_denseSeq E⟩
  -- clamp the values on the dense sequence into a compact interval
  obtain ⟨clamp, hclamp⟩ : ∃ clamp : ℝ → ℝ, clamp = fun y => max (-|C|) (min |C| y) := ⟨_, rfl⟩
  have hclamp_mem : ∀ y, clamp y ∈ Icc (-|C|) |C| := fun y => by
    rw [hclamp]
    exact ⟨le_max_left _ _, max_le (by linarith [abs_nonneg C]) (min_le_left _ _)⟩
  have hclamp_eq : ∀ y, |y| ≤ C → clamp y = y := by
    intro y hy
    have h1 : C ≤ |C| := le_abs_self C
    have h2 := abs_le.1 hy
    rw [hclamp]
    simp only
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  -- Tychonoff: a subsequence converges at every point of the dense sequence
  obtain ⟨a, -, φ, hφ, ha⟩ :=
    (isCompact_univ_pi fun _ : ℕ => isCompact_Icc (a := -|C|) (b := |C|)).tendsto_subseq
      (x := fun k j => clamp (w k (d j))) (fun k j _ => hclamp_mem _)
  rw [tendsto_pi_nhds] at ha
  have hpt : ∀ j, d j ∈ D → Tendsto (fun k => w (φ k) (d j)) atTop (𝓝 (a j)) := by
    intro j hj
    obtain ⟨Λ, hΛ⟩ := h {d j} (singleton_subset_iff.2 hj) isCompact_singleton
    refine (ha j).congr' ?_
    filter_upwards [hφ.tendsto_atTop.eventually hΛ] with k hk
    exact hclamp_eq _ (hk.2 _ rfl)
  -- the subsequence is uniformly Cauchy on compact subsets
  have hcauchy : ∀ F ⊆ D, IsCompact F → UniformCauchySeqOn (fun k => w (φ k)) atTop F := by
    intro F hFD hF
    obtain ⟨t, ht, htD⟩ := hF.exists_cthickening_subset_open hD hFD
    obtain ⟨Λ, hΛ⟩ := h _ htD hF.cthickening
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min t (ε / (6 * (Λ + 1))) := ⟨_, rfl⟩
    have hΛ0 : (0 : ℝ) ≤ Λ := Λ.coe_nonneg
    have hrpos : 0 < r := hr ▸ lt_min ht (by positivity)
    have hrt : r ≤ t := hr ▸ min_le_left _ _
    have hΛr : Λ * r ≤ ε / 6 := by
      have h1 : (Λ : ℝ) * r ≤ Λ * (ε / (6 * (Λ + 1))) :=
        mul_le_mul_of_nonneg_left (hr ▸ min_le_right _ _) hΛ0
      have h2 : (Λ : ℝ) * (ε / (6 * (Λ + 1))) ≤ ε / 6 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      exact h1.trans h2
    obtain ⟨T, hT⟩ := hF.elim_finite_subcover (fun j => ball (d j) r) (fun j => isOpen_ball)
      (fun x _ => by
        obtain ⟨j, hj⟩ := hd.exists_dist_lt x hrpos
        exact mem_iUnion.2 ⟨j, mem_ball.2 hj⟩)
    have hev : ∀ᶠ k in atTop, ∀ j ∈ T, d j ∈ cthickening t F →
        |w (φ k) (d j) - a j| < ε / 6 := by
      rw [Filter.eventually_all_finset]
      intro j _
      by_cases hj : d j ∈ cthickening t F
      · filter_upwards [Metric.tendsto_nhds.1 (hpt j (htD hj)) (ε / 6) (by positivity)]
          with k hk _
        rwa [Real.dist_eq] at hk
      · exact Eventually.of_forall fun k hj' => absurd hj' hj
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hev.and (hφ.tendsto_atTop.eventually hΛ))
    refine ⟨N, fun k hk l hl x hx => ?_⟩
    obtain ⟨j, hjT, hxj⟩ : ∃ j ∈ T, x ∈ ball (d j) r := by simpa using hT hx
    have hdx : dist x (d j) < r := mem_ball.1 hxj
    have hxF : x ∈ cthickening t F := self_subset_cthickening _ hx
    have hjF : d j ∈ cthickening t F :=
      mem_cthickening_of_dist_le (d j) x t F hx (by rw [dist_comm]; exact (hdx.le.trans hrt))
    obtain ⟨h1k, h2k, -⟩ := hN k hk
    obtain ⟨h1l, h2l, -⟩ := hN l hl
    have e1 := h2k.dist_le_mul x hxF (d j) hjF
    have e2 := h2l.dist_le_mul x hxF (d j) hjF
    have e3 := abs_lt.1 (h1k j hjT hjF)
    have e4 := abs_lt.1 (h1l j hjT hjF)
    have e5 : (Λ : ℝ) * dist x (d j) ≤ ε / 6 :=
      (mul_le_mul_of_nonneg_left hdx.le hΛ0).trans hΛr
    rw [Real.dist_eq] at e1 e2 ⊢
    have e1' := abs_le.1 (e1.trans e5)
    have e2' := abs_le.1 (e2.trans e5)
    rw [abs_lt]
    constructor <;> linarith [e1'.1, e1'.2, e2'.1, e2'.2, e3.1, e3.2, e4.1, e4.2]
  -- hence it converges uniformly on compact subsets
  refine ⟨φ, hφ, fun x => limUnder atTop fun k => w (φ k) x, fun F hFD hF => ?_⟩
  refine (hcauchy F hFD hF).tendstoUniformlyOn_of_tendsto fun x hx => ?_
  have hc : CauchySeq fun k => w (φ k) x :=
    (hcauchy {x} (singleton_subset_iff.2 (hFD hx)) isCompact_singleton).cauchySeq
      (mem_singleton x)
  exact hc.tendsto_limUnder

/-- The moduli `C (t ^ (1/2) + t ^ (1/n)) + B t` of Lemma H (`lem:H`) and of `cor2b:step4` are
small for small `t > 0`: given `ε > 0` and `d > 0` there is `t ∈ (0, d)` with
`C (t ^ (1/2) + t ^ (1/n)) + B t < ε`. -/
theorem exists_pos_lt_mul_rpow_add_lt {n : ℕ} [NeZero n] (C B : ℝ) {ε d : ℝ} (hε : 0 < ε)
    (hd : 0 < d) :
    ∃ t : ℝ, 0 < t ∧ t < d ∧
      C * (t ^ (1 / 2 : ℝ) + t ^ (1 / (n : ℝ))) + B * t < ε := by
  have hn : (0 : ℝ) < 1 / (n : ℝ) := by
    have : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
    positivity
  have hcont : Continuous fun t : ℝ =>
      C * (t ^ (1 / 2 : ℝ) + t ^ (1 / (n : ℝ))) + B * t :=
    (continuous_const.mul ((Real.continuous_rpow_const (by norm_num)).add
      (Real.continuous_rpow_const hn.le))).add (continuous_const.mul continuous_id)
  have h0 : (fun t : ℝ => C * (t ^ (1 / 2 : ℝ) + t ^ (1 / (n : ℝ))) + B * t) 0 < ε := by
    simp only
    rw [Real.zero_rpow (by norm_num), Real.zero_rpow hn.ne']
    simpa using hε
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      C * (t ^ (1 / 2 : ℝ) + t ^ (1 / (n : ℝ))) + B * t < ε :=
    nhdsWithin_le_nhds (hcont.continuousAt.eventually_lt continuousAt_const h0)
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < d := nhdsWithin_le_nhds (Iio_mem_nhds hd)
  obtain ⟨t, ⟨ht1, ht2⟩, ht0⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  exact ⟨t, ht0, ht2, ht1⟩

end MongeAmpere

end
