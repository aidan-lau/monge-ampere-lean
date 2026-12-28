/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Evans–Krylov: the covering ("growing ink spots") lemma

A ball version of the Calderón–Zygmund
covering lemma of [CC, Lemma 4.2]. Let `A ⊆ B₁` and `B` be measurable, `δ > 0`, with
`|B₁ \ A| ≥ δ |B̄₂|`, and suppose that every closed ball `B̄_r(x)`, `x ∈ B₁`, `r ≤ 1`, in which `A`
fills all but `δ |B̄_r(x)|` of `B̄_r(x) ∩ B₁` has `B̄_{2r}(x) ∩ B₁ ⊆ B`. Then
`δ |A| ≤ 4ⁿ |B \ A|`, hence `(1 + δ / 4ⁿ) |A| ≤ |B|` if `A ⊆ B`.

Proof: at a Lebesgue density point `x` of `A` (`Besicovitch.ae_tendsto_measure_inter_div`), let
`2^{1-k}` be the first dyadic radius at which `A` is dense; the ball `B̄_ρ(x)`, `ρ = 2^{2-k}`, is
then contained in `B` (inside `B₁`) and not dense, so `|B̄_ρ(x) ∩ (B \ A)| ≥ δ |B̄_ρ(x)|`. The
Vitali covering lemma (`Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall`, factor
`4`) gives a countable disjoint subfamily whose `4`-fold enlargements cover almost all of `A`.

## Main results

* `eventually_measure_closedBall_diff_lt`: density points have `δ`-dense small balls.
* `ink_spots`, `ink_spots_volume`: the covering lemma.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped ENNReal

variable {n : ℕ}

/-- At a point of density `1` of a measurable set `A`, all small closed balls are `δ`-dense. -/
theorem eventually_measure_closedBall_diff_lt {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) {x : EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto (fun r => volume (A ∩ closedBall x r) / volume (closedBall x r)) (𝓝[>] 0)
      (𝓝 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      volume (closedBall x r \ A) < ENNReal.ofReal δ * volume (closedBall x r) := by
  have h1 : (1 : ℝ≥0∞) - ENNReal.ofReal δ < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (by simpa using hδ)
  filter_upwards [hx.eventually (lt_mem_nhds h1), self_mem_nhdsWithin] with r hr hr0
  have hpos : volume (closedBall x r) ≠ 0 := (measure_closedBall_pos volume x hr0).ne'
  have hfin : volume (closedBall x r) ≠ ∞ := measure_closedBall_lt_top.ne
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl hpos) (Or.inl hfin)] at hr
  set V := volume (closedBall x r)
  set m := volume (A ∩ closedBall x r)
  have hm : m ≤ V := measure_mono inter_subset_right
  have hdiff : volume (closedBall x r \ A) = V - m := by
    rw [← sdiff_inter_self_eq_sdiff, measure_sdiff inter_subset_right
      (hA.inter measurableSet_closedBall).nullMeasurableSet (ne_top_of_le_ne_top hfin hm)]
  rw [hdiff]
  by_contra hcon
  push Not at hcon
  have hδV : ENNReal.ofReal δ * V ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have : V < V :=
    calc V ≤ (ENNReal.ofReal δ + (1 - ENNReal.ofReal δ)) * V := by
          refine le_mul_of_one_le_left (zero_le) ?_
          exact le_add_tsub
      _ = ENNReal.ofReal δ * V + (1 - ENNReal.ofReal δ) * V := add_mul _ _ _
      _ < ENNReal.ofReal δ * V + m := ENNReal.add_lt_add_left hδV hr
      _ ≤ (V - m) + m := by gcongr
      _ = V := tsub_add_cancel_of_le hm
  exact lt_irrefl _ this

/-- **Growing ink spots** (ball version): `δ |A| ≤ 4ⁿ |B \ A|`. -/
theorem ink_spots {δ : ℝ} (hδ : 0 < δ) {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hA1 : A ⊆ ball 0 1)
    (hbase : ENNReal.ofReal δ * volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 2) ≤
      volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ A))
    (hdense : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ r : ℝ, 0 < r → r ≤ 1 →
      volume ((closedBall x r ∩ ball 0 1) \ A) < ENNReal.ofReal δ * volume (closedBall x r) →
      closedBall x (2 * r) ∩ ball 0 1 ⊆ B) :
    ENNReal.ofReal δ * volume A ≤ 4 ^ n * volume (B \ A) := by
  classical
  set ρ : ℕ → ℝ := fun k => 2 * (1 / 2 : ℝ) ^ k with hρ
  have hρpos : ∀ k, 0 < ρ k := fun k => by positivity
  have hρsucc : ∀ k, 2 * ρ (k + 1) = ρ k := fun k => by simp only [hρ, pow_succ]; ring
  have hρle1 : ∀ k, ρ (k + 1) ≤ 1 := fun k => by
    have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simp only [hρ, pow_succ]; nlinarith
  have hρle2 : ∀ k, ρ k ≤ 2 := fun k => by
    have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simp only [hρ]; nlinarith
  have hρlim : Tendsto ρ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => hρpos k⟩
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul 2
    simpa [hρ] using this
  set D : EuclideanSpace ℝ (Fin n) → ℕ → Prop := fun x k =>
    volume ((closedBall x (ρ k) ∩ ball 0 1) \ A) < ENNReal.ofReal δ * volume (closedBall x (ρ k))
    with hD
  have hae : ∀ᵐ x ∂volume, x ∈ A → ∃ k, D x k := by
    rw [← ae_restrict_iff' hA]
    filter_upwards [Besicovitch.ae_tendsto_measure_inter_div volume A] with x hx
    obtain ⟨k, hk⟩ := (hρlim.eventually (eventually_measure_closedBall_diff_lt hA hx hδ)).exists
    exact ⟨k, lt_of_le_of_lt (measure_mono (sdiff_subset_sdiff_left inter_subset_left)) hk⟩
  set A' := {x | x ∈ A ∧ ∃ k, D x k} with hA'
  have hnull : volume (A \ A') = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 hae)
    rintro x ⟨hxA, hxA'⟩
    exact fun h => hxA' ⟨hxA, h hxA⟩
  have hrad : ∀ x ∈ A', ∃ r, 0 < r ∧ r ≤ 2 ∧
      ENNReal.ofReal δ * volume (closedBall x r) ≤ volume (closedBall x r ∩ (B \ A)) := by
    rintro x ⟨hxA, hex⟩
    have hx1 := hA1 hxA
    have hk : D x (Nat.find hex) := Nat.find_spec hex
    have hk0 : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0] at hk
      have hsub : closedBall x (ρ 0) ∩ ball 0 1 = ball 0 1 := by
        refine inter_eq_right.2 fun y hy => ?_
        rw [mem_ball_zero_iff] at hy hx1
        rw [mem_closedBall, dist_eq_norm]
        simp only [hρ, pow_zero, mul_one]
        linarith [norm_sub_le y x]
      simp only [hD] at hk
      rw [hsub, Measure.addHaar_closedBall_center] at hk
      simp only [hρ, pow_zero, mul_one] at hk
      exact absurd hbase (not_le.2 hk)
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hnot : ¬ D x j := Nat.find_min hex (by omega)
    rw [hj] at hk
    have hcov := hdense x hx1 (ρ (j + 1)) (hρpos _) (hρle1 j) hk
    rw [hρsucc] at hcov
    refine ⟨ρ j, hρpos j, hρle2 j, ?_⟩
    simp only [hD, not_lt] at hnot
    refine hnot.trans (measure_mono ?_)
    rintro y ⟨⟨hy1, hy2⟩, hy3⟩
    exact ⟨hy1, hcov ⟨hy1, hy2⟩, hy3⟩
  choose! rad hrad0 hrad2 hradm using hrad
  obtain ⟨u, huA', hudisj, hucov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall A' id rad 2 hrad2 4
      (by norm_num)
  have hucount : u.Countable := hudisj.countable_of_nonempty_interior fun a ha =>
    ⟨a, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds a (hrad0 a (huA' ha)))⟩
  have hcover : A' ⊆ ⋃ b ∈ u, closedBall b (4 * rad b) := by
    intro a ha
    obtain ⟨b, hb, hsub⟩ := hucov a ha
    exact mem_biUnion hb (hsub (mem_closedBall_self (hrad0 a ha).le))
  have hAle : volume A ≤ volume A' := by
    calc volume A ≤ volume (A' ∪ (A \ A')) := measure_mono fun x hx => by
          by_cases h : x ∈ A'
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩
      _ ≤ volume A' + volume (A \ A') := measure_union_le _ _
      _ = volume A' := by rw [hnull, add_zero]
  have hball4 : ∀ b : u, volume (closedBall (b : EuclideanSpace ℝ (Fin n)) (4 * rad b)) =
      4 ^ n * volume (closedBall (b : EuclideanSpace ℝ (Fin n)) (rad b)) := fun b => by
    rw [Measure.addHaar_closedBall_mul volume _ (by norm_num : (0 : ℝ) ≤ 4)
      (hrad0 _ (huA' b.2)).le,
      Measure.addHaar_closedBall_center volume (b : EuclideanSpace ℝ (Fin n)) (rad b),
      finrank_euclideanSpace_fin, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  calc ENNReal.ofReal δ * volume A
      ≤ ENNReal.ofReal δ * volume (⋃ b ∈ u, closedBall b (4 * rad b)) := by
        exact mul_le_mul_right (hAle.trans (measure_mono hcover)) _
    _ ≤ ENNReal.ofReal δ * ∑' b : u, volume (closedBall (b : EuclideanSpace ℝ (Fin n))
          (4 * rad b)) := by
        gcongr; exact measure_biUnion_le volume hucount _
    _ = ∑' b : u, 4 ^ n * (ENNReal.ofReal δ *
          volume (closedBall (b : EuclideanSpace ℝ (Fin n)) (rad b))) := by
        rw [← ENNReal.tsum_mul_left]
        congr 1
        funext b
        rw [hball4 b, mul_left_comm]
    _ ≤ ∑' b : u, 4 ^ n * volume (closedBall (b : EuclideanSpace ℝ (Fin n)) (rad b) ∩ (B \ A)) :=
        tsum_le_tsum fun b => by gcongr; exact hradm _ (huA' b.2)
    _ = 4 ^ n * volume (⋃ b ∈ u, closedBall b (rad b) ∩ (B \ A)) := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact (measure_biUnion hucount (hudisj.mono fun b => inter_subset_left)
          fun b _ => measurableSet_closedBall.inter (hB.diff hA)).symm
    _ ≤ 4 ^ n * volume (B \ A) := by
        gcongr; exact iUnion₂_subset fun b _ => inter_subset_right

/-- **Growing ink spots**, volume form: `(1 + δ / 4ⁿ) |A| ≤ |B|` when moreover `A ⊆ B`. -/
theorem ink_spots_volume {δ : ℝ} (hδ : 0 < δ) {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) (hA1 : A ⊆ ball 0 1)
    (hbase : ENNReal.ofReal δ * volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 2) ≤
      volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ A))
    (hdense : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ r : ℝ, 0 < r → r ≤ 1 →
      volume ((closedBall x r ∩ ball 0 1) \ A) < ENNReal.ofReal δ * volume (closedBall x r) →
      closedBall x (2 * r) ∩ ball 0 1 ⊆ B) :
    (1 + ENNReal.ofReal δ / 4 ^ n) * volume A ≤ volume B := by
  have h := ink_spots hδ hA hB hA1 hbase hdense
  have h2 : ENNReal.ofReal δ / 4 ^ n * volume A ≤ volume (B \ A) := by
    rw [mul_comm, ← mul_div_assoc, mul_comm (volume A)]
    exact ENNReal.div_le_of_le_mul (by rw [mul_comm (volume (B \ A))]; exact h)
  calc (1 + ENNReal.ofReal δ / 4 ^ n) * volume A
      = volume A + ENNReal.ofReal δ / 4 ^ n * volume A := by rw [add_mul, one_mul]
    _ ≤ volume A + volume (B \ A) := by gcongr
    _ = volume B := by rw [measure_add_sdiff hA.nullMeasurableSet, union_eq_right.2 hAB]

end MongeAmpere

end
