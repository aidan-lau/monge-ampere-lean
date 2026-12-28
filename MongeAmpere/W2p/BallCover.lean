/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Theorem 1(b), Step 4: covering `Ω_ρ` by boundedly many small balls

The covering of Step 4 of the proof of Theorem 1(b) (`w2p:thm1b:step4`): a maximal `r`-separated
subset of a set `Y ⊆ B_R` has at most `((2R + r)/r)ⁿ` points (volume packing), and the balls
`B_r(xᵢ)` cover `Y`.

## Main results

* `card_le_of_separated`: the packing bound.
* `exists_finset_cover`: the finite cover with the bound on the number of balls.
-/

public section

namespace MongeAmpere

open Set Metric MeasureTheory

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- An `r`-separated finite subset of `B_R` has at most `((2R + r)/r)ⁿ` points. -/
theorem card_le_of_separated {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (s : Finset (E n))
    (hs : ∀ x ∈ s, x ∈ ball (0 : E n) R) (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y) :
    (s.card : ℝ) ≤ ((2 * R + r) / r) ^ n := by
  have hD : (s : Set (E n)).PairwiseDisjoint fun x => ball x (r / 2) := by
    intro x hx y hy hxy
    refine ball_disjoint_ball ?_
    have := hsep x hx y hy hxy
    linarith
  have hsub : (⋃ x ∈ s, ball x (r / 2)) ⊆ ball (0 : E n) (R + r / 2) := by
    refine iUnion₂_subset fun x hx => ball_subset_ball' ?_
    have := mem_ball_zero_iff.1 (hs x hx)
    rw [dist_zero_right]; linarith
  have h := measure_mono (μ := (volume : Measure (E n))) hsub
  rw [measure_biUnion_finset hD fun _ _ => measurableSet_ball] at h
  simp only [Measure.addHaar_ball_of_pos _ _ (half_pos hr),
    Measure.addHaar_ball_of_pos _ _ (by positivity : 0 < R + r / 2), Finset.sum_const,
    nsmul_eq_mul, finrank_euclideanSpace_fin] at h
  rw [← mul_assoc] at h
  have h' := (ENNReal.mul_le_mul_iff_left (measure_ball_pos volume (0 : E n) one_pos).ne'
    measure_ball_lt_top.ne).1 h
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h'
  have hpos : 0 < (r / 2) ^ n := by positivity
  rw [← le_div_iff₀ hpos, ← div_pow] at h'
  convert h' using 2
  field_simp

/-- **Theorem 1(b), Step 4** (`w2p:thm1b:step4`), the covering: for `Y ⊆ B_R` and `r > 0` there
are at most `((2R + r)/r)ⁿ` points `xᵢ ∈ Y` with `Y ⊆ ⋃ B_r(xᵢ)` (a maximal `r`-separated
subset). -/
theorem exists_finset_cover {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (Y : Set (E n))
    (hY : Y ⊆ ball 0 R) :
    ∃ F : Finset (E n), (∀ x ∈ F, x ∈ Y) ∧ (F.card : ℝ) ≤ ((2 * R + r) / r) ^ n ∧
      Y ⊆ ⋃ x ∈ F, ball x r := by
  classical
  set N := ⌊((2 * R + r) / r) ^ n⌋₊ with hN
  set P : ℕ → Prop := fun k => ∃ s : Finset (E n), (∀ x ∈ s, x ∈ Y) ∧ s.card = k ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y with hP
  have hP0 : P 0 := ⟨∅, by simp, rfl, by simp⟩
  have hbound : ∀ k, P k → k ≤ N := by
    rintro k ⟨s, hsY, rfl, hsep⟩
    exact Nat.le_floor (card_le_of_separated hR hr s (fun x hx => hY (hsY x hx)) hsep)
  obtain ⟨s, hsY, hsk, hsep⟩ := Nat.findGreatest_spec (Nat.zero_le N) hP0
  refine ⟨s, hsY, card_le_of_separated hR hr s (fun x hx => hY (hsY x hx)) hsep, ?_⟩
  intro y hy
  by_contra hny
  simp only [mem_iUnion, mem_ball, not_exists, not_lt] at hny
  have hys : y ∉ s := fun h => by
    have := hny y h
    rw [dist_self] at this
    linarith
  have hP1 : P (Nat.findGreatest P N + 1) := by
    refine ⟨insert y s, fun x hx => ?_, by rw [Finset.card_insert_of_notMem hys, hsk], ?_⟩
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hy
      · exact hsY x hx
    · intro x hx z hz hxz
      rcases Finset.mem_insert.1 hx with h1 | h1 <;> rcases Finset.mem_insert.1 hz with h2 | h2
      · exact absurd (h1.trans h2.symm) hxz
      · rw [h1]; exact hny z h2
      · rw [h2, dist_comm]; exact hny x h1
      · exact hsep x h1 z h2 hxz
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hbound _ hP1) hP1

end MongeAmpere

end
