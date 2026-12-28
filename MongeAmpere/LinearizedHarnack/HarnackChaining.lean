/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Chaining a local Harnack inequality

No premises. `le_pow_mul_of_chain`: on a preconnected set `S` covered by finitely many open
sets `B x`, `x ∈ F`, a function `f ≥ 0` with `f y ≤ A f w` for `y, w ∈ B x ∩ S` (`A ≥ 1`)
satisfies `f y ≤ A^{#F + 1} f z` for all `y, z ∈ S`. This is the chaining step of [Le]
(N. Q. Le, arXiv:1603.04763) §6, proof of Thm 1.1.

Proof: the sets `G k` of indices reachable from `z` in `k` overlap steps increase inside `F`, so
some `G (k + 1) ⊆ G k` with `k ≤ #F`; then `⋃_{G k} B x` and `⋃_{F \ G k} B x` split `S`, so the
first one contains `S`; along `k` steps, `f ≤ A^{k+1} f z`.
-/

public section

open Set

namespace MongeAmpere.LinearizedHarnack

variable {X : Type*}

/-- The indices reachable from `z` in `k` overlap steps (inside `S`). -/
def chainSets (F : Set X) (B : X → Set X) (S : Set X) (z : X) : ℕ → Set X
  | 0 => {x | x ∈ F ∧ z ∈ B x}
  | k + 1 => chainSets F B S z k ∪
      {x' | x' ∈ F ∧ ∃ x ∈ chainSets F B S z k, ∃ w ∈ S, w ∈ B x ∧ w ∈ B x'}

theorem chainSets_subset (F : Set X) (B : X → Set X) (S : Set X) (z : X) :
    ∀ k, chainSets F B S z k ⊆ F
  | 0 => fun _ hx => hx.1
  | k + 1 => union_subset (chainSets_subset F B S z k) fun _ hx => hx.1

theorem chainSets_mono (F : Set X) (B : X → Set X) (S : Set X) (z : X) (k : ℕ) :
    chainSets F B S z k ⊆ chainSets F B S z (k + 1) :=
  subset_union_left

/-- **Chaining** a local Harnack inequality over a finite open cover of a preconnected set; see
the module docstring. -/
theorem le_pow_mul_of_chain [TopologicalSpace X] {S F : Set X} (hS : IsPreconnected S)
    (hF : F.Finite) {B : X → Set X} (hBo : ∀ x, IsOpen (B x)) (hcov : S ⊆ ⋃ x ∈ F, B x)
    {f : X → ℝ} {A : ℝ} (hA : 1 ≤ A) (hf0 : ∀ w ∈ S, 0 ≤ f w)
    (hloc : ∀ x ∈ F, ∀ y ∈ B x, y ∈ S → ∀ w ∈ B x, w ∈ S → f y ≤ A * f w) :
    ∀ y ∈ S, ∀ z ∈ S, f y ≤ A ^ (F.ncard + 1) * f z := by
  intro y hy z hz
  set G := chainSets F B S z with hG
  have hfz := hf0 z hz
  -- the bound along the chain
  have hbound : ∀ k, ∀ x ∈ G k, ∀ w ∈ B x, w ∈ S → f w ≤ A ^ (k + 1) * f z := by
    intro k
    induction k with
    | zero =>
      intro x hx w hw hwS
      simpa using hloc x hx.1 w hw hwS z hx.2 hz
    | succ k ih =>
      intro x hx w hw hwS
      rcases hx with hx | ⟨hxF, x', hx', p, hpS, hpx', hpx⟩
      · have h1 := ih x hx w hw hwS
        have h2 : A ^ (k + 1) * f z ≤ A ^ (k + 1 + 1) * f z :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA (by omega)) hfz
        linarith
      · have h1 := hloc x hxF w hw hwS p hpx hpS
        have h2 := ih x' hx' p hpx' hpS
        calc f w ≤ A * f p := h1
          _ ≤ A * (A ^ (k + 1) * f z) := mul_le_mul_of_nonneg_left h2 (by linarith)
          _ = A ^ (k + 1 + 1) * f z := by ring
  -- stabilization
  set n := F.ncard with hn
  have hGfin : ∀ k, (G k).Finite := fun k => hF.subset (chainSets_subset F B S z k)
  have hstab : ∃ k ≤ n, G (k + 1) ⊆ G k := by
    by_contra hcon
    push Not at hcon
    have hgrow : ∀ k, k ≤ n + 1 → k ≤ (G k).ncard := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hlt : (G k).ncard < (G (k + 1)).ncard :=
          Set.ncard_lt_ncard (ssubset_iff_subset_ne.2 ⟨chainSets_mono F B S z k,
            fun heq => hcon k (by omega) (heq ▸ le_rfl)⟩) (hGfin _)
        have := ih (by omega)
        omega
    have h1 := hgrow (n + 1) le_rfl
    have h2 : (G (n + 1)).ncard ≤ n := Set.ncard_le_ncard (chainSets_subset F B S z _) hF
    omega
  obtain ⟨k, hkn, hk⟩ := hstab
  -- connectedness: `S ⊆ ⋃_{G k} B x`
  have hyU : y ∈ ⋃ x ∈ G k, B x := by
    by_contra hyU
    obtain ⟨x₁, hx₁F, hyx₁⟩ := mem_iUnion₂.1 (hcov hy)
    obtain ⟨x₀, hx₀F, hzx₀⟩ := mem_iUnion₂.1 (hcov hz)
    have hU : IsOpen (⋃ x ∈ G k, B x) := isOpen_biUnion fun x _ => hBo x
    have hV : IsOpen (⋃ x ∈ F \ G k, B x) := isOpen_biUnion fun x _ => hBo x
    have hcovUV : S ⊆ (⋃ x ∈ G k, B x) ∪ ⋃ x ∈ F \ G k, B x := by
      intro w hw
      obtain ⟨x, hxF, hwx⟩ := mem_iUnion₂.1 (hcov hw)
      by_cases hxG : x ∈ G k
      · exact Or.inl (mem_iUnion₂.2 ⟨x, hxG, hwx⟩)
      · exact Or.inr (mem_iUnion₂.2 ⟨x, ⟨hxF, hxG⟩, hwx⟩)
    have hzU : (S ∩ ⋃ x ∈ G k, B x).Nonempty := by
      refine ⟨z, hz, mem_iUnion₂.2 ⟨x₀, ?_, hzx₀⟩⟩
      have h0 : x₀ ∈ G 0 := ⟨hx₀F, hzx₀⟩
      have hmono : ∀ j, G 0 ⊆ G j := by
        intro j
        induction j with
        | zero => exact le_rfl
        | succ j ih => exact ih.trans (chainSets_mono F B S z j)
      exact hmono k h0
    have hyV : (S ∩ ⋃ x ∈ F \ G k, B x).Nonempty := by
      refine ⟨y, hy, mem_iUnion₂.2 ⟨x₁, ⟨hx₁F, fun hx₁G => hyU ?_⟩, hyx₁⟩⟩
      exact mem_iUnion₂.2 ⟨x₁, hx₁G, hyx₁⟩
    obtain ⟨w, hwS, hwU, hwV⟩ := hS _ _ hU hV hcovUV hzU hyV
    obtain ⟨x, hxG, hwx⟩ := mem_iUnion₂.1 hwU
    obtain ⟨x', ⟨hx'F, hx'G⟩, hwx'⟩ := mem_iUnion₂.1 hwV
    exact hx'G (hk (Or.inr ⟨hx'F, x, hxG, w, hwS, hwx, hwx'⟩))
  obtain ⟨x, hxG, hyx⟩ := mem_iUnion₂.1 hyU
  calc f y ≤ A ^ (k + 1) * f z := hbound k x hxG y hyx hy
    _ ≤ A ^ (n + 1) * f z :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA (by omega)) hfz

/-- A family of maximal cardinality among the sets satisfying `good`, when `good ∅` and all
cardinalities are bounded. -/
theorem exists_max_ncard (good : Set X → Prop) (N : ℕ) (h0 : good ∅)
    (hN : ∀ s, good s → s.ncard ≤ N) : ∃ F, good F ∧ ∀ s, good s → s.ncard ≤ F.ncard := by
  classical
  obtain ⟨F, hF, hFc⟩ := Nat.findGreatest_spec (P := fun m => ∃ s, good s ∧ s.ncard = m)
    (Nat.zero_le N) ⟨∅, h0, ncard_empty _⟩
  exact ⟨F, hF, fun s hs => hFc ▸ Nat.le_findGreatest (hN s hs) ⟨s, hs, rfl⟩⟩

/-- The count of [Le] §6: `n c (ρh)^p ≤ C (2h)^p` gives `n ≤ C 2^p / (c ρ^p)`. -/
theorem le_div_of_mul_rpow_le {n c C ρ h p : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (hh : 0 < h)
    (H : n * (c * (ρ * h) ^ p) ≤ C * (2 * h) ^ p) : n ≤ C * 2 ^ p / (c * ρ ^ p) := by
  rw [Real.mul_rpow hρ.le hh.le, Real.mul_rpow (by norm_num) hh.le] at H
  have hhp : 0 < h ^ p := Real.rpow_pos_of_pos hh _
  have hρp : 0 < ρ ^ p := Real.rpow_pos_of_pos hρ _
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ hhp
  calc n * (c * ρ ^ p) * h ^ p = n * (c * (ρ ^ p * h ^ p)) := by ring
    _ ≤ C * (2 ^ p * h ^ p) := H
    _ = C * 2 ^ p * h ^ p := by ring

end MongeAmpere.LinearizedHarnack

end
