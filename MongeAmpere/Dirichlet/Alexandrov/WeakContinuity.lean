/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Alexandrov.SharedSlopes
import Mathlib.Analysis.Convex.Continuous

/-!
# Weak continuity of Alexandrov measures under uniform convergence

Gutiérrez, Lemma 1.2.3: if convex `F k → w` uniformly on the open domain `U`, then
* `|∂w(K)| ≥ limsup |∂F_k(K)|` for compact `K ⊆ U`;
* `|∂w(O)| ≤ liminf |∂F_k(O)|` for open `O ⊆ U`.
-/

public section

namespace MongeAmpere

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

variable {n : ℕ} {U : Set (Space n)}

/-- Upper semicontinuity on compact sets. -/
theorem le_volume_subgradientImage_of_tendsto (hU : IsOpen U) {K : Set (Space n)}
    (hK : IsCompact K) (hKU : K ⊆ U) {F : ℕ → Space n → ℝ} {w : Space n → ℝ}
    (hF : TendstoUniformlyOn F w atTop U) (hw : ContinuousOn w U)
    (hFc : ∀ k, ContinuousOn (F k) U) {M : ℝ} (hM : ∀ k, ∀ z ∈ U, |F k z| ≤ M)
    {B : ℝ≥0∞} (hB : ∀ᶠ k in atTop, B ≤ volume (subgradientImage U (F k) K)) :
    B ≤ volume (subgradientImage U w K) := by
  obtain ⟨R, hR⟩ := exists_subgradientImage_subset_closedBall hU hK hKU M
  set A : ℕ → Set (Space n) := fun k ↦ subgradientImage U (F k) K
  set S : ℕ → Set (Space n) := fun N ↦ ⋃ m, ⋃ (_ : N ≤ m), A m
  have hanti : Antitone S := by
    intro N₁ N₂ hN p hp
    simp only [S, mem_iUnion] at hp ⊢
    obtain ⟨m, hm, hpm⟩ := hp
    exact ⟨m, hN.trans hm, hpm⟩
  have hmeas (N : ℕ) : NullMeasurableSet (S N) volume :=
    (MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦
      (isClosed_subgradientImage hK hKU (hFc m)).measurableSet).nullMeasurableSet
  have hfin : volume (S 0) ≠ ∞ := by
    refine ne_top_of_le_ne_top (measure_closedBall_lt_top (x := (0 : Space n)) (r := R)).ne
      (measure_mono ?_)
    intro p hp
    simp only [S, mem_iUnion] at hp
    obtain ⟨m, _, hpm⟩ := hp
    exact hR (F m) (hM m) hpm
  have hsub : (⋂ N, S N) ⊆ subgradientImage U w K := by
    intro p hp
    simp only [S, mem_iInter, mem_iUnion] at hp
    have hfreq : ∃ᶠ m in atTop, p ∈ A m := frequently_atTop.mpr fun N ↦ by
      obtain ⟨m, hm, hpm⟩ := hp N
      exact ⟨m, hm, hpm⟩
    obtain ⟨φ, hφ, hpφ⟩ := extraction_of_frequently_atTop hfreq
    exact mem_subgradientImage_of_tendsto hK hKU
      (tendstoUniformlyOn_comp_atTop hF hφ.tendsto_atTop) hw tendsto_const_nhds hpφ
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hB
  calc B ≤ ⨅ N, volume (S N) := le_iInf fun N ↦ by
        refine (hN₀ (max N N₀) (le_max_right _ _)).trans (measure_mono ?_)
        intro p hp
        simp only [S, mem_iUnion]
        exact ⟨max N N₀, le_max_left _ _, hp⟩
    _ = volume (⋂ N, S N) := (hanti.measure_iInter hmeas ⟨0, hfin⟩).symm
    _ ≤ _ := measure_mono hsub

/-- Lower semicontinuity on open sets. -/
theorem volume_subgradientImage_le_of_tendsto (hU : IsOpen U) {O : Set (Space n)}
    (hO : IsOpen O) (hOU : O ⊆ U) {F : ℕ → Space n → ℝ} {w : Space n → ℝ}
    (hF : TendstoUniformlyOn F w atTop U) (hw : ConvexOn ℝ U w)
    (hFconv : ∀ k, ConvexOn ℝ U (F k)) {B : ℝ≥0∞}
    (hB : ∀ᶠ k in atTop, volume (subgradientImage U (F k) O) ≤ B) :
    volume (subgradientImage U w O) ≤ B := by
  have hwc : ContinuousOn w U := hw.continuousOn hU
  set G : ℕ → Set (Space n) := fun N ↦ ⋂ m, ⋂ (_ : N ≤ m), subgradientImage U (F m) O
  have hmono : Monotone G := by
    intro N₁ N₂ hN p hp
    simp only [G, mem_iInter] at hp ⊢
    exact fun m hm ↦ hp m (hN.trans hm)
  have hsub : subgradientImage U w O ⊆ multiSlopes U w ∪ ⋃ N, G N := by
    rintro p ⟨x, ⟨hxO, hxU⟩, hs⟩
    by_cases hT : p ∈ multiSlopes U w
    · exact Or.inl hT
    right
    set f : Space n → ℝ := fun z ↦ w z - ⟪p, z - x⟫_ℝ
    have hfc : ContinuousOn f U :=
      hwc.sub (continuous_const.inner (continuous_id.sub continuous_const)).continuousOn
    have hfx : f x = w x := by simp [f]
    have hfpos : ∀ z ∈ U, z ≠ x → w x < f z := by
      intro z hz hzx
      have h1 := hs z hz
      refine lt_of_le_of_ne (by simp only [f]; linarith only [h1]) fun heq ↦ hT ?_
      refine mem_multiSlopes_of_eq hxU hz (Ne.symm hzx) hs ?_
      simp only [f] at heq
      linarith only [heq]
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO x hxO
    have hcb : closedBall x (r / 2) ⊆ O := (closedBall_subset_ball (half_lt_self hr)).trans hball
    have hsph : sphere x (r / 2) ⊆ U := sphere_subset_closedBall.trans (hcb.trans hOU)
    obtain ⟨η, hη, hηle⟩ : ∃ η > 0, ∀ z ∈ sphere x (r / 2), w x + η ≤ f z := by
      rcases (sphere x (r / 2)).eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, fun z hz ↦ by rw [he] at hz; exact hz.elim⟩
      obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_sphere x (r / 2)).exists_isMinOn hne (hfc.mono hsph)
      have hz₀x : z₀ ≠ x := by
        intro h
        rw [h, mem_sphere, dist_self] at hz₀
        linarith only [hz₀, hr]
      refine ⟨f z₀ - w x, sub_pos.mpr (hfpos z₀ (hsph hz₀) hz₀x), fun z hz ↦ ?_⟩
      have : f z₀ ≤ f z := hmin hz
      linarith only [this]
    have hev : ∀ᶠ m in atTop, ∀ z ∈ U, dist (w z) (F m z) < η / 2 :=
      Metric.tendstoUniformlyOn_iff.mp hF (η / 2) (half_pos hη)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
    refine mem_iUnion.mpr ⟨N₀, ?_⟩
    simp only [G, mem_iInter]
    intro m hm
    have hclose := hN₀ m hm
    set g : Space n → ℝ := fun z ↦ F m z - ⟪p, z - x⟫_ℝ
    have hgc : ContinuousOn g (closedBall x (r / 2)) :=
      (((hFconv m).continuousOn hU).mono (hcb.trans hOU)).sub
        (continuous_const.inner (continuous_id.sub continuous_const)).continuousOn
    obtain ⟨y, hy, hymin⟩ := (isCompact_closedBall x (r / 2)).exists_isMinOn
      ⟨x, mem_closedBall_self (by positivity)⟩ hgc
    have hgx : g x < w x + η / 2 := by
      have := hclose x hxU
      rw [Real.dist_eq, abs_sub_lt_iff] at this
      simp only [g, sub_self, inner_zero_right, sub_zero]
      linarith only [this.2]
    have hyball : y ∈ ball x (r / 2) := by
      by_contra hyb
      have hysph : y ∈ sphere x (r / 2) := by
        rw [mem_sphere]
        rw [mem_closedBall] at hy
        rw [mem_ball, not_lt] at hyb
        exact le_antisymm hy hyb
      have h1 := hηle y hysph
      have h2 := hclose y (hsph hysph)
      rw [Real.dist_eq, abs_sub_lt_iff] at h2
      have h3 : g y ≤ g x := hymin (mem_closedBall_self (by positivity))
      simp only [f] at h1
      simp only [g] at h3
      simp only [g] at hgx
      linarith only [h1, h2.1, h3, hgx]
    have hyO : y ∈ O := hball ((ball_subset_ball (half_le_self hr.le)) hyball)
    refine ⟨y, ⟨hyO, hOU hyO⟩, ?_⟩
    refine support_on_domain_of_support_on_open (hFconv m) isOpen_ball
      ((ball_subset_closedBall).trans (hcb.trans hOU)) hyball fun z hz ↦ ?_
    have h1 : g y ≤ g z := hymin (ball_subset_closedBall hz)
    simp only [g] at h1
    have h2 : ⟪p, z - y⟫_ℝ = ⟪p, z - x⟫_ℝ - ⟪p, y - x⟫_ℝ := by
      rw [← inner_sub_right]
      congr 1
      abel
    rw [h2]
    linarith only [h1]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hB
  calc volume (subgradientImage U w O)
      ≤ volume (multiSlopes U w ∪ ⋃ N, G N) := measure_mono hsub
    _ ≤ volume (multiSlopes U w) + volume (⋃ N, G N) := measure_union_le _ _
    _ = volume (⋃ N, G N) := by rw [volume_multiSlopes_eq_zero hU hw, zero_add]
    _ = ⨆ N, volume (G N) := hmono.measure_iUnion
    _ ≤ B := iSup_le fun N ↦ by
        refine (measure_mono fun p hp ↦ ?_).trans (hN₀ (max N N₀) (le_max_right _ _))
        simp only [G, mem_iInter] at hp
        exact hp _ (le_max_left _ _)

end MongeAmpere
