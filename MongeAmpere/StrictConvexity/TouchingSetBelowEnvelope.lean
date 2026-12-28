/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.StrictConvexity.StrictConvexAt
public import MongeAmpere.Convex.BoundaryConvexEnvelope
public import MongeAmpere.Convex.LipschitzMinkowski
public import MongeAmpere.StrictConvexity.LocalizationTheorem
public import MongeAmpere.Convex.ExposedPointsDense
public import MongeAmpere.Viscosity.Basic

/-!
# Strict convexity below the convex envelope: the proof of Corollary 2(a)

The mathematics of Corollary 2(a) (`cor2:a`), assembled in
`MongeAmpere.StrictConvexity.BelowConvexEnvelope`.

## Main results

* `MongeAmpere.touchingSet_closure_eq_singleton_of_lt_convexEnvelope`: if
  `u X₀ < Γ(f)(X₀)`, a supporting affine function at `X₀` touches `u` on `closure Ω` only at
  `X₀` (first paragraph of the proof: Theorem 1 and Minkowski–Carathéodory).
* `MongeAmpere.tendsto_diam_section_of_touchingSet_eq_singleton`: the sections
  `S_ρ = {x ∈ closure Ω | u x ≤ L x + ρ}` then shrink to `X₀` (second paragraph).
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {f u : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Subtracting an affine function preserves convexity. -/
private theorem convexOn_sub_affine_aux {s : Set (EuclideanSpace ℝ (Fin n))}
    (hu : ConvexOn ℝ s u) (p : EuclideanSpace ℝ (Fin n)) (a : ℝ) :
    ConvexOn ℝ s (fun x => u x - (⟪p, x⟫_ℝ + a)) := by
  refine ⟨hu.1, fun x hx y hy α β hα hβ hαβ => ?_⟩
  have h := hu.2 hx hy hα hβ hαβ
  have ha : a = α * a + β * a := by rw [← add_mul, hαβ, one_mul]
  simp only [inner_add_right, real_inner_smul_right, smul_eq_mul] at h ⊢
  linarith

/-- A supporting affine function on `Ω` lies below `u` on `closure Ω`, for `u` continuous on
`closure Ω` (`cor2:a`: "`u ≥ L` on `closure Ω`"). -/
theorem IsSupportingAt.le_of_mem_closure {X₀ p : EuclideanSpace ℝ (Fin n)}
    (hp : IsSupportingAt Ω u X₀ p) (hu_cont : ContinuousOn u (closure Ω))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω) : u X₀ + ⟪p, x - X₀⟫_ℝ ≤ u x := by
  have h := affine_le_of_mem_closure hu_cont (p := p) (a := u X₀ - ⟪p, X₀⟫_ℝ)
    (fun y hy => by
      have := hp y hy
      rw [inner_sub_right] at this
      linarith) hx
  rw [inner_sub_right]
  linarith

/-- **Corollary 2(a)** (`cor2:a`), first paragraph of the proof: under the hypotheses of the
corollary, an affine function supporting `u` at `X₀` touches `u` on `closure Ω` only at `X₀`. -/
theorem touchingSet_closure_eq_singleton_of_lt_convexEnvelope [NeZero n] {lam₁ lam₂ : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_conv : Convex ℝ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hu_cont : ContinuousOn u (closure Ω))
    (hu_conv : ConvexOn ℝ Ω u) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hu_ge : DetHessianGE Ω u lam₁) (hu_le : DetHessianLE Ω u lam₂)
    (hu_bd : ∀ x ∈ frontier Ω, u x = f x)
    {X₀ : EuclideanSpace ℝ (Fin n)} (hX₀ : X₀ ∈ Ω) (hlt : (u X₀ : EReal) < convexEnvelope Ω f X₀)
    {p : EuclideanSpace ℝ (Fin n)} (hp : IsSupportingAt Ω u X₀ p) :
    {x ∈ closure Ω | u x = u X₀ + ⟪p, x - X₀⟫_ℝ} = {X₀} := by
  obtain ⟨a, ha⟩ : ∃ a, a = u X₀ - ⟪p, X₀⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨w, hw_def⟩ : ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, w = fun x => u x - (⟪p, x⟫_ℝ + a) :=
    ⟨_, rfl⟩
  have hw : ∀ x, w x = u x - (u X₀ + ⟪p, x - X₀⟫_ℝ) := fun x => by
    rw [hw_def, ha, inner_sub_right]
    ring
  have hwX₀ : w X₀ = 0 := by rw [hw]; simp
  have hw_nonneg : ∀ x ∈ closure Ω, 0 ≤ w x := fun x hx => by
    rw [hw]
    linarith [hp.le_of_mem_closure hu_cont hx]
  have hw_cont : ContinuousOn w (closure Ω) := by
    rw [hw_def]
    exact hu_cont.sub (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) =>
      ⟪p, x⟫_ℝ + a).continuousOn
  have hw_conv : ConvexOn ℝ Ω w := hw_def ▸ convexOn_sub_affine_aux hu_conv p a
  have hw_conv_cl : ConvexOn ℝ (closure Ω) w := convexOn_closure_of_continuousOn hw_conv hw_cont
  -- the touching set `Ẑ`
  obtain ⟨Zh, hZh_def⟩ : ∃ Zh, Zh = {x ∈ closure Ω | w x ≤ 0} := ⟨_, rfl⟩
  have hZh_mem : ∀ x, x ∈ Zh ↔ x ∈ closure Ω ∧ w x ≤ 0 := fun x => by rw [hZh_def]; rfl
  have hZh_conv : Convex ℝ Zh := hZh_def ▸ hw_conv_cl.convex_le 0
  have hZh_compact : IsCompact Zh :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset
      (hZh_def ▸ isClosed_closure.isClosed_le hw_cont continuousOn_const)
      (fun x hx => ((hZh_mem x).1 hx).1)
  have hX₀Zh : X₀ ∈ Zh := (hZh_mem X₀).2 ⟨subset_closure hX₀, hwX₀.le⟩
  have key : Zh = {X₀} := by
    refine eq_singleton_iff_unique_mem.2 ⟨hX₀Zh, fun P hP => ?_⟩
    by_contra hPX
    -- the midpoint of `X₀` and `P` lies in `Ω ∩ Ẑ`
    obtain ⟨m, hm_def⟩ : ∃ m, m = (1 / 2 : ℝ) • X₀ + (1 / 2 : ℝ) • P := ⟨_, rfl⟩
    have hmZh : m ∈ Zh := hm_def ▸ hZh_conv hX₀Zh hP (by norm_num) (by norm_num) (by norm_num)
    have hmΩ : m ∈ Ω := by
      have h := hΩ_conv.openSegment_interior_closure_subset_interior
        (hΩ_open.interior_eq.symm ▸ hX₀) ((hZh_mem P).1 hP).1
        (show m ∈ openSegment ℝ X₀ P from
          ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hm_def.symm⟩)
      rwa [hΩ_open.interior_eq] at h
    have hmX₀ : m ≠ X₀ := fun h => hPX <| by
      have h2 : (1 / 2 : ℝ) • (P - X₀) = 0 := by
        rw [smul_sub, sub_eq_zero]
        have h3 : (1 / 2 : ℝ) • X₀ + (1 / 2 : ℝ) • P = (1 / 2 : ℝ) • X₀ + (1 / 2 : ℝ) • X₀ := by
          rw [← hm_def, h, ← add_smul]
          norm_num
        exact add_left_cancel h3
      rcases smul_eq_zero.1 h2 with h3 | h3
      · norm_num at h3
      · exact sub_eq_zero.1 h3
    -- Theorem 1 for `w` on `Ω`
    have hZ : ∀ x, {x ∈ Ω | w x = 0} ≠ {x} := fun x hx => by
      have h1 : X₀ ∈ ({x} : Set (EuclideanSpace ℝ (Fin n))) := hx ▸ ⟨hX₀, hwX₀⟩
      have h2 : m ∈ ({x} : Set (EuclideanSpace ℝ (Fin n))) :=
        hx ▸ ⟨hmΩ, le_antisymm ((hZh_mem m).1 hmZh).2 (hw_nonneg m (subset_closure hmΩ))⟩
      exact hmX₀ ((mem_singleton_iff.1 h2).trans (mem_singleton_iff.1 h1).symm)
    have hthm1 : {x ∈ Ω | w x = 0}.extremePoints ℝ = ∅ :=
      Proofs.extremePoints_zeroSet_eq_empty hΩ_open hΩ_ne hΩ_conv hw_conv
        (fun x hx => hw_nonneg x (subset_closure hx)) hlam₁ hlam₂
        (hw_def ▸ hu_ge.sub_affine p a) (hw_def ▸ hu_le.sub_affine p a) hZ
    -- the extreme points of `Ẑ` lie on `∂Ω`
    have hinter : Zh ∩ Ω = {x ∈ Ω | w x = 0} := by
      ext x
      constructor
      · rintro ⟨hx1, hx2⟩
        exact ⟨hx2, le_antisymm ((hZh_mem x).1 hx1).2 (hw_nonneg x (subset_closure hx2))⟩
      · rintro ⟨hx1, hx2⟩
        exact ⟨(hZh_mem x).2 ⟨subset_closure hx1, hx2.le⟩, hx1⟩
    have hext : ∀ e ∈ Zh.extremePoints ℝ, e ∈ frontier Ω ∧ u e = ⟪p, e⟫_ℝ + a := by
      intro e he
      have heZ := (hZh_mem e).1 he.1
      refine ⟨?_, ?_⟩
      · rw [hΩ_open.frontier_eq]
        refine ⟨heZ.1, fun heΩ => ?_⟩
        have := mem_extremePoints_inter he heΩ
        rw [hinter, hthm1] at this
        exact this
      · have h1 := le_antisymm heZ.2 (hw_nonneg e heZ.1)
        rw [hw_def] at h1
        linarith
    -- Minkowski–Carathéodory at `X₀`, and the contradiction with `u X₀ < Γ(f)(X₀)`
    obtain ⟨N, θ, pt, -, hθ, hθ1, hpt, hsum⟩ :=
      exists_pos_convex_combination_extremePoints hZh_compact hZh_conv hX₀Zh
    obtain ⟨q, b, hqb, hlt'⟩ := lt_convexEnvelope_iff.1 hlt
    rw [EReal.coe_lt_coe_iff] at hlt'
    have haff : ∀ (q : EuclideanSpace ℝ (Fin n)) (b : ℝ),
        ⟪q, X₀⟫_ℝ + b = ∑ i, θ i * (⟪q, pt i⟫_ℝ + b) := fun q b => by
      rw [← hsum, inner_sum]
      simp only [real_inner_smul_right, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hθ1,
        one_mul]
    have hle : ∑ i, θ i * (⟪q, pt i⟫_ℝ + b) ≤ ∑ i, θ i * (⟪p, pt i⟫_ℝ + a) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (by
          obtain ⟨h1, h2⟩ := hext (pt i) (hpt i)
          linarith [hqb (pt i) h1, hu_bd (pt i) h1]) (hθ i).le
    rw [← haff, ← haff, ha] at hle
    linarith
  ext x
  have hx := congrArg (fun S : Set (EuclideanSpace ℝ (Fin n)) => x ∈ S) key
  simp only [hZh_mem, mem_singleton_iff, eq_iff_iff] at hx
  simp only [mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact hx.1 ⟨h1, by rw [hw]; linarith⟩
  · rintro rfl
    exact ⟨subset_closure hX₀, by simp⟩

/-- **Corollary 2(a)** (`cor2:a`), second paragraph of the proof: if the affine function
`L x = u X₀ + ⟪p, x - X₀⟫` lies below `u` on the compact set `closure Ω` and touches it only at
`X₀`, then the diameters of the sections `S_ρ = {x ∈ closure Ω | u x ≤ L x + ρ}` tend to `0` as
`ρ ↓ 0`. -/
theorem tendsto_diam_section_of_touchingSet_eq_singleton (hΩ_bdd : Bornology.IsBounded Ω)
    (hu_cont : ContinuousOn u (closure Ω)) {X₀ p : EuclideanSpace ℝ (Fin n)}
    (hle : ∀ x ∈ closure Ω, u X₀ + ⟪p, x - X₀⟫_ℝ ≤ u x)
    (hZ : {x ∈ closure Ω | u x = u X₀ + ⟪p, x - X₀⟫_ℝ} = {X₀}) :
    Tendsto (fun ρ : ℝ => Metric.diam {x ∈ closure Ω | u x ≤ u X₀ + ⟪p, x - X₀⟫_ℝ + ρ})
      (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨g, hg_def⟩ : ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      g = fun x => u x - (u X₀ + ⟪p, x - X₀⟫_ℝ) := ⟨_, rfl⟩
  have hg : ∀ x, g x = u x - (u X₀ + ⟪p, x - X₀⟫_ℝ) := fun x => by rw [hg_def]
  have hg_cont : ContinuousOn g (closure Ω) := by
    rw [hg_def]
    exact hu_cont.sub (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) =>
      u X₀ + ⟪p, x - X₀⟫_ℝ).continuousOn
  have hK : IsCompact (closure Ω \ ball X₀ (ε / 3)) := hΩ_bdd.isCompact_closure.diff isOpen_ball
  -- `u - L` is bounded below by some `δ > 0` away from `X₀`
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ > 0, ∀ x ∈ closure Ω \ ball X₀ (ε / 3), δ ≤ g x := by
    rcases (closure Ω \ ball X₀ (ε / 3)).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx => absurd hx (he ▸ notMem_empty x)⟩
    · obtain ⟨x₁, hx₁, hmin⟩ := hK.exists_isMinOn hne (hg_cont.mono sdiff_subset)
      refine ⟨g x₁, lt_of_le_of_ne ?_ fun h0 => hx₁.2 ?_, fun x hx => hmin hx⟩
      · rw [hg]
        linarith [hle x₁ hx₁.1]
      · have h1 : x₁ ∈ {x ∈ closure Ω | u x = u X₀ + ⟪p, x - X₀⟫_ℝ} := by
          refine ⟨hx₁.1, ?_⟩
          have := h0
          rw [hg] at this
          linarith
        rw [hZ, mem_singleton_iff] at h1
        rw [h1]
        exact mem_ball_self (by positivity)
  refine ⟨δ, hδ, fun ρ hρ hρδ => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (hρ : (0 : ℝ) < ρ)] at hρδ
  have hsub : {x ∈ closure Ω | u x ≤ u X₀ + ⟪p, x - X₀⟫_ℝ + ρ} ⊆ closedBall X₀ (ε / 3) := by
    rintro x ⟨hx1, hx2⟩
    by_contra hxb
    have h1 := hδK x ⟨hx1, fun h => hxb (ball_subset_closedBall h)⟩
    rw [hg] at h1
    linarith
  have h1 := (diam_mono hsub isBounded_closedBall).trans (diam_closedBall (by positivity))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg diam_nonneg]
  linarith

end MongeAmpere

end
