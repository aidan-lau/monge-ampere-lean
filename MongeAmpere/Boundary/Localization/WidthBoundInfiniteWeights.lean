/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.ConeImprovementInfiniteWeights
public import MongeAmpere.Boundary.Localization.ClassDCompactness

/-!
# Savin, Proposition 5.2 for `k = 0`

Source: O. Savin, JAMS 2013 (arXiv 1101.5436), §5, Proposition 5.2 and Lemma 5.5, p. 18 and 20: "By
compactness we need to show that there does not exist `u ∈ D⁰_μ(∞, …, ∞)` with `b(h) ≤ M` for all
`h`."

`exists_le_bOf_of_weights_eq_top`: there is `c₀ > 0` (depending on `M, μ, λ, Λ, n`) such that every
`u ∈ D⁰_μ(∞, …, ∞)` has `b(h) ≥ M` for some `c₀ ≤ h ≤ 1`. Proof: a failing sequence with
`c₀ = 1/(j+1)` has a limit in `D⁰_μ(∞, …, ∞)` (`exists_limit_classD`) with `b(h) ≤ M` for all
`h ∈ (0, 1]`, contradicting `false_of_forall_width_le`.
-/

public section

open Set Filter Topology Metric MeasureTheory

namespace MongeAmpere.LocalizationClass

open MongeAmpere.BoundaryViscosity

variable {m : ℕ}

theorem IsClassD.bddAbove_xn_sect {μ σ lam Lam : ℝ} {a : Fin m → EReal} {Ω : Set (Ep m)}
    {u : Ep m → ℝ} {φ : Ep m → EReal} {G : Set (Ep m)} (hD : IsClassD μ σ lam Lam a Ω u φ G)
    (h : ℝ) : BddAbove (xn '' sect Ω u h) := by
  refine ⟨μ⁻¹, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have := hD.sub_ball hy.1
  rw [mem_ball_zero_iff] at this
  exact ((le_abs_self _).trans (abs_xn_le_norm y)).trans this.le

/-- `b(h) < M` gives `x_n ≤ M h^{1/2}` on `S_h`. -/
theorem IsClassD.xn_le_of_bOf_lt {μ σ lam Lam : ℝ} {a : Fin m → EReal} {Ω : Set (Ep m)}
    {u : Ep m → ℝ} {φ : Ep m → EReal} {G : Set (Ep m)} (hD : IsClassD μ σ lam Lam a Ω u φ G)
    {h M : ℝ} (hh : 0 < h) (hb : bOf Ω u h < M) {x : Ep m} (hx : x ∈ sect Ω u h) :
    xn x ≤ M * Real.sqrt h := by
  have h1 : xn x ≤ sSup (xn '' sect Ω u h) := le_csSup (hD.bddAbove_xn_sect h) ⟨x, hx, rfl⟩
  rw [bOf, div_lt_iff₀ (Real.sqrt_pos.2 hh)] at hb
  linarith

/-- **Savin, Proposition 5.2, case `k = 0`** (Lemma 5.5 and compactness): for every `M` there is
`c₀ ∈ (0, 1]` such that every `u ∈ D⁰_μ(∞, …, ∞)` has `b(h) ≥ M` for some `h ∈ [c₀, 1]`
(`n ≥ 2`). -/
theorem exists_le_bOf_of_weights_eq_top (hm : 0 < m) {μ lam Lam M : ℝ} (hlam : 0 < lam)
    (hle : lam ≤ Lam) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ (Ω : Set (Ep m)) (u : Ep m → ℝ) (φ : Ep m → EReal)
      (G : Set (Ep m)), IsClassD μ 0 lam Lam (fun _ => ⊤) Ω u φ G →
        ∃ h, c₀ ≤ h ∧ h ≤ 1 ∧ M ≤ bOf Ω u h := by
  by_contra hcon
  push Not at hcon
  have hseq : ∀ j : ℕ, ∃ (Ω : Set (Ep m)) (u : Ep m → ℝ) (φ : Ep m → EReal) (G : Set (Ep m)),
      IsClassD μ 0 lam Lam (fun _ => ⊤) Ω u φ G ∧
        ∀ h, 1 / ((j : ℝ) + 1) ≤ h → h ≤ 1 → bOf Ω u h < M := by
    intro j
    have h1 : 1 / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    exact hcon (1 / ((j : ℝ) + 1)) (by positivity) h1
  choose Ω u φ G hD hb using hseq
  obtain ⟨ψ, Ω', u', φ', G', hψ, hD', -, hev⟩ := exists_limit_classD (σ := fun _ => 0)
    (a := fun _ _ => ⊤) (a' := fun _ => ⊤) hlam hle hD tendsto_const_nhds
    (fun _ => tendsto_const_nhds)
  refine false_of_forall_width_le hm (hlam.trans_le hle) hD' (M := M) fun h hh hh1 x hx => ?_
  have h1 := hev x hx.1 h hx.2
  have h2 : ∀ᶠ j in atTop, 1 / ((ψ j : ℝ) + 1) < h :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop).eventually
      (gt_mem_nhds hh)
  obtain ⟨j, ⟨hxΩ, hxu⟩, hj⟩ := (h1.and h2).exists
  exact (hD (ψ j)).xn_le_of_bOf_lt hh (hb (ψ j) h hj.le hh1) ⟨hxΩ, hxu⟩

end MongeAmpere.LocalizationClass

end
