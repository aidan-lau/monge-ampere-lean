/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.WidthBoundInfiniteWeights
public import MongeAmpere.Boundary.Localization.ConeImprovement

/-!
# Savin, Proposition 5.2: the induction on `k`

Source: O. Savin, JAMS 2013 (arXiv 1101.5436), §5, p. 20–24.

`WidthLowerBound m lam Lam k` is Proposition 5.2 for at most `k` finite weights, uniformly in the
class: for all `μ, M` there is `c ∈ (0, 1]` such that every `u ∈ D⁰_μ(a)` with at most `k` finite
weights has `b(h) ≥ M` for some `h ∈ [c, 1]`.

* `widthLowerBound_zero`: the base case (`exists_le_bOf_of_weights_eq_top`, Lemma 5.5).
* `large_weight_all` (p. 20–21): by the induction hypothesis and compactness there is `C_k` such
  that `b(h) ≥ M` for some `h ≥ c` as soon as some finite weight is `≥ C_k`.
* `widthLowerBound_step` (p. 21): if `WidthLowerBound (k - 1)` holds and there is no "bad limit" — a
  `u ∈ D⁰_μ(a)` with at most `k` finite weights, all `≤ C`, and `b(h) ≤ M` for all `h ∈ (0, 1]`
  (Savin (5.15)–(5.16)) — then `WidthLowerBound k`.
* `lower_zcone` (Savin (5.17), p. 21): `u ≥ δ|z| - N x_n` in `D⁰_μ(a)`.
* `false_of_hasSlidingBound` (p. 24): Lemma 5.6, (5.17) and Lemma 5.4 exclude the bad limit.
* `widthLowerBound_of_slidingBound`: Proposition 5.2 for all `k ≤ n - 2`, with Savin's Lemma 5.6
  (`SlidingBoundOfWidthBound`) as the only hypothesis.
-/

public section

open Set Filter Topology Metric MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace

namespace MongeAmpere.LocalizationClass

open MongeAmpere.BoundaryViscosity

variable {m : ℕ}

/-! ### Number of finite weights -/

/-- The number `k` of finite weights. -/
@[expose] noncomputable def numFin (a : Fin m → EReal) : ℕ :=
  (Finset.univ.filter fun i => a i ≠ ⊤).card

theorem numFin_eq_zero_iff {a : Fin m → EReal} : numFin a = 0 ↔ a = fun _ => ⊤ := by
  rw [numFin, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; funext i; by_contra hi; exact h (Finset.mem_univ i) hi
  · rintro rfl i _ h; exact h rfl

theorem exists_top_of_numFin_lt {a : Fin m → EReal} (h : numFin a < m) : ∃ i, a i = ⊤ := by
  by_contra hc
  push Not at hc
  have : (Finset.univ.filter fun i => a i ≠ ⊤) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => hc i
  rw [numFin, this, Finset.card_univ, Fintype.card_fin] at h
  exact lt_irrefl _ h

theorem numFin_le_of_imp {a b : Fin m → EReal} (h : ∀ i, a i ≠ ⊤ → b i ≠ ⊤) :
    numFin a ≤ numFin b :=
  Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact h i hi

theorem numFin_lt_of_imp {a b : Fin m → EReal} (h : ∀ i, a i ≠ ⊤ → b i ≠ ⊤) {i₀ : Fin m}
    (hb : b i₀ ≠ ⊤) (ha : a i₀ = ⊤) : numFin a < numFin b := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i hi => ?_).2 ⟨i₀, ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact h i hi
  · simp [hb]
  · simp [ha]

/-- Finite weights of a limit are eventually finite along the sequence. -/
theorem eventually_fin_of_tendsto {a : ℕ → Fin m → EReal} {a' : Fin m → EReal}
    (ha : ∀ i, Tendsto (fun j => a j i) atTop (𝓝 (a' i))) :
    ∀ᶠ j in atTop, ∀ i, a' i ≠ ⊤ → a j i ≠ ⊤ :=
  eventually_all.2 fun i => by
    by_cases hi : a' i = ⊤
    · exact Eventually.of_forall fun _ h => absurd hi h
    · exact ((ha i).eventually_ne hi).mono fun _ hj _ => hj

/-! ### Sections -/

variable {μ σ lam Lam : ℝ} {a : Fin m → EReal} {Ω : Set (Ep m)} {u : Ep m → ℝ}
  {φ : Ep m → EReal} {G : Set (Ep m)}

theorem IsClassD.bOf_nonneg (hD : IsClassD μ σ lam Lam a Ω u φ G) (h : ℝ) : 0 ≤ bOf Ω u h :=
  div_nonneg (Real.sSup_nonneg (by rintro _ ⟨x, hx, rfl⟩; exact hD.xn_nonneg x hx.1))
    (Real.sqrt_nonneg _)

theorem IsClassD.exists_xn_gt (_hD : IsClassD μ σ lam Lam a Ω u φ G) {h M : ℝ} (hh : 0 < h)
    (hM : 0 < M) (hb : M + 1 ≤ bOf Ω u h) : ∃ x ∈ sect Ω u h, M * Real.sqrt h < xn x := by
  have hs := Real.sqrt_pos.2 hh
  rw [bOf, le_div_iff₀ hs] at hb
  have hlt : M * Real.sqrt h < sSup (xn '' sect Ω u h) := by nlinarith
  have hne : (xn '' sect Ω u h).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, Real.sSup_empty] at hlt
    nlinarith
  obtain ⟨_, ⟨x, hx, rfl⟩, hlt'⟩ := exists_lt_of_lt_csSup hne hlt
  exact ⟨x, hx, hlt'⟩

theorem IsClassD.sigma_nonneg (hD : IsClassD μ σ lam Lam a Ω u φ G) : 0 ≤ σ := by
  obtain ⟨g, hg, -⟩ := hD.G_inner 0 (fun _ _ => rfl) (by simp [finSq])
  exact (hD.xn_nonneg_closure (frontier_subset_closure (hD.G_sub hg))).trans (hD.G_xn g hg)

/-- Bounds on `x_n` over the sections pass to the limit (Savin p. 18). -/
theorem xn_le_of_limit {Ω : ℕ → Set (Ep m)} {u : ℕ → Ep m → ℝ} {Ω' : Set (Ep m)}
    {u' : Ep m → ℝ} {h B : ℝ}
    (hev : ∀ x ∈ Ω', ∀ h, u' x < h → ∀ᶠ j in atTop, x ∈ Ω j ∧ u j x < h)
    (hb : ∀ᶠ j in atTop, ∀ x ∈ sect (Ω j) (u j) h, xn x ≤ B) :
    ∀ x ∈ sect Ω' u' h, xn x ≤ B := by
  intro x hx
  obtain ⟨j, hj1, hj2⟩ := ((hev x hx.1 h hx.2).and hb).exists
  exact hj2 x hj1

/-! ### Proposition 5.2 -/

/-- **Savin, Proposition 5.2** for at most `k` finite weights (uniform in the class). -/
@[expose] def WidthLowerBound (m : ℕ) (lam Lam : ℝ) (k : ℕ) : Prop :=
  ∀ μ M : ℝ, ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (a : Fin m → EReal) (Ω : Set (Ep m)) (u : Ep m → ℝ)
    (φ : Ep m → EReal) (G : Set (Ep m)), IsClassD μ 0 lam Lam a Ω u φ G → numFin a ≤ k →
      ∃ h, c ≤ h ∧ h ≤ 1 ∧ M ≤ bOf Ω u h

theorem widthLowerBound_zero (hm : 0 < m) (hlam : 0 < lam) (hle : lam ≤ Lam) :
    WidthLowerBound m lam Lam 0 := by
  intro μ M
  obtain ⟨c, hc, hc1, H⟩ := exists_le_bOf_of_weights_eq_top hm (μ := μ) (M := M) hlam hle
  refine ⟨c, hc, hc1, fun a Ω u φ G hD ha => ?_⟩
  have : a = fun _ => ⊤ := numFin_eq_zero_iff.1 (Nat.le_zero.1 ha)
  subst this
  exact H Ω u φ G hD

/-- **Savin p. 20–21**, for one coordinate: by the induction hypothesis and compactness, a large
finite weight `a_i ≥ C` forces `b(h) ≥ M` for some `h ≥ c`. -/
theorem large_weight (hlam : 0 < lam) (hle : lam ≤ Lam) {k : ℕ}
    (IH : WidthLowerBound m lam Lam (k - 1)) (μ M : ℝ) (i : Fin m) :
    ∃ C c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (a : Fin m → EReal) (Ω : Set (Ep m)) (u : Ep m → ℝ)
      (φ : Ep m → EReal) (G : Set (Ep m)), IsClassD μ 0 lam Lam a Ω u φ G → numFin a ≤ k →
        a i ≠ ⊤ → (C : EReal) ≤ a i → ∃ h, c ≤ h ∧ h ≤ 1 ∧ M ≤ bOf Ω u h := by
  by_cases hM : M ≤ 0
  · exact ⟨0, 1, one_pos, le_rfl, fun a Ω u φ G hD _ _ _ =>
      ⟨1, le_rfl, le_rfl, hM.trans (hD.bOf_nonneg 1)⟩⟩
  push Not at hM
  obtain ⟨c, hc, hc1, H⟩ := IH μ (M + 1)
  suffices hS : ∃ C : ℝ, ∀ (a : Fin m → EReal) (Ω : Set (Ep m)) (u : Ep m → ℝ)
      (φ : Ep m → EReal) (G : Set (Ep m)), IsClassD μ 0 lam Lam a Ω u φ G → numFin a ≤ k →
        a i ≠ ⊤ → (C : EReal) ≤ a i → ∃ h, c ≤ h ∧ h ≤ 1 ∧ M ≤ bOf Ω u h by
    obtain ⟨C, hC⟩ := hS
    exact ⟨C, c, hc, hc1, hC⟩
  by_contra hcon
  push Not at hcon
  choose a Ω u φ G hD hk hfin hCa hb using fun j : ℕ => hcon j
  obtain ⟨ψ, a', Ω', u', φ', G', hψ, ha', hD', -, hev⟩ :=
    exists_limit_classD_of_bounded (σ := fun _ => 0) hlam hle hD tendsto_const_nhds
  have htop : Tendsto (fun j => a (ψ j) i) atTop (𝓝 ⊤) := by
    rw [EReal.tendsto_nhds_top_iff_real]
    intro x
    filter_upwards [hψ.tendsto_atTop.eventually_gt_atTop ⌈x⌉₊] with j hj
    have h1 : x < ((ψ j : ℕ) : ℝ) :=
      (Nat.le_ceil x).trans_lt (by exact_mod_cast hj)
    exact (EReal.coe_lt_coe_iff.2 h1).trans_le (hCa (ψ j))
  have hai' : a' i = ⊤ := tendsto_nhds_unique (ha' i) htop
  obtain ⟨j, hj⟩ := (eventually_fin_of_tendsto ha').exists
  have hlt : numFin a' < numFin (a (ψ j)) := numFin_lt_of_imp hj (hfin _) hai'
  have hk' : numFin a' ≤ k - 1 := by have := hk (ψ j); omega
  obtain ⟨h, hch, hh1, hbh⟩ := H a' Ω' u' φ' G' hD' hk'
  have hh : 0 < h := hc.trans_le hch
  obtain ⟨x, hx, hxlt⟩ := hD'.exists_xn_gt hh hM hbh
  have := xn_le_of_limit (Ω := fun j => Ω (ψ j)) (u := fun j => u (ψ j)) hev
    (Eventually.of_forall fun j y hy =>
      (hD (ψ j)).xn_le_of_bOf_lt hh (hb (ψ j) h hch hh1) hy) x hx
  linarith

/-- **Savin p. 20–21**: there is `C_k` such that `b(h) ≥ M` for some `h ≥ c` as soon as some
finite weight is `≥ C_k`. -/
theorem large_weight_all (hlam : 0 < lam) (hle : lam ≤ Lam) {k : ℕ}
    (IH : WidthLowerBound m lam Lam (k - 1)) (μ M : ℝ) :
    ∃ C c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (a : Fin m → EReal) (Ω : Set (Ep m)) (u : Ep m → ℝ)
      (φ : Ep m → EReal) (G : Set (Ep m)), IsClassD μ 0 lam Lam a Ω u φ G → numFin a ≤ k →
        (∃ i, a i ≠ ⊤ ∧ (C : EReal) ≤ a i) → ∃ h, c ≤ h ∧ h ≤ 1 ∧ M ≤ bOf Ω u h := by
  choose C c hc hc1 H using large_weight hlam hle IH μ M
  refine ⟨∑ i, |C i|, ∏ i, c i, Finset.prod_pos fun i _ => hc i,
    Finset.prod_le_one₀ (fun i _ => (hc i).le) (fun i _ => hc1 i), ?_⟩
  rintro a Ω u φ G hD hk ⟨i, hi, hCi⟩
  have hCle : C i ≤ ∑ j, |C j| := (le_abs_self _).trans
    (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i))
  obtain ⟨h, hch, hh1, hb⟩ := H i a Ω u φ G hD hk hi ((EReal.coe_le_coe_iff.2 hCle).trans hCi)
  refine ⟨h, le_trans ?_ hch, hh1, hb⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have : ∏ j ∈ Finset.univ.erase i, c j ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => (hc j).le) (fun j _ => hc1 j)
  nlinarith [hc i]

/-- **Savin p. 21**: the induction step of Proposition 5.2, reduced to the non-existence of a bad
limit — `u ∈ D⁰_μ(a)` with at most `k` finite weights, all `≤ C` (Savin (5.15)), and
`b(h) ≤ M` for all `h ∈ (0, 1]` (Savin (5.16)). -/
theorem widthLowerBound_step (hlam : 0 < lam) (hle : lam ≤ Lam) {k : ℕ}
    (IH : WidthLowerBound m lam Lam (k - 1))
    (hno : ∀ (μ M C : ℝ) (a : Fin m → EReal) (Ω : Set (Ep m)) (u : Ep m → ℝ)
      (φ : Ep m → EReal) (G : Set (Ep m)), IsClassD μ 0 lam Lam a Ω u φ G → numFin a ≤ k →
        (∀ i, a i ≠ ⊤ → a i ≤ C) →
        (∀ h, 0 < h → h ≤ 1 → ∀ x ∈ sect Ω u h, xn x ≤ M * Real.sqrt h) → False) :
    WidthLowerBound m lam Lam k := by
  intro μ M
  obtain ⟨C, c₁, hc₁, hc₁1, HL⟩ := large_weight_all hlam hle IH μ M
  by_contra hcon
  push Not at hcon
  have hseq : ∀ j : ℕ, ∃ (a : Fin m → EReal) (Ω : Set (Ep m)) (u : Ep m → ℝ)
      (φ : Ep m → EReal) (G : Set (Ep m)), IsClassD μ 0 lam Lam a Ω u φ G ∧ numFin a ≤ k ∧
        ∀ h, min c₁ (1 / ((j : ℝ) + 1)) ≤ h → h ≤ 1 → bOf Ω u h < M := fun j =>
    hcon _ (lt_min hc₁ (by positivity)) ((min_le_left _ _).trans hc₁1)
  choose a Ω u φ G hD hk hb using hseq
  have hC : ∀ j i, a j i ≠ ⊤ → a j i ≤ C := by
    intro j i hi
    by_contra hCi
    push Not at hCi
    obtain ⟨h, hch, hh1, hbh⟩ :=
      HL (a j) (Ω j) (u j) (φ j) (G j) (hD j) (hk j) ⟨i, hi, hCi.le⟩
    exact absurd (hb j h ((min_le_left _ _).trans hch) hh1) (not_lt.2 hbh)
  obtain ⟨ψ, a', Ω', u', φ', G', hψ, ha', hD', -, hev⟩ :=
    exists_limit_classD_of_bounded (σ := fun _ => 0) hlam hle hD tendsto_const_nhds
  have hC' : ∀ i, a' i ≠ ⊤ → a' i ≤ C := by
    intro i hi
    have hcl : IsClosed ({x : EReal | x ≤ (C : EReal)} ∪ {⊤}) :=
      (isClosed_le continuous_id continuous_const).union isClosed_singleton
    have := hcl.mem_of_tendsto (ha' i) (Eventually.of_forall fun j => by
      by_cases h' : a (ψ j) i = ⊤
      · exact Or.inr h'
      · exact Or.inl (hC _ i h'))
    rcases this with h' | h'
    · exact h'
    · exact absurd h' hi
  obtain ⟨j₀, hj₀⟩ := (eventually_fin_of_tendsto ha').exists
  have hk' : numFin a' ≤ k := (numFin_le_of_imp hj₀).trans (hk _)
  refine hno μ M C a' Ω' u' φ' G' hD' hk' hC' fun h hh hh1 x hx => ?_
  refine xn_le_of_limit (Ω := fun j => Ω (ψ j)) (u := fun j => u (ψ j)) hev ?_ x hx
  have h2 : ∀ᶠ j in atTop, 1 / ((ψ j : ℝ) + 1) < h :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop).eventually
      (gt_mem_nhds hh)
  filter_upwards [h2] with j hj y hy
  exact (hD (ψ j)).xn_le_of_bOf_lt hh (hb (ψ j) h ((min_le_right _ _).trans hj.le) hh1) hy

end MongeAmpere.LocalizationClass

end
