/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.WidthBoundInduction

/-!
# Savin, Propositions 5.2 and 5.1 from Lemma 5.6

Source: O. Savin, JAMS 2013 (arXiv 1101.5436), §5, p. 17–24.

* `lower_zcone` (Savin (5.17), p. 21): every `u ∈ D⁰_μ(a)` satisfies
  `u ≥ δ(|z| - q x_n)`, `δ = μ³/2`, `q = Λ δ^{-n} μ⁻¹`.
* `false_of_hasSlidingBound` (p. 24, "End of the proof of Proposition 5.2"): the conclusion of Lemma
  5.6, (5.17) and Lemma 5.4 (`false_of_zcone_of_sliding`) are incompatible.
* `SlidingBoundOfWidthBound`: the statement of Savin's Lemma 5.6 (p. 22) for the bad limit of
  `widthLowerBound_step`.
* `widthLowerBound_of_slidingBound`: Proposition 5.2 for every `k ≤ n - 2`, given
  `SlidingBoundOfWidthBound`.
* `exists_le_bOf_of_widthLowerBound` (p. 17–18): Proposition 5.1 from Proposition 5.2 by
  compactness.
-/

public section

open Set Filter Topology Metric MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace

namespace MongeAmpere.LocalizationClass

open MongeAmpere.BoundaryViscosity

variable {m : ℕ} {μ lam Lam : ℝ} {a : Fin m → EReal} {Ω : Set (Ep m)} {u : Ep m → ℝ}
  {φ : Ep m → EReal} {G : Set (Ep m)}

/-! ### (5.17) -/

/-- **Savin (5.17)** (p. 21): `u ≥ δ(|z| - q x_n)` in `D⁰_μ(a)`, with `δ = μ³/2` and
`q = Λ δ^{-n} μ⁻¹`. Barrier `δ(½|x|² + ⟪e, x⟫) + Λδ^{1-n} x_n² - Λδ^{1-n}μ⁻¹ x_n` for each unit
`z`-vector `e` (Savin uses `δ|z|` directly). -/
theorem lower_zcone (hLam : 0 < Lam) (hD : IsClassD μ 0 lam Lam a Ω u φ G)
    (htop : ∃ j, a j = ⊤) :
    ∀ x ∈ Ω, μ ^ 3 / 2 * (‖zPart a x‖ - Lam / (μ ^ 3 / 2) ^ m * μ⁻¹ / (μ ^ 3 / 2) * xn x) ≤
      u x := by
  have hμ := hD.μ_pos
  have hμ1 := hD.μ_le_one
  set δ : ℝ := μ ^ 3 / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  set K : ℝ := Lam / δ ^ m with hK
  have hK0 : 0 < K := by positivity
  have hKδ : δ ^ m * K = Lam := by rw [hK]; field_simp
  intro x hx
  obtain ⟨e, he1, he, hez, hex⟩ := exists_unit_z htop x
  have hval : ∀ y, quadB δ (2 * K) (en m) (δ • e - (K * μ⁻¹) • en m) 0 y =
      δ / 2 * ‖y‖ ^ 2 + K * xn y ^ 2 + δ * ⟪e, y⟫ - K * μ⁻¹ * xn y := by
    intro y
    rw [quadB_apply, inner_en, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      inner_en]
    ring
  have hdet : Lam ≤ δ ^ m * (δ + 2 * K * ‖en m‖ ^ 2) := by
    rw [norm_en]
    nlinarith [pow_pos hδ0 m]
  have hbd : ∀ z ∈ frontier Ω, (quadB δ (2 * K) (en m) (δ • e - (K * μ⁻¹) • en m) 0 z : EReal) ≤
      bdryValue Ω u z := by
    intro z hz
    refine coe_le_bdryValue_of_le_data (convexOn_quadB hδ0.le (by positivity) _ _ _)
      (continuous_quadB _ _ _ _ _) hD.bdry (fun y hy => ?_) hz
    rw [hval]
    by_cases hyG : y ∈ G
    · have hY := hD.isY_of_mem_G hyG
      have hey : ⟪e, y⟫ = 0 := by
        rw [real_inner_comm]; exact inner_eq_zero_of_isY hY hez
      have h2 := mul_le_mul_of_nonneg_left (hD.sq_norm_le_finSq hY) hμ.le
      have : δ / 2 * ‖y‖ ^ 2 + K * xn y ^ 2 + δ * ⟪e, y⟫ - K * μ⁻¹ * xn y ≤ μ * finSq a y := by
        rw [hY.1, hey, hδ]; nlinarith [sq_nonneg ‖y‖, pow_pos hμ 3]
      exact (EReal.coe_le_coe_iff.2 this).trans (hD.data_lower y hyG)
    · rw [hD.data_off y hy hyG]
      have hcl := frontier_subset_closure hy
      have hy1 := hD.norm_le_of_mem_closure hcl
      have hxn0 := hD.xn_nonneg_closure hcl
      have hxn1 : xn y ≤ μ⁻¹ := (le_abs_self _).trans ((abs_xn_le_norm y).trans hy1)
      have hey : ⟪e, y⟫ ≤ μ⁻¹ := (real_inner_le_norm e y).trans (by rw [he1, one_mul]; exact hy1)
      have hny : ‖y‖ ^ 2 ≤ μ⁻¹ ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy1 2
      have hq : K * xn y ^ 2 - K * μ⁻¹ * xn y ≤ 0 := by
        have : xn y * (xn y - μ⁻¹) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hxn0 (by linarith)
        nlinarith
      have h2 : δ / 2 * ‖y‖ ^ 2 ≤ 1 / 4 := by
        calc δ / 2 * ‖y‖ ^ 2 ≤ δ / 2 * μ⁻¹ ^ 2 := by gcongr
          _ = μ / 4 := by rw [hδ]; field_simp; ring
          _ ≤ 1 / 4 := by linarith
      have h3 : δ * ⟪e, y⟫ ≤ 1 / 2 := by
        calc δ * ⟪e, y⟫ ≤ δ * μ⁻¹ := by gcongr
          _ = μ ^ 2 / 2 := by rw [hδ]; field_simp
          _ ≤ 1 / 2 := by nlinarith
      have : δ / 2 * ‖y‖ ^ 2 + K * xn y ^ 2 + δ * ⟪e, y⟫ - K * μ⁻¹ * xn y ≤ 1 := by linarith
      exact_mod_cast this
  have hv := le_of_barrier hD.isOpen hD.convex hD.isBounded hD.convexOn hD.detLE hLam hδ0
    (by positivity) hdet hbd x hx
  rw [hval, hex] at hv
  have hkey : δ * (‖zPart a x‖ - K * μ⁻¹ / δ * xn x) = δ * ‖zPart a x‖ - K * μ⁻¹ * xn x := by
    field_simp
  rw [hkey]
  nlinarith [sq_nonneg ‖x‖, sq_nonneg (xn x)]

/-! ### End of the proof of Proposition 5.2 -/

/-- The conclusion of **Savin, Lemma 5.6** (p. 22): `T_h S_h ⊆ C₀ h^{1/2} B₁` for slidings
`T_h = id + ℓ_h` along `y`, for all `h ∈ (0, 1)`. -/
@[expose] def HasSlidingBound (a : Fin m → EReal) (Ω : Set (Ep m)) (u : Ep m → ℝ) : Prop :=
  ∃ C₀ > 0, ∀ h, 0 < h → h < 1 → ∃ ℓ : Ep m →L[ℝ] Ep m, IsSliding a ℓ ∧
    ∀ x ∈ sect Ω u h, ‖x + ℓ x‖ ≤ C₀ * Real.sqrt h

/-- **Savin p. 24**: Lemma 5.6, (5.17) and Lemma 5.4 exclude the bad limit. -/
theorem false_of_hasSlidingBound (hLam : 0 < Lam) (hD : IsClassD μ 0 lam Lam a Ω u φ G)
    (htop : ∃ j, a j = ⊤) (h56 : HasSlidingBound a Ω u) : False := by
  obtain ⟨C₀, hC₀, hs⟩ := h56
  have hμ := hD.μ_pos
  exact false_of_zcone_of_sliding hLam hD htop (by positivity) hC₀ (lower_zcone hLam hD htop) hs

/-- **Savin, Lemma 5.6** (p. 22), for the bad limit of `widthLowerBound_step`: under the induction
hypothesis `WidthLowerBound (k - 1)`, every `u ∈ D⁰_μ(a)` with at most `k ≤ n - 2` finite weights,
all
`≤ C`, and `b(h) ≤ M` for `h ∈ (0, 1]` satisfies `T_h S_h ⊆ C₀ h^{1/2} B₁`. -/
@[expose] def SlidingBoundOfWidthBound (m : ℕ) (lam Lam : ℝ) : Prop :=
  ∀ k, 1 ≤ k → k < m → WidthLowerBound m lam Lam (k - 1) →
    ∀ (μ M C : ℝ) (a : Fin m → EReal) (Ω : Set (Ep m)) (u : Ep m → ℝ) (φ : Ep m → EReal)
      (G : Set (Ep m)), IsClassD μ 0 lam Lam a Ω u φ G → numFin a ≤ k →
        (∀ i, a i ≠ ⊤ → a i ≤ C) →
        (∀ h, 0 < h → h ≤ 1 → ∀ x ∈ sect Ω u h, xn x ≤ M * Real.sqrt h) → HasSlidingBound a Ω u

/-- **Savin, Proposition 5.2** (p. 18–24) for every `k ≤ n - 2`, given Lemma 5.6. -/
theorem widthLowerBound_of_slidingBound (hm : 0 < m) (hlam : 0 < lam) (hle : lam ≤ Lam)
    (h56 : SlidingBoundOfWidthBound m lam Lam) : ∀ k, k < m → WidthLowerBound m lam Lam k := by
  intro k
  induction k with
  | zero => exact fun _ => widthLowerBound_zero hm hlam hle
  | succ k ih =>
    intro hk
    have IH : WidthLowerBound m lam Lam (k + 1 - 1) := ih (by omega)
    refine widthLowerBound_step hlam hle IH fun μ M C a Ω u φ G hD ha hC hb => ?_
    exact false_of_hasSlidingBound (hlam.trans_le hle) hD
      (exists_top_of_numFin_lt (by omega))
      (h56 (k + 1) (by omega) hk IH μ M C a Ω u φ G hD ha hC hb)

/-! ### Proposition 5.1 -/

theorem numFin_le (a : Fin m → EReal) : numFin a ≤ m := by
  have := Finset.card_le_univ (Finset.univ.filter fun i => a i ≠ ⊤)
  rwa [Fintype.card_fin] at this

/-- **Savin, Proposition 5.1**, for one coordinate. -/
theorem exists_le_bOf_of_large_weight_at (hm : 0 < m) (hlam : 0 < lam) (hle : lam ≤ Lam)
    (h52 : WidthLowerBound m lam Lam (m - 1)) (μ M : ℝ) (i : Fin m) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ (σ : ℝ) (a : Fin m → EReal) (Ω : Set (Ep m)) (u : Ep m → ℝ)
      (φ : Ep m → EReal) (G : Set (Ep m)), IsClassD μ σ lam Lam a Ω u φ G → σ ≤ Cs⁻¹ →
        (Cs : EReal) ≤ a i → ∃ h, Cs⁻¹ ≤ h ∧ h ≤ 1 ∧ M ≤ bOf Ω u h := by
  by_cases hM : M ≤ 0
  · exact ⟨1, le_rfl, fun σ a Ω u φ G hD _ _ =>
      ⟨1, by norm_num, le_rfl, hM.trans (hD.bOf_nonneg 1)⟩⟩
  push Not at hM
  obtain ⟨c, hc, hc1, H⟩ := h52 μ (M + 1)
  by_contra hcon
  push Not at hcon
  set Cs : ℕ → ℝ := fun j => max (1 / c) ((j : ℝ) + 1) with hCs
  have hCs1 : ∀ j, 1 ≤ Cs j := fun j => (le_div_iff₀ hc |>.2 (by linarith)).trans (le_max_left _ _)
  have hCs0 : ∀ j, 0 < Cs j := fun j => one_pos.trans_le (hCs1 j)
  have hCsc : ∀ j, (Cs j)⁻¹ ≤ c := fun j => by
    rw [inv_le_comm₀ (hCs0 j) hc, ← one_div]; exact le_max_left _ _
  have hCsj : ∀ j, (Cs j)⁻¹ ≤ 1 / ((j : ℝ) + 1) := fun j => by
    rw [one_div]; exact inv_anti₀ (by positivity) (le_max_right _ _)
  choose σ a Ω u φ G hD hσ hai hb using fun j => hcon (Cs j) (hCs1 j)
  have hσ0 : Tendsto σ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun j => (hD j).sigma_nonneg)
      (fun j => (hσ j).trans (hCsj j))
  obtain ⟨ψ, a', Ω', u', φ', G', hψ, ha', hD', -, hev⟩ :=
    exists_limit_classD_of_bounded hlam hle hD hσ0
  have htop : Tendsto (fun j => a (ψ j) i) atTop (𝓝 ⊤) := by
    rw [EReal.tendsto_nhds_top_iff_real]
    intro x
    filter_upwards [hψ.tendsto_atTop.eventually_gt_atTop ⌈x⌉₊] with j hj
    have h1 : x < Cs (ψ j) :=
      ((Nat.le_ceil x).trans_lt (by exact_mod_cast hj)).trans
        ((lt_add_one _).trans_le (le_max_right _ _))
    exact (EReal.coe_lt_coe_iff.2 h1).trans_le (hai (ψ j))
  have hai' : a' i = ⊤ := tendsto_nhds_unique (ha' i) htop
  have hk' : numFin a' ≤ m - 1 := by
    have h1 : numFin a' < numFin (fun _ : Fin m => (0 : EReal)) :=
      numFin_lt_of_imp (fun _ _ => EReal.zero_ne_top) EReal.zero_ne_top hai'
    have h2 := numFin_le (fun _ : Fin m => (0 : EReal))
    omega
  obtain ⟨h, hch, hh1, hbh⟩ := H a' Ω' u' φ' G' hD' hk'
  have hh : 0 < h := hc.trans_le hch
  obtain ⟨x, hx, hxlt⟩ := hD'.exists_xn_gt hh hM hbh
  have := xn_le_of_limit (Ω := fun j => Ω (ψ j)) (u := fun j => u (ψ j)) hev
    (Eventually.of_forall fun j y hy =>
      (hD (ψ j)).xn_le_of_bOf_lt hh (hb (ψ j) h ((hCsc _).trans hch) hh1) hy) x hx
  linarith

/-- **Savin, Proposition 5.1** (p. 17), from Proposition 5.2 for `k ≤ n - 2`: for every `M` there
is `C*` such that every `u ∈ D^σ_μ(a)` with some weight `a_i ≥ C*` and `σ ≤ 1/C*` has
`b(h) ≥ M` for some `h ∈ [1/C*, 1]`. (Savin's `D^σ_μ` has finite weights and `a_{n-1}` the
largest; we allow any `IsClassD` and any index.) -/
theorem exists_le_bOf_of_widthLowerBound (hm : 0 < m) (hlam : 0 < lam) (hle : lam ≤ Lam)
    (h52 : WidthLowerBound m lam Lam (m - 1)) (μ M : ℝ) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ (σ : ℝ) (a : Fin m → EReal) (Ω : Set (Ep m)) (u : Ep m → ℝ)
      (φ : Ep m → EReal) (G : Set (Ep m)), IsClassD μ σ lam Lam a Ω u φ G → σ ≤ Cs⁻¹ →
        (∃ i, (Cs : EReal) ≤ a i) → ∃ h, Cs⁻¹ ≤ h ∧ h ≤ 1 ∧ M ≤ bOf Ω u h := by
  choose C hC1 H using exists_le_bOf_of_large_weight_at hm hlam hle h52 μ M
  refine ⟨1 + ∑ i, C i, by
    have : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => zero_le_one.trans (hC1 i)
    linarith, ?_⟩
  rintro σ a Ω u φ G hD hσ ⟨i, hi⟩
  have hCi : C i ≤ 1 + ∑ j, C j := by
    have := Finset.single_le_sum (fun j _ => zero_le_one.trans (hC1 j)) (Finset.mem_univ i)
    linarith
  have hpos : 0 < C i := one_pos.trans_le (hC1 i)
  have hinv : (1 + ∑ j, C j)⁻¹ ≤ (C i)⁻¹ := inv_anti₀ hpos hCi
  obtain ⟨h, hch, hh1, hb⟩ := H i σ a Ω u φ G hD (hσ.trans hinv)
    ((EReal.coe_le_coe_iff.2 hCi).trans hi)
  exact ⟨h, hinv.trans hch, hh1, hb⟩

/-- **Savin, Proposition 5.1**, given Lemma 5.6. -/
theorem exists_le_bOf_of_slidingBound (hm : 0 < m) (hlam : 0 < lam) (hle : lam ≤ Lam)
    (h56 : SlidingBoundOfWidthBound m lam Lam) (μ M : ℝ) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ (σ : ℝ) (a : Fin m → EReal) (Ω : Set (Ep m)) (u : Ep m → ℝ)
      (φ : Ep m → EReal) (G : Set (Ep m)), IsClassD μ σ lam Lam a Ω u φ G → σ ≤ Cs⁻¹ →
        (∃ i, (Cs : EReal) ≤ a i) → ∃ h, Cs⁻¹ ≤ h ∧ h ≤ 1 ∧ M ≤ bOf Ω u h :=
  exists_le_bOf_of_widthLowerBound hm hlam hle
      (widthLowerBound_of_slidingBound hm hlam hle h56 (m - 1) (by omega)) μ M

end MongeAmpere.LocalizationClass

end
