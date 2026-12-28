/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Section.NearUnitDensity.ModelNearMinimum
import MongeAmpere.W2p.ContactSet.ModelComparison
import MongeAmpere.Convex.ClosureConvexEnvelope
import MongeAmpere.Basic.Hessian
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Lemma G: the gradient near the minimum

Lemma G (`w2p:lem:G`) and its two steps `w2p:lemG:step1`, `w2p:lemG:step2`.

The constants `c = c_{ρ₂}`, `C₁ = C_P(n, ρ₂)`, `s₀`, `ε_g`, `C_g` depend on the constant `C_P`
of Lemma M; they are defined here for a function `CP` and the results are stated for every `CP`
satisfying the conclusion of Lemma M (`IsModelFamily CP n`). `lemG` obtains `CP` from Lemma M,
with the proved inputs (F7), (F8a), (F8b), (F8c), (F9) as verbatim hypotheses.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace RealInnerProductSpace ContDiff

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- `c = c_{ρ₂} = C_P(n, ρ₂)^{1-n}/4`. -/
noncomputable def sectC (CP : ℝ → ℝ) (n : ℕ) : ℝ := unifConvConst CP n (sectRho₂ n)

/-- `C₁ = C_P(n, ρ₂)`. -/
noncomputable def sectC₁ (CP : ℝ → ℝ) (n : ℕ) : ℝ := CP (sectRho₂ n)

/-- `s₀ = c ρ₂²/8` (Lemma G). -/
noncomputable def lemGs₀ (CP : ℝ → ℝ) (n : ℕ) : ℝ := sectC CP n * sectRho₂ n ^ 2 / 8

/-- `ε_g = c ρ₂²/(8 n²)` (Lemma G). -/
noncomputable def lemGεg (CP : ℝ → ℝ) (n : ℕ) : ℝ := sectC CP n * sectRho₂ n ^ 2 / (8 * n ^ 2)

/-- `C_g = n C₁ (2c)^{-1/2} + n (2 C₁)^{1/2}` (Lemma G). -/
noncomputable def lemGCg (CP : ℝ → ℝ) (n : ℕ) : ℝ :=
  n * sectC₁ CP n * (Real.sqrt (2 * sectC CP n))⁻¹ + n * Real.sqrt (2 * sectC₁ CP n)

theorem IsModelFamily.one_le_C₁ [NeZero n] {CP : ℝ → ℝ} (hCP : IsModelFamily CP n) :
    1 ≤ sectC₁ CP n :=
  hCP.1 _ (sectRho₂_pos n)

theorem IsModelFamily.c_pos [NeZero n] {CP : ℝ → ℝ} (hCP : IsModelFamily CP n) : 0 < sectC CP n :=
  unifConvConst_pos hCP.one_le_C₁

theorem IsModelFamily.c_le [NeZero n] {CP : ℝ → ℝ} (hCP : IsModelFamily CP n) :
    sectC CP n ≤ 1 / 4 := by
  have h1 : 1 ≤ CP (sectRho₂ n) ^ (n - 1) := one_le_pow₀ hCP.one_le_C₁
  unfold sectC unifConvConst
  have : (CP (sectRho₂ n) ^ (n - 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  linarith

theorem IsModelFamily.s₀_pos [NeZero n] {CP : ℝ → ℝ} (hCP : IsModelFamily CP n) :
    0 < lemGs₀ CP n := by
  have := hCP.c_pos; have := sectRho₂_pos n; unfold lemGs₀; positivity

theorem IsModelFamily.εg_pos (hn : 2 ≤ n) {CP : ℝ → ℝ} (hCP : IsModelFamily CP n) :
    0 < lemGεg CP n := by
  have : NeZero n := ⟨by omega⟩
  have := hCP.c_pos; have := sectRho₂_pos n
  have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold lemGεg; positivity

theorem IsModelFamily.Cg_pos (hn : 2 ≤ n) {CP : ℝ → ℝ} (hCP : IsModelFamily CP n) :
    0 < lemGCg CP n := by
  have : NeZero n := ⟨by omega⟩
  have := hCP.c_pos; have := hCP.one_le_C₁
  have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have : 0 < Real.sqrt (2 * sectC CP n) := Real.sqrt_pos.2 (by positivity)
  unfold lemGCg
  have : 0 < sectC₁ CP n := by linarith
  positivity

/-- `(H_ε)` in the bundled form, as the predicate `IsNearUnitSolution` of
`W2p/ContactSet/Defs.lean`. -/
theorem NearUnitSolution.isHEps (hn : 2 ≤ n) {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ}
    (h : NearUnitSolution Ω u ε) : IsNearUnitSolution ε Ω u :=
  ⟨hn, h.eps_pos, h.eps_le, h.isOpen, h.convex, h.ball_subset, h.subset_ball, h.cont,
    h.convexOn, h.frontier_eq, h.ge, h.le⟩

/-- `|u - w| ≤ η = ε n²/2` in `Ω` (Lemma 4(d), `w2p:lem:4.d`). -/
theorem NearUnitSolution.abs_sub_model_le (hn : 2 ≤ n) {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ}
    (h : NearUnitSolution Ω u ε) {w : (E n) → ℝ} (hw : IsModelSolution Ω w) :
    ∀ x ∈ Ω, |u x - w x| ≤ ε * n ^ 2 / 2 := fun x hx => by
  obtain ⟨-, -, h1, h2, -, -⟩ := MongeAmpere.abs_sub_model_le (h.isHEps hn) hw x hx
  linarith

/-- Model solutions of a normalized domain attain their minimum at a point of `Ω_{2ρ₂}`, and
every minimum point of `w` lies there (Lemma N(b) for `(Ω, w)`, which satisfies `(H_ε)` by
Lemma A(c)). -/
theorem IsModelSolution.two_mul_sectRho₂_lt (hn : 2 ≤ n) {Ω : Set (E n)} (hΩo : IsOpen Ω)
    (hΩc : Convex ℝ Ω) (hB1 : ball 0 1 ⊆ Ω) (hBn : Ω ⊆ ball 0 n) {w : (E n) → ℝ}
    (hw : IsModelSolution Ω w) {xw : E n} (hxw : xw ∈ Ω)
    (hmin : ∀ x ∈ closure Ω, w xw ≤ w x) : 2 * sectRho₂ n < infDist xw (frontier Ω) := by
  have : NeZero n := ⟨by omega⟩
  have hH := hw.sectHyp hΩo hΩc hB1 hBn (ε := 1 / 2) (by norm_num) le_rfl
  obtain ⟨xs, hxs, -, -, -, hle, -⟩ := hH.exists_min hn
  refine hH.two_mul_sectRho₂_lt hxw ?_
  have := hmin xs (subset_closure hxs)
  have := sectM₁_pos n
  linarith

theorem sqrt_add_le_add_sqrt' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (by positivity)]
  have := Real.sq_sqrt ha; have := Real.sq_sqrt hb
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, mul_nonneg (Real.sqrt_nonneg a)
    (Real.sqrt_nonneg b)]

/-- **Lemma G, Step 1** (`w2p:lemG:step1`). Let `C_P` be the constant of Lemma M
(`IsModelFamily CP n`), `n ≥ 2`, `(Ω, u)` satisfy `(H_ε)` with `ε ≤ ε_g`, `w = w_Ω`, `x_w` the
minimum point of `w`, `η = ε n²/2`, and `y₁ ∈ Ω` with `u(y₁) ≤ min u + s`, `0 ≤ s ≤ s₀`. Then
`B_{ρ₂}(x_w) ⊆ Ω_{ρ₂}`, `|y₁ - x_w| ≤ ((s + 2η)/(2c))^{1/2} < ρ₂/2` and
`|∇w(y₁)| ≤ C₁ (2c)^{-1/2} (s^{1/2} + n ε^{1/2})`. Graph dependencies: `w2p:lem:4.d`,
`w2p:lem:A.c`, `w2p:lem:model`, `w2p:lem:N.b`, `w2p:eq:unifconv`. -/
theorem lemG_step1 (hn : 2 ≤ n) {CP : ℝ → ℝ} (hCP : IsModelFamily CP n) {Ω : Set (E n)}
    {u : (E n) → ℝ} {ε : ℝ} (h : NearUnitSolution Ω u ε) (hεg : ε ≤ lemGεg CP n) {w : (E n) → ℝ}
    (hw : IsModelSolution Ω w) {xw : E n} (hxw : xw ∈ Ω) (hmin : ∀ x ∈ closure Ω, w xw ≤ w x)
    {y₁ : E n} (hy₁ : y₁ ∈ Ω) {s : ℝ} (hs : 0 ≤ s) (hs₀ : s ≤ lemGs₀ CP n)
    (hus : ∀ x ∈ Ω, u y₁ ≤ u x + s) :
    ball xw (sectRho₂ n) ⊆ {x ∈ Ω | sectRho₂ n < infDist x (frontier Ω)} ∧
      ‖y₁ - xw‖ ≤ Real.sqrt ((s + 2 * (ε * n ^ 2 / 2)) / (2 * sectC CP n)) ∧
      Real.sqrt ((s + 2 * (ε * n ^ 2 / 2)) / (2 * sectC CP n)) < sectRho₂ n / 2 ∧
      ‖gradient w y₁‖ ≤
        sectC₁ CP n * (Real.sqrt (2 * sectC CP n))⁻¹ * (Real.sqrt s + n * Real.sqrt ε) := by
  have : NeZero n := ⟨by omega⟩
  set ρ₂ := sectRho₂ n with hρ₂
  set c := sectC CP n with hc
  set C₁ := sectC₁ CP n with hC₁
  set η := ε * n ^ 2 / 2 with hη
  have hρ₂0 : 0 < ρ₂ := sectRho₂_pos n
  have hc0 : 0 < c := hCP.c_pos
  have hC₁1 : 1 ≤ C₁ := hCP.one_le_C₁
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hε0 := h.eps_pos
  obtain ⟨hwb, -⟩ := (hCP.2 Ω h.isOpen h.convex h.ball_subset h.subset_ball).2 w hw
  -- `x_w ∈ Ω_{2ρ₂}` and the balls about it
  have hxw2 := hw.two_mul_sectRho₂_lt hn h.isOpen h.convex h.ball_subset h.subset_ball hxw hmin
  have hcb : closedBall xw ρ₂ ⊆ {x ∈ Ω | ρ₂ < infDist x (frontier Ω)} :=
    closedBall_subset_innerParallel h.isOpen hρ₂0 ⟨hxw, by linarith⟩
  have hball : ball xw ρ₂ ⊆ {x ∈ Ω | ρ₂ < infDist x (frontier Ω)} :=
    ball_subset_closedBall.trans hcb
  have hxwP : xw ∈ {x ∈ Ω | ρ₂ < infDist x (frontier Ω)} := hcb (mem_closedBall_self hρ₂0.le)
  -- `∇w(x_w) = 0`
  have hw2 : ContDiffOn ℝ 2 w Ω := hw.2.1.of_le (by norm_num)
  have hgw0 : gradient w xw = 0 := by
    have hloc : IsLocalMin w xw :=
      Filter.eventually_of_mem (h.isOpen.mem_nhds hxw) fun x hx => hmin x (subset_closure hx)
    have := hloc.fderiv_eq_zero
    simp [gradient, this]
  have hquad : ∀ y ∈ {x ∈ Ω | ρ₂ < infDist x (frontier Ω)}, w xw + 2 * c * ‖y - xw‖ ^ 2 ≤ w y :=
    fun y hy => by
      have := hw.add_le_of_mem_innerParallel h.isOpen h.convex hwb hρ₂0 hC₁1 hxwP hy
      rw [hgw0, inner_zero_left, add_zero] at this
      exact this
  -- `w(y₁) ≤ w(x_w) + s + 2η ≤ w(x_w) + c ρ₂²/4`
  have habs := h.abs_sub_model_le hn hw
  have h1 := habs y₁ hy₁; have h2 := habs xw hxw
  rw [abs_le] at h1 h2
  have hwy₁ : w y₁ ≤ w xw + (s + 2 * η) := by have := hus xw hxw; linarith
  have h2η : 2 * η ≤ c * ρ₂ ^ 2 / 8 := by
    have : ε * n ^ 2 ≤ c * ρ₂ ^ 2 / (8 * n ^ 2) * n ^ 2 :=
      mul_le_mul_of_nonneg_right hεg (by positivity)
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (by positivity)] at this
    rw [hη]; linarith
  have hsη : s + 2 * η ≤ c * ρ₂ ^ 2 / 4 := by
    have : s ≤ c * ρ₂ ^ 2 / 8 := hs₀
    linarith
  -- `|y₁ - x_w| < ρ₂`
  have hd : ‖y₁ - xw‖ < ρ₂ := by
    by_contra hcon
    push Not at hcon
    set d := ‖y₁ - xw‖
    have hd0 : 0 < d := hρ₂0.trans_le hcon
    set l := ρ₂ / d with hl
    have hl0 : 0 ≤ l := by positivity
    have hl1 : l ≤ 1 := (div_le_one hd0).2 hcon
    set y' := (1 - l) • xw + l • y₁ with hy'
    have hy'x : y' - xw = l • (y₁ - xw) := by rw [hy']; module
    have hy'n : ‖y' - xw‖ = ρ₂ := by
      rw [hy'x, norm_smul, Real.norm_eq_abs, abs_of_nonneg hl0, hl, div_mul_cancel₀ _ hd0.ne']
    have hy'P := hcb (by rw [mem_closedBall, dist_eq_norm, hy'n])
    have hconv := hw.2.2.1.2 (subset_closure hxw) (subset_closure hy₁) (by linarith : 0 ≤ 1 - l)
      hl0 (by ring)
    simp only [smul_eq_mul] at hconv
    have hq := hquad y' hy'P
    rw [hy'n] at hq
    have : w xw ≤ w y₁ := hmin y₁ (subset_closure hy₁)
    have : (1 - l) * w xw + l * w y₁ ≤ w y₁ := by nlinarith
    nlinarith [sq_nonneg ρ₂, mul_pos hc0 (pow_pos hρ₂0 2)]
  have hy₁P : y₁ ∈ {x ∈ Ω | ρ₂ < infDist x (frontier Ω)} :=
    hball (by rw [mem_ball, dist_eq_norm]; exact hd)
  have hq := hquad y₁ hy₁P
  have hsq : ‖y₁ - xw‖ ≤ Real.sqrt ((s + 2 * η) / (2 * c)) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hlt : Real.sqrt ((s + 2 * η) / (2 * c)) < ρ₂ / 2 := by
    rw [Real.sqrt_lt' (by positivity), div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hc0 (pow_pos hρ₂0 2)]
  refine ⟨hball, hsq, hlt, ?_⟩
  -- `|∇w(y₁)| ≤ C₁ |y₁ - x_w|`
  have hmv : ‖gradient w y₁ - gradient w xw‖ ≤ C₁ * ‖y₁ - xw‖ := by
    refine (convex_ball xw ρ₂).norm_image_sub_le_of_norm_fderiv_le (fun x hx => ?_)
      (fun x hx => hwb ρ₂ hρ₂0 x (hball hx)) (mem_ball_self hρ₂0)
      (by rw [mem_ball, dist_eq_norm]; exact hd)
    exact differentiableAt_gradient (hw2.contDiffAt (h.isOpen.mem_nhds (hball hx).1))
  rw [hgw0, sub_zero] at hmv
  have hsplit : Real.sqrt ((s + 2 * η) / (2 * c)) ≤
      (Real.sqrt (2 * c))⁻¹ * (Real.sqrt s + n * Real.sqrt ε) := by
    rw [Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ 2 * c), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (sqrt_add_le_add_sqrt' hs (by positivity)).trans (le_of_eq ?_)
    congr 1
    rw [hη, show 2 * (ε * (n : ℝ) ^ 2 / 2) = (n : ℝ) ^ 2 * ε by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hnpos.le]
  calc ‖gradient w y₁‖ ≤ C₁ * ‖y₁ - xw‖ := hmv
    _ ≤ C₁ * ((Real.sqrt (2 * c))⁻¹ * (Real.sqrt s + n * Real.sqrt ε)) :=
        mul_le_mul_of_nonneg_left (hsq.trans hsplit) (by linarith)
    _ = _ := by ring

/-- **Lemma G, Step 2** (`w2p:lemG:step2`). In the situation of Step 1,
`|∇u(y₁) - ∇w(y₁)| ≤ n (2 C₁ ε)^{1/2}`. Graph dependencies: `w2p:lemG:step1`, `w2p:lem:4.d`,
`w2p:lem:N.a`, `w2p:eq:unifconv`. -/
theorem lemG_step2 (hn : 2 ≤ n) {CP : ℝ → ℝ} (hCP : IsModelFamily CP n) {Ω : Set (E n)}
    {u : (E n) → ℝ} {ε : ℝ} (h : NearUnitSolution Ω u ε) (hεg : ε ≤ lemGεg CP n) {w : (E n) → ℝ}
    (hw : IsModelSolution Ω w) {xw : E n} (hxw : xw ∈ Ω) (hmin : ∀ x ∈ closure Ω, w xw ≤ w x)
    {y₁ : E n} (hy₁ : y₁ ∈ Ω) {s : ℝ} (hs : 0 ≤ s) (hs₀ : s ≤ lemGs₀ CP n)
    (hus : ∀ x ∈ Ω, u y₁ ≤ u x + s) :
    ‖gradient u y₁ - gradient w y₁‖ ≤ n * Real.sqrt (2 * sectC₁ CP n * ε) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hball, hsq, hlt, -⟩ := lemG_step1 hn hCP h hεg hw hxw hmin hy₁ hs hs₀ hus
  set ρ₂ := sectRho₂ n
  set C₁ := sectC₁ CP n
  have hρ₂0 : 0 < ρ₂ := sectRho₂_pos n
  have hC₁1 : 1 ≤ C₁ := hCP.one_le_C₁
  have hc0 := hCP.c_pos
  have hc4 := hCP.c_le
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hε0 := h.eps_pos
  obtain ⟨hwb, -⟩ := (hCP.2 Ω h.isOpen h.convex h.ball_subset h.subset_ball).2 w hw
  set η := ε * n ^ 2 / 2 with hη
  have hη0 : 0 < η := by positivity
  have hd : ‖y₁ - xw‖ < ρ₂ / 2 := hsq.trans_lt hlt
  have hsub : ball y₁ (ρ₂ / 2) ⊆ ball xw ρ₂ := by
    intro y hy
    rw [mem_ball, dist_eq_norm] at hy ⊢
    calc ‖y - xw‖ = ‖(y - y₁) + (y₁ - xw)‖ := by abel_nf
      _ ≤ ‖y - y₁‖ + ‖y₁ - xw‖ := norm_add_le _ _
      _ < ρ₂ := by linarith
  have hPΩ : ball xw ρ₂ ⊆ Ω := fun x hx => (hball hx).1
  have hw2 : ContDiffOn ℝ 2 w (ball xw ρ₂) := (hw.2.1.of_le (by norm_num)).mono hPΩ
  have hwC : ∀ y ∈ ball xw ρ₂, ∀ v : E n, fderiv ℝ (fderiv ℝ w) y v v ≤ C₁ * ‖v‖ ^ 2 :=
    fun y hy v => by
      rw [fderiv_fderiv_eq_inner]
      exact (model_hessian_bounds h.isOpen hw hwb hρ₂0 hC₁1 y (hball hy) v).2
  -- `2 (η/C₁)^{1/2} < ρ₂/2`
  have hη' : η ≤ ρ₂ ^ 2 / 64 := by
    have h2η : ε * n ^ 2 ≤ sectC CP n * ρ₂ ^ 2 / 8 := by
      have : ε * n ^ 2 ≤ sectC CP n * ρ₂ ^ 2 / (8 * n ^ 2) * n ^ 2 :=
        mul_le_mul_of_nonneg_right hεg (by positivity)
      rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ (by positivity)] at this
    rw [hη]; nlinarith [sq_nonneg ρ₂]
  have ht : 2 * Real.sqrt (η / C₁) < ρ₂ / 2 := by
    have : Real.sqrt (η / C₁) ≤ ρ₂ / 8 := by
      rw [Real.sqrt_le_left (by positivity), div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg ρ₂]
    linarith
  have key := norm_gradient_sub_le h.convexOn hy₁ (h.differentiableAt hn hy₁) isOpen_ball hPΩ
    hsub hw2 hwC (h.abs_sub_model_le hn hw) hη0 (by linarith) ht
  refine key.trans (le_of_eq ?_)
  rw [show C₁ * (ε * (n : ℝ) ^ 2 / 2) = (n / 2) ^ 2 * (2 * C₁ * ε) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  ring

/-- Lemma G for a constant `C_P` satisfying the conclusion of Lemma M: with `c = c_{ρ₂}`,
`C₁ = C_P(n, ρ₂)`, `s₀ = c ρ₂²/8`, `ε_g = c ρ₂²/(8n²)`,
`C_g = n C₁ (2c)^{-1/2} + n (2C₁)^{1/2}`: if `(Ω, u)` satisfies `(H_ε)` with `ε ≤ ε_g` and
`y₁ ∈ Ω` has `u(y₁) ≤ min u + s`, `0 ≤ s ≤ s₀`, then `|∇u(y₁)| ≤ C_g (s^{1/2} + ε^{1/2})`. -/
theorem norm_gradient_le_near_minimum (hn : 2 ≤ n) {CP : ℝ → ℝ} (hCP : IsModelFamily CP n)
    {Ω : Set (E n)}
    {u : (E n) → ℝ} {ε : ℝ} (h : NearUnitSolution Ω u ε) (hεg : ε ≤ lemGεg CP n) {y₁ : E n}
    (hy₁ : y₁ ∈ Ω) {s : ℝ} (hs : 0 ≤ s) (hs₀ : s ≤ lemGs₀ CP n)
    (hus : ∀ x ∈ Ω, u y₁ ≤ u x + s) :
    ‖gradient u y₁‖ ≤ lemGCg CP n * (Real.sqrt s + Real.sqrt ε) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨⟨w, hw⟩, -⟩ := hCP.2 Ω h.isOpen h.convex h.ball_subset h.subset_ball
  obtain ⟨xw, hxw, hmin, -⟩ :=
    (hw.sectHyp h.isOpen h.convex h.ball_subset h.subset_ball h.eps_pos h.eps_le).exists_min hn
  have h1 := (lemG_step1 hn hCP h hεg hw hxw hmin hy₁ hs hs₀ hus).2.2.2
  have h2 := lemG_step2 hn hCP h hεg hw hxw hmin hy₁ hs hs₀ hus
  have hnpos : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hC₁ := hCP.one_le_C₁
  have hc0 := hCP.c_pos
  set A := sectC₁ CP n * (Real.sqrt (2 * sectC CP n))⁻¹
  have hA : 0 ≤ A := by positivity
  have hss := Real.sqrt_nonneg s
  have hse := Real.sqrt_nonneg ε
  have h2' : Real.sqrt (2 * sectC₁ CP n * ε) = Real.sqrt (2 * sectC₁ CP n) * Real.sqrt ε :=
    Real.sqrt_mul (by positivity) _
  have hB := Real.sqrt_nonneg (2 * sectC₁ CP n)
  calc ‖gradient u y₁‖ = ‖(gradient u y₁ - gradient w y₁) + gradient w y₁‖ := by abel_nf
    _ ≤ ‖gradient u y₁ - gradient w y₁‖ + ‖gradient w y₁‖ := norm_add_le _ _
    _ ≤ n * Real.sqrt (2 * sectC₁ CP n * ε) + A * (Real.sqrt s + n * Real.sqrt ε) :=
        add_le_add h2 h1
    _ ≤ lemGCg CP n * (Real.sqrt s + Real.sqrt ε) := by
        rw [h2']
        have hG : lemGCg CP n = n * A + n * Real.sqrt (2 * sectC₁ CP n) := by
          unfold lemGCg; ring
        rw [hG]
        nlinarith [mul_nonneg hA hss, mul_nonneg hA hse, mul_nonneg hB hss,
          mul_nonneg (mul_nonneg hA hss) (by linarith : (0 : ℝ) ≤ n - 1)]

end MongeAmpere

end
