/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Smooth.BoundaryRegularity.HolderClassAt
public import MongeAmpere.Elliptic.LinearDirichlet.BoundaryFlattening
public import MongeAmpere.Dirichlet.Smooth.Continuity.C2AlphaCompactness
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Tangential difference quotients at a flat boundary

Step S1 of the outline in `MongeAmpere/Dirichlet/Smooth/BoundaryRegularity/HolderClassAt.lean`. On half balls
`B_r(x₀)⁺ = ball x₀ r ∩ upperH e` (`⟪x₀, e⟫ = 0`), tangential translations `y ↦ y + s τ`
(`⟪τ, e⟫ = 0`) preserve the half space, so difference quotients `dq u τ s` of a `C^{2,α}` function
stay `C^{2,α}` and keep zero boundary values.

## Main results

* `cAlphaBound_dq_set_breg`, `hasC2AlphaBound_dq_set_breg`: difference quotients on sets.
* `continuousOn_zext_breg`: the extension by `0` across the flat boundary of a function tending
  to `0` there is continuous on the closed half ball.
* `exists_dir_of_dq_bdry`: uniform hypotheses of R2 (`exists_hasC2AlphaBound_halfBall_var_ball`)
  for `dq u τ s`, `0 < s < s₀`, give `∂_τ u ∈ C^{2,β}(B_ρ(x₀)⁺)` and `∂_τ u → 0` at the flat
  boundary.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped ContDiff

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-! ### Difference quotients on sets -/

theorem cAlphaBound_dq_set_breg {h : (E n) → ℝ} {τ : E n} {V V' : Set (E n)} {s α K : ℝ}
    (hs : 0 < s) (hseg : ∀ z ∈ V, ∀ t ∈ Icc 0 s, z + t • τ ∈ V')
    (hd : ∀ y ∈ V', DifferentiableAt ℝ h y)
    (hK : CAlphaBound V' (fun y => fderiv ℝ h y τ) α K) :
    CAlphaBound V (dq h τ s) α K := by
  intro x hx y hy
  constructor
  · have h1 := abs_sub_le_of_dir hs.le (fun t ht => hd _ (hseg x hx t ht))
      (fun t ht => hK.abs_le (hseg x hx t ht))
    rw [dq, abs_mul, abs_inv, abs_of_pos hs, inv_mul_le_iff₀ hs]
    linarith
  set d : E n := y - x with hd_def
  have hxd : ∀ t ∈ Icc 0 s, x + t • τ + d = y + t • τ := fun t _ => by
    rw [hd_def]; abel
  have hmx : ∀ t ∈ Icc 0 s, x + t • τ ∈ V' := fun t ht => hseg x hx t ht
  have hmy : ∀ t ∈ Icc 0 s, x + t • τ + d ∈ V' := fun t ht => by
    rw [hxd t ht]; exact hseg y hy t ht
  have hdd : ∀ t ∈ Icc 0 s, DifferentiableAt ℝ (fun z => h (z + d)) (x + t • τ) := fun t ht =>
    (differentiableAt_comp_add_right d).2 (hd _ (hmy t ht))
  have hφd : ∀ t ∈ Icc 0 s, DifferentiableAt ℝ (fun z => h z - h (z + d)) (x + t • τ) :=
    fun t ht => (hd _ (hmx t ht)).sub (hdd t ht)
  have hφb : ∀ t ∈ Icc 0 s, |fderiv ℝ (fun z => h z - h (z + d)) (x + t • τ) τ| ≤
      K * dist x y ^ α := fun t ht => by
    rw [fderiv_fun_sub (hd _ (hmx t ht)) (hdd t ht), fderiv_comp_add_right]
    have := (hK _ (hmx t ht) _ (hmy t ht)).2
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, hd_def, ← dist_eq_norm, dist_comm] at this
    simpa using this
  have h1 := abs_sub_le_of_dir hs.le hφd hφb
  have e1 : (h (x + s • τ) - h (x + s • τ + d)) - (h x - h (x + d)) =
      (h (x + s • τ) - h x) - (h (y + s • τ) - h y) := by
    rw [hxd s (right_mem_Icc.2 hs.le), show x + d = y by rw [hd_def]; abel]
    ring
  rw [e1] at h1
  have e2 : dq h τ s x - dq h τ s y = s⁻¹ * ((h (x + s • τ) - h x) - (h (y + s • τ) - h y)) := by
    simp only [dq]; ring
  rw [e2, abs_mul, abs_inv, abs_of_pos hs, inv_mul_le_iff₀ hs]
  linarith

theorem hasC2AlphaBound_dq_set_breg {u : (E n) → ℝ} {τ : E n} {V V' : Set (E n)} {s β C : ℝ}
    (hV : IsOpen V) (hs : 0 < s) (hm0 : ∀ z ∈ V, z ∈ V') (hms : ∀ z ∈ V, z + s • τ ∈ V')
    (hu : MongeAmpere.HasC2AlphaBound V' u β C) :
    MongeAmpere.HasC2AlphaBound V (dq u τ s) β (s⁻¹ * (2 * C)) := by
  have hc : ∀ z ∈ V', ContDiffAt ℝ 2 u z := fun z hz => hu.2.1.contDiffAt (hu.1.mem_nhds hz)
  have hd1 : ∀ z ∈ V', DifferentiableAt ℝ u z := fun z hz =>
    (hc z hz).differentiableAt (by norm_num)
  have hd2 : ∀ z ∈ V', DifferentiableAt ℝ (fderiv ℝ u) z := fun z hz =>
    ((hc z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdq : dq u τ s = fun y => s⁻¹ • (u (y + s • τ) - u y) := by
    funext y; simp [dq, smul_eq_mul]
  have hF1 : ∀ z ∈ V, fderiv ℝ (dq u τ s) z =
      s⁻¹ • (fderiv ℝ u (z + s • τ) - fderiv ℝ u z) := fun z hz => by
    rw [hdq]; exact (hasFDerivAt_dq_aux (hd1 _ (hms z hz)) (hd1 _ (hm0 z hz))).fderiv
  have hF2 : ∀ z ∈ V, fderiv ℝ (fderiv ℝ (dq u τ s)) z =
      s⁻¹ • (fderiv ℝ (fderiv ℝ u) (z + s • τ) - fderiv ℝ (fderiv ℝ u) z) := fun z hz => by
    have hev : fderiv ℝ (dq u τ s) =ᶠ[𝓝 z]
        fun y => s⁻¹ • (fderiv ℝ u (y + s • τ) - fderiv ℝ u y) := by
      filter_upwards [hV.mem_nhds hz] with y hy using hF1 y hy
    rw [hev.fderiv_eq]
    exact (hasFDerivAt_dq_aux (hd2 _ (hms z hz)) (hd2 _ (hm0 z hz))).fderiv
  have hcd : ContDiffOn ℝ 2 (dq u τ s) V := by
    rw [hdq]
    refine ContDiffOn.const_smul s⁻¹ (ContDiffOn.sub ?_ (hu.2.1.mono hm0))
    exact hu.2.1.comp (contDiffOn_id.add contDiffOn_const) hms
  have hsi : 0 ≤ s⁻¹ := inv_nonneg.2 hs.le
  refine ⟨hV, hcd, fun x hx y hy => ?_⟩
  obtain ⟨a0, a1, a2, a3⟩ := hu.2.2 _ (hms x hx) _ (hms y hy)
  obtain ⟨b0, b1, b2, b3⟩ := hu.2.2 _ (hm0 x hx) _ (hm0 y hy)
  rw [hF1 x hx, hF2 x hx, hF2 y hy]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dq, abs_mul, abs_of_nonneg hsi]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hsi
    linarith [(hu.2.2 _ (hm0 x hx) _ (hm0 x hx)).1]
  · rw [norm_smul, Real.norm_of_nonneg hsi]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hsi
    linarith
  · rw [norm_smul_bilin, Real.norm_of_nonneg hsi]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le_bilin _ _).trans ?_) hsi
    linarith
  · rw [smul_sub_bilin, norm_smul_bilin, Real.norm_of_nonneg hsi, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hsi
    have e1 : fderiv ℝ (fderiv ℝ u) (x + s • τ) - fderiv ℝ (fderiv ℝ u) x -
        (fderiv ℝ (fderiv ℝ u) (y + s • τ) - fderiv ℝ (fderiv ℝ u) y) =
        (fderiv ℝ (fderiv ℝ u) (x + s • τ) - fderiv ℝ (fderiv ℝ u) (y + s • τ)) -
        (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) := by abel
    rw [e1]
    refine (norm_sub_le_bilin _ _).trans ?_
    rw [show dist (x + s • τ) (y + s • τ) = dist x y by
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub]] at a3
    linarith

/-- Tangential segments stay in the half ball. -/
theorem mem_halfBall_of_dir_breg {e τ x₀ z : E n} (hτ : inner ℝ τ e = (0 : ℝ)) {ρ R s t : ℝ}
    (hz : z ∈ ball x₀ ρ ∩ upperH e) (ht : t ∈ Icc 0 s) (hR : ρ + s * ‖τ‖ ≤ R) :
    z + t • τ ∈ ball x₀ R ∩ upperH e := by
  refine ⟨mem_ball_of_dir hz.1 ht hR, ?_⟩
  change 0 < inner ℝ (z + t • τ) e
  rw [inner_add_left, real_inner_smul_left, hτ, mul_zero, add_zero]
  exact hz.2

/-! ### Extension by zero across the flat boundary -/

theorem continuousOn_zext_breg {e x₀ : E n} {r : ℝ} {f : (E n) → ℝ}
    (hc : ContinuousOn f (ball x₀ r ∩ upperH e))
    (h0 : ∀ y ∈ ball x₀ r, inner ℝ y e = (0 : ℝ) → Tendsto f (𝓝[upperH e] y) (𝓝 0)) :
    ContinuousOn (fun y => if 0 < inner ℝ y e then f y else 0)
      (ball x₀ r ∩ {y | 0 ≤ inner ℝ y e}) := by
  intro y hy
  rcases (show (0 : ℝ) ≤ inner ℝ y e from hy.2).lt_or_eq with hpos | hzero
  · have hmem : ball x₀ r ∩ upperH e ∈ 𝓝 y :=
      (isOpen_ball_inter_upperH_breg x₀ e r).mem_nhds ⟨hy.1, hpos⟩
    have hev : (fun y => if 0 < inner ℝ y e then f y else 0) =ᶠ[𝓝 y] f := by
      filter_upwards [hmem] with z hz
      rw [if_pos (show 0 < inner ℝ z e from hz.2)]
    refine ContinuousAt.continuousWithinAt ?_
    exact ((hc.continuousAt hmem).congr hev.symm)
  · have hy0 : (if 0 < inner ℝ y e then f y else 0) = 0 := by
      rw [← hzero]; simp
    rw [ContinuousWithinAt, hy0, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have ht := h0 y hy.1 hzero.symm
    rw [Metric.tendsto_nhdsWithin_nhds] at ht
    obtain ⟨δ, hδ, hδε⟩ := ht ε hε
    refine ⟨δ, hδ, fun z _ hz => ?_⟩
    by_cases hze : 0 < inner ℝ z e
    · rw [if_pos hze]; exact hδε hze hz
    · rw [if_neg hze, dist_self]; exact hε

/-- Points of the flat boundary are in the closure of the half ball. -/
theorem mem_closure_halfBall_breg {e x₀ y : E n} (he : ‖e‖ = 1) {ρ : ℝ} (hy : y ∈ ball x₀ ρ)
    (hye : inner ℝ y e = (0 : ℝ)) : y ∈ closure (ball x₀ ρ ∩ upperH e) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hd : 0 < ρ - dist y x₀ := by rw [mem_ball] at hy; linarith
  set t : ℝ := min (ε / 2) ((ρ - dist y x₀) / 2) with ht
  have ht0 : 0 < t := lt_min (by positivity) (by positivity)
  have hnorm : ‖t • e‖ = t := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg ht0.le]
  refine ⟨y + t • e, ⟨?_, ?_⟩, ?_⟩
  · rw [mem_ball]
    calc dist (y + t • e) x₀ ≤ dist (y + t • e) y + dist y x₀ := dist_triangle _ _ _
      _ = t + dist y x₀ := by rw [dist_eq_norm, add_sub_cancel_left, hnorm]
      _ < ρ := by linarith [min_le_right (ε / 2) ((ρ - dist y x₀) / 2)]
  · change 0 < inner ℝ (y + t • e) e
    rw [inner_add_left, real_inner_smul_left, hye, real_inner_self_eq_norm_sq, he]
    simpa using ht0
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, hnorm]
    linarith [min_le_left (ε / 2) ((ρ - dist y x₀) / 2)]

theorem closure_halfBall_subset_breg {e x₀ : E n} {ρ : ℝ} :
    closure (ball x₀ ρ ∩ upperH e) ⊆ closedBall x₀ ρ ∩ {y | 0 ≤ inner ℝ y e} := by
  refine closure_minimal (inter_subset_inter ball_subset_closedBall
    fun y (hy : 0 < inner ℝ y e) => show 0 ≤ inner ℝ y e from hy.le) ?_
  exact isClosed_closedBall.inter (isClosed_le continuous_const
    (continuous_id.inner continuous_const))

/-! ### The limit step -/

/-- **Tangential difference quotients to derivatives at the flat boundary.** Uniform
hypotheses of the rescaled R2 estimate for `dq u τ s` (`0 < s < s₀`) on `B_r(x₀)⁺` give
`∂_τ u ∈ C^{2,β}(B_ρ(x₀)⁺)` and `∂_τ u → 0` at the flat boundary. -/
theorem exists_dir_of_dq_bdry [NeZero n] {e τ x₀ : E n} (he : ‖e‖ = 1)
    (hx₀ : inner ℝ x₀ e = (0 : ℝ)) {β θ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hθ : 0 < θ)
    {u : (E n) → ℝ} {r s₀ M Ff : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hs₀ : 0 < s₀)
    {a : ℝ → (E n) → Matrix (Fin n) (Fin n) ℝ} {b : ℝ → (E n) → E n} {F : ℝ → (E n) → ℝ}
    (hdu : ∀ y ∈ ball x₀ r ∩ upperH e, DifferentiableAt ℝ u y)
    (hsym : ∀ s ∈ Ioo 0 s₀, ∀ y ∈ ball x₀ r ∩ upperH e, (a s y).IsSymm)
    (hell : ∀ s ∈ Ioo 0 s₀, ∀ y ∈ ball x₀ r ∩ upperH e, ∀ ξ : E n,
      θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a s y i j * ξ i * ξ j)
    (ha : ∀ s ∈ Ioo 0 s₀, ∀ i j, CAlphaBound (ball x₀ r ∩ upperH e) (fun y => a s y i j) β θ⁻¹)
    (hb : ∀ s ∈ Ioo 0 s₀, ∀ i, CAlphaBound (ball x₀ r ∩ upperH e) (fun y => b s y i) β θ⁻¹)
    (hreg : ∀ s ∈ Ioo 0 s₀, ∃ C',
      MongeAmpere.HasC2AlphaBound (ball x₀ r ∩ upperH e) (dq u τ s) β C')
    (h0 : ∀ s ∈ Ioo 0 s₀, ∀ y ∈ ball x₀ r, inner ℝ y e = (0 : ℝ) →
      Tendsto (dq u τ s) (𝓝[upperH e] y) (𝓝 0))
    (heq : ∀ s ∈ Ioo 0 s₀, ∀ y ∈ ball x₀ r ∩ upperH e, linOp (a s) (b s) (dq u τ s) y = F s y)
    (hF : ∀ s ∈ Ioo 0 s₀, CAlphaBound (ball x₀ r ∩ upperH e) (F s) β Ff)
    (hM : ∀ s ∈ Ioo 0 s₀, ∀ y ∈ ball x₀ r ∩ upperH e, |dq u τ s y| ≤ M) :
    ∃ ρ > 0, (∃ C, MongeAmpere.HasC2AlphaBound (ball x₀ ρ ∩ upperH e)
      (fun y => fderiv ℝ u y τ) β C) ∧ ∀ y ∈ ball x₀ ρ, inner ℝ y e = (0 : ℝ) →
        Tendsto (fun y => fderiv ℝ u y τ) (𝓝[upperH e] y) (𝓝 0) := by
  obtain ⟨C, ρ, hC, hρ, hR2⟩ := exists_hasC2AlphaBound_halfBall_var_ball (n := n) he hβ₀ hβ₁ hθ
  set B : Set (E n) := ball x₀ r ∩ upperH e with hB
  set z : ℝ → (E n) → ℝ := fun s y => if 0 < inner ℝ y e then dq u τ s y else 0 with hz
  have hzB : ∀ s, EqOn (dq u τ s) (z s) B := fun s y hy => by
    simp only [hz]; rw [if_pos (show 0 < inner ℝ y e from hy.2)]
  set ρ' : ℝ := min ρ 1 * r / 2 with hρ'
  have hρ'0 : 0 < ρ' := by positivity
  have hρ'1 : ρ' ≤ ρ * r := by
    rw [hρ']; nlinarith [min_le_left ρ 1, min_le_right ρ 1, lt_min hρ one_pos]
  have hρ'2 : ρ' < r := by
    rw [hρ']; nlinarith [min_le_right ρ 1, lt_min hρ one_pos]
  set V : Set (E n) := ball x₀ ρ' ∩ upperH e with hV
  set K₁ : ℝ := C * (M + r ^ 2 * Ff) / (r ^ 2 * r ^ β) with hK₁
  have hbd : ∀ s ∈ Ioo 0 s₀, MongeAmpere.HasC2AlphaBound V (z s) β K₁ := by
    intro s hs
    obtain ⟨C', hC'⟩ := hreg s hs
    have hcont : ContinuousOn (dq u τ s) B := hC'.2.1.continuousOn
    have hzc := continuousOn_zext_breg hcont (h0 s hs)
    have hR := hR2 x₀ hx₀ r hr hr1 (a s) (b s) (z s) (F s) M Ff (hsym s hs) (hell s hs)
      (ha s hs) (hb s hs) ⟨C', hasC2AlphaBound_congr_dq hC' (hzB s)⟩ hzc
      (fun y _ hye => by simp only [hz]; rw [if_neg (by rw [hye]; exact lt_irrefl 0)])
      (fun y hy => by
        rw [← heq s hs y hy]
        refine linOp_congr_of_eventuallyEq _ _ ?_
        filter_upwards [(isOpen_ball_inter_upperH_breg x₀ e r).mem_nhds hy] with w hw
        exact (hzB s hw).symm)
      (hF s hs) (fun y hy => by rw [← hzB s hy]; exact hM s hs y hy)
    exact hasC2AlphaBound_mono (isOpen_ball_inter_upperH_breg x₀ e ρ')
      (inter_subset_inter_left _ (ball_subset_ball hρ'1)) hR
  -- the sequence `σ k = s₀ / (k + 2)`
  set σ : ℕ → ℝ := fun k => s₀ / ((k : ℝ) + 2) with hσ
  have hσmem : ∀ k, σ k ∈ Ioo 0 s₀ := fun k => by
    have hk : (1 : ℝ) < (k : ℝ) + 2 := by have := k.cast_nonneg (α := ℝ); linarith
    refine ⟨div_pos hs₀ (by linarith), ?_⟩
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have hσlim : Tendsto σ atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    simpa using h1.const_div_atTop s₀ |>.congr fun k => rfl
  have hclos : closure V ⊆ ball x₀ r ∩ {y | 0 ≤ inner ℝ y e} := fun y hy => by
    have := closure_halfBall_subset_breg hy
    exact ⟨closedBall_subset_ball hρ'2 this.1, this.2⟩
  have hwc : ∀ k, ContinuousOn (z (σ k)) (closure V) := fun k => by
    obtain ⟨C', hC'⟩ := hreg _ (hσmem k)
    exact (continuousOn_zext_breg hC'.2.1.continuousOn (h0 _ (hσmem k))).mono hclos
  have hVb : Bornology.IsBounded V := isBounded_ball.subset inter_subset_left
  have hVc : Convex ℝ V := (convex_ball x₀ ρ').inter (convex_upperH_breg e)
  obtain ⟨φ, hφ, v, hvc, hv, hvu, -⟩ := exists_limit_of_hasC2AlphaBound hVb hVc hβ₀ hwc
    fun k => hbd _ (hσmem k)
  have hσφ : Tendsto (fun k => σ (φ k)) atTop (𝓝 0) := hσlim.comp hφ.tendsto_atTop
  have hlim : EqOn v (fun y => fderiv ℝ u y τ) V := fun y hy => by
    have h1 := hvu.tendsto_at (subset_closure hy)
    have h2 := tendsto_dq (e := τ) (hdu y ⟨ball_subset_ball hρ'2.le hy.1, hy.2⟩) hσφ
      (fun k => (hσmem _).1.ne')
    have h3 : (fun k => z (σ (φ k)) y) = fun k => dq u τ (σ (φ k)) y := funext fun k =>
      (hzB _ ⟨ball_subset_ball hρ'2.le hy.1, hy.2⟩).symm
    rw [h3] at h1
    exact tendsto_nhds_unique h1 h2
  refine ⟨ρ', hρ'0, ⟨K₁, hasC2AlphaBound_congr_dq hv hlim⟩, fun y hy hye => ?_⟩
  have hycl : y ∈ closure V := mem_closure_halfBall_breg he hy hye
  have hv0 : v y = 0 := by
    have h1 := hvu.tendsto_at hycl
    have h3 : (fun k => z (σ (φ k)) y) = fun _ => 0 := funext fun k => by
      simp only [hz]; rw [if_neg (by rw [hye]; exact lt_irrefl 0)]
    rw [h3] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hnhds : 𝓝[V] y = 𝓝[upperH e] y :=
    nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hy))
  have h1 : Tendsto v (𝓝[V] y) (𝓝 0) := by
    rw [← hv0]; exact (hvc y hycl).mono subset_closure
  rw [← hnhds]
  exact h1.congr' (eventually_nhdsWithin_of_forall fun w hw => hlim hw)

end MongeAmpere

end
