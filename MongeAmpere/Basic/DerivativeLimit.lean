/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Uniform limits of derivatives under equicontinuity

Generic infrastructure for Lemma M, Step 6 (`w2p:lemM:step6`): passage to the limit in a sequence
of functions whose derivatives are equicontinuous.

The source invokes the Arzelà–Ascoli theorem (`ext:arzela-ascoli`) and then identifies the limits
of subsequences. Here the compactness argument is replaced by an interpolation inequality, which
gives convergence of the whole sequence directly: if `f_k → g` uniformly on a neighbourhood
`V ⊇ U` of margin `δ` and the derivatives `Df_k` are equicontinuous on `U` (uniformly in `k`),
then `Df_k` is uniformly Cauchy on `U`, because on a ball `B_t(x)`
`‖Dh(x)‖ ≤ 4 sup_{B_t(x)} |h| / t + sup_{y ∈ B_t(x)} ‖Dh(y) - Dh(x)‖` for `h = f_k - f_m`.
The limit of `Df_k` is then `Dg` (`hasFDerivAt_of_tendstoUniformlyOnFilter`).

## Main results

* `norm_fderiv_le_of_ball`: the interpolation inequality.
* `tendstoUniformlyOn_fderiv_of_equicontinuous`: uniform convergence of the derivatives.
* `equicontinuous_of_norm_fderiv_le`, `equicontinuous_of_holder`: the two sources of
  equicontinuity used in Step 6 (a uniform bound on the next derivative; a uniform Hölder bound).
* `opNorm_le_of_unit_norm₂`: the operator norm of a bilinear map from its values on unit
  vectors.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology

section Generic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Interpolation inequality.** If `f` has derivative `f'` on the ball `B_t(x)`, `‖f‖ ≤ A` and
`‖f'(y) - f'(x)‖ ≤ B` there, then `‖f'(x)‖ ≤ 4A/t + B`. -/
theorem norm_fderiv_le_of_ball {f : E → F} {f' : E → E →L[ℝ] F} {x : E} {t A B : ℝ}
    (ht : 0 < t) (hf : ∀ y ∈ ball x t, HasFDerivAt f (f' y) y)
    (hA : ∀ y ∈ ball x t, ‖f y‖ ≤ A) (hB : ∀ y ∈ ball x t, ‖f' y - f' x‖ ≤ B) :
    ‖f' x‖ ≤ 4 * A / t + B := by
  have hx : x ∈ ball x t := mem_ball_self ht
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA x hx)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x hx)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
  set y : E := x + (t / 2) • v
  have hyx : y - x = (t / 2) • v := by simp [y]
  have hnyx : ‖y - x‖ = t / 2 := by
    rw [hyx, norm_smul, hv, Real.norm_eq_abs, abs_of_pos (by positivity), mul_one]
  have hy : y ∈ ball x t := by
    rw [mem_ball, dist_eq_norm, hnyx]; linarith
  have hmv := (convex_ball x t).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => (hf z hz).hasFDerivWithinAt) hB hx hy
  rw [hnyx, hyx, map_smul] at hmv
  have h1 : ‖(t / 2) • f' x v‖ ≤ ‖f y‖ + ‖f x‖ + B * (t / 2) := by
    have := norm_sub_le (f y - f x) (f y - f x - (t / 2) • f' x v)
    have h2 : f y - f x - (f y - f x - (t / 2) • f' x v) = (t / 2) • f' x v := by abel
    rw [h2] at this
    have := norm_sub_le (f y) (f x)
    linarith
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at h1
  have h3 : t / 2 * ‖f' x v‖ ≤ 2 * A + B * (t / 2) := by
    linarith [hA y hy, hA x hx]
  have h4 : 4 * A / t + B = (2 * A + B * (t / 2)) / (t / 2) := by field_simp; ring
  rw [h4, le_div_iff₀ (by positivity)]
  linarith

/-- Equicontinuity of a sequence from a uniform bound on the derivatives: if eventually
`‖Df_k‖ ≤ K` on `V ⊇ ⋃_{x ∈ U} B_δ(x)`, then for every `ε > 0` there is `t > 0` with
`‖f_k(y) - f_k(x)‖ ≤ ε` for `x ∈ U`, `y ∈ B_t(x)`, eventually in `k`. -/
theorem equicontinuous_of_norm_fderiv_le {U V : Set E} {δ : ℝ} (hδ : 0 < δ)
    (hUV : ∀ x ∈ U, ball x δ ⊆ V) {f : ℕ → E → F} {K : ℝ}
    (hf : ∀ᶠ k in atTop, ∀ y ∈ V, DifferentiableAt ℝ (f k) y ∧ ‖fderiv ℝ (f k) y‖ ≤ K) :
    ∀ ε > 0, ∃ t > 0, ∀ᶠ k in atTop, ∀ x ∈ U, ∀ y ∈ ball x t, ‖f k y - f k x‖ ≤ ε := by
  intro ε hε
  set K' : ℝ := max K 1
  have hK' : 0 < K' := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨min δ (ε / K'), lt_min hδ (div_pos hε hK'), ?_⟩
  filter_upwards [hf] with k hk x hx y hy
  have hball : ball x (min δ (ε / K')) ⊆ V := (ball_subset_ball (min_le_left _ _)).trans
    (hUV x hx)
  have hmv := (convex_ball x (min δ (ε / K'))).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hk z (hball hz)).1)
    (fun z hz => ((hk z (hball hz)).2.trans (le_max_left K 1))) (mem_ball_self
      (lt_min hδ (div_pos hε hK'))) hy
  have hyx : ‖y - x‖ < ε / K' := by
    rw [← dist_eq_norm]; exact lt_of_lt_of_le hy (min_le_right _ _)
  calc ‖f k y - f k x‖ ≤ K' * ‖y - x‖ := hmv
    _ ≤ K' * (ε / K') := mul_le_mul_of_nonneg_left hyx.le hK'.le
    _ = ε := by field_simp

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Equicontinuity of a sequence from a uniform Hölder bound on balls of a fixed radius. -/
theorem equicontinuous_of_holder {U : Set E} {r K α : ℝ} (hr : 0 < r) (hα : 0 < α)
    {f : ℕ → E → F}
    (hf : ∀ᶠ k in atTop, ∀ x ∈ U, ∀ y ∈ ball x r, ‖f k y - f k x‖ ≤ K * dist y x ^ α) :
    ∀ ε > 0, ∃ t > 0, ∀ᶠ k in atTop, ∀ x ∈ U, ∀ y ∈ ball x t, ‖f k y - f k x‖ ≤ ε := by
  intro ε hε
  have hc : ContinuousAt (fun s : ℝ => |K| * s ^ α) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 α (Or.inr hα.le))
  obtain ⟨t₀, ht₀, ht₀'⟩ := Metric.continuousAt_iff.1 hc ε hε
  refine ⟨min r t₀, lt_min hr ht₀, ?_⟩
  filter_upwards [hf] with k hk x hx y hy
  have hd : dist y x < min r t₀ := hy
  have h1 := hk x hx y (lt_of_lt_of_le hd (min_le_left _ _))
  have h2 := ht₀' (x := dist y x) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    exact lt_of_lt_of_le hd (min_le_right _ _))
  rw [Real.zero_rpow hα.ne', mul_zero, Real.dist_eq, sub_zero] at h2
  have h3 : K * dist y x ^ α ≤ |K| * dist y x ^ α :=
    mul_le_mul_of_nonneg_right (le_abs_self K) (Real.rpow_nonneg dist_nonneg _)
  have h4 : 0 ≤ |K| * dist y x ^ α := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg dist_nonneg _)
  rw [abs_of_nonneg h4] at h2
  linarith

variable [CompleteSpace F]

/-- **Uniform limits of derivatives under equicontinuity** (replacing the Arzelà–Ascoli step of
`w2p:lemM:step6`). Let `U` be open, `B_δ(x) ⊆ V` for `x ∈ U`, `f_k → g` uniformly on `V`, the
`f_k` eventually differentiable on `V`, and the derivatives `Df_k` equicontinuous on `U` uniformly
in `k`. Then `g` is differentiable on `U` and `Df_k → Dg` uniformly on `U`. -/
theorem tendstoUniformlyOn_fderiv_of_equicontinuous {U V : Set E} (hU : IsOpen U) {δ : ℝ}
    (hδ : 0 < δ) (hUV : ∀ x ∈ U, ball x δ ⊆ V) {f : ℕ → E → F} {g : E → F}
    (hfg : TendstoUniformlyOn f g atTop V)
    (hd : ∀ᶠ k in atTop, ∀ y ∈ V, DifferentiableAt ℝ (f k) y)
    (heq : ∀ ε > 0, ∃ t > 0, ∀ᶠ k in atTop, ∀ x ∈ U, ∀ y ∈ ball x t,
      ‖fderiv ℝ (f k) y - fderiv ℝ (f k) x‖ ≤ ε) :
    (∀ x ∈ U, DifferentiableAt ℝ g x) ∧
      TendstoUniformlyOn (fun k => fderiv ℝ (f k)) (fderiv ℝ g) atTop U := by
  -- the derivatives are uniformly Cauchy on `U`
  have hcauchy : UniformCauchySeqOn (fun k => fderiv ℝ (f k)) atTop U := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨t₀, ht₀, hk₀⟩ := heq (ε / 6) (by positivity)
    set t : ℝ := min t₀ δ
    have ht : 0 < t := lt_min ht₀ hδ
    have hfc := (Metric.uniformCauchySeqOn_iff.1 hfg.uniformCauchySeqOn) (ε * t / 16)
      (by positivity)
    obtain ⟨N₁, hN₁⟩ := hfc
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hk₀.and hd)
    refine ⟨max N₁ N₂, fun m hm k hk x hx => ?_⟩
    have hm₁ : N₁ ≤ m := le_of_max_le_left hm
    have hk₁ : N₁ ≤ k := le_of_max_le_left hk
    obtain ⟨hem, hdm⟩ := hN₂ m (le_of_max_le_right hm)
    obtain ⟨hek, hdk⟩ := hN₂ k (le_of_max_le_right hk)
    have hball : ball x t ⊆ V := (ball_subset_ball (min_le_right _ _)).trans (hUV x hx)
    have hball₀ : ball x t ⊆ ball x t₀ := ball_subset_ball (min_le_left _ _)
    have key := norm_fderiv_le_of_ball (f := fun y => f m y - f k y)
      (f' := fun y => fderiv ℝ (f m) y - fderiv ℝ (f k) y) (x := x) (A := ε * t / 16)
      (B := ε / 3) ht
      (fun y hy => ((hdm y (hball hy)).hasFDerivAt.sub (hdk y (hball hy)).hasFDerivAt))
      (fun y hy => by
        have := hN₁ m hm₁ k hk₁ y (hball hy)
        rw [dist_eq_norm] at this
        exact this.le)
      (fun y hy => by
        have h1 := hem x hx y (hball₀ hy)
        have h2 := hek x hx y (hball₀ hy)
        have : fderiv ℝ (f m) y - fderiv ℝ (f k) y - (fderiv ℝ (f m) x - fderiv ℝ (f k) x) =
            (fderiv ℝ (f m) y - fderiv ℝ (f m) x) - (fderiv ℝ (f k) y - fderiv ℝ (f k) x) := by
          abel
        rw [this]
        refine (norm_sub_le _ _).trans ?_
        linarith)
    rw [dist_eq_norm]
    refine lt_of_le_of_lt key ?_
    have : 4 * (ε * t / 16) / t = ε / 4 := by field_simp; ring
    rw [this]
    linarith
  -- pointwise limits
  have hlim : ∀ x ∈ U, ∃ L, Tendsto (fun k => fderiv ℝ (f k) x) atTop (𝓝 L) := fun x hx =>
    cauchySeq_tendsto_of_complete (hcauchy.cauchySeq hx)
  choose! g' hg' using hlim
  have hunif : TendstoUniformlyOn (fun k => fderiv ℝ (f k)) g' atTop U :=
    hcauchy.tendstoUniformlyOn_of_tendsto hg'
  have hderiv : ∀ x ∈ U, HasFDerivAt g (g' x) x := by
    intro x hx
    have hUx : U ∈ 𝓝 x := hU.mem_nhds hx
    have hVx : V ∈ 𝓝 x := mem_of_superset (ball_mem_nhds x hδ) (hUV x hx)
    refine hasFDerivAt_of_tendstoUniformlyOnFilter (f := f)
      ((tendstoUniformlyOn_iff_tendstoUniformlyOnFilter.1 hunif).mono_right
        (le_principal_iff.2 hUx)) ?_ ?_
    · filter_upwards [hd.prod_mk hVx] with p hp
      exact (hp.1 p.2 hp.2).hasFDerivAt
    · filter_upwards [hVx] with y hy
      exact hfg.tendsto_at hy
  refine ⟨fun x hx => (hderiv x hx).differentiableAt, ?_⟩
  exact hunif.congr_right fun x hx => ((hderiv x hx).fderiv).symm

end Generic

section Multilinear

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- The norm of a bilinear map from its values on unit vectors. -/
theorem opNorm_le_of_unit_norm₂ {S : E →L[ℝ] E →L[ℝ] G} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a b : E, ‖a‖ = 1 → ‖b‖ = 1 → ‖S a b‖ ≤ C) : ‖S‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_of_unit_norm hC fun a ha =>
    ContinuousLinearMap.opNorm_le_of_unit_norm hC fun b hb => h a b ha hb

end Multilinear


end MongeAmpere

end
