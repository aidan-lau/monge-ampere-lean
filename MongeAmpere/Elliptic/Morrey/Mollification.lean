/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.WithDensity
import MongeAmpere.Elliptic.Morrey.C1Estimate

/-!
# Mollification for Morrey's embedding

Facts about mollification `ρ ⋆ w` with the normed bump `ρ`, used for the external input (F11)
(`w2p:F:morrey`).

## Main results

* `lintegral_moll_rpow_le`: `‖ρ ⋆ g‖_{L^p} ≤ ‖g‖_{L^p}` (Jensen and Tonelli).
* `fderiv_moll_apply`: if `g` is the weak derivative `∂_j w` on `V` and the support of the
  bump centred at `x` lies in `V`, then `∂_j (ρ ⋆ w)(x) = (ρ ⋆ g)(x)`.
* `bumpSeq`, `ae_tendsto_moll`: a standard sequence of bumps, and almost everywhere convergence
  of the mollifications (Lebesgue differentiation).
-/

public section

open Set Metric Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal Convolution ContDiff

namespace MongeAmpere


variable {m : ℕ}

/-- Jensen's inequality `(∫ ρ a)^p ≤ ∫ ρ a^p` for a probability density `ρ`, `p > 1`. -/
theorem rpow_lintegral_mul_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ρ a : α → ℝ≥0∞} (hρ : Measurable ρ) (ha : Measurable a) (h1 : ∫⁻ x, ρ x ∂μ = 1) {p : ℝ}
    (hp : 1 < p) : (∫⁻ x, ρ x * a x ∂μ) ^ p ≤ ∫⁻ x, ρ x * a x ^ p ∂μ := by
  have huniv : μ.withDensity ρ univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h1]
  have := lintegral_le_lintegral_rpow_mul (μ.withDensity ρ) ha.aemeasurable hp
  rw [huniv, ENNReal.one_rpow, mul_one, lintegral_withDensity_eq_lintegral_mul _ hρ ha,
    lintegral_withDensity_eq_lintegral_mul _ hρ (ha.pow_const p)] at this
  have h2 := ENNReal.rpow_le_rpow this (by linarith : (0 : ℝ) ≤ p)
  rw [one_div, ENNReal.rpow_inv_rpow (by linarith)] at h2
  simpa only [Pi.mul_apply] using h2

/-- Mollification does not increase the `L^p` norm: `‖ρ ⋆ g‖_p ≤ ‖g‖_p`. -/
theorem lintegral_moll_rpow_le (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : Measurable g) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, ‖(φ.normed volume ⋆[lsmul ℝ ℝ, volume] g) x‖ₑ ^ p ≤ ∫⁻ x, ‖g x‖ₑ ^ p := by
  set ρ := φ.normed volume with hρ
  set R : EuclideanSpace ℝ (Fin m) → ℝ≥0∞ := fun t => ENNReal.ofReal (ρ t) with hR
  have hRm : Measurable R := φ.continuous_normed.measurable.ennreal_ofReal
  have hR1 : ∫⁻ t, R t = 1 := by
    rw [hR, ← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed
      (Eventually.of_forall fun t => φ.nonneg_normed t), φ.integral_normed, ENNReal.ofReal_one]
  have hpt : ∀ x, ‖(ρ ⋆[lsmul ℝ ℝ, volume] g) x‖ₑ ^ p ≤
      ∫⁻ t, R t * ‖g (x - t)‖ₑ ^ p := by
    intro x
    have h1 : ‖(ρ ⋆[lsmul ℝ ℝ, volume] g) x‖ₑ ≤ ∫⁻ t, R t * ‖g (x - t)‖ₑ := by
      rw [convolution_def]
      refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun t => ?_))
      simp only [lsmul_apply, smul_eq_mul, eNorm_mul, R]
      rw [Real.eNorm_of_nonneg (φ.nonneg_normed t)]
    refine (ENNReal.rpow_le_rpow h1 (by linarith)).trans ?_
    exact rpow_lintegral_mul_le volume hRm (hg.comp (measurable_const_sub x)).eNorm hR1 hp
  have hmeas : Measurable (Function.uncurry fun (x t : EuclideanSpace ℝ (Fin m)) =>
      R t * ‖g (x - t)‖ₑ ^ p) :=
    (hRm.comp measurable_snd).mul ((hg.comp measurable_sub).eNorm.pow_const p)
  calc ∫⁻ x, ‖(ρ ⋆[lsmul ℝ ℝ, volume] g) x‖ₑ ^ p
      ≤ ∫⁻ x, ∫⁻ t, R t * ‖g (x - t)‖ₑ ^ p := lintegral_mono hpt
    _ = ∫⁻ t, ∫⁻ x, R t * ‖g (x - t)‖ₑ ^ p := lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ t, R t * ∫⁻ x, ‖g x‖ₑ ^ p := by
        refine lintegral_congr fun t => ?_
        have hm : Measurable fun x => ‖g (x - t)‖ₑ ^ p :=
          (hg.comp (measurable_sub_const t)).eNorm.pow_const p
        rw [lintegral_const_mul _ hm,
          lintegral_sub_right_eq_self (fun x => ‖g x‖ₑ ^ p) t]
    _ = ∫⁻ x, ‖g x‖ₑ ^ p := by rw [lintegral_mul_const _ hRm, hR1, one_mul]

/-- If `g` is the weak derivative `∂_j w` on `V` and `closedBall x rOut ⊆ V`, then
`∂_j (ρ ⋆ w)(x) = (ρ ⋆ g)(x)`. -/
theorem fderiv_moll_apply (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    {V : Set (EuclideanSpace ℝ (Fin m))} {w g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hw : LocallyIntegrable w volume) {j : Fin m}
    (hwg : ∀ ψ : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ V →
        ∫ x, w x * fderiv ℝ ψ x (EuclideanSpace.single j 1) = -∫ x, g x * ψ x)
    {x : EuclideanSpace ℝ (Fin m)} (hx : closedBall x φ.rOut ⊆ V) :
    fderiv ℝ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] w) x (EuclideanSpace.single j 1) =
      (φ.normed volume ⋆[lsmul ℝ ℝ, volume] g) x := by
  set ρ := φ.normed volume with hρ
  set e : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j 1
  have hflip : ρ ⋆[lsmul ℝ ℝ, volume] w = w ⋆[(lsmul ℝ ℝ).flip, volume] ρ :=
    (convolution_flip _).symm
  have hρ1 : ContDiff ℝ 1 ρ := φ.contDiff_normed
  have hd := φ.hasCompactSupport_normed.hasFDerivAt_convolution_right ((lsmul ℝ ℝ).flip) hw
    hρ1 x
  rw [hflip, hd.fderiv, convolution_precompR_apply _ hw (φ.hasCompactSupport_normed.fderiv ℝ)
    (hρ1.continuous_fderiv one_ne_zero) x e, convolution_def, convolution_eq_swap]
  simp only [flip_apply, lsmul_apply, smul_eq_mul]
  set ψ : EuclideanSpace ℝ (Fin m) → ℝ := fun t => ρ (x - t) with hψ
  have hψs : ContDiff ℝ ∞ ψ := φ.contDiff_normed.comp (contDiff_const.sub contDiff_id)
  have hψd : ∀ t, fderiv ℝ ψ t e = -fderiv ℝ ρ (x - t) e := by
    intro t
    have h := ((hρ1.differentiable one_ne_zero) (x - t)).hasFDerivAt.comp t
      ((hasFDerivAt_id t).const_sub x)
    have h' : HasFDerivAt ψ ((fderiv ℝ ρ (x - t)).comp (-ContinuousLinearMap.id ℝ _)) t := h
    rw [h'.fderiv]
    simp
  have hsupp : tsupport ψ ⊆ closedBall x φ.rOut := by
    refine closure_minimal (fun t ht => ?_) isClosed_closedBall
    have : x - t ∈ Function.support ρ := ht
    rw [φ.support_normed_eq, mem_ball, dist_zero_right] at this
    rw [mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub]
    exact this.le
  have hψc : HasCompactSupport ψ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall x _) (isClosed_tsupport _) hsupp
  have h := hwg ψ hψs hψc (hsupp.trans hx)
  simp only [hψd, mul_neg, integral_neg, neg_inj] at h
  calc ∫ t, fderiv ℝ ρ (x - t) e * w t = ∫ t, w t * fderiv ℝ ρ (x - t) e := by
        simp_rw [mul_comm]
    _ = ∫ t, g t * ψ t := h
    _ = ∫ t, ρ (x - t) * g t := by simp_rw [mul_comm (g _)]; rfl

/-- The standard sequence of bumps with `rOut = 1/(n+1)`. -/
@[expose] noncomputable def bumpSeq (m : ℕ) (n : ℕ) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin m)) where
  rIn := 1 / (2 * (n + 1))
  rOut := 1 / (n + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    apply one_div_lt_one_div_of_lt (by positivity); linarith

/-- The outer radius of `bumpSeq m n`. -/
theorem bumpSeq_rOut (n : ℕ) : (bumpSeq m n).rOut = 1 / (n + 1) := rfl

/-- The outer radii of `bumpSeq m n` tend to `0`. -/
theorem tendsto_bumpSeq_rOut : Tendsto (fun n => (bumpSeq m n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The radii of `bumpSeq m n` have bounded ratio. -/
theorem bumpSeq_rOut_le (n : ℕ) : (bumpSeq m n).rOut ≤ 2 * (bumpSeq m n).rIn := by
  simp only [bumpSeq]
  rw [mul_one_div, ← div_div, div_self two_ne_zero]

/-- The mollifications of a locally integrable function converge to it almost everywhere. -/
theorem ae_tendsto_moll {w : EuclideanSpace ℝ (Fin m) → ℝ} (hw : LocallyIntegrable w volume) :
    ∀ᵐ x, Tendsto (fun n => ((bumpSeq m n).normed volume ⋆[lsmul ℝ ℝ, volume] w) x) atTop
      (𝓝 (w x)) :=
  ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable tendsto_bumpSeq_rOut
    (Eventually.of_forall bumpSeq_rOut_le) hw

end MongeAmpere

end
