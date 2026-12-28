/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.LinearDirichlet.KernelDerivative
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# The unit-scale lifting kernel

Part of step L5b of the linear Schauder theory used in the continuity method for (F7). Fix a unit
vector `e` (the inner normal of the flat boundary `T = {⟪x, e⟫ = 0}`). With the normalised bump `ψ`
(`ContDiffBump`, support `ball 0 1`, integral `1`) and a smooth `σ ≥ 1/8` with `σ s = s` for
`s ≥ 1/4`, the unit-scale operator `unitQ e h w = ∫ h y K(w, y) dy`,
`K(w, y) = σ²/2 σ⁻ⁿ ψ(σ⁻¹ (w - y))`, `σ = σ ⟪w, e⟫`, is `C^∞` for continuous `h` (Mathlib's
parametric convolution), equals `σ²/2 ∫ h (w - σ z) ψ z dz` (change of variables), and its iterated
derivatives at `e` are bounded by `C sup_{B₃(e)} |h|`
(`Elliptic/LinearDirichlet/KernelDerivative.lean`).

## Main results

* `liftPsi`, `liftSigma`, `liftKer`, `unitQ`: the constructions.
* `contDiff_unitQ`, `unitQ_eq`, `exists_unitQ_bound`.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff Convolution

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- The bump function used for the lifting. -/
noncomputable def liftBump : ContDiffBump (0 : E n) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The normalised bump `ψ`: smooth, nonnegative, supported in `ball 0 1`, integral `1`. -/
noncomputable def liftPsi (z : E n) : ℝ := (liftBump (n := n)).normed volume z

theorem contDiff_liftPsi : ContDiff ℝ ∞ (liftPsi (n := n)) :=
  (liftBump (n := n)).contDiff_normed

theorem continuous_liftPsi : Continuous (liftPsi (n := n)) :=
  (liftBump (n := n)).continuous_normed

theorem liftPsi_nonneg (z : E n) : 0 ≤ liftPsi z := (liftBump (n := n)).nonneg_normed z

theorem integral_liftPsi : ∫ z, liftPsi (n := n) z = 1 :=
  (liftBump (n := n)).integral_normed

theorem liftPsi_eq_zero {z : E n} (hz : 1 ≤ ‖z‖) : liftPsi z = 0 := by
  have : z ∉ Function.support (liftPsi (n := n)) := by
    unfold liftPsi
    rw [ContDiffBump.support_normed_eq, show (liftBump (n := n)).rOut = 1 from rfl]
    simpa using hz
  simpa using this

theorem hasCompactSupport_liftPsi : HasCompactSupport (liftPsi (n := n)) :=
  (liftBump (n := n)).hasCompactSupport_normed

/-- A smooth `σ ≥ 1/8` with `σ s = s` for `s ≥ 1/4`. -/
noncomputable def liftSigma (s : ℝ) : ℝ :=
  s * Real.smoothTransition (8 * s - 1) + (1 - Real.smoothTransition (8 * s - 1)) / 8

theorem contDiff_liftSigma : ContDiff ℝ ∞ liftSigma := by
  unfold liftSigma
  have h : ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition (8 * s - 1)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact (contDiff_id.mul h).add ((contDiff_const.sub h).div_const _)

theorem liftSigma_eq {s : ℝ} (hs : 1 / 4 ≤ s) : liftSigma s = s := by
  rw [liftSigma, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem le_liftSigma (s : ℝ) : 1 / 8 ≤ liftSigma s := by
  unfold liftSigma
  have h0 := Real.smoothTransition.nonneg (8 * s - 1)
  have h1 := Real.smoothTransition.le_one (8 * s - 1)
  rcases le_or_gt (8 * s - 1) 0 with hs | hs
  · rw [Real.smoothTransition.zero_of_nonpos hs]; norm_num
  · nlinarith

theorem liftSigma_pos (s : ℝ) : 0 < liftSigma s := lt_of_lt_of_le (by norm_num) (le_liftSigma s)

theorem liftSigma_le (s : ℝ) : liftSigma s ≤ |s| + 1 := by
  unfold liftSigma
  have h0 := Real.smoothTransition.nonneg (8 * s - 1)
  have h1 := Real.smoothTransition.le_one (8 * s - 1)
  have := le_abs_self s
  have := abs_nonneg s
  nlinarith

/-- The unit-scale kernel `K(p, u) = σ²/2 σ⁻ⁿ ψ(σ⁻¹ u)`, `σ = σ ⟪p, e⟫`. -/
noncomputable def liftKer (e : E n) (p u : E n) : ℝ :=
  liftSigma (inner ℝ p e) ^ 2 / 2 * (liftSigma (inner ℝ p e))⁻¹ ^ n *
    liftPsi ((liftSigma (inner ℝ p e))⁻¹ • u)

/-- The unit-scale lifting operator. -/
noncomputable def unitQ (e : E n) (h : (E n) → ℝ) (w : E n) : ℝ :=
  ∫ y, h y * liftKer e w (w - y)

theorem contDiff_liftKer (e : E n) :
    ContDiff ℝ ∞ (fun q : (E n) × (E n) => liftKer e q.1 q.2) := by
  have hs : ContDiff ℝ ∞ (fun q : (E n) × (E n) => liftSigma (inner ℝ q.1 e)) :=
    contDiff_liftSigma.comp (contDiff_fst.inner ℝ contDiff_const)
  have hinv : ContDiff ℝ ∞ (fun q : (E n) × (E n) => (liftSigma (inner ℝ q.1 e))⁻¹) :=
    hs.inv fun q => (liftSigma_pos _).ne'
  exact (((hs.pow 2).div_const 2).mul (hinv.pow n)).mul
    (contDiff_liftPsi.comp (hinv.smul contDiff_snd))

theorem contDiff_liftKer_sub (e : E n) :
    ContDiff ℝ ∞ (fun q : (E n) × (E n) => liftKer e q.1 (q.1 - q.2)) :=
  (contDiff_liftKer e).comp (contDiff_fst.prodMk (contDiff_fst.sub contDiff_snd))

theorem liftKer_eq_zero (e : E n) {p u : E n} (hu : liftSigma (inner ℝ p e) ≤ ‖u‖) :
    liftKer e p u = 0 := by
  unfold liftKer
  rw [liftPsi_eq_zero, mul_zero]
  have hσ := liftSigma_pos (inner ℝ p e)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hσ.le), inv_mul_eq_div, le_div_iff₀ hσ,
    one_mul]
  exact hu

theorem liftKer_eq_zero_of_le (e : E n) (he : ‖e‖ = 1) {p u : E n} (hu : ‖p‖ + 1 ≤ ‖u‖) :
    liftKer e p u = 0 := by
  refine liftKer_eq_zero e ((liftSigma_le _).trans (le_trans ?_ hu))
  have := abs_real_inner_le_norm p e
  rw [he, mul_one] at this
  linarith

theorem contDiff_unitQ (e : E n) (he : ‖e‖ = 1) {h : (E n) → ℝ} (hh : Continuous h) :
    ContDiff ℝ ∞ (unitQ e h) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  have hcd : ContDiffOn ℝ ∞ (fun x => (h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      liftKer e x) (id x)) (ball (0 : E n) (‖w‖ + 1)) := by
    refine contDiffOn_convolution_right_with_param_comp (ContinuousLinearMap.lsmul ℝ ℝ)
      contDiffOn_id isOpen_ball (isCompact_closedBall (0 : E n) (‖w‖ + 2)) ?_
      hh.locallyIntegrable (contDiff_liftKer e).contDiffOn
    intro p x hp hx
    rw [mem_ball, dist_zero_right] at hp
    rw [mem_closedBall, dist_zero_right, not_le] at hx
    exact liftKer_eq_zero_of_le e he (by linarith)
  have hw : w ∈ ball (0 : E n) (‖w‖ + 1) := by simp
  refine (hcd.contDiffAt (isOpen_ball.mem_nhds hw)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun x => by
    simp [unitQ, convolution_lsmul, smul_eq_mul]

/-- Change of variables: `unitQ e h w = σ²/2 ∫ h (w - σ z) ψ z dz`. -/
theorem unitQ_eq (e : E n) (h : (E n) → ℝ) (w : E n) :
    unitQ e h w = liftSigma (inner ℝ w e) ^ 2 / 2 *
      ∫ z, h (w - liftSigma (inner ℝ w e) • z) * liftPsi z := by
  set σ := liftSigma (inner ℝ w e) with hσdef
  have hσ : 0 < σ := liftSigma_pos _
  have h0 : unitQ e h w = σ ^ 2 / 2 * σ⁻¹ ^ n * ∫ y, h y * liftPsi (σ⁻¹ • (w - y)) := by
    rw [← integral_const_mul]
    unfold unitQ liftKer
    congr 1
    funext y
    rw [← hσdef]
    ring
  set G : (E n) → ℝ := fun u => h (w - u) * liftPsi (σ⁻¹ • u) with hG
  have h1 : (fun z : E n => h (w - σ • z) * liftPsi z) = fun z => G (σ • z) := by
    funext z
    simp only [hG, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]
  have h2 : ∫ u, G u = ∫ y, h y * liftPsi (σ⁻¹ • (w - y)) := by
    have h3 : ∫ y, h y * liftPsi (σ⁻¹ • (w - y)) = ∫ y, G (w + (-1 : ℝ) • y) := by
      congr 1; funext y; simp only [hG]; congr 2 <;> simp [sub_eq_add_neg]
    rw [h3, Measure.integral_comp_smul volume (fun y => G (w + y)), integral_add_left_eq_self]
    simp
  rw [h0, h1, Measure.integral_comp_smul, h2, finrank_euclideanSpace_fin, smul_eq_mul,
    abs_of_pos (by positivity), inv_pow]
  ring

/-- Unit-scale bound: the `k`-th derivative of `unitQ e h` at points of `ball e (1/2)` is at most
`C sup_{B₃(e)} |h|`. -/
theorem exists_unitQ_bound (e : E n) (he : ‖e‖ = 1) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : (E n) → ℝ) (M : ℝ), Continuous h → 0 ≤ M →
      (∀ y ∈ closedBall e 3, |h y| ≤ M) →
      ∀ w ∈ ball e (1 / 2), ‖iteratedFDeriv ℝ k (unitQ e h) w‖ ≤ C * M := by
  set K : (E n) × (E n) → ℝ := fun q => liftKer e q.1 (q.1 - q.2) with hKdef
  have hK : ContDiff ℝ ∞ K := contDiff_liftKer_sub e
  have hcpt : IsCompact (closedBall e (1 / 2) ×ˢ closedBall e 3) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn
    ((hK.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).continuousOn)
  refine ⟨max B 0 * volume.real (closedBall e 3), by positivity, ?_⟩
  intro h M hh hM0 hM w hw
  have hsupp : ∀ w ∈ ball e (1 / 2), ∀ y, 3 < dist y e → K (w, y) = 0 := by
    intro w hw y hy
    refine liftKer_eq_zero_of_le e he ?_
    rw [mem_ball, dist_eq_norm] at hw
    have h1 : ‖w‖ ≤ ‖w - e‖ + ‖e‖ := norm_le_norm_sub_add w e
    have h2 : dist y e ≤ dist y w + dist w e := dist_triangle y w e
    rw [dist_eq_norm y w, ← norm_neg (y - w), neg_sub, dist_eq_norm w e] at h2
    linarith
  have hF : ContDiff ℝ ∞ (fun w => ∫ y, h y * K (w, y)) := contDiff_unitQ e he hh
  have := norm_iteratedFDeriv_integral_kernel_le hK hh hF isOpen_ball hsupp k hM0
    (le_max_right B 0) hM (fun w hw y hy => (hB (w, y) ⟨ball_subset_closedBall hw, hy⟩).trans
      (le_max_left B 0)) hw
  calc ‖iteratedFDeriv ℝ k (unitQ e h) w‖ = ‖iteratedFDeriv ℝ k
        (fun w => ∫ y, h y * K (w, y)) w‖ := rfl
    _ ≤ M * max B 0 * volume.real (closedBall e 3) := this
    _ = max B 0 * volume.real (closedBall e 3) * M := by ring

end MongeAmpere

end
