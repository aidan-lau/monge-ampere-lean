/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Basic.Hessian
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# A smooth convex ramp and the Hessian of `H ∘ φ` (for (F7))

`smoothRamp t = ∫₀ᵗ smoothTransition` is a `C^∞` convex nondecreasing function with
`smoothRamp = 0` on `(-∞, 0]` and `smoothRamp t = t - (1 - smoothRamp 1)` on `[1, ∞)`
(`smoothRamp_of_nonpos`, `smoothRamp_of_one_le`). It is used as a smooth maximum
`b + smoothRamp (a - b)` in the construction of a uniformly convex defining function
(`Dirichlet/Smooth/Domain/ConvexDefiningFunction.lean`). `inner_hessian_comp_real` is the chain rule
`D²(H ∘ φ)[v, v] = H'(φ) D²φ[v, v] + H''(φ) ⟪∇φ, v⟫²`.
-/

public section

namespace MongeAmpere

open Set Filter Topology
open scoped InnerProductSpace ContDiff

/-- The primitive `t ↦ ∫₀ᵗ smoothTransition` of the smooth transition function. -/
noncomputable def smoothRamp (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, Real.smoothTransition u

theorem hasDerivAt_smoothRamp (t : ℝ) :
    HasDerivAt smoothRamp (Real.smoothTransition t) t :=
  (Real.smoothTransition.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem differentiable_smoothRamp : Differentiable ℝ smoothRamp := fun t =>
  (hasDerivAt_smoothRamp t).differentiableAt

theorem deriv_smoothRamp : deriv smoothRamp = Real.smoothTransition :=
  funext fun t => (hasDerivAt_smoothRamp t).deriv

theorem contDiff_smoothRamp : ContDiff ℝ ∞ smoothRamp := by
  rw [contDiff_infty_iff_deriv, deriv_smoothRamp]
  exact ⟨differentiable_smoothRamp, Real.smoothTransition.contDiff⟩

theorem smoothRamp_zero : smoothRamp 0 = 0 := by simp [smoothRamp]

theorem monotone_smoothRamp : Monotone smoothRamp :=
  monotone_of_deriv_nonneg differentiable_smoothRamp fun t => by
    rw [deriv_smoothRamp]; exact Real.smoothTransition.nonneg t

theorem monotone_sub_smoothRamp : Monotone fun t => t - smoothRamp t := by
  have hd : ∀ t, HasDerivAt (fun t => t - smoothRamp t) (1 - Real.smoothTransition t) t :=
    fun t => (hasDerivAt_id t).sub (hasDerivAt_smoothRamp t)
  refine monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) fun t => ?_
  rw [(hd t).deriv]
  linarith [Real.smoothTransition.le_one t]

theorem smoothRamp_of_nonpos {t : ℝ} (ht : t ≤ 0) : smoothRamp t = 0 := by
  unfold smoothRamp
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
  · simp
  intro u hu
  rw [uIcc_of_ge ht] at hu
  exact Real.smoothTransition.zero_of_nonpos hu.2

theorem smoothRamp_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    smoothRamp t = t - (1 - smoothRamp 1) := by
  have hc : ∀ a b : ℝ, IntervalIntegrable Real.smoothTransition MeasureTheory.volume a b :=
    fun a b => Real.smoothTransition.continuous.intervalIntegrable a b
  have h := intervalIntegral.integral_add_adjacent_intervals (hc 0 1) (hc 1 t)
  have h2 : ∫ u in (1 : ℝ)..t, Real.smoothTransition u = t - 1 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) ?_]
    · simp
    intro u hu
    rw [uIcc_of_le ht] at hu
    exact Real.smoothTransition.one_of_one_le hu.1
  simp only [smoothRamp] at *
  rw [← h, h2]
  ring

theorem smoothRamp_nonneg (t : ℝ) : 0 ≤ smoothRamp t := by
  rcases le_total t 0 with ht | ht
  · rw [smoothRamp_of_nonpos ht]
  · exact smoothRamp_zero ▸ monotone_smoothRamp ht

theorem smoothRamp_one_le : smoothRamp 1 ≤ 1 := by
  have := monotone_sub_smoothRamp (zero_le_one' ℝ)
  simp only [smoothRamp_zero, sub_zero] at this
  linarith

/-- `smoothRamp t ≥ t - (1 - smoothRamp 1)` for all `t`. -/
theorem sub_le_smoothRamp (t : ℝ) : t - (1 - smoothRamp 1) ≤ smoothRamp t := by
  rcases le_total t 1 with ht | ht
  · have := monotone_sub_smoothRamp ht
    simp only at this
    linarith
  · rw [smoothRamp_of_one_le ht]

theorem deriv_deriv_smoothRamp_nonneg (t : ℝ) : 0 ≤ deriv (deriv smoothRamp) t := by
  rw [deriv_smoothRamp]
  exact Real.smoothTransition.monotone.deriv_nonneg

/-! ### Hessian of a composition with a real function -/

variable {n : ℕ}

theorem gradient_comp_real {H : ℝ → ℝ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hH : DifferentiableAt ℝ H (φ y))
    (hφ : DifferentiableAt ℝ φ y) :
    gradient (fun z => H (φ z)) y = deriv H (φ y) • gradient φ y := by
  have h : HasFDerivAt (fun z => H (φ z)) (deriv H (φ y) • fderiv ℝ φ y) y :=
    hH.hasDerivAt.comp_hasFDerivAt y hφ.hasFDerivAt
  rw [gradient, h.fderiv, map_smul]
  rfl

/-- `D²(H ∘ φ)[v, v] = H'(φ) D²φ[v, v] + H''(φ) ⟪∇φ, v⟫²`. -/
theorem inner_hessian_comp_real {H : ℝ → ℝ} (hH : ContDiff ℝ 2 H)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ x)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪fderiv ℝ (gradient (fun z => H (φ z))) x v, v⟫_ℝ =
      deriv H (φ x) * ⟪fderiv ℝ (gradient φ) x v, v⟫_ℝ +
        deriv (deriv H) (φ x) * ⟪gradient φ x, v⟫_ℝ ^ 2 := by
  have hHd : Differentiable ℝ H := hH.differentiable (by norm_num)
  have hdH : Differentiable ℝ (deriv H) := by
    have := (contDiff_succ_iff_deriv (n := 1)).1 hH
    exact this.2.2.differentiable one_ne_zero
  have hev : gradient (fun z => H (φ z)) =ᶠ[𝓝 x]
      fun y => deriv H (φ y) • gradient φ y := by
    filter_upwards [eventually_differentiableAt hφ] with y hy
    exact gradient_comp_real (hHd _) hy
  have hφ1 : DifferentiableAt ℝ φ x := hφ.differentiableAt (by norm_num)
  have hc : HasFDerivAt (fun y => deriv H (φ y))
      (deriv (deriv H) (φ x) • fderiv ℝ φ x) x :=
    (hdH _).hasDerivAt.comp_hasFDerivAt x hφ1.hasFDerivAt
  have hg : HasFDerivAt (gradient φ) (fderiv ℝ (gradient φ) x) x :=
    (differentiableAt_gradient hφ).hasFDerivAt
  rw [hev.fderiv_eq, (hc.fun_smul hg).fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  have hfd : fderiv ℝ φ x v = ⟪gradient φ x, v⟫_ℝ := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [hfd]
  ring

end MongeAmpere

end
