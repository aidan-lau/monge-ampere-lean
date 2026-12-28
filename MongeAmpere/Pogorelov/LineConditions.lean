/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Basic.Hessian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import MongeAmpere.ModelSolution.LinearizedEquation
import MongeAmpere.Pogorelov.FourthDerivativeCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Pogorelov's estimate: first- and second-order conditions along a line

Let `v ∈ C⁴(U)`, `x₀ ∈ U`, `a = -v(x₀) - δ > 0` and `v_{ee}(x₀) > 0`, and suppose that
`(-v - δ) v_{ee} exp(|∇v|²/2)` has a local maximum at `x₀`. Then along every line
`t ↦ x₀ + t w` the function `φ = log(-v - δ) + log v_{ee} + |∇v|²/2` satisfies `φ'(0) = 0` and
`φ''(0) ≤ 0`; `pogorelov_line` records both, computed in terms of the derivatives of `v`.
-/

public section

namespace MongeAmpere

open Set Filter Topology InnerProductSpace
open scoped InnerProductSpace

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **First- and second-order conditions along a line** for
`φ = log(-v - δ) + log v_{ee} + |∇v|²/2` at a local maximum `x₀` of `(-v - δ) v_{ee} e^{|∇v|²/2}`.
-/
theorem pogorelov_line {v : E → ℝ} {U : Set E} (hU : IsOpen U) (hv : ContDiffOn ℝ 4 v U)
    {x₀ : E} (hx₀ : x₀ ∈ U) {δ : ℝ} (e w : E) (ha : 0 < -v x₀ - δ)
    (hβ : 0 < fderiv ℝ (fderiv ℝ v) x₀ e e)
    (hmax : ∀ᶠ y in 𝓝 x₀, (-v y - δ) * fderiv ℝ (fderiv ℝ v) y e e *
        Real.exp (‖gradient v y‖ ^ 2 / 2) ≤
      (-v x₀ - δ) * fderiv ℝ (fderiv ℝ v) x₀ e e * Real.exp (‖gradient v x₀‖ ^ 2 / 2)) :
    -fderiv ℝ v x₀ w / (-v x₀ - δ) +
        fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x₀ w e e / fderiv ℝ (fderiv ℝ v) x₀ e e +
        ⟪gradient v x₀, hessian v x₀ w⟫_ℝ = 0 ∧
      (-fderiv ℝ (fderiv ℝ v) x₀ w w * (-v x₀ - δ) - -fderiv ℝ v x₀ w * -fderiv ℝ v x₀ w) /
          (-v x₀ - δ) ^ 2 +
        (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) x₀ w w e e *
            fderiv ℝ (fderiv ℝ v) x₀ e e -
          fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x₀ w e e *
            fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x₀ w e e) / fderiv ℝ (fderiv ℝ v) x₀ e e ^ 2 +
        (⟪gradient v x₀, fderiv ℝ (hessian v) x₀ w w⟫_ℝ +
          ⟪hessian v x₀ w, hessian v x₀ w⟫_ℝ) ≤ 0 := by
  -- regularity
  have hvA : ∀ y ∈ U, ContDiffAt ℝ 4 v y := fun y hy => hv.contDiffAt (hU.mem_nhds hy)
  have hD1 : ∀ y ∈ U, DifferentiableAt ℝ v y := fun y hy =>
    (hvA y hy).differentiableAt (by norm_num)
  have hD2 : ∀ y ∈ U, DifferentiableAt ℝ (fderiv ℝ v) y := fun y hy =>
    differentiableAt_fderiv ((hvA y hy).of_le (by norm_num))
  have hD3 : ∀ y ∈ U, DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ v)) y := fun y hy =>
    (((hvA y hy).fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2)
      (by norm_num)).differentiableAt (by norm_num)
  have hG : ∀ y ∈ U, DifferentiableAt ℝ (gradient v) y := fun y hy =>
    differentiableAt_gradient ((hvA y hy).of_le (by norm_num))
  have hH : DifferentiableAt ℝ (hessian v) x₀ :=
    differentiableAt_hessian ((hvA x₀ hx₀).of_le (by norm_num))
  have hD4 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) x₀ :=
    differentiableAt_fderiv3 hU hv hx₀
  -- the line
  have hcont : Continuous fun t : ℝ => x₀ + t • w := by fun_prop
  have hlim : Tendsto (fun t : ℝ => x₀ + t • w) (𝓝 0) (𝓝 x₀) := by
    simpa using hcont.tendsto 0
  have hU' : ∀ᶠ t in 𝓝 (0 : ℝ), x₀ + t • w ∈ U := hlim.eventually (hU.mem_nhds hx₀)
  -- derivatives of the three pieces at points of the line in `U`
  have hα : ∀ t : ℝ, x₀ + t • w ∈ U → HasDerivAt (fun s : ℝ => -v (x₀ + s • w) - δ)
      (-fderiv ℝ v (x₀ + t • w) w) t := fun t ht =>
    ((hasDerivAt_line_comp (hD1 _ ht)).neg).sub_const δ
  have hβd : ∀ t : ℝ, x₀ + t • w ∈ U →
      HasDerivAt (fun s : ℝ => fderiv ℝ (fderiv ℝ v) (x₀ + s • w) e e)
        (fderiv ℝ (fderiv ℝ (fderiv ℝ v)) (x₀ + t • w) w e e) t := by
    intro t ht
    have hdiff : DifferentiableAt ℝ (fun y => fderiv ℝ (fderiv ℝ v) y e e) (x₀ + t • w) :=
      ((hD3 _ ht).hasFDerivAt.clm_apply (hasFDerivAt_const e _)).differentiableAt.hasFDerivAt
        |>.clm_apply (hasFDerivAt_const e _) |>.differentiableAt
    have h := hasDerivAt_line_comp hdiff
    rwa [fderiv_apply_apply_const (hD3 _ ht) e e w] at h
  have hγ : ∀ t : ℝ, x₀ + t • w ∈ U →
      HasDerivAt (fun s : ℝ => ‖gradient v (x₀ + s • w)‖ ^ 2)
        (2 * ⟪gradient v (x₀ + t • w), hessian v (x₀ + t • w) w⟫_ℝ) t := fun t ht =>
    (hasDerivAt_line_comp (hG _ ht)).norm_sq
  -- the function `φ` and its derivative
  set a := -v x₀ - δ with ha_def
  set β0 := fderiv ℝ (fderiv ℝ v) x₀ e e with hβ0_def
  have hαc : ContinuousAt (fun s : ℝ => -v (x₀ + s • w) - δ) 0 :=
    (hα 0 (by simpa using hx₀)).continuousAt
  have hβc : ContinuousAt (fun s : ℝ => fderiv ℝ (fderiv ℝ v) (x₀ + s • w) e e) 0 :=
    (hβd 0 (by simpa using hx₀)).continuousAt
  have hαpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < -v (x₀ + t • w) - δ :=
    hαc.eventually (lt_mem_nhds (by simp only [zero_smul, add_zero]; exact ha))
  have hβpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < fderiv ℝ (fderiv ℝ v) (x₀ + t • w) e e :=
    hβc.eventually (lt_mem_nhds (by simpa using hβ))
  set φ : ℝ → ℝ := fun t => Real.log (-v (x₀ + t • w) - δ) +
    Real.log (fderiv ℝ (fderiv ℝ v) (x₀ + t • w) e e) + ‖gradient v (x₀ + t • w)‖ ^ 2 / 2
    with hφ_def
  set φ' : ℝ → ℝ := fun t => -fderiv ℝ v (x₀ + t • w) w / (-v (x₀ + t • w) - δ) +
    fderiv ℝ (fderiv ℝ (fderiv ℝ v)) (x₀ + t • w) w e e /
      fderiv ℝ (fderiv ℝ v) (x₀ + t • w) e e +
    ⟪gradient v (x₀ + t • w), hessian v (x₀ + t • w) w⟫_ℝ with hφ'_def
  have hφd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt φ (φ' t) t := by
    filter_upwards [hU', hαpos, hβpos] with t ht hαt hβt
    have h := (((hα t ht).log hαt.ne').add ((hβd t ht).log hβt.ne')).add ((hγ t ht).div_const 2)
    convert h using 1
    simp only [hφ'_def]
    ring
  -- second derivative at `0`
  have hα'0 : HasDerivAt (fun s : ℝ => -fderiv ℝ v (x₀ + s • w) w)
      (-fderiv ℝ (fderiv ℝ v) x₀ w w) 0 := by
    have hdiff : DifferentiableAt ℝ (fun y => fderiv ℝ v y w) x₀ :=
      ((hD2 x₀ hx₀).hasFDerivAt.clm_apply (hasFDerivAt_const w _)).differentiableAt
    have h := (hasDerivAt_line_zero (b := w) hdiff).neg
    rwa [fderiv_apply_const (hD2 x₀ hx₀) w w] at h
  have hα0 : HasDerivAt (fun s : ℝ => -v (x₀ + s • w) - δ) (-fderiv ℝ v x₀ w) 0 := by
    simpa using hα 0 (by simpa using hx₀)
  have hβ'0 : HasDerivAt (fun s : ℝ => fderiv ℝ (fderiv ℝ (fderiv ℝ v)) (x₀ + s • w) w e e)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) x₀ w w e e) 0 := by
    have hdiff : DifferentiableAt ℝ (fun y => fderiv ℝ (fderiv ℝ (fderiv ℝ v)) y w e e) x₀ :=
      ((hD4.hasFDerivAt.clm_apply (hasFDerivAt_const w _)).clm_apply
        (hasFDerivAt_const e _) |>.clm_apply (hasFDerivAt_const e _)).differentiableAt
    have h := hasDerivAt_line_zero (b := w) hdiff
    rwa [fderiv_apply_three hD4 w e e w] at h
  have hβ0d : HasDerivAt (fun s : ℝ => fderiv ℝ (fderiv ℝ v) (x₀ + s • w) e e)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x₀ w e e) 0 := by
    simpa using hβd 0 (by simpa using hx₀)
  have hinner : HasDerivAt
      (fun s : ℝ => ⟪gradient v (x₀ + s • w), hessian v (x₀ + s • w) w⟫_ℝ)
      (⟪gradient v x₀, fderiv ℝ (hessian v) x₀ w w⟫_ℝ + ⟪hessian v x₀ w, hessian v x₀ w⟫_ℝ)
      0 := by
    have hg := hasDerivAt_line_zero (b := w) (hG x₀ hx₀)
    have hdiff : DifferentiableAt ℝ (fun y => hessian v y w) x₀ :=
      (hH.hasFDerivAt.clm_apply (hasFDerivAt_const w _)).differentiableAt
    have hh := hasDerivAt_line_zero (b := w) hdiff
    rw [fderiv_apply_const hH w w] at hh
    have := hg.inner ℝ hh
    simpa using this
  have hφ'd : HasDerivAt φ'
      ((-fderiv ℝ (fderiv ℝ v) x₀ w w * a - -fderiv ℝ v x₀ w * -fderiv ℝ v x₀ w) / a ^ 2 +
        (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) x₀ w w e e * β0 -
          fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x₀ w e e *
            fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x₀ w e e) / β0 ^ 2 +
        (⟪gradient v x₀, fderiv ℝ (hessian v) x₀ w w⟫_ℝ +
          ⟪hessian v x₀ w, hessian v x₀ w⟫_ℝ)) 0 := by
    have h1 := hα'0.div hα0 (by simpa using ha.ne')
    have h2 := hβ'0.div hβ0d (by simpa using hβ.ne')
    have h := (h1.add h2).add hinner
    simp only [zero_smul, add_zero] at h
    exact h
  -- local maximum
  have hlocmax : IsLocalMax φ 0 := by
    have hm : ∀ᶠ t in 𝓝 (0 : ℝ), (-v (x₀ + t • w) - δ) *
        fderiv ℝ (fderiv ℝ v) (x₀ + t • w) e e *
        Real.exp (‖gradient v (x₀ + t • w)‖ ^ 2 / 2) ≤
        a * β0 * Real.exp (‖gradient v x₀‖ ^ 2 / 2) := hlim.eventually hmax
    filter_upwards [hm, hαpos, hβpos] with t hm hαt hβt
    have hexp : ∀ s : ℝ, 0 < -v (x₀ + s • w) - δ → 0 < fderiv ℝ (fderiv ℝ v) (x₀ + s • w) e e →
        Real.exp (φ s) = (-v (x₀ + s • w) - δ) * fderiv ℝ (fderiv ℝ v) (x₀ + s • w) e e *
          Real.exp (‖gradient v (x₀ + s • w)‖ ^ 2 / 2) := by
      intro s h1 h2
      simp only [hφ_def, Real.exp_add, Real.exp_log h1, Real.exp_log h2]
    have h0 := hexp 0 (by simp only [zero_smul, add_zero]; exact ha)
      (by simp only [zero_smul, add_zero]; exact hβ)
    simp only [zero_smul, add_zero] at h0
    rw [← Real.exp_le_exp, hexp t hαt hβt, h0]
    exact hm
  have hres := deriv_eq_zero_and_le_of_isLocalMax hlocmax hφd hφ'd
  refine ⟨?_, hres.2⟩
  have h := hres.1
  simp only [hφ'_def, zero_smul, add_zero] at h
  exact h

end MongeAmpere

end
