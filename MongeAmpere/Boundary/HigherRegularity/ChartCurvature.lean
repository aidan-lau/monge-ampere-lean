/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.HigherRegularity.DifferenceQuotientEquation
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! # Curvature expressed using the forward boundary chart -/

public section

open Set Filter
open scoped Topology

namespace MongeAmpere

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
local notation "e" => (fun k : Fin d => (EuclideanSpace.single k (1 : ℝ) : E))

/-- Differentiating the inverse identity twice expresses chart curvature using the second
derivative of the forward chart. This form uses at most three derivatives of the inverse
when differentiated twice further. -/
theorem chartCurvatureCoeff_eq_neg_forwardHessian {U : Set E} (hU : IsOpen U)
    {χ φ : E → E} (hχ : ContDiff ℝ 2 χ) (hφ : ContDiffOn ℝ 2 φ U)
    (hinv : ∀ y ∈ U, χ (φ y) = y) (T : E → E ≃L[ℝ] E)
    (hT : ∀ y ∈ U, fderiv ℝ φ y = (T y).toContinuousLinearMap)
    {x : E} (hx : x ∈ U) (i j k : Fin d) :
    chartCurvatureCoeff φ T x k i j =
      -fderiv ℝ (fderiv ℝ (fun y => χ y k)) (φ x) (fderiv ℝ φ x (e i))
        (fderiv ℝ φ x (e j)) := by
  let π : E →L[ℝ] ℝ := EuclideanSpace.proj k
  have hφx := (hφ x hx).contDiffAt (hU.mem_nhds hx)
  have hχx := hχ.contDiffAt (x := φ x)
  have hId : χ ∘ φ =ᶠ[𝓝 x] id := eventuallyEq_of_mem (hU.mem_nhds hx) hinv
  have hJac := hId.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x (hχx.differentiableAt two_ne_zero) (hφx.differentiableAt two_ne_zero),
    fderiv_id, hT x hx] at hJac
  have hJacInv : fderiv ℝ χ (φ x) = (T x).symm.toContinuousLinearMap := by
    ext1 a
    have h := congrArg (fun m : E →L[ℝ] E => m ((T x).symm a)) hJac
    simpa using h
  have hπχ : ContDiffAt ℝ 2 (π ∘ χ) (φ x) := π.contDiff.contDiffAt.comp _ hχx
  have hEq : ((π : E → ℝ) ∘ χ) ∘ φ =ᶠ[𝓝 x] (π : E → ℝ) :=
    hId.mono fun y hy => congrArg π hy
  have hzero : fderiv ℝ (fderiv ℝ (((π : E → ℝ) ∘ χ) ∘ φ)) x = 0 := by
    rw [hEq.fderiv.fderiv_eq]
    have heq : fderiv ℝ (π : E → ℝ) = fun _ => π :=
      funext fun y => (π.hasFDerivAt (x := y)).fderiv
    rw [heq, fderiv_const_apply]
  have he := fderiv_fderiv_chart_comp hπχ hφx (e i) (e j)
  rw [hzero] at he
  simp only [zero_apply] at he
  have hfirst : fderiv ℝ ((π : E → ℝ) ∘ χ) (φ x) =
      π.comp (T x).symm.toContinuousLinearMap := by
    rw [π.fderiv_comp_left (hχx.differentiableAt two_ne_zero), hJacInv]
  rw [hfirst] at he
  change 0 = fderiv ℝ (fderiv ℝ (fun y => χ y k)) (φ x) (fderiv ℝ φ x (e i))
    (fderiv ℝ φ x (e j)) + chartCurvatureCoeff φ T x k i j at he
  linarith only [he]

/-- For the chart defined by replacing the normal coordinate with the negative defining
function, the curvature coefficients are finite products of entries of the inverse Jacobian
and the Hessian of the defining function. -/
theorem chartCurvatureCoeff_of_level_set_formula {U : Set E} (hU : IsOpen U)
    {χ φ : E → E} {ρ : E → ℝ} {x₀ : E} {n : Fin d}
    (hχ : ContDiff ℝ 2 χ) (hφ : ContDiffOn ℝ 2 φ U)
    (hformula : ∀ y, χ y = y - x₀ + (-ρ y - (y n - x₀ n)) • e n)
    (hinv : ∀ y ∈ U, χ (φ y) = y) (T : E → E ≃L[ℝ] E)
    (hT : ∀ y ∈ U, fderiv ℝ φ y = (T y).toContinuousLinearMap)
    {x : E} (hx : x ∈ U) (i j k : Fin d) :
    chartCurvatureCoeff φ T x k i j = if k = n then
      ∑ a : Fin d, ∑ b : Fin d,
        fderiv ℝ φ x (e i) a * hessianMatrix ρ (φ x) a b * fderiv ℝ φ x (e j) b
      else 0 := by
  rw [chartCurvatureCoeff_eq_neg_forwardHessian hU hχ hφ hinv T hT hx]
  by_cases hk : k = n
  · subst k
    rw [ite_eq_left rfl]
    have he : (fun y => χ y n) = fun y => -ρ y := by
      funext y
      rw [hformula]
      simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [he, show fderiv ℝ (fun y => -ρ y) = fun y => -fderiv ℝ ρ y from
      funext fun _ => fderiv_fun_neg, fderiv_fun_neg]
    simp only [neg_apply, neg_neg]
    exact hessian_apply_basis_sum ρ (φ x) _ _
  · rw [ite_eq_right hk]
    let p : E →L[ℝ] ℝ := EuclideanSpace.proj k
    have he : (fun y => χ y k) = fun y => p y - x₀ k := by
      funext y
      rw [hformula]
      simp [p, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hk]
    rw [he, show fderiv ℝ (fun y => p y - x₀ k) = fun _ => p from funext fun y => by
      rw [fderiv_sub_const, (p.hasFDerivAt (x := y)).fderiv], fderiv_const_apply]
    simp

end MongeAmpere

end
