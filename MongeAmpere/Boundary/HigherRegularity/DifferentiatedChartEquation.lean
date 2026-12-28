/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.HigherRegularity.DifferenceQuotientEquation
public import MongeAmpere.Boundary.HigherRegularity.DifferenceQuotientLimits
import MongeAmpere.Basic.Determinant.Derivative
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # The differentiated boundary equation and its quotients -/

public section

open Set Filter Matrix Finset
open scoped Topology ContDiff

namespace MongeAmpere

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

set_option hygiene false in
local notation "e" => (fun k : Fin d => (EuclideanSpace.single k (1 : ℝ) : E))

/-- The directional derivative of the solution solves the linear equation obtained from
Jacobi's formula for the corrected chart Hessian. Its first-order coefficient contains the
curvature of the chart, and the forcing contains the directional derivatives of the
curvature and Jacobian determinant. -/
theorem chart_directional_equation {U : Set E} (hU : IsOpen U)
    {f g : E → ℝ} (P : E → Fin d → Mat) (hf : ContDiffOn ℝ 3 f U)
    (hg : ContDiffOn ℝ 1 g U) (hP : ∀ i j k, ContDiffOn ℝ 1 (fun y => P y k i j) U)
    (hdet : ∀ y ∈ U, (chartCorrectedHessian P f y).det = g y)
    (v : E) {x : E} (hx : x ∈ U) :
    let q (y : E) := fderiv ℝ f y v
    let A := (chartCorrectedHessian P f x).adjugateᵀ
    (∑ i, ∑ j, A i j * hessianMatrix q x i j) +
      (∑ k, (-(∑ i, ∑ j, A i j * P x k i j)) * fderiv ℝ q x (e k)) =
      fderiv ℝ g x v + ∑ i, ∑ j, A i j *
        ∑ k, fderiv ℝ f x (e k) * fderiv ℝ (fun y => P y k i j) x v := by
  intro q A
  let w (s : ℝ) := x + s • v
  let X (s : ℝ) := chartCorrectedHessian P f (w s)
  have hw : HasDerivAt w v 0 := by
    simpa only [w, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hw₀ : w 0 = x := by simp [w]
  have hfx : ContDiffAt ℝ 3 f x := (hf x hx).contDiffAt (hU.mem_nhds hx)
  have hdG : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 f) x :=
    (hfx.iteratedFDeriv_right (m := 1) (i := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdH : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 f) x :=
    (hfx.iteratedFDeriv_right (m := 1) (i := 2) (by norm_num)).differentiableAt one_ne_zero
  have hG (k : Fin d) : HasDerivAt (fun s => fderiv ℝ f (w s) (e k))
      (fderiv ℝ q x (e k)) 0 := by
    have h := (hdG.hasFDerivAt.continuousMultilinear_apply_const (fun _ => e k))
      |>.comp_hasDerivAt_of_eq 0 hw hw₀.symm
    change HasDerivAt ((fun y => iteratedFDeriv ℝ 1 f y (fun _ => e k)) ∘ w)
      ((fderiv ℝ (iteratedFDeriv ℝ 1 f) x v) (fun _ => e k)) 0 at h
    rw [← iteratedFDeriv_directional_eq hU v 1 (hf.of_le (by norm_num)) hx] at h
    simpa only [iteratedFDeriv_one_apply, Function.comp_def, q] using h
  have hH (i j : Fin d) : HasDerivAt (fun s => hessianMatrix f (w s) i j)
      (hessianMatrix q x i j) 0 := by
    have h := (hdH.hasFDerivAt.continuousMultilinear_apply_const ![e i, e j])
      |>.comp_hasDerivAt_of_eq 0 hw hw₀.symm
    change HasDerivAt ((fun y => iteratedFDeriv ℝ 2 f y ![e i, e j]) ∘ w)
      ((fderiv ℝ (iteratedFDeriv ℝ 2 f) x v) ![e i, e j]) 0 at h
    rw [← iteratedFDeriv_directional_eq hU v 2 hf hx] at h
    simpa only [Function.comp_def, iteratedFDeriv_two_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hessianMatrix, q] using h
  have hQ (i j k : Fin d) : HasDerivAt (fun s => P (w s) k i j)
      (fderiv ℝ (fun y => P y k i j) x v) 0 := by
    have h := ((hP i j k x hx).differentiableWithinAt one_ne_zero)
      |>.differentiableAt (hU.mem_nhds hx)
    exact h.hasFDerivAt.comp_hasDerivAt_of_eq 0 hw hw₀.symm
  let Y : Mat := fun i j => hessianMatrix q x i j -
    ∑ k, (fderiv ℝ q x (e k) * P x k i j +
      fderiv ℝ f x (e k) * fderiv ℝ (fun y => P y k i j) x v)
  have hX (i j : Fin d) : HasDerivAt (fun s => X s i j) (Y i j) 0 := by
    have h := (hH i j).fun_sub (HasDerivAt.fun_sum (u := univ)
      (fun k _ => (hG k).mul (hQ i j k)))
    simpa only [X, Y, chartCorrectedHessian, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Pi.mul_apply, hw₀] using h
  have hEq : (fun s => (X s).det) =ᶠ[𝓝 (0 : ℝ)] g ∘ w := by
    have hcont : Continuous w := by dsimp [w]; fun_prop
    have hwU : ∀ᶠ s in 𝓝 (0 : ℝ), w s ∈ U :=
      hcont.continuousAt (hU.mem_nhds (hw₀.symm ▸ hx))
    exact hwU.mono fun s hs => hdet (w s) hs
  have hJac := (hasDerivAt_det hX).congr_of_eventuallyEq hEq.symm
  have hDg := ((hg x hx).differentiableWithinAt one_ne_zero)
    |>.differentiableAt (hU.mem_nhds hx)
  have he := hJac.unique (hDg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hw hw₀.symm)
  change ∑ i, ∑ j, (chartCorrectedHessian P f (w 0)).adjugateᵀ i j * Y i j = _ at he
  rw [hw₀] at he
  change ∑ i, ∑ j, A i j * Y i j = _ at he
  simp only [Y, Finset.sum_add_distrib, mul_sub, mul_add, Finset.sum_sub_distrib] at he
  have hswap : (∑ k, (-(∑ i, ∑ j, A i j * P x k i j)) * fderiv ℝ q x (e k)) =
      -(∑ i, ∑ j, ∑ k, A i j * (fderiv ℝ q x (e k) * P x k i j)) := by
    simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
    simp only [← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hswap]
  simp only [Finset.mul_sum] at he ⊢
  linarith only [he]

/-- A quotient of a solution of the first differentiated equation solves the linear equation
with coefficients translated by the quotient step. The new forcing consists of quotients of
the old forcing and of both coefficients. -/
theorem differentiated_chart_quotient_equation {q F : E → ℝ} (a : E → Mat)
    (b : E → Fin d → ℝ) {x v : E} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q x) (hq' : ContDiffAt ℝ 2 q (x + t • v))
    (hF : ∀ y ∈ ({x, x + t • v} : Set E),
      (∑ i, ∑ j, a y i j * hessianMatrix q y i j) +
        (∑ k, b y k * fderiv ℝ q y (e k)) = F y) :
    let z := x + t • v
    let Q (y : E) := t⁻¹ • (q (y + t • v) - q y)
    (∑ i, ∑ j, a z i j * hessianMatrix Q x i j) +
      (∑ k, b z k * fderiv ℝ Q x (e k)) =
      t⁻¹ * (F z - F x) -
        (∑ i, ∑ j, (t⁻¹ * (a z i j - a x i j)) * hessianMatrix q x i j) -
        (∑ k, (t⁻¹ * (b z k - b x k)) * fderiv ℝ q x (e k)) := by
  intro z Q
  have hz : z ∈ ({x, x + t • v} : Set E) := by simp [z]
  have hx : x ∈ ({x, x + t • v} : Set E) := by simp
  have hG (k : Fin d) : fderiv ℝ Q x (e k) =
      t⁻¹ * (fderiv ℝ q z (e k) - fderiv ℝ q x (e k)) := by
    have h := congrArg (fun m => m (fun _ => e k)) <|
      iteratedFDeriv_chart_quotient (x := x) (v := v) (t := t) (j := 1)
        (hq.of_le (by norm_num)) (hq'.of_le (by norm_num))
    simpa only [Q, z, iteratedFDeriv_one_apply, smul_apply, sub_apply, smul_eq_mul] using h
  have hH (i j : Fin d) : hessianMatrix Q x i j =
      t⁻¹ * (hessianMatrix q z i j - hessianMatrix q x i j) := by
    have h := congrArg (fun m => m ![e i, e j]) <|
      iteratedFDeriv_chart_quotient (x := x) (v := v) (t := t) (j := 2) hq hq'
    simpa only [Q, z, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_apply, sub_apply, smul_eq_mul, hessianMatrix] using h
  have hA : t⁻¹ * ((∑ i, ∑ j, a z i j * hessianMatrix q z i j) -
      (∑ i, ∑ j, a x i j * hessianMatrix q x i j)) =
      (∑ i, ∑ j, a z i j * hessianMatrix Q x i j) +
        (∑ i, ∑ j, (t⁻¹ * (a z i j - a x i j)) * hessianMatrix q x i j) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hH]
      ring
  have hB : t⁻¹ * ((∑ k, b z k * fderiv ℝ q z (e k)) -
      (∑ k, b x k * fderiv ℝ q x (e k))) =
      (∑ k, b z k * fderiv ℝ Q x (e k)) +
        (∑ k, (t⁻¹ * (b z k - b x k)) * fderiv ℝ q x (e k)) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [hG]
      ring
  rw [← hF z hz, ← hF x hx]
  linarith only [hA, hB]

end MongeAmpere

end
