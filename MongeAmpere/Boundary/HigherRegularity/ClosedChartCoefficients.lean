/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.HigherRegularity.DifferenceQuotientEquation
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Extensions of the differentiated equation coefficients to the closed chart -/

public section

open Set Filter Finset Matrix
open scoped Topology

namespace MongeAmpere

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

set_option hygiene false in
local notation "e" => (fun k : Fin d => (EuclideanSpace.single k (1 : ℝ) : E))

/-- The coefficients and forcing of the differentiated equation extend with one continuous
derivative to the closure, using within-domain derivatives of the transformed solution. -/
theorem exists_differentiated_chart_closure_data {W O : Set E} (hW : IsOpen W)
    (hO : IsOpen O) (hS : UniqueDiffOn ℝ (closure W)) (hWO : closure W ⊆ O)
    {f g : E → ℝ} (P : E → Fin d → Mat) (v : E)
    (hf : ContDiffOn ℝ 3 f (closure W)) (hg : ContDiffOn ℝ 2 g O)
    (hP : ∀ i j k, ContDiffOn ℝ 2 (fun x => P x k i j) O) :
    let A (x : E) := (chartCorrectedHessian P f x).adjugateᵀ
    let B (x : E) (k : Fin d) := -(∑ i, ∑ j, A x i j * P x k i j)
    let F (x : E) := fderiv ℝ g x v +
      ∑ i, ∑ j, A x i j * ∑ k, fderiv ℝ f x (e k) * fderiv ℝ (fun y => P y k i j) x v
    ∃ (Ac : E → Mat) (Bc : E → Fin d → ℝ) (Fc : E → ℝ),
      EqOn Ac A W ∧ EqOn Bc B W ∧ EqOn Fc F W ∧
      (∀ i j, ContDiffOn ℝ 1 (fun x => Ac x i j) (closure W)) ∧
      (∀ k, ContDiffOn ℝ 1 (fun x => Bc x k) (closure W)) ∧ ContDiffOn ℝ 1 Fc (closure W) := by
  intro A B F
  let S := closure W
  let G := fderivWithin ℝ f S
  let H (x : E) : Mat := fun i j => fderivWithin ℝ G S x (e i) (e j)
  let D (x : E) : Mat := H x - ∑ k, G x (e k) • P x k
  let Ac (x : E) : Mat := (D x).adjugateᵀ
  let Bc (x : E) (k : Fin d) := -(∑ i, ∑ j, Ac x i j * P x k i j)
  let Fc (x : E) := fderiv ℝ g x v +
    ∑ i, ∑ j, Ac x i j * ∑ k, G x (e k) * fderiv ℝ (fun y => P y k i j) x v
  have hG : ContDiffOn ℝ 2 G S := hf.fderivWithin hS (by norm_num)
  have hH : ContDiffOn ℝ 1 (fderivWithin ℝ G S) S := hG.fderivWithin hS (by norm_num)
  have hP₁ (i j k : Fin d) : ContDiffOn ℝ 1 (fun x => P x k i j) S :=
    ((hP i j k).of_le (by norm_num)).mono hWO
  have hGrad (k : Fin d) : ContDiffOn ℝ 1 (fun x => G x (e k)) S :=
    (hG.clm_apply contDiffOn_const).of_le (by norm_num)
  have hD (i j : Fin d) : ContDiffOn ℝ 1 (fun x => D x i j) S := by
    simp only [D, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((hH.clm_apply (g := fun _ => e i) contDiffOn_const).clm_apply
      (g := fun _ => e j) contDiffOn_const).sub
      (ContDiffOn.sum fun k _ => (hGrad k).mul (hP₁ i j k))
  have hAc (i j : Fin d) : ContDiffOn ℝ 1 (fun x => Ac x i j) S := by
    let M (x : E) := (D x).updateRow i (Pi.single j 1)
    have hM (k l : Fin d) : ContDiffOn ℝ 1 (fun x => M x k l) S := by
      by_cases hk : k = i
      · subst k
        simp only [M, Matrix.updateRow_self]
        exact contDiffOn_const (c := (Pi.single j (1 : ℝ) : Fin d → ℝ) l)
      · simpa only [M, Matrix.updateRow_ne hk] using hD k l
    change ContDiffOn ℝ 1 (fun x => (D x).adjugateᵀ i j) S
    simp only [Matrix.transpose_apply, Matrix.adjugate_apply]
    change ContDiffOn ℝ 1 (fun x => (M x).det) S
    simp only [Matrix.det_apply']
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (contDiffOn_prod fun l _ => hM (σ l) l)
  have hGerm (x : E) (hx : x ∈ W) : G =ᶠ[𝓝 x] fderiv ℝ f := by
    filter_upwards [hW.mem_nhds hx] with y hy
    exact fderivWithin_of_mem_nhds (mem_of_superset (hW.mem_nhds hy) subset_closure)
  have hAcEq : EqOn Ac A W := by
    intro x hx
    have hHx : H x = hessianMatrix f x := by
      ext i j
      change fderivWithin ℝ G S x (e i) (e j) = fderiv ℝ (fderiv ℝ f) x (e i) (e j)
      rw [fderivWithin_of_mem_nhds (mem_of_superset (hW.mem_nhds hx) subset_closure),
        (hGerm x hx).fderiv_eq]
    simp only [Ac, A, D, hHx, (hGerm x hx).eq_of_nhds, chartCorrectedHessian]
  refine ⟨Ac, Bc, Fc, hAcEq, fun x hx => ?_, fun x hx => ?_, hAc, fun k => ?_, ?_⟩
  · simp only [Bc, B, hAcEq hx]
  · simp only [Fc, F, hAcEq hx, (hGerm x hx).eq_of_nhds]
  · exact (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hAc i j).mul (hP₁ i j k)).neg
  · have hgD : ContDiffOn ℝ 1 (fun x => fderiv ℝ g x v) S :=
      ((hg.fderiv_of_isOpen hO (by norm_num)).clm_apply contDiffOn_const).mono hWO
    have hPD (i j k : Fin d) :
        ContDiffOn ℝ 1 (fun x => fderiv ℝ (fun y => P y k i j) x v) S :=
      (((hP i j k).fderiv_of_isOpen hO (by norm_num)).clm_apply contDiffOn_const).mono hWO
    exact hgD.add (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hAc i j).mul
      (ContDiffOn.sum fun k _ => (hGrad k).mul (hPD i j k)))

end MongeAmpere

end
