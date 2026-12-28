/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.HigherRegularity.HolderProducts
import MongeAmpere.Basic.Determinant.CofactorSegment

/-! # Hölder coefficients of the first differentiated Monge–Ampère equation -/

public section

open Set Finset Matrix
open scoped NNReal

namespace MongeAmpere

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

set_option hygiene false in
local notation "e" => (fun i : Fin d => (EuclideanSpace.single i (1 : ℝ) : E))

/-- A bounded `C^{1,α}` corrected Hessian gives a bounded `C^{1,α}` cofactor. -/
theorem exists_holderNormLE_one_chart_cofactor {W : Set E} (hW : IsOpen W)
    (hc : Convex ℝ W) (hb : Bornology.IsBounded W) {α : ℝ≥0} (hα : α ∈ Ioo (0 : ℝ≥0) 1)
    {X : E → Mat} (hX : ∀ i j, ∃ C, HolderNormLE 1 α W (fun x => X x i j) C)
    (i j : Fin d) : ∃ C, HolderNormLE 1 α W (fun x => (X x).adjugateᵀ i j) C := by
  let Y (x : E) := (X x).updateRow i (Pi.single j 1)
  have hY (k l : Fin d) : ∃ C, HolderNormLE 1 α W (fun x => Y x k l) C := by
    by_cases hk : k = i
    · subst k
      simpa only [Y, Matrix.updateRow_self] using
        exists_holderNormLE_one_const (W := W) (α := α) ((Pi.single j (1 : ℝ) : Fin d → ℝ) l)
    · simpa only [Y, Matrix.updateRow_ne hk] using hX k l
  obtain ⟨C, hC⟩ := exists_holderNormLE_one_det_of_isOpen hW hc hb hα hY
  exact ⟨C, holderNormLE_congr_of_isOpen hW hC fun x _ => by
    rw [Matrix.transpose_apply, Matrix.adjugate_apply]⟩

/-- The actual coefficients and forcing of the differentiated equation have bounded
`C^{1,α}` norms when the chart solution has a bounded `C^{3,α}` norm and the curvature and
Jacobian forcing have bounded `C^{2,α}` norms. -/
theorem exists_holderNormLE_one_differentiated_chart_data {W : Set E} (hW : IsOpen W)
    (hc : Convex ℝ W) (hb : Bornology.IsBounded W) {α K : ℝ≥0} (hα : α ∈ Ioo (0 : ℝ≥0) 1)
    {f g : E → ℝ} (P : E → Fin d → Mat) (v : E)
    (hf : HolderNormLE 3 α W f K) (hg : ∃ C, HolderNormLE 2 α W g C)
    (hP : ∀ i j k, ∃ C, HolderNormLE 2 α W (fun x => P x k i j) C) :
    let A (x : E) := (chartCorrectedHessian P f x).adjugateᵀ
    let B (x : E) (k : Fin d) := -(∑ i, ∑ j, A x i j * P x k i j)
    let F (x : E) := fderiv ℝ g x v +
      ∑ i, ∑ j, A x i j * ∑ k, fderiv ℝ f x (e k) * fderiv ℝ (fun y => P y k i j) x v
    (∀ i j, ∃ C, HolderNormLE 1 α W (fun x => A x i j) C) ∧
      (∀ k, ∃ C, HolderNormLE 1 α W (fun x => B x k) C) ∧
      ∃ C, HolderNormLE 1 α W F C := by
  classical
  intro A B F
  let X := chartCorrectedHessian P f
  have hDf (k : Fin d) : ∃ C, HolderNormLE 1 α W (fun x => fderiv ℝ f x (e k)) C := by
    let ev := ContinuousLinearMap.apply ℝ ℝ (e k)
    have hC : HolderNormLE 2 α W (fderiv ℝ f) K := hf.fderiv_of_isOpen hW
    exact exists_holderNormLE_pred_of_holderNormLE_succ hW hc hb hα
      (hC.clm_comp_of_isOpen hW ev)
  have hH (i j : Fin d) : ∃ C, HolderNormLE 1 α W (fun x => hessianMatrix f x i j) C := by
    let ev : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (e j)).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (e i))
    have hC : HolderNormLE 1 α W (fderiv ℝ (fderiv ℝ f)) K :=
      (hf.fderiv_of_isOpen hW (j := 2)).fderiv_of_isOpen hW
    exact ⟨_, hC.clm_comp_of_isOpen hW ev⟩
  have hPV (i j k : Fin d) : ∃ C, HolderNormLE 1 α W (fun x => P x k i j) C := by
    obtain ⟨C, hC⟩ := hP i j k
    exact exists_holderNormLE_pred_of_holderNormLE_succ hW hc hb hα hC
  have hDP (i j k : Fin d) :
      ∃ C, HolderNormLE 1 α W (fun x => fderiv ℝ (fun y => P y k i j) x v) C := by
    obtain ⟨C, hC⟩ := hP i j k
    exact ⟨_, (hC.fderiv_of_isOpen hW (j := 1)).clm_comp_of_isOpen hW
      (ContinuousLinearMap.apply ℝ ℝ v)⟩
  have hX (i j : Fin d) : ∃ C, HolderNormLE 1 α W (fun x => X x i j) C := by
    have hTerm (k : Fin d) : ∃ C, HolderNormLE 1 α W
        (fun x => fderiv ℝ f x (e k) * P x k i j) C := by
      obtain ⟨C, hC⟩ := hDf k
      obtain ⟨D, hD⟩ := hPV i j k
      exact exists_holderNormLE_one_fun_mul hW hc hb hα hC hD
    choose C hC using hTerm
    have hSum := holderNormLE_finset_sum_of_isOpen hW (u := univ) (fun k _ => hC k)
    obtain ⟨D, hD⟩ := hH i j
    have h' := hD.fun_add_of_isOpen hW hSum.neg_fun
    exact ⟨_, holderNormLE_congr_of_isOpen hW h' fun x _ => by
      simp only [X, chartCorrectedHessian, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, sub_eq_add_neg]⟩
  have hA (i j : Fin d) : ∃ C, HolderNormLE 1 α W (fun x => A x i j) C :=
    exists_holderNormLE_one_chart_cofactor hW hc hb hα hX i j
  have hB (k : Fin d) : ∃ C, HolderNormLE 1 α W (fun x => B x k) C := by
    have hTerm (i j : Fin d) : ∃ C, HolderNormLE 1 α W (fun x => A x i j * P x k i j) C := by
      obtain ⟨C, hC⟩ := hA i j
      obtain ⟨D, hD⟩ := hPV i j k
      exact exists_holderNormLE_one_fun_mul hW hc hb hα hC hD
    choose C hC using hTerm
    exact ⟨_, (holderNormLE_finset_sum_of_isOpen hW (u := univ) fun i _ =>
      holderNormLE_finset_sum_of_isOpen hW (u := univ) fun j _ => hC i j).neg_fun⟩
  have hTerm (i j : Fin d) : ∃ C, HolderNormLE 1 α W
      (fun x => A x i j * ∑ k, fderiv ℝ f x (e k) * fderiv ℝ (fun y => P y k i j) x v) C := by
    have hInner (k : Fin d) : ∃ C, HolderNormLE 1 α W
        (fun x => fderiv ℝ f x (e k) * fderiv ℝ (fun y => P y k i j) x v) C := by
      obtain ⟨C, hC⟩ := hDf k
      obtain ⟨D, hD⟩ := hDP i j k
      exact exists_holderNormLE_one_fun_mul hW hc hb hα hC hD
    choose C hC using hInner
    obtain ⟨D, hD⟩ := hA i j
    exact exists_holderNormLE_one_fun_mul hW hc hb hα hD
      (holderNormLE_finset_sum_of_isOpen hW (u := univ) fun k _ => hC k)
  choose C hC using hTerm
  obtain ⟨D, hD⟩ := hg
  have hDg := (hD.fderiv_of_isOpen hW (j := 1)).clm_comp_of_isOpen hW
    (ContinuousLinearMap.apply ℝ ℝ v)
  exact ⟨hA, hB, _, hDg.fun_add_of_isOpen hW
    (holderNormLE_finset_sum_of_isOpen hW (u := univ) fun i _ =>
      holderNormLE_finset_sum_of_isOpen hW (u := univ) fun j _ => hC i j)⟩

end MongeAmpere

end
