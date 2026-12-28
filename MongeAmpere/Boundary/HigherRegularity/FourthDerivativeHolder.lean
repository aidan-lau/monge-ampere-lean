/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.HigherRegularity.ChartC4Estimate
import MongeAmpere.Basic.HessianThirdDerivative
import MongeAmpere.Basic.HessianEntries
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Fourth-order Hölder estimates in the flattened chart -/

public section

open Set Filter Matrix Finset
open scoped Topology NNReal ENNReal ContDiff

namespace MongeAmpere

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

set_option hygiene false in
local notation "e" => (fun k : Fin d => (EuclideanSpace.single k (1 : ℝ) : E))

/-- Differentiating the linear chart equation along the normal expresses the terms
of third order in the solution through the normal cofactor. -/
theorem linear_chart_normal_directional_equation {W : Set E} (hW : IsOpen W)
    (n : Fin d) {q F : E → ℝ} (a : E → Mat) (b : E → Fin d → ℝ)
    (hq : ContDiffOn ℝ 3 q W) (ha : ∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) W)
    (hb : ∀ k, ContDiffOn ℝ 1 (fun x => b x k) W)
    (hF : ∀ x ∈ W, (∑ i, ∑ j, a x i j * hessianMatrix q x i j) +
      (∑ k, b x k * fderiv ℝ q x (e k)) = F x)
    {x : E} (hx : x ∈ W) :
    let r (x : E) := fderiv ℝ q x (e n)
    (∑ i, ∑ j, a x i j * hessianMatrix r x i j) + (∑ k, b x k * hessianMatrix q x k n) =
      fderiv ℝ F x (e n) -
        (∑ i, ∑ j, fderiv ℝ (fun y => a y i j) x (e n) * hessianMatrix q x i j) -
        (∑ k, fderiv ℝ (fun y => b y k) x (e n) * fderiv ℝ q x (e k)) := by
  intro r
  let A (i j : Fin d) (y : E) := a y i j * hessianMatrix q y i j
  let B (k : Fin d) (y : E) := b y k * fderiv ℝ q y (e k)
  have hqx := (hq x hx).contDiffAt (hW.mem_nhds hx)
  have hdq := (hqx.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdH (i j : Fin d) : DifferentiableAt ℝ (fun y => hessianMatrix q y i j) x :=
    differentiableAt_hessianMatrix_apply (differentiableAt_fderiv_fderiv_of_contDiffAt hqx) i j
  have hdG (k : Fin d) : DifferentiableAt ℝ (fun y => fderiv ℝ q y (e k)) x :=
    hdq.clm_apply (differentiableAt_const _)
  have hda (i j : Fin d) := ((ha i j x hx).contDiffAt (hW.mem_nhds hx)).differentiableAt one_ne_zero
  have hdb (k : Fin d) := ((hb k x hx).contDiffAt (hW.mem_nhds hx)).differentiableAt one_ne_zero
  have dA (i j : Fin d) : DifferentiableAt ℝ (A i j) x := (hda i j).mul (hdH i j)
  have dB (k : Fin d) : DifferentiableAt ℝ (B k) x := (hdb k).mul (hdG k)
  have hA (i j : Fin d) : fderiv ℝ (A i j) x (e n) =
      a x i j * hessianMatrix r x i j +
        fderiv ℝ (fun y => a y i j) x (e n) * hessianMatrix q x i j := by
    rw [show A i j = fun y => a y i j * hessianMatrix q y i j from rfl,
      fderiv_fun_mul (hda i j) (hdH i j)]
    simp only [add_apply, smul_apply, smul_eq_mul, hessianMatrix_directional_eq hW hq hx, r]
    ring
  have hB (k : Fin d) : fderiv ℝ (B k) x (e n) =
      b x k * hessianMatrix q x k n +
        fderiv ℝ (fun y => b y k) x (e n) * fderiv ℝ q x (e k) := by
    rw [show B k = fun y => b y k * fderiv ℝ q y (e k) from rfl,
      fderiv_fun_mul (hdb k) (hdG k)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [fderiv_apply_const_apply hdq (e k) (e n)]
    have he := (hqx.isSymmSndFDerivAt (by norm_num)) (e n) (e k)
    simp only [he, hessianMatrix]
    ring
  have hEq : (fun y => (∑ i, ∑ j, A i j y) + ∑ k, B k y) =ᶠ[𝓝 x] F :=
    eventuallyEq_of_mem (hW.mem_nhds hx) hF
  have H := hEq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_add (f := fun y => ∑ i, ∑ j, A i j y) (g := fun y => ∑ k, B k y)
    (DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => dA i j)
    (DifferentiableAt.fun_sum fun k _ => dB k)] at H
  have h := congrArg (fun L : E →L[ℝ] ℝ => L (e n)) H
  simp only [add_apply, fderiv_fun_sum (fun i (_ : i ∈ Finset.univ) =>
    DifferentiableAt.fun_sum fun j _ => dA i j), fderiv_fun_sum (fun j (_ : j ∈ Finset.univ) =>
    dA _ j), fderiv_fun_sum (fun k (_ : k ∈ Finset.univ) => dB k), sum_apply, hA, hB,
    Finset.sum_add_distrib] at h
  linarith only [h]

/-- Recovery of all third derivative `C^α` estimates from tangent estimates for the
solution of the differentiated linear equation. -/
theorem exists_holderNormLE_three_of_linear_chart {W : Set E} (hW : IsOpen W)
    (hc : Convex ℝ W) (hbW : Bornology.IsBounded W) {α K : ℝ≥0} (hα : α ∈ Ioo (0 : ℝ≥0) 1)
    (n : Fin d) {q F : E → ℝ} (a : E → Mat) (b : E → Fin d → ℝ)
    (hq₂ : HolderNormLE 2 α W q K) (hq₃ : ContDiffOn ℝ 3 q W)
    (hTan : ∀ k : Fin d, k ≠ n → ∃ C, HolderNormLE 2 α W (fun x => fderiv ℝ q x (e k)) C)
    (hA : ∀ i j, ∃ C, HolderNormLE 1 α W (fun x => a x i j) C)
    (hB : ∀ k, ∃ C, HolderNormLE 1 α W (fun x => b x k) C)
    (hF : ∃ C, HolderNormLE 1 α W F C)
    {lam : ℝ} (hlam : 0 < lam) (hEll : ∀ x ∈ W, lam ≤ a x n n)
    (hEq : ∀ x ∈ W, (∑ i, ∑ j, a x i j * hessianMatrix q x i j) +
      (∑ k, b x k * fderiv ℝ q x (e k)) = F x) : ∃ C, HolderNormLE 3 α W q C := by
  classical
  let H (i j k : Fin d) (x : E) := hessianMatrix (fun y => fderiv ℝ q y (e k)) x i j
  let ev := ContinuousLinearMap.apply ℝ ℝ (e n)
  have hTan' (i j k : Fin d) (hk : k ≠ n) : ∃ C, HolderNormLE 0 α W (H i j k) C := by
    obtain ⟨C, hC⟩ := hTan k hk
    exact ⟨C, holderZero_hessian_entry hα.1 hC i j⟩
  have hOther (i j k : Fin d) (h : i ≠ n ∨ j ≠ n ∨ k ≠ n) :
      ∃ C, HolderNormLE 0 α W (H i j k) C := by
    rcases h with hi | hj | hk
    · obtain ⟨C, hC⟩ := hTan' k j i hi
      exact ⟨C, holderZero_congr hα.1 hC fun x hx =>
        (hessianMatrix_directional_swap_first hW hq₃ hx i j k).symm⟩
    · obtain ⟨C, hC⟩ := hTan' i k j hj
      exact ⟨C, holderZero_congr hα.1 hC fun x hx =>
        (hessianMatrix_directional_swap_last hW hq₃ hx i j k).symm⟩
    · exact hTan' i j k hk
  choose CA hCA using hA
  choose CB hCB using hB
  obtain ⟨CF, hCF⟩ := hF
  have hAV (i j : Fin d) : ∃ C, HolderNormLE 0 α W (fun x => a x i j) C :=
    exists_holderZero_of_holderNormLE_one hW hc hbW hα (hCA i j)
  choose CAV hCAV using hAV
  have hBV (k : Fin d) : ∃ C, HolderNormLE 0 α W (fun x => b x k) C :=
    exists_holderZero_of_holderNormLE_one hW hc hbW hα (hCB k)
  choose CBV hCBV using hBV
  obtain ⟨CG, hCG⟩ := exists_holderZero_family (ι := Fin d) fun k =>
    exists_holderZero_directional_of_holderNormLE_two hW hc hbW hα hq₂ (e k)
  let T := (univ : Finset (Fin d × Fin d)).erase (n, n)
  have hRest (p : Fin d × Fin d) :
      ∃ C, ∀ hp : p ∈ T, HolderNormLE 0 α W (fun x => a x p.1 p.2 * H p.1 p.2 n x) C := by
    by_cases hp : p ∈ T
    · have hp' : p.1 ≠ n ∨ p.2 ≠ n := by
        by_contra! h
        exact (mem_erase.1 hp).1 (Prod.ext h.1 h.2)
      obtain ⟨C, hC⟩ := hOther p.1 p.2 n (hp'.elim Or.inl fun h => Or.inr (Or.inl h))
      exact ⟨_, fun _ => holderZero_mul hα.1 (hCAV p.1 p.2) hC⟩
    · exact ⟨0, fun hp' => (hp hp').elim⟩
  choose CR hCR using hRest
  let hR := holderZero_sum hα.1 T hCR
  have hFA := holderZero_sum hα.1 univ fun i _ => holderZero_sum hα.1 univ fun j _ =>
    holderZero_mul hα.1 ((hCA i j).fderiv_of_isOpen hW (j := 0) |>.clm_comp_of_isOpen hW ev)
      (holderZero_hessian_entry hα.1 hq₂ i j)
  have hFB := holderZero_sum hα.1 univ fun k _ =>
    holderZero_mul hα.1 ((hCB k).fderiv_of_isOpen hW (j := 0) |>.clm_comp_of_isOpen hW ev) (hCG k)
  have hG := holderZero_sum hα.1 univ fun k _ =>
    holderZero_mul hα.1 (hCBV k) (holderZero_hessian_entry hα.1 hq₂ k n)
  have hDF := (hCF.fderiv_of_isOpen hW (j := 0)).clm_comp_of_isOpen hW ev
  obtain ⟨CI, hCI⟩ := exists_holderZero_inv hα.1 (hCAV n n) hlam hEll
  have hW₁ := holderZero_add hα.1 hDF (holderZero_neg hα.1 hFA)
  have hW₂ := holderZero_add hα.1 hW₁ (holderZero_neg hα.1 hFB)
  have hW₃ := holderZero_add hα.1 hW₂ (holderZero_neg hα.1 hG)
  have hW₄ := holderZero_add hα.1 hW₃ (holderZero_neg hα.1 hR)
  have hQ := holderZero_mul hα.1 hW₄ hCI
  have hNormal : ∃ C, HolderNormLE 0 α W (H n n n) C := by
    refine ⟨_, holderZero_congr hα.1 hQ fun x hx => ?_⟩
    have he := linear_chart_normal_directional_equation hW n a b hq₃
      (fun i j => (hCA i j).1) (fun k => (hCB k).1) hEq hx
    change (∑ i, ∑ j, a x i j * H i j n x) + _ = _ at he
    have hsplit : (∑ i, ∑ j, a x i j * H i j n x) =
        a x n n * H n n n x + ∑ p ∈ T, a x p.1 p.2 * H p.1 p.2 n x := by
      calc
        _ = ∑ p ∈ (univ : Finset (Fin d)) ×ˢ (univ : Finset (Fin d)),
            a x p.1 p.2 * H p.1 p.2 n x := (Finset.sum_product' _ _ _).symm
        _ = _ := by
          rw [Finset.univ_product_univ]
          exact (Finset.add_sum_erase _ _ (Finset.mem_univ (n, n))).symm
    rw [hsplit] at he
    simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, ev]
    rw [← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_eq_add_neg, ← div_eq_mul_inv]
    apply (div_eq_iff ((hlam.trans_le (hEll x hx)).ne')).2
    rw [mul_comm]
    linarith only [he]
  obtain ⟨C, hC⟩ := exists_holderZero_family
    (f := fun ijk : Fin d × Fin d × Fin d => H ijk.1 ijk.2.1 ijk.2.2) fun ijk => by
    by_cases he : ijk.1 = n ∧ ijk.2.1 = n ∧ ijk.2.2 = n
    · simpa only [he.1, he.2.1, he.2.2] using hNormal
    · exact hOther _ _ _ ((not_and_or.mp he).elim Or.inl fun h => Or.inr (not_and_or.mp h))
  exact exists_holderNormLE_three_of_chart_entries hW hq₂ hq₃ fun i j k => hC (i, j, k)

/-- The top derivative estimate extends from the interior to the closure if the derivative
within the closure is continuous there. -/
theorem holderOnWith_iteratedFDerivWithin_on_closure {U : Set E} (hU : IsOpen U)
    (huniq : UniqueDiffOn ℝ (closure U)) {m : ℕ} {f : E → ℝ}
    (hf : ContDiffOn ℝ m f (closure U)) {α K : ℝ≥0}
    (hH : HolderOnWith K α (iteratedFDeriv ℝ m f) U) :
    HolderOnWith K α (iteratedFDerivWithin ℝ m f (closure U)) (closure U) := by
  let D := iteratedFDerivWithin ℝ m f (closure U)
  have hD : ContinuousOn D (closure U) := hf.continuousOn_iteratedFDerivWithin le_rfl huniq
  have heq (x : E) (hx : x ∈ U) : D x = iteratedFDeriv ℝ m f x :=
    iteratedFDerivWithin_congr_set
      (eventuallyEqSet_univ.mpr (mem_of_superset (hU.mem_nhds hx) subset_closure)) m
      |>.trans (congrFun iteratedFDerivWithin_univ x)
  intro x hx y hy
  have hxy : (x, y) ∈ closure (U ×ˢ U) := by rw [closure_prod_eq]; exact ⟨hx, hy⟩
  have hfst : ContinuousOn (fun z => D z.1) (closure (U ×ˢ U)) := by
    rw [closure_prod_eq]
    exact hD.comp continuous_fst.continuousOn fun _ hz => hz.1
  have hsnd : ContinuousOn (fun z => D z.2) (closure (U ×ˢ U)) := by
    rw [closure_prod_eq]
    exact hD.comp continuous_snd.continuousOn fun _ hz => hz.2
  have hright : Continuous fun z : E × E => (K : ℝ≥0∞) * edist z.1 z.2 ^ (α : ℝ) :=
    (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
      (ENNReal.continuous_rpow_const.comp (continuous_fst.edist continuous_snd))
  have hleft : ContinuousWithinAt (fun z => edist (D z.1) (D z.2))
      (closure (U ×ˢ U)) (x, y) := (hfst (x, y) hxy).edist (hsnd (x, y) hxy)
  exact ContinuousWithinAt.closure_le hxy (hleft.mono subset_closure)
    hright.continuousAt.continuousWithinAt fun z hz => by
      simpa only [heq z.1 hz.1, heq z.2 hz.2] using hH.edist_le hz.1 hz.2

/-- Bounded third derivatives of all first coordinate derivatives give a bounded fourth
derivative in the operator norm. -/
theorem exists_holderNormLE_four_of_directionals {U : Set E} (hU : IsOpen U) {α K : ℝ≥0}
    {f : E → ℝ} (hf₃ : HolderNormLE 3 α U f K) (hf₄ : ContDiffOn ℝ 4 f U)
    (h : ∀ i : Fin d, ∃ C, HolderNormLE 3 α U (fun x => fderiv ℝ f x (e i)) C) :
    ∃ C, HolderNormLE 4 α U f C := by
  classical
  choose B hB using h
  let M : ℝ≥0 := ∑ i, B i
  have hM (i : Fin d) : B i ≤ M := Finset.single_le_sum (fun _ _ => zero_le) (mem_univ i)
  have he (x : E) (hx : x ∈ U) (r : Fin 4 → Fin d) :
      iteratedFDeriv ℝ 4 f x (fun j => e (r j)) =
        iteratedFDeriv ℝ 3 (fun y => fderiv ℝ f y (e (r 0))) x (fun j => e (r j.succ)) := by
    rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_directional_eq hU (e (r 0)) 3 hf₄ hx]
    rfl
  have hone (r : Fin 4 → Fin d) : ∏ j : Fin 3, ‖e (r j.succ)‖ = 1 := by
    simp [PiLp.norm_single]
  let C := max K ((d : ℝ≥0) ^ 4 * M)
  have hKC : (K : ℝ) ≤ (C : ℝ) := by exact_mod_cast le_max_left K _
  have hMC : (d : ℝ) ^ 4 * M ≤ (C : ℝ) := by
    have h : (d : ℝ≥0) ^ (4 : ℕ) * M ≤ C := le_max_right _ _
    simpa only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast] using NNReal.coe_le_coe.mpr h
  refine ⟨C, hf₄, fun j hj x hx => ?_, holderOnWith_of_forall_dist_le fun x hx y hy => ?_⟩
  · by_cases hj' : j ≤ 3
    · exact (hf₃.2.1 j hj' x hx).trans hKC
    have heq : j = 4 := by omega
    subst j
    refine (norm_multilinear_le_of_abs_basis_apply M.coe_nonneg fun r => ?_).trans hMC
    rw [he x hx, ← Real.norm_eq_abs]
    have h := (iteratedFDeriv ℝ 3 (fun y => fderiv ℝ f y (e (r 0))) x).le_opNorm
      (fun j => e (r j.succ))
    rw [hone r, mul_one] at h
    exact h.trans (((hB (r 0)).2.1 3 le_rfl x hx).trans (by exact_mod_cast hM (r 0)))
  · rw [dist_eq_norm]
    have H : ‖iteratedFDeriv ℝ 4 f x - iteratedFDeriv ℝ 4 f y‖ ≤
        (d : ℝ) ^ 4 * ((M : ℝ) * dist x y ^ (α : ℝ)) := by
      refine norm_multilinear_le_of_abs_basis_apply (by positivity) fun r => ?_
      let F (z : E) := iteratedFDeriv ℝ 3 (fun y => fderiv ℝ f y (e (r 0))) z
      rw [_root_.sub_apply, he x hx, he y hy, ← Real.norm_eq_abs]
      have h := (F x - F y).le_opNorm (fun j => e (r j.succ))
      rw [hone r, mul_one, _root_.sub_apply] at h
      have H := (hB (r 0)).2.2.dist_le hx hy
      rw [dist_eq_norm] at H
      refine h.trans (H.trans ?_)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM (r 0)) (Real.rpow_nonneg dist_nonneg _)
    exact H.trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hMC (Real.rpow_nonneg dist_nonneg _))

end MongeAmpere

end
