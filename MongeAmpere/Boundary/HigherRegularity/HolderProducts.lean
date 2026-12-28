/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.HigherRegularity.ThirdDerivativeHolder
import MongeAmpere.Basic.HessianEntries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Bounded Hölder norms of products and finite sums through two derivatives -/

public section

open Set Filter Finset Metric
open scoped Topology NNReal ENNReal

namespace MongeAmpere

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
local notation "e" => (fun k : Fin d => (EuclideanSpace.single k (1 : ℝ) : E))

/-- The derivative inherits the top Hölder estimate via the isometric currying map. -/
theorem HolderNormLE.fderiv_of_isOpen {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set E} (hW : IsOpen W) {j : ℕ} {α K : ℝ≥0} {f : E → F}
    (hf : HolderNormLE (j + 1) α W f K) : HolderNormLE j α W (fderiv ℝ f) K := by
  refine ⟨hf.1.fderiv_of_isOpen hW (by norm_num), fun m hm x hx => ?_, fun x hx y hy => ?_⟩
  · rw [norm_iteratedFDeriv_fderiv]
    exact hf.2.1 (m + 1) (Nat.succ_le_succ hm) x hx
  · let C := (continuousMultilinearCurryRightEquiv' ℝ j E F).symm
    have hC (x : E) : iteratedFDeriv ℝ (j + 1) f x = C (iteratedFDeriv ℝ j (fderiv ℝ f) x) :=
      iteratedFDeriv_succ_eq_comp_right
    have h := hf.2.2.edist_le hx hy
    rw [hC x, hC y, C.isometry.edist_eq] at h
    exact h

/-- Evaluating a bounded Hölder function by a continuous linear map preserves its
derivative estimates. -/
theorem HolderNormLE.clm_comp_of_isOpen {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {W : Set E} (hW : IsOpen W) {j : ℕ}
    {α K : ℝ≥0} {f : E → F} (hf : HolderNormLE j α W f K) (L : F →L[ℝ] G) :
    HolderNormLE j α W (L ∘ f) (‖L‖₊ * K) := by
  have hD (m : ℕ) (hm : m ≤ j) (x : E) (hx : x ∈ W) :
      iteratedFDeriv ℝ m (L ∘ f) x = L.compContinuousMultilinearMap (iteratedFDeriv ℝ m f x) :=
    L.iteratedFDeriv_comp_left ((hf.1 x hx).contDiffAt (hW.mem_nhds hx)) (by exact_mod_cast hm)
  refine ⟨L.contDiff.comp_contDiffOn hf.1, fun m hm x hx => ?_,
    holderOnWith_of_forall_dist_le fun x hx y hy => ?_⟩
  · rw [hD m hm x hx, NNReal.coe_mul, coe_nnNorm]
    exact (L.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul_of_nonneg_left (hf.2.1 m hm x hx) (norm_nonneg _))
  · let A := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin j => E) F G L
    rw [dist_eq_norm, hD j le_rfl x hx, hD j le_rfl y hy, NNReal.coe_mul, coe_nnNorm]
    change ‖A (iteratedFDeriv ℝ j f x) - A (iteratedFDeriv ℝ j f y)‖ ≤ _
    rw [← map_sub]
    exact (L.norm_compContinuousMultilinearMap_le _).trans (by
      rw [mul_assoc, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (hf.2.2.dist_le hx hy) (norm_nonneg _))

theorem exists_holderNormLE_pred_of_holderNormLE_succ {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {W : Set E} (hW : IsOpen W)
    (hc : Convex ℝ W) (hb : Bornology.IsBounded W) {j : ℕ} {α K : ℝ≥0}
    (hα : α ∈ Ioo (0 : ℝ≥0) 1) {f : E → F} (hf : HolderNormLE (j + 1) α W f K) :
    ∃ C, HolderNormLE j α W f C := by
  have hD (x : E) (hx : x ∈ W) : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) x :=
    (((hf.1 x hx).contDiffAt (hW.mem_nhds hx)).iteratedFDeriv_right (i := j) (m := 1)
      (by norm_num [add_comm])).differentiableAt one_ne_zero
  have hL : LipschitzOnWith K (iteratedFDeriv ℝ j f) W := by
    refine hc.lipschitzOnWith_of_nnNorm_fderiv_le hD fun x hx => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, norm_fderiv_iteratedFDeriv]
    exact hf.2.1 (j + 1) le_rfl x hx
  let D := (ediam W).toNNReal
  have hd (x : E) (hx : x ∈ W) (y : E) (hy : y ∈ W) : edist x y ≤ D := by
    rw [show (D : ℝ≥0∞) = ediam W from ENNReal.coe_toNNReal hb.ediam_ne_top]
    exact edist_le_ediam_of_mem hx hy
  let M := K * D ^ (1 - (α : ℝ))
  refine ⟨max K M, hf.1.of_le (by exact_mod_cast Nat.le_succ j), fun m hm x hx => ?_,
    (hL.holderOnWith.of_le hd hα.2.le).mono_const (le_max_right _ _)⟩
  exact (hf.2.1 m (hm.trans (Nat.le_succ _)) x hx).trans (by exact_mod_cast le_max_left K M)

theorem exists_holderZero_of_holderNormLE_one {W : Set E} (hW : IsOpen W)
    (hc : Convex ℝ W) (hb : Bornology.IsBounded W) {α K : ℝ≥0} (hα : α ∈ Ioo (0 : ℝ≥0) 1)
    {f : E → ℝ} (hf : HolderNormLE 1 α W f K) : ∃ C, HolderNormLE 0 α W f C :=
  exists_holderNormLE_pred_of_holderNormLE_succ hW hc hb hα hf

theorem exists_holderZero_of_holderNormLE_two {W : Set E} (hW : IsOpen W)
    (hc : Convex ℝ W) (hb : Bornology.IsBounded W) {α K : ℝ≥0} (hα : α ∈ Ioo (0 : ℝ≥0) 1)
    {f : E → ℝ} (hf : HolderNormLE 2 α W f K) : ∃ C, HolderNormLE 0 α W f C := by
  obtain ⟨B, hB⟩ := exists_holderNormLE_pred_of_holderNormLE_succ (j := 1) hW hc hb hα hf
  exact exists_holderZero_of_holderNormLE_one hW hc hb hα hB

/-- The scalar product rule preserves bounded Hölder norms through one derivative. -/
theorem exists_holderNormLE_one_fun_mul {W : Set E} (hW : IsOpen W) (hc : Convex ℝ W)
    (hb : Bornology.IsBounded W) {α K L : ℝ≥0} (hα : α ∈ Ioo (0 : ℝ≥0) 1)
    {f g : E → ℝ} (hf : HolderNormLE 1 α W f K) (hg : HolderNormLE 1 α W g L) :
    ∃ C, HolderNormLE 1 α W (fun y => f y * g y) C := by
  let F (y : E) := f y * g y
  obtain ⟨Bf, hBf⟩ := exists_holderZero_of_holderNormLE_one hW hc hb hα hf
  obtain ⟨Bg, hBg⟩ := exists_holderZero_of_holderNormLE_one hW hc hb hα hg
  have hF := holderZero_mul hα.1 hBf hBg
  have hG (i : Fin d) : ∃ C, HolderNormLE 0 α W (fun x => fderiv ℝ F x (e i)) C := by
    let ev := ContinuousLinearMap.apply ℝ ℝ (e i)
    have hDf := (hf.fderiv_of_isOpen hW).clm_comp_of_isOpen hW ev
    have hDg := (hg.fderiv_of_isOpen hW).clm_comp_of_isOpen hW ev
    have H := holderZero_add hα.1 (holderZero_mul hα.1 hBf hDg) (holderZero_mul hα.1 hBg hDf)
    have he (x : E) (hx : x ∈ W) : fderiv ℝ F x (e i) =
        f x * fderiv ℝ g x (e i) + g x * fderiv ℝ f x (e i) := by
      have hdf := ((hf.1 x hx).contDiffAt (hW.mem_nhds hx)).differentiableAt one_ne_zero
      have hdg := ((hg.1 x hx).contDiffAt (hW.mem_nhds hx)).differentiableAt one_ne_zero
      rw [show F = (fun y => f y * g y) from rfl, fderiv_fun_mul hdf hdg]
      simp only [add_apply, smul_apply, smul_eq_mul]
    refine ⟨_, holderZero_of_abs_le hα.1
      (fun x hx => by rw [he x hx]; exact holderZero_abs_le H x hx)
      (fun x hx y hy => by rw [he x hx, he y hy]; exact (holderZero_holderOnWith H).edist_le hx hy)⟩
  obtain ⟨G, hG⟩ := exists_holderZero_family hG
  let C := max (2 * Bf * Bg) ((d : ℝ≥0) * G)
  have hLo : (2 : ℝ) * Bf * Bg ≤ (C : ℝ) := by exact_mod_cast le_max_left (2 * Bf * Bg) _
  have hHi : (d : ℝ) * G ≤ (C : ℝ) := by exact_mod_cast le_max_right (2 * Bf * Bg) _
  refine ⟨C, hf.1.mul hg.1, fun j hj x hx => ?_, holderOnWith_of_forall_dist_le fun x hx y hy => ?_⟩
  · interval_cases j
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact (holderZero_abs_le hF x hx).trans hLo
    · have hB : ‖iteratedFDeriv ℝ 1 F x‖ ≤ (d : ℝ) ^ 1 * G :=
        norm_multilinear_le_of_abs_basis_apply G.coe_nonneg fun r => by
          rw [iteratedFDeriv_one_apply]
          exact holderZero_abs_le (hG (r 0)) x hx
      exact (by simpa only [pow_one] using hB : ‖iteratedFDeriv ℝ 1 F x‖ ≤ (d : ℝ) * G).trans hHi
  · have H : ‖iteratedFDeriv ℝ 1 F x - iteratedFDeriv ℝ 1 F y‖ ≤
        (d : ℝ) ^ 1 * ((G : ℝ) * dist x y ^ (α : ℝ)) := by
      refine norm_multilinear_le_of_abs_basis_apply (by positivity) fun r => ?_
      rw [_root_.sub_apply, iteratedFDeriv_one_apply, iteratedFDeriv_one_apply]
      simpa only [Real.dist_eq] using (holderZero_holderOnWith (hG (r 0))).dist_le hx hy
    rw [dist_eq_norm]
    refine H.trans ?_
    rw [pow_one, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hHi (Real.rpow_nonneg dist_nonneg _)

private theorem hessianMatrix_fun_mul {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (i j : Fin d) :
    hessianMatrix (fun y => f y * g y) x i j =
      f x * hessianMatrix g x i j + g x * hessianMatrix f x i j +
        fderiv ℝ f x (e i) * fderiv ℝ g x (e j) +
        fderiv ℝ g x (e i) * fderiv ℝ f x (e j) := by
  have hEq : fderiv ℝ (fun y => f y * g y) =ᶠ[𝓝 x]
      fun y => f y • fderiv ℝ g y + g y • fderiv ℝ f y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hfy hgy
    exact fderiv_fun_mul (hfy.differentiableAt two_ne_zero) (hgy.differentiableAt two_ne_zero)
  have hdf := hf.differentiableAt two_ne_zero
  have hdg := hg.differentiableAt two_ne_zero
  have hDf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hDg := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  simp only [hessianMatrix]
  rw [hEq.fderiv_eq, fderiv_fun_add (f := fun y => f y • fderiv ℝ g y)
    (g := fun y => g y • fderiv ℝ f y) (hdf.smul hDg) (hdg.smul hDf),
    fderiv_fun_smul hdf hDg, fderiv_fun_smul hdg hDf]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

/-- The product of two bounded `C^{2,α}` functions is bounded in `C^{2,α}` on an open,
convex, bounded chart domain. -/
theorem exists_holderNormLE_two_fun_mul {W : Set E} (hW : IsOpen W) (hc : Convex ℝ W)
    (hb : Bornology.IsBounded W) {α K L : ℝ≥0} (hα : α ∈ Ioo (0 : ℝ≥0) 1)
    {f g : E → ℝ} (hf : HolderNormLE 2 α W f K) (hg : HolderNormLE 2 α W g L) :
    ∃ C, HolderNormLE 2 α W (fun y => f y * g y) C := by
  let F (y : E) := f y * g y
  obtain ⟨Bf, hBf⟩ := exists_holderZero_of_holderNormLE_two hW hc hb hα hf
  obtain ⟨Bg, hBg⟩ := exists_holderZero_of_holderNormLE_two hW hc hb hα hg
  obtain ⟨Cf, hCf⟩ := exists_holderZero_family (ι := Fin d) fun i =>
    exists_holderZero_directional_of_holderNormLE_two hW hc hb hα hf (e i)
  obtain ⟨Cg, hCg⟩ := exists_holderZero_family (ι := Fin d) fun i =>
    exists_holderZero_directional_of_holderNormLE_two hW hc hb hα hg (e i)
  let M := 2 * Bf * L + 2 * Bg * K + 2 * Cf * Cg + 2 * Cg * Cf
  have hH (i j : Fin d) : HolderNormLE 0 α W (fun y => hessianMatrix F y i j) M := by
    have H1 := holderZero_mul hα.1 hBf (holderZero_hessian_entry hα.1 hg i j)
    have H2 := holderZero_mul hα.1 hBg (holderZero_hessian_entry hα.1 hf i j)
    have H3 := holderZero_mul hα.1 (hCf i) (hCg j)
    have H4 := holderZero_mul hα.1 (hCg i) (hCf j)
    have H := holderZero_add hα.1 (holderZero_add hα.1 (holderZero_add hα.1 H1 H2) H3) H4
    have he (x : E) (hx : x ∈ W) := hessianMatrix_fun_mul
      ((hf.1 x hx).contDiffAt (hW.mem_nhds hx)) ((hg.1 x hx).contDiffAt (hW.mem_nhds hx)) i j
    exact holderZero_of_abs_le hα.1 (fun x hx => by rw [he x hx]; exact holderZero_abs_le H x hx)
      (fun x hx y hy => by
        rw [he x hx, he y hy]
        exact (holderZero_holderOnWith H).edist_le hx hy)
  let B := max (2 * K * L) ((d : ℝ≥0) ^ 2 * M)
  have hlo : (2 : ℝ) * K * L ≤ (B : ℝ) := by exact_mod_cast le_max_left (2 * K * L) _
  have hhi : (d : ℝ) ^ 2 * M ≤ (B : ℝ) := by
    have h : (d : ℝ≥0) ^ (2 : ℕ) * M ≤ B := le_max_right _ _
    simpa only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast] using NNReal.coe_le_coe.mpr h
  refine ⟨B, hf.1.mul hg.1, fun n hn x hx => ?_, holderOnWith_of_forall_dist_le fun x hx y hy => ?_⟩
  · interval_cases n
    · rw [norm_iteratedFDeriv_zero]
      have ha := hf.2.1 0 (Nat.zero_le 2) x hx
      have hb := hg.2.1 0 (Nat.zero_le 2) x hx
      rw [norm_iteratedFDeriv_zero] at ha hb
      rw [norm_mul]
      exact (mul_le_mul ha hb (norm_nonneg _) K.coe_nonneg).trans
        ((by nlinarith [mul_nonneg K.coe_nonneg L.coe_nonneg] :
          (K : ℝ) * L ≤ (2 : ℝ) * K * L).trans hlo)
    · rw [norm_iteratedFDeriv_one]
      have hdf := ((hf.1 x hx).contDiffAt (hW.mem_nhds hx)).differentiableAt two_ne_zero
      have hdg := ((hg.1 x hx).contDiffAt (hW.mem_nhds hx)).differentiableAt two_ne_zero
      have ha := hf.2.1 0 (Nat.zero_le 2) x hx
      have hb := hg.2.1 0 (Nat.zero_le 2) x hx
      have hda := hf.2.1 1 (by norm_num) x hx
      have hdb := hg.2.1 1 (by norm_num) x hx
      rw [norm_iteratedFDeriv_zero] at ha hb
      rw [norm_iteratedFDeriv_one] at hda hdb
      rw [fderiv_fun_mul hdf hdg]
      calc
        _ ≤ ‖f x • fderiv ℝ g x‖ + ‖g x • fderiv ℝ f x‖ := norm_add_le _ _
        _ ≤ (K : ℝ) * L + (L : ℝ) * K := by
          rw [norm_smul, norm_smul]
          exact add_le_add (mul_le_mul ha hdb (norm_nonneg _) K.coe_nonneg)
            (mul_le_mul hb hda (norm_nonneg _) L.coe_nonneg)
        _ = (2 : ℝ) * K * L := by ring
        _ ≤ _ := hlo
    · exact (norm_iteratedFDeriv_two_le_of_abs_hessianMatrix_le F x M.coe_nonneg
        (fun i j => holderZero_abs_le (hH i j) x hx)).trans hhi
  · have H := norm_iteratedFDeriv_two_sub_le_of_abs_hessianMatrix_sub_le F x y
      (c := (M : ℝ) * dist x y ^ (α : ℝ)) (by positivity) fun i j => by
        simpa only [Real.dist_eq] using (holderZero_holderOnWith (hH i j)).dist_le hx hy
    rw [dist_eq_norm]
    refine H.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hhi (Real.rpow_nonneg dist_nonneg _)

theorem holderNormLE_congr_of_isOpen {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set E} (hW : IsOpen W) {m : ℕ} {α K : ℝ≥0}
    {f g : E → F} (hf : HolderNormLE m α W f K) (he : EqOn f g W) :
    HolderNormLE m α W g K := by
  have hD (j : ℕ) (x : E) (hx : x ∈ W) :
      iteratedFDeriv ℝ j f x = iteratedFDeriv ℝ j g x :=
    ((eventuallyEq_of_mem (hW.mem_nhds hx) he).iteratedFDeriv (𝕜 := ℝ) j).self_of_nhds
  exact ⟨hf.1.congr he.symm, fun j hj x hx => by rw [← hD j x hx]; exact hf.2.1 j hj x hx,
    fun x hx y hy => by rw [← hD m x hx, ← hD m y hy]; exact hf.2.2.edist_le hx hy⟩

theorem holderNormLE_finset_sum_of_isOpen {ι : Type*} {W : Set E} (hW : IsOpen W)
    {m : ℕ} {α : ℝ≥0} {u : Finset ι} {f : ι → E → ℝ} {K : ι → ℝ≥0}
    (h : ∀ i ∈ u, HolderNormLE m α W (f i) (K i)) :
    HolderNormLE m α W (fun y => ∑ i ∈ u, f i y) (∑ i ∈ u, K i) := by
  have hD (j : ℕ) (hj : j ≤ m) (x : E) (hx : x ∈ W) :
      iteratedFDeriv ℝ j (fun y => ∑ i ∈ u, f i y) x = ∑ i ∈ u, iteratedFDeriv ℝ j (f i) x :=
    iteratedFDeriv_fun_sum_apply fun i hi =>
      (((h i hi).1 x hx).contDiffAt (hW.mem_nhds hx)).of_le (by exact_mod_cast hj)
  refine ⟨ContDiffOn.sum (fun i hi => (h i hi).1), fun n hn x hx => ?_,
    holderOnWith_of_forall_dist_le fun x hx y hy => ?_⟩
  · rw [hD n hn x hx, NNReal.coe_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => (h i hi).2.1 n hn x hx)
  · rw [hD m le_rfl x hx, hD m le_rfl y hy, dist_eq_norm, ← Finset.sum_sub_distrib,
      NNReal.coe_sum, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => by
      rw [← dist_eq_norm]
      exact (h i hi).2.2.dist_le hx hy)

theorem exists_holderNormLE_one_const {W : Set E} {α : ℝ≥0} (c : ℝ) :
    ∃ C, HolderNormLE 1 α W (fun _ => c) C := by
  refine ⟨‖c‖₊, contDiffOn_const, fun j hj x hx => ?_, fun x hx y hy => ?_⟩
  · interval_cases j
    · simp
    · simp [fderiv_const_apply]
  · have hz : iteratedFDeriv ℝ 1 (fun _ : E => c) = 0 :=
      iteratedFDeriv_const_of_ne (by decide) c
    rw [hz]
    simp

theorem exists_holderNormLE_one_finset_prod_of_isOpen {ι : Type*} {W : Set E} (hW : IsOpen W)
    (hc : Convex ℝ W) (hb : Bornology.IsBounded W) {α : ℝ≥0} (hα : α ∈ Ioo (0 : ℝ≥0) 1)
    {u : Finset ι} {f : ι → E → ℝ} (h : ∀ i ∈ u, ∃ K, HolderNormLE 1 α W (f i) K) :
    ∃ C, HolderNormLE 1 α W (fun y => ∏ i ∈ u, f i y) C := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using exists_holderNormLE_one_const (W := W) (α := α) 1
  | insert i u hi ih =>
    obtain ⟨Ci, hCi⟩ := h i (mem_insert_self _ _)
    obtain ⟨Cu, hCu⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    simpa only [Finset.prod_insert hi] using
      exists_holderNormLE_one_fun_mul hW hc hb hα hCi hCu

theorem HolderNormLE.neg_fun {W : Set E} {m : ℕ} {α K : ℝ≥0} {f : E → ℝ}
    (hf : HolderNormLE m α W f K) : HolderNormLE m α W (fun x => -f x) K := by
  change HolderNormLE m α W (-f) K
  refine ⟨hf.1.neg, fun j hj x hx => ?_, fun x hx y hy => ?_⟩
  · rw [iteratedFDeriv_neg_apply, norm_neg]
    exact hf.2.1 j hj x hx
  · rw [iteratedFDeriv_neg_apply, iteratedFDeriv_neg_apply, edist_neg_neg]
    exact hf.2.2.edist_le hx hy

theorem HolderNormLE.fun_add_of_isOpen {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set E} (hW : IsOpen W) {m : ℕ} {α K L : ℝ≥0} {f g : E → F}
    (hf : HolderNormLE m α W f K) (hg : HolderNormLE m α W g L) :
    HolderNormLE m α W (fun x => f x + g x) (K + L) := by
  have hD (j : ℕ) (hj : j ≤ m) (x : E) (hx : x ∈ W) :
      iteratedFDeriv ℝ j (fun y => f y + g y) x =
        iteratedFDeriv ℝ j f x + iteratedFDeriv ℝ j g x :=
    fun_iteratedFDeriv_add_apply (((hf.1 x hx).contDiffAt (hW.mem_nhds hx)).of_le
      (by exact_mod_cast hj)) (((hg.1 x hx).contDiffAt (hW.mem_nhds hx)).of_le
      (by exact_mod_cast hj))
  refine ⟨hf.1.add hg.1, fun j hj x hx => ?_, holderOnWith_of_forall_dist_le fun x hx y hy => ?_⟩
  · rw [hD j hj x hx, NNReal.coe_add]
    exact (norm_add_le _ _).trans (add_le_add (hf.2.1 j hj x hx) (hg.2.1 j hj x hx))
  · rw [hD m le_rfl x hx, hD m le_rfl y hy, NNReal.coe_add, add_mul]
    exact (dist_add_add_le _ _ _ _).trans (add_le_add (hf.2.2.dist_le hx hy) (hg.2.2.dist_le hx hy))

/-- Entrywise bounded `C^{1,α}` estimates give the same regularity for a determinant. -/
theorem exists_holderNormLE_one_det_of_isOpen {W : Set E} (hW : IsOpen W)
    (hc : Convex ℝ W) (hb : Bornology.IsBounded W) {α : ℝ≥0} (hα : α ∈ Ioo (0 : ℝ≥0) 1)
    {A : E → Matrix (Fin d) (Fin d) ℝ}
    (h : ∀ i j, ∃ K, HolderNormLE 1 α W (fun x => A x i j) K) :
    ∃ C, HolderNormLE 1 α W (fun x => (A x).det) C := by
  classical
  have hσ (σ : Equiv.Perm (Fin d)) : ∃ C, HolderNormLE 1 α W
      (fun x => (Equiv.Perm.sign σ : ℝ) * ∏ i, A x (σ i) i) C := by
    obtain ⟨B, hB⟩ := exists_holderNormLE_one_finset_prod_of_isOpen hW hc hb hα
      (u := univ) (fun i _ => h (σ i) i)
    obtain ⟨K, hK⟩ := exists_holderNormLE_one_const (W := W) (α := α) (Equiv.Perm.sign σ : ℝ)
    exact exists_holderNormLE_one_fun_mul hW hc hb hα hK hB
  choose C hC using hσ
  refine ⟨_, holderNormLE_congr_of_isOpen hW
    (holderNormLE_finset_sum_of_isOpen hW (u := univ) fun σ _ => hC σ) ?_⟩
  intro x hx
  exact (Matrix.det_apply' (A x)).symm

theorem exists_holderNormLE_two_of_contDiffOn_three_on_compact {O S : Set E} (hO : IsOpen O)
    (hSO : S ⊆ O) (hS : IsCompact S) (hc : Convex ℝ S) {α : ℝ≥0}
    (hα : α ∈ Ioo (0 : ℝ≥0) 1) {f : E → ℝ} (hf : ContDiffOn ℝ 3 f O) :
    ∃ C, HolderNormLE 2 α S f C := by
  have hD : ContDiffOn ℝ 1 (iteratedFDeriv ℝ 2 f) S := fun x hx =>
    (((hf x (hSO hx)).contDiffAt (hO.mem_nhds (hSO hx))).iteratedFDeriv_right
      (i := 2) (by norm_num)).contDiffWithinAt
  obtain ⟨L, hL⟩ := (hD.locallyLipschitzOn hc).exists_lipschitzOnWith_of_compact hS
  let D := (ediam S).toNNReal
  have hd (x : E) (hx : x ∈ S) (y : E) (hy : y ∈ S) : edist x y ≤ D := by
    rw [show (D : ℝ≥0∞) = ediam S from ENNReal.coe_toNNReal hS.isBounded.ediam_ne_top]
    exact edist_le_ediam_of_mem hx hy
  have hpoint (n : Fin 3) : ∃ B : ℝ≥0, ∀ x ∈ S, ‖iteratedFDeriv ℝ n.val f x‖ ≤ B := by
    have hn : n.val ≤ 3 := by omega
    have hCont : ContinuousOn (iteratedFDeriv ℝ n.val f) S := fun x hx =>
      (((hf x (hSO hx)).contDiffAt (hO.mem_nhds (hSO hx))).continuousAt_iteratedFDeriv
        (by exact_mod_cast hn)).continuousWithinAt
    obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hCont
    exact ⟨B.toNNReal, fun x hx => (hB x hx).trans (Real.le_coe_toNNReal B)⟩
  choose B hB using hpoint
  let M := L * D ^ (1 - (α : ℝ))
  let C := max M (∑ n, B n)
  refine ⟨C, (hf.of_le (by norm_num)).mono hSO, fun n hn x hx => ?_,
    (hL.holderOnWith.of_le hd hα.2.le).mono_const (le_max_left _ _)⟩
  let j : Fin 3 := ⟨n, by omega⟩
  have hBj : B j ≤ C := (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j)).trans
    (le_max_right M _)
  exact (hB j x hx).trans (by exact_mod_cast hBj)

end MongeAmpere

end
