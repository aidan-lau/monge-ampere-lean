/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.HigherRegularity.ChartC3Estimate
public import MongeAmpere.Boundary.HigherRegularity.DifferentiatedChartEquation
import MongeAmpere.Basic.HessianThirdDerivative
import MongeAmpere.Basic.HessianEntries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Hölder control of third derivatives in the flattened chart -/

public section

open Set Matrix Finset Filter Metric
open scoped NNReal ContDiff Topology

namespace MongeAmpere

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

set_option hygiene false in
local notation "e" => (fun k : Fin d => (EuclideanSpace.single k (1 : ℝ) : E))

theorem holderZero_congr {U : Set E} {f g : E → ℝ} {α K : ℝ≥0}
    (hα : 0 < α) (hf : HolderNormLE 0 α U f K) (he : EqOn f g U) :
    HolderNormLE 0 α U g K :=
  holderZero_of_abs_le hα (fun x hx => by rw [← he hx]; exact holderZero_abs_le hf x hx)
    (fun x hx y hy => by rw [← he hx, ← he hy]; exact (holderZero_holderOnWith hf).edist_le hx hy)

theorem exists_holderZero_inv {U : Set E} {f : E → ℝ} {α K : ℝ≥0} (hα : 0 < α)
    (hf : HolderNormLE 0 α U f K) {l : ℝ} (hl : 0 < l) (hlo : ∀ x ∈ U, l ≤ f x) :
    ∃ C, HolderNormLE 0 α U (fun x => (f x)⁻¹) C := by
  let C := Real.toNNReal (max l⁻¹ ((K : ℝ) * l⁻¹ * l⁻¹))
  have hC : (C : ℝ) = max l⁻¹ ((K : ℝ) * l⁻¹ * l⁻¹) :=
    Real.coe_toNNReal _ ((inv_nonneg.mpr hl.le).trans (le_max_left _ _))
  have hpos (x : E) (hx : x ∈ U) : 0 < f x := hl.trans_le (hlo x hx)
  have hinv (x : E) (hx : x ∈ U) : |(f x)⁻¹| ≤ l⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr (hpos x hx))]
    exact (inv_le_inv₀ (hpos x hx) hl).2 (hlo x hx)
  refine ⟨C, holderZero_of_abs_le hα (fun x hx => (hinv x hx).trans
    (by rw [hC]; exact le_max_left _ _)) (holderOnWith_of_forall_dist_le fun x hx y hy => ?_)⟩
  rw [Real.dist_eq, inv_sub_inv' (hpos x hx).ne' (hpos y hy).ne', abs_mul, abs_mul,
    abs_sub_comm (f y) (f x)]
  have hab := (holderZero_holderOnWith hf).dist_le hx hy
  rw [Real.dist_eq] at hab
  calc
    _ ≤ l⁻¹ * ((K : ℝ) * dist x y ^ (α : ℝ)) * l⁻¹ :=
      mul_le_mul (mul_le_mul (hinv x hx) hab (abs_nonneg _) (inv_nonneg.mpr hl.le))
        (hinv y hy) (abs_nonneg _) (by positivity)
    _ = ((K : ℝ) * l⁻¹ * l⁻¹) * dist x y ^ (α : ℝ) := by ring
    _ ≤ _ := by
      rw [hC]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)

theorem holderZero_hessian_entry {U : Set E} {f : E → ℝ} {α K : ℝ≥0}
    (hα : 0 < α) (hf : HolderNormLE 2 α U f K) (i j : Fin d) :
    HolderNormLE 0 α U (fun x => hessianMatrix f x i j) K := by
  refine holderZero_of_abs_le hα (fun x hx => (abs_hessianMatrix_le f x i j).trans
    (hf.2.1 2 le_rfl x hx)) (holderOnWith_of_forall_dist_le fun x hx y hy => ?_)
  rw [Real.dist_eq]
  exact (abs_hessianMatrix_sub_le f x y i j).trans (by
    rw [← dist_eq_norm]
    exact hf.2.2.dist_le hx hy)

theorem hessianMatrix_directional_eq {U : Set E} (hU : IsOpen U)
    {f : E → ℝ} (hf : ContDiffOn ℝ 3 f U) {x : E} (hx : x ∈ U) (v : E) (i j : Fin d) :
    hessianMatrix (fun y => fderiv ℝ f y v) x i j =
      fderiv ℝ (fun y => hessianMatrix f y i j) x v := by
  have hfx := (hf x hx).contDiffAt (hU.mem_nhds hx)
  have hdH : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 f) x :=
    (hfx.iteratedFDeriv_right (m := 1) (i := 2) (by norm_num)).differentiableAt one_ne_zero
  rw [hessianMatrix_eq_iteratedFDeriv, iteratedFDeriv_directional_eq hU v 2 hf hx]
  have h := (hdH.hasFDerivAt.continuousMultilinear_apply_const ![e i, e j]).fderiv
  have heq : (fun y => iteratedFDeriv ℝ 2 f y ![e i, e j]) =
      fun y => hessianMatrix f y i j :=
    funext fun y => (hessianMatrix_eq_iteratedFDeriv f y i j).symm
  rw [heq] at h
  exact (congrArg (fun L : E →L[ℝ] ℝ => L v) h).symm

theorem hessianMatrix_directional_swap_last {U : Set E} (hU : IsOpen U)
    {f : E → ℝ} (hf : ContDiffOn ℝ 3 f U) {x : E} (hx : x ∈ U) (i j k : Fin d) :
    hessianMatrix (fun y => fderiv ℝ f y (e k)) x i j =
      hessianMatrix (fun y => fderiv ℝ f y (e j)) x i k := by
  rw [hessianMatrix_directional_eq hU hf hx, hessianMatrix_directional_eq hU hf hx]
  exact fderiv_hessianMatrix_apply_comm ((hf x hx).contDiffAt (hU.mem_nhds hx)) i k j

theorem hessianMatrix_directional_swap_first {U : Set E} (hU : IsOpen U)
    {f : E → ℝ} (hf : ContDiffOn ℝ 3 f U) {x : E} (hx : x ∈ U) (i j k : Fin d) :
    hessianMatrix (fun y => fderiv ℝ f y (e k)) x i j =
      hessianMatrix (fun y => fderiv ℝ f y (e i)) x k j := by
  have hsymm (a b c : Fin d) : hessianMatrix (fun y => fderiv ℝ f y (e c)) x a b =
      hessianMatrix (fun y => fderiv ℝ f y (e c)) x b a := by
    have h : ContDiffOn ℝ 2 (fun y => fderiv ℝ f y (e c)) U :=
      (hf.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
    exact (((h x hx).contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by norm_num)) (e a) (e b)
  rw [hsymm i j k, hessianMatrix_directional_swap_last hU hf hx j i k, hsymm j k i]

theorem fderiv_directional_eq_hessian_entry {U : Set E} (hU : IsOpen U)
    {f : E → ℝ} (hf : ContDiffOn ℝ 3 f U) {x : E} (hx : x ∈ U) (j k : Fin d) :
    fderiv ℝ (fun y => fderiv ℝ f y (e k)) x (e j) = hessianMatrix f x j k := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (((hf x hx).contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  exact fderiv_apply_const_apply hfd (e k) (e j)

/-- Once the tangential third derivatives have the first Schauder bounds, the normal
derivative follows by solving the differentiated determinant equation for the remaining
third derivative. The denominator is the strictly positive normal cofactor. -/
theorem exists_chart_third_entry_holder {U : Set E} (hU : IsOpen U) {α K : ℝ≥0} (hα : 0 < α)
    (n : Fin d) {f g : E → ℝ} (P : E → Fin d → Mat) (hf₂ : HolderNormLE 2 α U f K)
    (hf₃ : ContDiffOn ℝ 3 f U) (hg : ContDiffOn ℝ 1 g U)
    (hP : ∀ i j k, ContDiffOn ℝ 1 (fun y => P y k i j) U)
    (hdet : ∀ y ∈ U, (chartCorrectedHessian P f y).det = g y)
    (hTan : ∀ k : Fin d, k ≠ n → ∃ C, HolderNormLE 2 α U (fun y => fderiv ℝ f y (e k)) C)
    (hGrad : ∀ k, ∃ C, HolderNormLE 0 α U (fun y => fderiv ℝ f y (e k)) C)
    (hDnP : ∀ i j k, ∃ C, HolderNormLE 0 α U
      (fun y => fderiv ℝ (fun z => P z k i j) y (e n)) C)
    (hPV : ∀ i j k, ∃ C, HolderNormLE 0 α U (fun y => P y k i j) C)
    (hDg : ∃ C, HolderNormLE 0 α U (fun y => fderiv ℝ g y (e n)) C)
    {l : ℝ} (hl : 0 < l)
    (ha : ∀ i j, ∃ C, HolderNormLE 0 α U
      (fun y => (chartCorrectedHessian P f y).adjugateᵀ i j) C)
    (hn : ∀ y ∈ U, l ≤ (chartCorrectedHessian P f y).adjugateᵀ n n) :
    ∃ C, ∀ i j k, HolderNormLE 0 α U
      (fun y => hessianMatrix (fun z => fderiv ℝ f z (e k)) y i j) C := by
  classical
  let A (y : E) : Mat := (chartCorrectedHessian P f y).adjugateᵀ
  let H (i j k : Fin d) (y : E) := hessianMatrix (fun z => fderiv ℝ f z (e k)) y i j
  have hTan' (i j k : Fin d) (hk : k ≠ n) : ∃ C, HolderNormLE 0 α U (H i j k) C := by
    obtain ⟨C, hC⟩ := hTan k hk
    exact ⟨C, holderZero_hessian_entry hα hC i j⟩
  have hOther (i j k : Fin d) (h : i ≠ n ∨ j ≠ n ∨ k ≠ n) :
      ∃ C, HolderNormLE 0 α U (H i j k) C := by
    rcases h with hi | hj | hk
    · obtain ⟨C, hC⟩ := hTan' k j i hi
      exact ⟨C, holderZero_congr hα hC fun x hx => (hessianMatrix_directional_swap_first
        hU hf₃ hx i j k).symm⟩
    · obtain ⟨C, hC⟩ := hTan' i k j hj
      exact ⟨C, holderZero_congr hα hC fun x hx => (hessianMatrix_directional_swap_last
        hU hf₃ hx i j k).symm⟩
    · exact hTan' i j k hk
  let S := (univ : Finset (Fin d × Fin d)).erase (n, n)
  choose CA hCA using ha
  choose CG hCG using hGrad
  choose CP hCP using hPV
  choose CD hCD using hDnP
  obtain ⟨CK, hCK⟩ := hDg
  have hH (i j : Fin d) := holderZero_hessian_entry hα hf₂ i j
  have hb (k : Fin d) := holderZero_neg hα
    (holderZero_sum hα univ fun i _ => holderZero_sum hα univ fun j _ =>
      holderZero_mul hα (hCA i j) (hCP i j k))
  have hF := holderZero_add hα hCK (holderZero_sum hα univ fun i _ =>
    holderZero_sum hα univ fun j _ => holderZero_mul hα (hCA i j)
      (holderZero_sum hα univ fun k _ => holderZero_mul hα (hCG k) (hCD i j k)))
  have hB := holderZero_sum hα univ fun k _ =>
    holderZero_mul hα (hb k) (hH k n)
  have hRest (p : Fin d × Fin d) (hp : p ∈ S) :
      ∃ C, HolderNormLE 0 α U (fun y => A y p.1 p.2 * H p.1 p.2 n y) C := by
    have hp' : p.1 ≠ n ∨ p.2 ≠ n := by
      by_contra! h
      exact (mem_erase.1 hp).1 (Prod.ext h.1 h.2)
    obtain ⟨C, hC⟩ := hOther p.1 p.2 n (hp'.elim Or.inl fun h => Or.inr (Or.inl h))
    exact ⟨_, holderZero_mul hα (hCA p.1 p.2) hC⟩
  have hRest' (p : Fin d × Fin d) : ∃ C, ∀ hp : p ∈ S,
      HolderNormLE 0 α U (fun y => A y p.1 p.2 * H p.1 p.2 n y) C := by
    by_cases hp : p ∈ S
    · obtain ⟨C, hC⟩ := hRest p hp
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun hp' => (hp hp').elim⟩
  choose CR hCR using hRest'
  have hR := holderZero_sum hα S hCR
  obtain ⟨CI, hCI⟩ := exists_holderZero_inv hα (hCA n n) hl hn
  have hquot := holderZero_mul hα
    (holderZero_add hα (holderZero_add hα hF (holderZero_neg hα hB)) (holderZero_neg hα hR)) hCI
  have hNormal : ∃ C, HolderNormLE 0 α U (H n n n) C := by
    refine ⟨_, holderZero_congr hα hquot fun y hy => ?_⟩
    have he := chart_directional_equation hU P hf₃ hg hP hdet (e n) hy
    change (∑ i, ∑ j, A y i j * H i j n y) + _ = _ at he
    have hsplit : (∑ i, ∑ j, A y i j * H i j n y) =
        A y n n * H n n n y + ∑ p ∈ S, A y p.1 p.2 * H p.1 p.2 n y := by
      calc
        _ = ∑ p ∈ (univ : Finset (Fin d)) ×ˢ (univ : Finset (Fin d)),
            A y p.1 p.2 * H p.1 p.2 n y := (Finset.sum_product' _ _ _).symm
        _ = _ := by
          rw [Finset.univ_product_univ]
          exact (Finset.add_sum_erase _ _ (Finset.mem_univ (n, n))).symm
    rw [hsplit] at he
    simp only [← fderiv_directional_eq_hessian_entry hU hf₃ hy]
    rw [← sub_eq_add_neg, ← sub_eq_add_neg, ← div_eq_mul_inv]
    apply (div_eq_iff ((hl.trans_le (hn y hy)).ne')).2
    rw [mul_comm]
    linarith only [he]
  obtain ⟨C, hC⟩ := exists_holderZero_family
    (f := fun ijk : Fin d × Fin d × Fin d => H ijk.1 ijk.2.1 ijk.2.2) fun ijk => by
    by_cases hin : ijk.1 = n ∧ ijk.2.1 = n ∧ ijk.2.2 = n
    · simpa only [hin.1, hin.2.1, hin.2.2] using hNormal
    · exact hOther _ _ _ ((not_and_or.mp hin).elim Or.inl fun h => Or.inr (not_and_or.mp h))
  exact ⟨C, fun i j k => hC (i, j, k)⟩

theorem norm_multilinear_le_of_abs_basis_apply {m : ℕ}
    {T : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ r : Fin m → Fin d, |T (fun k => e (r k))| ≤ c) : ‖T‖ ≤ d ^ m * c := by
  refine T.opNorm_le_bound (by positivity) fun v => ?_
  have hv (k : Fin m) : v k = ∑ j, v k j • e j := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hT : T v = ∑ r : Fin m → Fin d, (∏ k, v k (r k)) * T (fun k => e (r k)) := by
    conv_lhs => rw [show v = fun k => ∑ j, v k j • e j from funext hv]
    rw [T.map_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [T.map_smul_univ, smul_eq_mul]
  rw [hT, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _r : Fin m → Fin d, (∏ k, ‖v k‖) * c := Finset.sum_le_sum fun r _ => by
      rw [abs_mul, Finset.abs_prod]
      refine mul_le_mul (Finset.prod_le_prod₀ (fun k _ => abs_nonneg _) fun k _ => ?_) (h r)
        (abs_nonneg _) (Finset.prod_nonneg fun k _ => norm_nonneg _)
      rw [← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (v k) (r k)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

theorem iteratedFDeriv_three_basis_eq {U : Set E} (hU : IsOpen U)
    {f : E → ℝ} (hf : ContDiffOn ℝ 3 f U) {x : E} (hx : x ∈ U) (r : Fin 3 → Fin d) :
    iteratedFDeriv ℝ 3 f x (fun k => e (r k)) =
      hessianMatrix (fun y => fderiv ℝ f y (e (r 0))) x (r 1) (r 2) := by
  rw [iteratedFDeriv_succ_apply_left, hessianMatrix_eq_iteratedFDeriv,
    iteratedFDeriv_directional_eq hU (e (r 0)) 2 hf hx]
  congr 1
  funext k
  fin_cases k <;> rfl

/-- Componentwise third-derivative estimates control the full operator norm and
Hölder seminorm through order three on the open half-ball. -/
theorem exists_holderNormLE_three_of_chart_entries {U : Set E} (hU : IsOpen U)
    {α K C : ℝ≥0} {f : E → ℝ} (hf₂ : HolderNormLE 2 α U f K) (hf₃ : ContDiffOn ℝ 3 f U)
    (h : ∀ i j k, HolderNormLE 0 α U
      (fun y => hessianMatrix (fun z => fderiv ℝ f z (e k)) y i j) C) :
    ∃ K', HolderNormLE 3 α U f K' := by
  let B : ℝ≥0 := (d : ℝ≥0) ^ 3 * C
  let K' := max K B
  have hK : (K : ℝ) ≤ K' := by exact_mod_cast le_max_left K B
  have hB : (B : ℝ) ≤ K' := by exact_mod_cast le_max_right K B
  refine ⟨K', hf₃, fun j hj x hx => ?_, holderOnWith_of_forall_dist_le fun x hx y hy => ?_⟩
  · by_cases hle : j ≤ 2
    · exact (hf₂.2.1 j hle x hx).trans hK
    have hEq : j = 3 := by omega
    subst j
    have htop : ‖iteratedFDeriv ℝ 3 f x‖ ≤ B := by
      change _ ≤ ((d : ℝ) ^ 3) * (C : ℝ)
      refine norm_multilinear_le_of_abs_basis_apply C.coe_nonneg fun r => ?_
      rw [iteratedFDeriv_three_basis_eq hU hf₃ hx]
      exact holderZero_abs_le (h (r 1) (r 2) (r 0)) x hx
    exact htop.trans hB
  · rw [dist_eq_norm]
    have htop : ‖iteratedFDeriv ℝ 3 f x - iteratedFDeriv ℝ 3 f y‖ ≤
        (d : ℝ) ^ 3 * ((C : ℝ) * dist x y ^ (α : ℝ)) := by
      refine norm_multilinear_le_of_abs_basis_apply (by positivity) fun r => ?_
      rw [_root_.sub_apply, iteratedFDeriv_three_basis_eq hU hf₃ hx,
        iteratedFDeriv_three_basis_eq hU hf₃ hy]
      simpa only [Real.dist_eq] using (holderZero_holderOnWith (h (r 1) (r 2) (r 0))).dist_le hx hy
    exact htop.trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg dist_nonneg _))

/-- The cofactor average for equal arguments is the cofactor itself. -/
theorem chartCofactorAverage_self (A : Mat) : chartCofactorAverage A A = A.adjugateᵀ := by
  ext i j
  simp only [chartCofactorAverage, ← add_smul, sub_add_cancel, one_smul]
  simp

set_option hygiene false in
local notation "halfBall" => (fun n : Fin d => fun r : ℝ => Metric.ball (0 : E) r ∩ {x | 0 < x n})

set_option linter.unusedVariables false in
/-- The first use of boundary Schauder yields a full `C^{3,α}` estimate in the flattened
chart. The pure normal third derivative is recovered from the cofactor equation. -/
theorem first_chart_bootstrap_c3alpha
    (hGT : ∀ (d : ℕ) (α : ℝ≥0) (hα : α ∈ Ioo (0 : ℝ≥0) 1) (lam : ℝ)
      (Λ : ℝ≥0) (r : ℝ) (hlam : 0 < lam) (hr : 0 < r),
      ∃ C : ℝ≥0, ∀ (n : Fin d) (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (c u f : EuclideanSpace ℝ (Fin d) → ℝ) (Mu Kf : ℝ≥0),
        ContDiffOn ℝ 2 u (ball 0 r ∩ {x | 0 ≤ x n}) →
        IsLocallyHolderOn α (ball 0 r ∩ {x | 0 ≤ x n})
          (iteratedFDerivWithin ℝ 2 u (ball 0 r ∩ {x | 0 ≤ x n})) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r, x n = 0 → u x = 0) →
        (∀ x ∈ ball 0 r ∩ {x | 0 < x n}, ∀ ξ : Fin d → ℝ,
          lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (a x *ᵥ ξ)) →
        (∀ x ∈ ball 0 r ∩ {x | 0 < x n},
          (∀ i j, |a x i j| ≤ Λ) ∧ (∀ i, |b x i| ≤ Λ) ∧ |c x| ≤ Λ) →
        (∀ i j, HolderOnWith Λ α (fun x => a x i j) (ball 0 r ∩ {x | 0 < x n})) →
        (∀ i, HolderOnWith Λ α (fun x => b x i) (ball 0 r ∩ {x | 0 < x n})) →
        HolderOnWith Λ α c (ball 0 r ∩ {x | 0 < x n}) →
        (∀ x ∈ ball 0 r ∩ {x | 0 < x n}, |u x| ≤ Mu) →
        (∀ x ∈ ball 0 r ∩ {x | 0 < x n}, |f x| ≤ Kf) →
        HolderOnWith Kf α f (ball 0 r ∩ {x | 0 < x n}) →
        (∀ x ∈ ball 0 r ∩ {x | 0 < x n}, ∑ i, ∑ j, a x i j * hessianMatrix u x i j +
          ∑ i, b x i * fderiv ℝ u x (EuclideanSpace.single i 1) + c x * u x = f x) →
        HolderNormLE 2 α (ball 0 (r / 2) ∩ {x | 0 < x n}) u (C * (Mu + Kf)))
    (n : Fin d) {r R : ℝ} (hr : 0 < r) (hrR : r < R) {α K₀ : ℝ≥0}
    (hα : α ∈ Ioo (0 : ℝ≥0) 1) {f g : E → ℝ} (P : E → Fin d → Mat)
    (hf : HolderNormLE 2 α (halfBall n R) f K₀)
    (hsmooth : ContDiffOn ℝ 3 f (halfBall n R))
    (hfc : ContinuousOn f (closure (halfBall n R)))
    (hflat : ∀ x ∈ Metric.ball 0 R, x n = 0 → f x = 0)
    {O : Set E} (hO : IsOpen O) (hRO : Metric.closedBall 0 R ⊆ O)
    (hg : ContDiffOn ℝ 2 g O) (hP : ∀ i j k, ContDiffOn ℝ 2 (fun x => P x k i j) O)
    (hdet : ∀ x ∈ halfBall n R, (chartCorrectedHessian P f x).det = g x)
    {μ : ℝ} (hμ : 0 < μ)
    (hell : ∀ x ∈ halfBall n R, (chartCorrectedHessian P f x - μ • (1 : Mat)).PosSemidef) :
    ∃ C, HolderNormLE 3 α (halfBall n (r / 2)) f C := by
  let U := halfBall n (r / 2)
  let W := halfBall n R
  have hU : IsOpen U := Metric.isOpen_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj n).continuous)
  have hUW : U ⊆ W :=
    fun _ hx => ⟨Metric.ball_subset_ball (by linarith only [hr, hrR]) hx.1, hx.2⟩
  have hWO : W ⊆ O := fun _ hx => hRO (Metric.ball_subset_closedBall hx.1)
  have hUO := hUW.trans hWO
  have hf₂U : HolderNormLE 2 α U f K₀ :=
    ⟨hf.1.mono hUW, fun j hj x hx => hf.2.1 j hj x (hUW hx), hf.2.2.mono hUW⟩
  have hTan (k : Fin d) (hk : k ≠ n) :
      ∃ C, HolderNormLE 2 α U (fun y => fderiv ℝ f y (e k)) C := by
    obtain ⟨K, hK₀, hK, hX, hGrad, hDf, hDg, hPC, hDP⟩ :=
      exists_first_chart_compact_bounds n hα P (e k) hf hO hRO hg hP
    have hfv : HolderNormLE 2 α W f K :=
      ⟨hf.1, fun j hj x hx => (hf.2.1 j hj x hx).trans (by exact_mod_cast hK₀),
        hf.2.2.mono_const hK₀⟩
    have hv : (e k) n = 0 := by simp [hk]
    obtain ⟨C, hCd, hCb, hCH⟩ := first_chart_tangential_regular hGT n hr hrR hα hv P
      hfv hsmooth hfc hflat ((hg.of_le (by norm_num)).mono hWO)
      (fun i j k => ((hP i j k).of_le (by norm_num)).mono hWO) hdet hμ (by exact_mod_cast hK)
      hell (fun x hx i j => holderZero_abs_le (hX i j) x hx)
      (fun i j => holderZero_holderOnWith (hX i j)) hGrad hDf hDg hPC hDP
    let D (x : E) := fderivWithin ℝ f (closure U) x (e k)
    let q (x : E) := fderiv ℝ f x (e k)
    have hEq : EqOn D q U := fun x hx => by
      change fderivWithin ℝ f (closure U) x (e k) = fderiv ℝ f x (e k)
      rw [fderivWithin_of_mem_nhds (mem_of_superset (hU.mem_nhds hx) subset_closure)]
    have hDeriv (j : ℕ) (x : E) (hx : x ∈ U) :
        iteratedFDerivWithin ℝ j D (closure U) x = iteratedFDeriv ℝ j q x := by
      rw [iteratedFDerivWithin_congr_set
        (eventuallyEqSet_univ.mpr (mem_of_superset (hU.mem_nhds hx) subset_closure)),
        iteratedFDerivWithin_univ]
      exact ((eventuallyEq_of_mem (hU.mem_nhds hx) hEq).iteratedFDeriv (𝕜 := ℝ) j).self_of_nhds
    refine ⟨C, (hCd.mono subset_closure).congr hEq.symm, fun j hj x hx => ?_, fun x hx y hy => ?_⟩
    · rw [← hDeriv j x hx]
      exact hCb j hj x (subset_closure hx)
    · rw [← hDeriv 2 x hx, ← hDeriv 2 y hy]
      exact hCH.edist_le (subset_closure hx) (subset_closure hy)
  obtain ⟨K, -, hK, hX, hGrad, -, hDg, hPC, hDP⟩ :=
    exists_first_chart_compact_bounds n hα P (e n) hf hO hRO hg hP
  obtain ⟨D, hD⟩ := exists_chart_quotient_principal_bounds d (by exact_mod_cast hK) K
  obtain ⟨hEll, hAsize, hAH⟩ :=
    hD (chartCorrectedHessian P f) (v := (0 : E)) (t := 0) hμ.le hUW
      (fun x hx => by simpa only [zero_smul, add_zero] using hUW hx)
      (fun x hx i j => holderZero_abs_le (hX i j) x hx)
      (fun i j => holderZero_holderOnWith (hX i j)) hell
  simp only [zero_smul, add_zero, chartCofactorAverage_self] at hEll hAsize hAH
  have hDiag (x : E) (hx : x ∈ U) :
      μ ^ (d - 1) ≤ (chartCorrectedHessian P f x).adjugateᵀ n n := by
    have h := (hEll x hx).diag_nonneg (i := n)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
      mul_one] at h
    exact sub_nonneg.mp h
  obtain ⟨C, hC⟩ := exists_chart_third_entry_holder hU hα.1 n P hf₂U (hsmooth.mono hUW)
    ((hg.of_le (by norm_num)).mono hUO) (fun i j k => ((hP i j k).of_le (by norm_num)).mono hUO)
    (fun y hy => hdet y (hUW hy)) hTan (fun k => ⟨K, holderZero_mono (hGrad k) hUW⟩)
    (fun i j k => ⟨K, holderZero_mono (hDP i j k) hUW⟩)
    (fun i j k => ⟨K, holderZero_mono (hPC i j k) hUW⟩)
    ⟨K, holderZero_mono hDg hUW⟩ (pow_pos hμ _) (fun i j => ⟨D,
      holderZero_of_abs_le hα.1 (fun y hy => hAsize y hy i j) (hAH i j)⟩) hDiag
  exact exists_holderNormLE_three_of_chart_entries hU hf₂U (hsmooth.mono hUW) hC

end MongeAmpere

end
