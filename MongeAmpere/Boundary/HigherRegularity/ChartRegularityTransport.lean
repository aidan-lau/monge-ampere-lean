/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.HigherRegularity.FlattenedDirichletEquation
import MongeAmpere.Basic.HessianEntries
import MongeAmpere.Basic.Determinant.CofactorBounds
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # Transport of the starting regularity to the flattened chart -/

public section

open Set Filter Metric Finset Matrix
open scoped Topology NNReal ENNReal ContDiff

namespace MongeAmpere

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

set_option hygiene false in
local notation "e" => (fun k : Fin d => (EuclideanSpace.single k (1 : ℝ) : E))

private theorem holderZero_comp_chart {U Ω : Set E} {u : E → ℝ} {φ : E → E}
    {α K L : ℝ≥0} (hα : 0 < α) (hu : HolderNormLE 0 α Ω u K)
    (hL : LipschitzOnWith L φ U) (hmap : MapsTo φ U Ω) :
    HolderNormLE 0 α U (u ∘ φ) (max K (K * L ^ (α : ℝ))) := by
  refine holderZero_of_abs_le hα (fun x hx => ?_) ?_
  · exact (holderZero_abs_le hu _ (hmap hx)).trans (by
      exact_mod_cast le_max_left K (K * L ^ (α : ℝ)))
  · have h := (holderZero_holderOnWith hu).comp hL.holderOnWith hmap
    rw [mul_one] at h
    exact h.mono_const (le_max_right _ _)

private theorem gradient_chart_entry {u : E → ℝ} {φ : E → E} {x : E}
    (hu : DifferentiableAt ℝ u (φ x)) (hφ : DifferentiableAt ℝ φ x) (i : Fin d) :
    fderiv ℝ (u ∘ φ) x (e i) =
      ∑ k, fderiv ℝ u (φ x) (e k) * (fderiv ℝ φ x (e i)) k := by
  let a := fderiv ℝ φ x (e i)
  have ha : a = ∑ k, a k • e k := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [fderiv_comp x hu hφ]
  change fderiv ℝ u (φ x) a = _
  conv_lhs => rw [ha]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The original interior `C²,α` estimate transfers to a compact half-ball under the
`C⁴` boundary chart. This proof uses the nonlinear Hessian identity with the chart curvature
term and controls the composed entries before assembling the operator norm. -/
theorem exists_holderNormLE_two_of_boundary_chart {Ω O U : Set E} {α K₀ : ℝ≥0}
    (hΩ : IsOpen Ω) (hcΩ : Convex ℝ Ω) (hbΩ : Bornology.IsBounded Ω)
    (hα : α ∈ Ioo (0 : ℝ≥0) 1) {u : E → ℝ} (hu : HolderNormLE 2 α Ω u K₀)
    (hO : IsOpen O) {R : ℝ} (hUR : U ⊆ closedBall 0 R)
    (hRO : closedBall (0 : E) R ⊆ O) {φ : E → E} (hφ : ContDiffOn ℝ 4 φ O)
    (hmap : MapsTo φ U Ω) (T : E → E ≃L[ℝ] E)
    (hT : ∀ x ∈ O, fderiv ℝ φ x = (T x).toContinuousLinearMap)
    (hP : ∀ i j k, ContDiffOn ℝ 2 (fun x => chartCurvatureCoeff φ T x k i j) O) :
    ∃ K : ℝ≥0, HolderNormLE 2 α U (u ∘ φ) K := by
  let S := closedBall (0 : E) R
  let P := chartCurvatureCoeff φ T
  let J (x : E) : Mat := fun i j => fderiv ℝ φ x (e j) i
  let f := u ∘ φ
  have hS := isCompact_closedBall (0 : E) R
  have hcS := convex_closedBall (0 : E) R
  have hUO := hUR.trans hRO
  obtain ⟨L, hL⟩ := (((hφ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 4)).mono hRO).locallyLipschitzOn hcS)
    |>.exists_lipschitzOnWith_of_compact hS
  have hDφ : ContDiffOn ℝ 3 (fderiv ℝ φ) O := hφ.fderiv_of_isOpen hO (by norm_num)
  have hJ (i j : Fin d) : ContDiffOn ℝ 1 (fun x => J x i j) S :=
    ((EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.comp_contDiffOn
      ((hDφ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).clm_apply contDiffOn_const)).mono hRO
  obtain ⟨CJ, hCJ⟩ := exists_holderZero_family (ι := Fin d × Fin d) fun ij =>
    exists_holderZero_of_contDiffOn_compact_convex hcS hS hα (hJ ij.1 ij.2)
  obtain ⟨CP, hCP⟩ := exists_holderZero_family (ι := Fin d × Fin d × Fin d) fun ijk =>
    exists_holderZero_of_contDiffOn_compact_convex hcS hS hα
      (((hP ijk.1 ijk.2.1 ijk.2.2).of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).mono hRO)
  obtain ⟨CG, hCG⟩ := exists_holderZero_family (ι := Fin d) fun k =>
    exists_holderZero_directional_of_holderNormLE_two hΩ hcΩ hbΩ hα hu (e k)
  have hHu (i j : Fin d) : HolderNormLE 0 α Ω (fun x => hessianMatrix u x i j) K₀ := by
    refine holderZero_of_abs_le hα.1 (fun x hx => (abs_hessianMatrix_le u x i j).trans
      (hu.2.1 2 le_rfl x hx)) (holderOnWith_of_forall_dist_le fun x hx y hy => ?_)
    rw [Real.dist_eq]
    exact (abs_hessianMatrix_sub_le u x y i j).trans (by
      rw [← dist_eq_norm]
      exact hu.2.2.dist_le hx hy)
  let CH := max K₀ (K₀ * L ^ (α : ℝ))
  let CGφ := max CG (CG * L ^ (α : ℝ))
  have hHuφ (i j : Fin d) : HolderNormLE 0 α U (fun x => hessianMatrix u (φ x) i j) CH :=
    holderZero_comp_chart hα.1 (hHu i j) (hL.mono hUR) hmap
  have hGuφ (i : Fin d) : HolderNormLE 0 α U (fun x => fderiv ℝ u (φ x) (e i)) CGφ :=
    holderZero_comp_chart hα.1 (hCG i) (hL.mono hUR) hmap
  have hJφ (i j : Fin d) := holderZero_mono (hCJ (i, j)) hUR
  have hPφ (i j k : Fin d) := holderZero_mono (hCP (i, j, k)) hUR
  have hf : ContDiffOn ℝ 2 f U := hu.1.comp ((hφ.of_le (by norm_num)).mono hUO) hmap
  have hdφ (x : E) (hx : x ∈ U) : ContDiffAt ℝ 2 φ x :=
    ((hφ x (hUO hx)).contDiffAt (hO.mem_nhds (hUO hx))).of_le (by norm_num)
  have hdu (x : E) (hx : x ∈ U) : ContDiffAt ℝ 2 u (φ x) :=
    (hu.1 _ (hmap hx)).contDiffAt (hΩ.mem_nhds (hmap hx))
  let Cgrad : ℝ≥0 := ∑ _ : Fin d, 2 * CGφ * CJ
  have hGf (k : Fin d) : HolderNormLE 0 α U (fun x => fderiv ℝ f x (e k)) Cgrad := by
    have h := holderZero_sum hα.1 (univ : Finset (Fin d)) fun i _ =>
      holderZero_mul hα.1 (hGuφ i) (hJφ i k)
    have heq (x : E) (hx : x ∈ U) : fderiv ℝ f x (e k) =
        ∑ i, fderiv ℝ u (φ x) (e i) * J x i k :=
      gradient_chart_entry ((hdu x hx).differentiableAt two_ne_zero)
        ((hdφ x hx).differentiableAt two_ne_zero) k
    exact holderZero_of_abs_le hα.1 (fun x hx => heq x hx ▸ holderZero_abs_le h x hx)
      (fun x hx y hy => by
        rw [heq x hx, heq y hy]
        exact (holderZero_holderOnWith h).edist_le hx hy)
  let CX : ℝ≥0 := (∑ _ : Fin d, (∑ _ : Fin d, 2 * CJ * CH) * 2 * CJ) +
    ∑ _ : Fin d, 2 * Cgrad * CP
  have hHf (i j : Fin d) : HolderNormLE 0 α U (fun x => hessianMatrix f x i j) CX := by
    have hleft := holderZero_sum hα.1 (univ : Finset (Fin d)) fun k _ =>
      holderZero_mul hα.1
        (holderZero_sum hα.1 (univ : Finset (Fin d)) fun l _ =>
          holderZero_mul hα.1 (hJφ l i) (hHuφ l k)) (hJφ k j)
    let CL : ℝ≥0 := ∑ _ : Fin d, 2 * (∑ _ : Fin d, 2 * CJ * CH) * CJ
    have hCL : CL = ∑ _ : Fin d, (∑ _ : Fin d, 2 * CJ * CH) * 2 * CJ := by
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hright := holderZero_sum hα.1 (univ : Finset (Fin d)) fun k _ =>
      holderZero_mul hα.1 (hGf k) (hPφ i j k)
    have h := holderZero_add hα.1 hleft hright
    change HolderNormLE 0 α U _ (CL + ∑ _ : Fin d, 2 * Cgrad * CP) at h
    rw [hCL] at h
    have heq (x : E) (hx : x ∈ U) : hessianMatrix f x i j =
        (∑ k, (∑ l, J x l i * hessianMatrix u (φ x) l k) * J x k j) +
          ∑ k, fderiv ℝ f x (e k) * P x k i j := by
      have hm := chartCorrectedHessian_eq_of_comp (hdu x hx) (hdφ x hx) T (hT x (hUO hx))
      have he : chartCorrectedHessian P f x i j =
          ((J x)ᵀ * hessianMatrix u (φ x) * J x) i j :=
        congrArg (fun (A : Mat) => A i j) hm
      have eh : hessianMatrix f x i j - (∑ k, fderiv ℝ f x (e k) * P x k i j) =
          ∑ k, (∑ l, J x l i * hessianMatrix u (φ x) l k) * J x k j := by
        simpa only [chartCorrectedHessian, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply] using he
      exact sub_eq_iff_eq_add.mp eh
    exact holderZero_of_abs_le hα.1 (fun x hx => by rw [heq x hx]; exact holderZero_abs_le h x hx)
      (fun x hx y hy => by
        rw [heq x hx, heq y hy]
        exact (holderZero_holderOnWith h).edist_le hx hy)
  have hnormG (x : E) (hx : x ∈ U) : ‖fderiv ℝ f x‖ ≤ (d : ℝ) * Cgrad := by
    refine (fderiv ℝ f x).opNorm_le_bound (by positivity) fun a => ?_
    have heq : a = ∑ i, a i • e i := by ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [heq]
    simp only [map_sum, map_smul, smul_eq_mul]
    calc
      _ ≤ ∑ i, ‖a i * fderiv ℝ f x (e i)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin d, ‖a‖ * (Cgrad : ℝ) := Finset.sum_le_sum fun i _ => by
        rw [norm_mul, Real.norm_eq_abs (fderiv ℝ f x (e i))]
        exact mul_le_mul (PiLp.norm_apply_le a i) (holderZero_abs_le (hGf i) x hx)
          (abs_nonneg _) (norm_nonneg _)
      _ = _ := by simp [mul_comm ‖a‖, mul_assoc]
  let K := max K₀ (max ((d : ℝ≥0) * Cgrad) ((d : ℝ≥0) ^ 2 * CX))
  have hCgradK : (d : ℝ≥0) * Cgrad ≤ K :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hCXK : (d : ℝ≥0) ^ 2 * CX ≤ K :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K, hf, fun j hj x hx => ?_, holderOnWith_of_forall_dist_le fun x hx y hy => ?_⟩
  · interval_cases j
    · rw [norm_iteratedFDeriv_zero]
      have h0 := hu.2.1 0 (Nat.zero_le 2) (φ x) (hmap hx)
      rw [norm_iteratedFDeriv_zero] at h0
      exact h0.trans (by exact_mod_cast le_max_left K₀ _)
    · rw [norm_iteratedFDeriv_one]
      exact (hnormG x hx).trans (by exact_mod_cast hCgradK)
    · exact (norm_iteratedFDeriv_two_le_of_abs_hessianMatrix_le f x CX.coe_nonneg
        (fun i j => holderZero_abs_le (hHf i j) x hx)).trans (by exact_mod_cast hCXK)
  · have h := norm_iteratedFDeriv_two_sub_le_of_abs_hessianMatrix_sub_le f x y
      (c := (CX : ℝ) * dist x y ^ (α : ℝ)) (by positivity) fun i j => by
        simpa only [Real.dist_eq] using (holderZero_holderOnWith (hHf i j)).dist_le hx hy
    rw [dist_eq_norm]
    refine h.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCXK)
      (Real.rpow_nonneg dist_nonneg _)

/-- A uniform lower Hessian bound on the original solution gives one on the corrected
Hessian in the chart. The loss is bounded by the squared norm of the inverse chart Jacobian
on the compact chart ball. -/
theorem exists_chartCorrectedHessian_lower {Ω O U : Set E} (hΩ : IsOpen Ω)
    (hO : IsOpen O) {R : ℝ} (hUR : U ⊆ closedBall 0 R) (hRO : closedBall (0 : E) R ⊆ O)
    {u : E → ℝ} (hu : ContDiffOn ℝ 2 u Ω) {χ φ : E → E} (hχ : ContDiff ℝ 4 χ)
    (hφ : ContDiffOn ℝ 4 φ O) (hmap : MapsTo φ U Ω) (hinv : ∀ y ∈ O, χ (φ y) = y)
    (T : E → E ≃L[ℝ] E) (hT : ∀ y ∈ O, fderiv ℝ φ y = (T y).toContinuousLinearMap)
    {μ : ℝ} (hμ : 0 < μ) (hell : ∀ x ∈ Ω, (hessianMatrix u x - μ • (1 : Mat)).PosSemidef) :
    ∃ μ' : ℝ, 0 < μ' ∧ ∀ y ∈ U,
      (chartCorrectedHessian (chartCurvatureCoeff φ T) (u ∘ φ) y - μ' • (1 : Mat)).PosSemidef := by
  let S := closedBall (0 : E) R
  have hGc : ContinuousOn (fun y => fderiv ℝ χ (φ y)) S :=
    (hχ.continuous_fderiv (by norm_num)).comp_continuousOn (hφ.continuousOn.mono hRO)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hGc
  let L := max 1 B
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨μ / L ^ 2, div_pos hμ (pow_pos hL _), fun y hy => ?_⟩
  have hyO := hRO (hUR hy)
  have huφ := (hu _ (hmap hy)).contDiffAt (hΩ.mem_nhds (hmap hy))
  have hφy := ((hφ y hyO).contDiffAt (hO.mem_nhds hyO)).of_le
    (show (2 : ℕ∞ω) ≤ 4 by norm_num)
  have hDχ : DifferentiableAt ℝ χ (φ y) := (hχ.contDiffAt (x := φ y)).differentiableAt (by norm_num)
  let J : Mat := fun i j => fderiv ℝ φ y (e j) i
  let A := hessianMatrix u (φ y)
  have hcorr : chartCorrectedHessian (chartCurvatureCoeff φ T) (u ∘ φ) y = Jᵀ * A * J :=
    chartCorrectedHessian_eq_of_comp huφ hφy T (hT y hyO)
  have hAlo := hell (φ y) (hmap hy)
  have hA : A.PosSemidef := by
    have hp := hAlo.add (PosSemidef.one.smul hμ.le)
    simpa only [A, sub_add_cancel] using hp
  have hJ : (Jᵀ * A * J).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same J
  have heq : χ ∘ φ =ᶠ[𝓝 y] id := Filter.eventuallyEq_of_mem (hO.mem_nhds hyO) hinv
  have hcomp : fderiv ℝ (χ ∘ φ) y = fderiv ℝ (id : E → E) y := heq.fderiv_eq
  rw [fderiv_comp y hDχ (hφy.differentiableAt two_ne_zero), fderiv_id] at hcomp
  rw [hcorr]
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (hJ.isHermitian.sub ((PosSemidef.one.smul (div_nonneg hμ.le (sq_nonneg L))).isHermitian)) ?_
  intro ξ
  let w : E := WithLp.toLp 2 ξ
  let z := fderiv ℝ φ y w
  have hmulVec : J *ᵥ ξ = z.ofLp := by
    have hw : w = ∑ i, ξ i • e i := by
      ext i
      simp [w, Finset.sum_apply, Pi.single_apply]
    funext i
    change ∑ j, fderiv ℝ φ y (e j) i * ξ j = (fderiv ℝ φ y w) i
    rw [hw]
    change (∑ j, fderiv ℝ φ y (e j) i * ξ j) =
      ((EuclideanSpace.proj i).comp (fderiv ℝ φ y)) (∑ j, ξ j • e j)
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_smul, smul_eq_mul, mul_comm]
      rfl
  have hlen : ‖w‖ ≤ L * ‖z‖ := by
    have hw : fderiv ℝ χ (φ y) z = w := congrArg (fun m : E →L[ℝ] E => m w) hcomp
    calc
      _ = ‖fderiv ℝ χ (φ y) z‖ := by rw [hw]
      _ ≤ ‖fderiv ℝ χ (φ y)‖ * ‖z‖ := (fderiv ℝ χ (φ y)).le_opNorm z
      _ ≤ _ := mul_le_mul_of_nonneg_right ((hB y (hUR hy)).trans (le_max_right _ _)) (norm_nonneg _)
  have hlen₂ : ‖w‖ ^ 2 / L ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [div_le_iff₀ (pow_pos hL 2), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [mul_comm L] using hlen) 2
  have hq : μ / L ^ 2 * ‖w‖ ^ 2 ≤ z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) := by
    calc
      _ = μ * (‖w‖ ^ 2 / L ^ 2) := by ring
      _ ≤ μ * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left hlen₂ hμ.le
      _ ≤ _ := mul_norm_sq_le_dotProduct hAlo z
  have hquad : ξ ⬝ᵥ (Jᵀ * A * J) *ᵥ ξ = z.ofLp ⬝ᵥ A *ᵥ z.ofLp := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hmulVec]
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, hquad]
  change 0 ≤ z.ofLp ⬝ᵥ A *ᵥ z.ofLp - μ / L ^ 2 * (w.ofLp ⬝ᵥ w.ofLp)
  rw [← norm_sq_eq_dotProduct]
  exact sub_nonneg.mpr hq

end MongeAmpere

end
