/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.HigherRegularity.FourthDerivativeHolder
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # The top Hölder estimate on the closed chart -/

public section

open Set Filter Finset Matrix Metric
open scoped NNReal Topology ContDiff

namespace MongeAmpere

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

set_option hygiene false in
local notation "e" => (fun k : Fin d => (EuclideanSpace.single k (1 : ℝ) : E))

set_option hygiene false in
local notation "halfBall" => (fun n : Fin d => fun r : ℝ => ball (0 : E) r ∩ {x | 0 < x n})

set_option linter.unusedVariables false in
/-- The top interior and within-closure Hölder estimates for the flattened solution.
The linear equation for the normal first derivative uses tangent estimates obtained
from the already controlled tangential first derivatives. -/
theorem fourth_chart_holder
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
    (n : Fin d) {R : ℝ} (hR : 0 < R) {α K₀ : ℝ≥0}
    (hα : α ∈ Ioo (0 : ℝ≥0) 1) {f g : E → ℝ} (P : E → Fin d → Mat)
    (hf : HolderNormLE 2 α (halfBall n R) f K₀)
    (hsmooth : ContDiffOn ℝ 4 f (halfBall n R))
    (hfc : ContinuousOn f (closure (halfBall n R)))
    (hflat : ∀ x ∈ ball 0 R, x n = 0 → f x = 0)
    {O : Set E} (hO : IsOpen O) (hRO : closedBall 0 R ⊆ O)
    (hg : ContDiffOn ℝ 3 g O) (hP : ∀ i j k, ContDiffOn ℝ 2 (fun x => P x k i j) O)
    (hPH : ∀ i j k, ∃ C, HolderNormLE 2 α (halfBall n R) (fun x => P x k i j) C)
    (hdet : ∀ x ∈ halfBall n R, (chartCorrectedHessian P f x).det = g x)
    {μ : ℝ} (hμ : 0 < μ)
    (hell : ∀ x ∈ halfBall n R, (chartCorrectedHessian P f x - μ • (1 : Mat)).PosSemidef) :
    let U := halfBall n (((R / 2) / 2 / 2) / 2)
    ContDiffOn ℝ 4 f (closure U) ∧ ∃ C, HolderNormLE 4 α U f C ∧
      HolderOnWith C α (iteratedFDerivWithin ℝ 4 f (closure U)) (closure U) := by
  let r := (((R / 2) / 2 / 2) / 2)
  let U := halfBall n r
  have hr : 0 < r := half_pos (half_pos (half_pos (half_pos hR)))
  have hrR : r ≤ R := by dsimp [r]; linarith
  have hUR : U ⊆ halfBall n R := fun _ hx => ⟨ball_subset_ball hrR hx.1, hx.2⟩
  have hUO : U ⊆ O := fun _ hx => hRO (ball_subset_closedBall (hUR hx).1)
  have hU : IsOpen U :=
    isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj n).continuous)
  have hcU : Convex ℝ U := (convex_ball _ _).inter
    ((convex_Ioi (0 : ℝ)).linear_preimage (EuclideanSpace.proj n : E →L[ℝ] ℝ).toLinearMap)
  have hbU : Bornology.IsBounded U := Metric.isBounded_ball.subset inter_subset_left
  have hneU : U.Nonempty := by
    refine ⟨(r / 2) • e n, ?_, ?_⟩
    · rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (half_pos hr).le]
      simpa using half_lt_self hr
    · simpa [PiLp.smul_apply, smul_eq_mul] using half_pos hr
  have hS := uniqueDiffOn_convex hcU.closure (hneU.mono (interior_maximal subset_closure hU))
  obtain ⟨hf₄, ⟨K, hf₃⟩, hTangential⟩ := fourth_chart_bootstrap_and_tangential_data
    hGT n hR hα P hf hsmooth hfc hflat hO hRO hg hP hPH hdet hμ hell
  have hgU : ∃ C, HolderNormLE 2 α U g C := by
    obtain ⟨C, hC⟩ := exists_holderNormLE_two_of_contDiffOn_three_on_compact hO hRO
      (isCompact_closedBall (0 : E) R) (convex_closedBall _ _) hα hg
    have hUS : U ⊆ closedBall (0 : E) R := fun _ hx => ball_subset_closedBall (hUR hx).1
    exact ⟨C, hC.1.mono hUS, fun m hm x hx => hC.2.1 m hm x (hUS hx), hC.2.2.mono hUS⟩
  have hPU (i j k : Fin d) : ∃ C, HolderNormLE 2 α U (fun x => P x k i j) C := by
    obtain ⟨C, hC⟩ := hPH i j k
    exact ⟨C, hC.1.mono hUR, fun m hm x hx => hC.2.1 m hm x (hUR hx), hC.2.2.mono hUR⟩
  have hRec (j : Fin d)
      (htan : ∀ k : Fin d, k ≠ n → ∃ C, HolderNormLE 2 α U
        (fun x => fderiv ℝ (fun y => fderiv ℝ f y (e j)) x (e k)) C) :
      ∃ C, HolderNormLE 3 α U (fun x => fderiv ℝ f x (e j)) C := by
    let v := e j
    let q (x : E) := fderiv ℝ f x v
    let ev := ContinuousLinearMap.apply ℝ ℝ v
    let A (x : E) := (chartCorrectedHessian P f x).adjugateᵀ
    let B (x : E) (k : Fin d) := -(∑ i, ∑ j, A x i j * P x k i j)
    let F (x : E) := fderiv ℝ g x v +
      ∑ i, ∑ j, A x i j * ∑ k, fderiv ℝ f x (e k) * fderiv ℝ (fun y => P y k i j) x v
    have hq₂ : HolderNormLE 2 α U q (‖ev‖₊ * K) :=
      (hf₃.fderiv_of_isOpen hU (j := 2)).clm_comp_of_isOpen hU ev
    have hq₃ : ContDiffOn ℝ 3 q U :=
      ((hsmooth.mono hUR).fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
    obtain ⟨hA, hB, hF⟩ := exists_holderNormLE_one_differentiated_chart_data hU hcU hbU hα
      P v hf₃ hgU hPU
    let lam := μ ^ (d - 1)
    have hEll (x : E) (hx : x ∈ U) : lam ≤ A x n n := by
      have hh := posSemidef_chartCofactorAverage_sub_smul_one hμ.le
        (hell x (hUR hx)) (hell x (hUR hx))
      rw [chartCofactorAverage_self] at hh
      have h := hh.diag_nonneg (i := n)
      simpa only [A, lam, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
        mul_one, sub_nonneg] using h
    have hEq (x : E) (hx : x ∈ U) : (∑ i, ∑ j, A x i j * hessianMatrix q x i j) +
        (∑ k, B x k * fderiv ℝ q x (e k)) = F x :=
      chart_directional_equation hU P (hf₃.1) ((hg.of_le (by norm_num)).mono hUO)
        (fun i j k => ((hP i j k).of_le (by norm_num)).mono hUO)
        (fun y hy => hdet y (hUR hy)) v hx
    exact exists_holderNormLE_three_of_linear_chart hU hcU hbU hα n A B hq₂ hq₃
      htan hA hB hF (pow_pos hμ _) hEll hEq
  have hQ (j : Fin d) : ∃ C, HolderNormLE 3 α U (fun x => fderiv ℝ f x (e j)) C := by
    by_cases hj : j = n
    · subst j
      refine hRec n fun k hk => ?_
      obtain ⟨C, hC⟩ := hRec k (hTangential k hk)
      let ev := ContinuousLinearMap.apply ℝ ℝ (e n)
      have hD := (hC.fderiv_of_isOpen hU (j := 2)).clm_comp_of_isOpen hU ev
      refine ⟨_, holderNormLE_congr_of_isOpen hU hD fun x hx => ?_⟩
      have hleft := fderiv_directional_eq_hessian_entry hU hf₃.1 hx n k
      have hright := fderiv_directional_eq_hessian_entry hU hf₃.1 hx k n
      change fderiv ℝ (fun y => fderiv ℝ f y (e k)) x (e n) =
        fderiv ℝ (fun y => fderiv ℝ f y (e n)) x (e k)
      rw [hleft, hright]
      exact (((hf₃.1 x hx).contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by norm_num)) (e n) (e k)
    · exact hRec j (hTangential j hj)
  obtain ⟨C, hC⟩ := exists_holderNormLE_four_of_directionals hU hf₃ (hf₄.mono subset_closure) hQ
  exact ⟨hf₄, C, hC, holderOnWith_iteratedFDerivWithin_on_closure hU hS hf₄ hC.2.2⟩

end MongeAmpere

end
