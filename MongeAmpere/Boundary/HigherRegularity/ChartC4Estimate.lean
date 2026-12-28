/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.HigherRegularity.ChartCurvatureHolder
public import MongeAmpere.Boundary.HigherRegularity.DifferentiatedBoundarySchauder
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The second bootstrap of the flattened Monge–Ampère solution -/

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

private theorem open_halfBall (n : Fin d) (r : ℝ) : IsOpen (halfBall n r) :=
  isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj n).continuous)

private theorem convex_halfBall (n : Fin d) (r : ℝ) : Convex ℝ (halfBall n r) :=
  (convex_ball _ _).inter ((convex_Ioi (0 : ℝ)).linear_preimage
    (EuclideanSpace.proj n : E →L[ℝ] ℝ).toLinearMap)

private theorem nonempty_halfBall (n : Fin d) {r : ℝ} (hr : 0 < r) :
    (halfBall n r).Nonempty := by
  refine ⟨(r / 2) • e n, ?_, ?_⟩
  · rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (half_pos hr).le]
    simpa using half_lt_self hr
  · simpa [PiLp.smul_apply, smul_eq_mul] using half_pos hr

set_option linter.unusedVariables false in
/-- A first tangential derivative satisfies the actual differentiated equation. A second
boundary Schauder step and the two normal recoveries give four continuous derivatives on a
smaller closed half-ball. -/
theorem fourth_chart_bootstrap_and_tangential_data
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
    ContDiffOn ℝ 4 f (closure U) ∧ (∃ C, HolderNormLE 3 α U f C) ∧
      ∀ j : Fin d, j ≠ n → ∀ k : Fin d, k ≠ n →
        ∃ C, HolderNormLE 2 α U
          (fun x => fderiv ℝ (fun y => fderiv ℝ f y (e j)) x (e k)) C := by
  let r₁ := R / 2
  let R₁ := r₁ / 2
  let r₂ := R₁ / 2
  let r₃ := r₂ / 2
  let W := halfBall n R₁
  let U := halfBall n r₃
  let S := closure W
  let T := closure U
  have hr₁ : 0 < r₁ := half_pos hR
  have hR₁ : 0 < R₁ := half_pos hr₁
  have hr₂ : 0 < r₂ := half_pos hR₁
  have hr₃ : 0 < r₃ := half_pos hr₂
  have hWR : W ⊆ halfBall n R := fun _ hx => ⟨
    ball_subset_ball ((half_lt_self hr₁).le.trans (half_lt_self hR).le) hx.1, hx.2⟩
  have hUW : U ⊆ W := fun _ hx => ⟨
    ball_subset_ball ((half_lt_self hr₂).le.trans (half_lt_self hR₁).le) hx.1, hx.2⟩
  have hTS : T ⊆ S := closure_mono hUW
  have hSO : S ⊆ O := (closure_minimal
    (fun _ hx => ball_subset_closedBall (hWR hx).1) isClosed_closedBall).trans hRO
  have hWO : W ⊆ O := subset_closure.trans hSO
  have hTO : T ⊆ O := hTS.trans hSO
  have hW := open_halfBall n R₁
  have hU := open_halfBall n r₃
  have hcW := convex_halfBall n R₁
  have hcU := convex_halfBall n r₃
  have hneW := nonempty_halfBall n hR₁
  have hneU := nonempty_halfBall n hr₃
  have hbW : Bornology.IsBounded W := Metric.isBounded_ball.subset inter_subset_left
  have hS := uniqueDiffOn_convex hcW.closure (hneW.mono (interior_maximal subset_closure hW))
  have hT := uniqueDiffOn_convex hcU.closure (hneU.mono (interior_maximal subset_closure hU))
  have hf₃ := first_chart_bootstrap_c3 hGT n hr₁ (half_lt_self hR) hα P hf
    (hsmooth.of_le (by norm_num)) hfc hflat hO hRO (hg.of_le (by norm_num)) hP hdet hμ hell
  obtain ⟨K, hK⟩ := first_chart_bootstrap_c3alpha hGT n hr₁ (half_lt_self hR)
    hα P hf (hsmooth.of_le (by norm_num)) hfc hflat hO hRO (hg.of_le (by norm_num)) hP hdet hμ hell
  have hgw : ∃ C, HolderNormLE 2 α W g C := by
    obtain ⟨C, hC⟩ := exists_holderNormLE_two_of_contDiffOn_three_on_compact hO hRO
      (isCompact_closedBall (0 : E) R) (convex_closedBall _ _) hα hg
    have hWS : W ⊆ closedBall (0 : E) R := fun _ hx => ball_subset_closedBall (hWR hx).1
    exact ⟨C, hC.1.mono hWS, fun m hm x hx => hC.2.1 m hm x (hWS hx), hC.2.2.mono hWS⟩
  have hPw (i j k : Fin d) : ∃ C, HolderNormLE 2 α W (fun x => P x k i j) C := by
    obtain ⟨C, hC⟩ := hPH i j k
    exact ⟨C, hC.1.mono hWR, fun m hm x hx => hC.2.1 m hm x (hWR hx), hC.2.2.mono hWR⟩
  have hTan (j : Fin d) (hj : j ≠ n) :
      ContDiffOn ℝ 3 (fun x => fderivWithin ℝ f T x (e j)) T ∧
        ∀ k : Fin d, k ≠ n → ∃ C, HolderNormLE 2 α U
          (fun x => fderiv ℝ (fun y => fderiv ℝ f y (e j)) x (e k)) C := by
    let v := e j
    let q (x : E) := fderivWithin ℝ f S x v
    let q₀ (x : E) := fderiv ℝ f x v
    let A (x : E) := (chartCorrectedHessian P f x).adjugateᵀ
    let B (x : E) (k : Fin d) := -(∑ i, ∑ j, A x i j * P x k i j)
    let F (x : E) := fderiv ℝ g x v +
      ∑ i, ∑ j, A x i j * ∑ k, fderiv ℝ f x (e k) * fderiv ℝ (fun y => P y k i j) x v
    have hv : v n = 0 := by simp [v, hj]
    have hqEq : EqOn q q₀ W := fun x hx =>
      congrArg (fun L : E →L[ℝ] ℝ => L v)
        (fderivWithin_of_mem_nhds (mem_of_superset (hW.mem_nhds hx) subset_closure))
    have hq₂cl : ContDiffOn ℝ 2 q S :=
      (hf₃.fderivWithin hS (by norm_num)).clm_apply contDiffOn_const
    have hq₃ : ContDiffOn ℝ 3 q W :=
      (((hsmooth.mono hWR).fderiv_of_isOpen hW (by norm_num)).clm_apply
        (g := fun _ => v) contDiffOn_const).congr hqEq
    let ev := ContinuousLinearMap.apply ℝ ℝ v
    have hqH : HolderNormLE 2 α W q (‖ev‖₊ * K) :=
      holderNormLE_congr_of_isOpen hW
        ((hK.fderiv_of_isOpen hW (j := 2)).clm_comp_of_isOpen hW ev) hqEq.symm
    have hqflat (x : E) (hx : x ∈ ball 0 R₁) (hxn : x n = 0) : q x = 0 :=
      directionalWithin_eq_zero_on_flat_face n R₁ hv (hf₃.of_le (by norm_num))
        (fun y hy hyn => hflat y
          (ball_subset_ball ((half_lt_self hr₁).le.trans (half_lt_self hR).le) hy) hyn) hx hxn
    obtain ⟨hA, hB, hF⟩ := exists_holderNormLE_one_differentiated_chart_data hW hcW hbW hα P v
      hK hgw hPw
    obtain ⟨Ac, Bc, Fc, hAc, hBc, hFc, hAreg, hBreg, hFreg⟩ :=
      exists_differentiated_chart_closure_data hW hO hS hSO P v hf₃
        (hg.of_le (by norm_num)) hP
    let lam := μ ^ (d - 1)
    have hlam : 0 < lam := pow_pos hμ _
    have hEll (x : E) (hx : x ∈ W) : (A x - lam • (1 : Mat)).PosSemidef := by
      have h := posSemidef_chartCofactorAverage_sub_smul_one hμ.le
        (hell x (hWR hx)) (hell x (hWR hx))
      simpa only [A, lam, chartCofactorAverage_self] using h
    have hEq (x : E) (hx : x ∈ W) : (∑ i, ∑ j, A x i j * hessianMatrix q x i j) +
        (∑ k, B x k * fderiv ℝ q x (e k)) = F x := by
      have he := chart_directional_equation hW P ((hsmooth.of_le (by norm_num)).mono hWR)
        ((hg.of_le (by norm_num)).mono hWO) (fun i j k => ((hP i j k).of_le (by norm_num)).mono hWO)
        (fun y hy => hdet y (hWR hy)) v hx
      have hGerm := eventuallyEq_of_mem (hW.mem_nhds hx) hqEq
      simp only [hessianMatrix, hGerm.fderiv.fderiv_eq, hGerm.fderiv_eq]
      exact he
    have hSecond (k : Fin d) (hk : k ≠ n) :
        ∃ C, ContDiffOn ℝ 2 (fun x => fderivWithin ℝ q T x (e k)) T ∧
          HolderNormLE 2 α U (fun x => fderiv ℝ q₀ x (e k)) C := by
      have hkv : (e k) n = 0 := by simp [hk]
      obtain ⟨C, hC, hCb, hCH⟩ := second_chart_tangential_regular_of_data hGT n hr₂
        (half_lt_self hR₁) hα hkv A B hqH hq₃ hq₂cl.continuousOn hqflat hlam hEll hEq hA hB hF
      let D (x : E) := fderivWithin ℝ q T x (e k)
      let D₀ (x : E) := fderiv ℝ q₀ x (e k)
      have hED : EqOn D D₀ U := fun x hx => by
        change fderivWithin ℝ q T x (e k) = fderiv ℝ q₀ x (e k)
        rw [fderivWithin_of_mem_nhds (mem_of_superset (hU.mem_nhds hx) subset_closure),
          (eventuallyEq_of_mem (hW.mem_nhds (hUW hx)) hqEq).fderiv_eq]
      have hDeriv (m : ℕ) (x : E) (hx : x ∈ U) :
          iteratedFDerivWithin ℝ m D T x = iteratedFDeriv ℝ m D₀ x := by
        rw [iteratedFDerivWithin_congr_set
          (eventuallyEqSet_univ.mpr (mem_of_superset (hU.mem_nhds hx) subset_closure)),
          iteratedFDerivWithin_univ]
        exact ((eventuallyEq_of_mem (hU.mem_nhds hx) hED).iteratedFDeriv (𝕜 := ℝ) m).self_of_nhds
      refine ⟨C, hC, (hC.mono subset_closure).congr hED.symm, fun m hm x hx => ?_,
        fun x hx y hy => ?_⟩
      · rw [← hDeriv m x hx]
        exact hCb m hm x (subset_closure hx)
      · rw [← hDeriv 2 x hx, ← hDeriv 2 y hy]
        exact hCH.edist_le (subset_closure hx) (subset_closure hy)
    have hq₃cl : ContDiffOn ℝ 3 q T :=
      contDiffOn_three_of_tangential_and_linear_chart_equation hU hcU hneU n Ac Bc (hq₂cl.mono hTS)
        (fun i j => (hAreg i j).mono hTS) (fun k => (hBreg k).mono hTS) (hFreg.mono hTS)
        (fun k hk => (hSecond k hk).choose_spec.1)
        hlam (fun x hx => by
          rw [hAc (hUW hx)]
          have h := (hEll x (hUW hx)).diag_nonneg (i := n)
          simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
            mul_one, sub_nonneg] using h)
        (fun x hx => by rw [hAc (hUW hx), hBc (hUW hx), hFc (hUW hx)]; exact hEq x (hUW hx))
    refine ⟨hq₃cl.congr fun x hx => ?_,
      fun k hk => ⟨(hSecond k hk).choose, (hSecond k hk).choose_spec.2⟩⟩
    have hsub := fderivWithin_subset hTS (hT x hx)
      ((hf₃ x (hTS hx)).differentiableWithinAt (by norm_num))
    exact congrArg (fun L : E →L[ℝ] ℝ => L v) hsub
  have hf₃T : ContDiffOn ℝ 3 f T := hf₃.mono hTS
  have hf₂T : ContDiffOn ℝ 2 f T := hf₃T.of_le (by norm_num)
  have hPos := chart_equation_posDef_on_closure hU hcU hneU P hf₂T
    (hg.continuousOn.mono hTO) (fun i j k => ((hP i j k).of_le (by norm_num)).mono hTO)
    hμ (fun y hy => hell y (hWR (hUW hy))) (fun y hy => hdet y (hWR (hUW hy)))
  have hFourth := contDiffOn_of_tangential_and_chart_equation (m := 2) hU hcU hneU n P hf₂T
    (by convert hf₃T using 1; norm_num) ((hg.of_le (by norm_num)).mono hTO)
    (fun i j k => (hP i j k).mono hTO) (fun j hj => by convert (hTan j hj).1 using 1; norm_num) hPos
  norm_num at hFourth
  exact ⟨hFourth, ⟨K, hK.1.mono hUW,
    fun m hm x hx => hK.2.1 m hm x (hUW hx), hK.2.2.mono hUW⟩, fun j hj => (hTan j hj).2⟩

set_option linter.unusedVariables false in
/-- A first tangential derivative satisfies the actual differentiated equation. A second
boundary Schauder step and the two normal recoveries give four continuous derivatives on a
smaller closed half-ball. -/
theorem fourth_chart_bootstrap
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
    ContDiffOn ℝ 4 f (closure (halfBall n (((R / 2) / 2 / 2) / 2))) := by
  exact (fourth_chart_bootstrap_and_tangential_data hGT n hR hα P hf hsmooth
    hfc hflat hO hRO hg hP hPH hdet hμ hell).1

end MongeAmpere

end
