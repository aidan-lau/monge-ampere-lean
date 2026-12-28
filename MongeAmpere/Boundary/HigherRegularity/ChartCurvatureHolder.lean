/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.HigherRegularity.ChartCurvature
public import MongeAmpere.Boundary.HigherRegularity.DefiningFunctionHessianHolder
public import MongeAmpere.Boundary.HigherRegularity.HolderProducts
public import MongeAmpere.Boundary.HigherRegularity.ChartRegularityTransport
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Curvature coefficients in the second boundary Schauder step -/

public section

open Set Filter Metric Finset
open scoped NNReal Topology ContDiff

namespace MongeAmpere

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
local notation "e" => (fun i : Fin d => (EuclideanSpace.single i (1 : ℝ) : E))

/-- A regular level-set chart with a `C^{4,α}` defining function has curvature coefficients
bounded in `C^{2,α}` on each compactly contained half-ball. -/
theorem exists_holderNormLE_two_chartCurvatureCoeff {O U : Set E} (hO : IsOpen O)
    (hU : IsOpen U) (hcU : Convex ℝ U) {R : ℝ}
    (hUR : U ⊆ closedBall 0 R) (hRO : closedBall (0 : E) R ⊆ O)
    {α : ℝ≥0} (hα : α ∈ Ioo (0 : ℝ≥0) 1) {χ φ : E → E} {ρ : E → ℝ}
    {x₀ : E} {n : Fin d} (hχ : ContDiff ℝ 4 χ) (hφ : ContDiffOn ℝ 4 φ O)
    (hρ : ContDiff ℝ 4 ρ)
    (hρH : ∀ r : ℝ, ∃ C : ℝ≥0,
      HolderOnWith C α (iteratedFDeriv ℝ 4 ρ) (closedBall 0 r))
    (hformula : ∀ y, χ y = y - x₀ + (-ρ y - (y n - x₀ n)) • e n)
    (hinv : ∀ y ∈ O, χ (φ y) = y) (T : E → E ≃L[ℝ] E)
    (hT : ∀ y ∈ O, fderiv ℝ φ y = (T y).toContinuousLinearMap)
    (i j k : Fin d) :
    ∃ C, HolderNormLE 2 α U (fun x => chartCurvatureCoeff φ T x k i j) C := by
  let S := closedBall (0 : E) R
  have hcS := convex_closedBall (0 : E) R
  have hS := isCompact_closedBall (0 : E) R
  have hbU := hS.isBounded.subset hUR
  have hφC : ContinuousOn φ S := hφ.continuousOn.mono hRO
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hφC
  let Ω := ball (0 : E) (B + 1)
  have hmap : MapsTo φ U Ω := fun x hx => by
    rw [show Ω = ball (0 : E) (B + 1) from rfl, mem_ball, dist_zero_right]
    exact (hB x (hUR hx)).trans_lt (lt_add_one B)
  have hP := contDiffOn_chartCurvatureCoeff hO isOpen_univ hχ.contDiffOn hφ
    (fun _ _ => mem_univ _) hinv T hT
  have hDφ : ContDiffOn ℝ 3 (fderiv ℝ φ) O := hφ.fderiv_of_isOpen hO (by norm_num)
  let J (a p : Fin d) (x : E) := fderiv ℝ φ x (e p) a
  have hJ (a p : Fin d) : ∃ C, HolderNormLE 2 α U (J a p) C := by
    have hJ₃ : ContDiffOn ℝ 3 (J a p) O :=
      ((EuclideanSpace.proj a : E →L[ℝ] ℝ).contDiff.comp_contDiffOn
        (hDφ.clm_apply contDiffOn_const))
    obtain ⟨C, hC⟩ := exists_holderNormLE_two_of_contDiffOn_three_on_compact hO hRO hS hcS hα hJ₃
    exact ⟨C, hC.1.mono hUR, fun m hm x hx => hC.2.1 m hm x (hUR hx), hC.2.2.mono hUR⟩
  obtain ⟨C₀, hC₀⟩ := hρH (B + 1)
  have hH (a b : Fin d) :
      ∃ C, HolderNormLE 2 α U (fun x => hessianMatrix ρ (φ x) a b) C := by
    obtain ⟨C, hC⟩ := exists_holderNormLE_two_hessian_entry hρ
      (isCompact_closedBall (0 : E) (B + 1)) hC₀ a b
    have hCΩ : HolderNormLE 2 α Ω (fun x => hessianMatrix ρ x a b) C :=
      ⟨hC.1.mono ball_subset_closedBall, fun m hm x hx => hC.2.1 m hm x (ball_subset_closedBall hx),
        hC.2.2.mono ball_subset_closedBall⟩
    exact exists_holderNormLE_two_of_boundary_chart isOpen_ball (convex_ball _ _)
      Metric.isBounded_ball hα hCΩ hO hUR hRO hφ hmap T hT hP
  have heq (x : E) (hx : x ∈ U) := chartCurvatureCoeff_of_level_set_formula hO
    (hχ.of_le (by norm_num)) (hφ.of_le (by norm_num)) hformula hinv T hT (hRO (hUR hx)) i j k
  by_cases hk : k = n
  · have hPr (a b : Fin d) :
        ∃ C, HolderNormLE 2 α U (fun x => J a i x * hessianMatrix ρ (φ x) a b * J b j x) C := by
      obtain ⟨Cᵢ, hCᵢ⟩ := hJ a i
      obtain ⟨Cⱼ, hCⱼ⟩ := hJ b j
      obtain ⟨Cᵢⱼ, hCᵢⱼ⟩ := hH a b
      obtain ⟨C', hC'⟩ := exists_holderNormLE_two_fun_mul hU hcU hbU hα hCᵢ hCᵢⱼ
      exact exists_holderNormLE_two_fun_mul hU hcU hbU hα hC' hCⱼ
    choose Cp hCp using hPr
    have hs := holderNormLE_finset_sum_of_isOpen hU (u := Finset.univ) fun a _ =>
      holderNormLE_finset_sum_of_isOpen hU (u := Finset.univ) fun b _ => hCp a b
    exact ⟨_, holderNormLE_congr_of_isOpen hU hs fun x hx => by
      rw [heq x hx, ite_eq_left hk]⟩
  · have hz : HolderNormLE 2 α U (fun _ => (0 : ℝ)) 0 := by
      refine ⟨contDiffOn_const, fun m hm x hx => ?_, ?_⟩
      · simp
      · intro x hx y hy
        simp
    exact ⟨0, holderNormLE_congr_of_isOpen hU hz fun x hx =>
      by rw [heq x hx, ite_eq_right hk]⟩

end MongeAmpere

end
