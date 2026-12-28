/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.HigherRegularity.ChartC3Estimate
public import MongeAmpere.Defs.IsConvexDirichletSolution
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # The flattened equation for the original homogeneous Dirichlet solution -/

public section

open Set Filter Metric Matrix
open scoped Topology NNReal

namespace MongeAmpere

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- On a boundary chart for the original unit-density solution, the transformed function is
smooth through order three on the open half-ball, continuous on its closure, and zero on the
flat face. The right-hand side and curvature coefficients in the corrected determinant
equation are regular on an open neighbourhood of the closed ball. -/
theorem IsUniformlyConvexDomain.exists_flattened_dirichlet_equation_with_formula
    {Ω : Set E} {α : ℝ≥0} (hΩ : IsUniformlyConvexDomain 4 α Ω) {x₀ : E} (hx₀ : x₀ ∈ frontier Ω)
    {u : E → ℝ} (hu : IsConvexDirichletSolution Ω (fun _ => 1) u)
    (hsmooth : ContDiffOn ℝ 3 u Ω) :
    ∃ (n : Fin d) (R : ℝ) (O : Set E) (χ : OpenPartialHomeomorph E E)
      (T : E → E ≃L[ℝ] E) (g ρ : E → ℝ),
      0 < R ∧ IsOpen O ∧ closedBall 0 R ⊆ O ∧ O ⊆ χ.target ∧
      x₀ ∈ χ.source ∧ χ x₀ = 0 ∧ ContDiff ℝ 4 χ ∧ ContDiffOn ℝ 4 χ.symm O ∧
      (∀ y ∈ χ.target, χ.symm y ∈ Ω ↔ 0 < y n) ∧
      (∀ y ∈ O, fderiv ℝ χ.symm y = (T y).toContinuousLinearMap) ∧
      ContDiff ℝ 4 ρ ∧
      (∀ s : ℝ, ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDeriv ℝ 4 ρ) (closedBall 0 s)) ∧
      (∀ y, χ y = y - x₀ + (-ρ y - (y n - x₀ n)) • EuclideanSpace.single n 1) ∧
      let U : Set E := ball 0 R ∩ {y | 0 < y n}
      let f := u ∘ χ.symm
      let P := chartCurvatureCoeff (χ.symm : E → E) T
      MapsTo χ.symm U Ω ∧ ContDiffOn ℝ 3 f U ∧ ContinuousOn f (closure U) ∧
      (∀ y ∈ ball 0 R, y n = 0 → f y = 0) ∧
      (∀ i j k, ContDiffOn ℝ 2 (fun y => P y k i j) O) ∧ ContDiffOn ℝ 3 g O ∧
      ∀ y ∈ U, (chartCorrectedHessian P f y).det = g y := by
  classical
  obtain ⟨n, χ, ρ, hsource, hcenter, htarget, hχ, hφat, hρ, hρH, hformula, hside⟩ :=
    hΩ.exists_c4_boundary_chart_with_formula hx₀
  obtain ⟨A, hA, hφA⟩ := hφat.contDiffOn (le_rfl : (4 : WithTop ℕ∞) ≤ 4) (by simp)
  obtain ⟨s, hs, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem hA (χ.open_target.mem_nhds htarget))
  let O := ball (0 : E) s
  let R := s / 2
  let U : Set E := ball 0 R ∩ {y | 0 < y n}
  let f := u ∘ χ.symm
  have hR : 0 < R := half_pos hs
  have hRO : closedBall (0 : E) R ⊆ O := closedBall_subset_ball (by dsimp [R]; linarith)
  have hOt : O ⊆ χ.target := fun y hy => (hball hy).2
  have hφ : ContDiffOn ℝ 4 χ.symm O := hφA.mono fun y hy => (hball hy).1
  have huO : U ⊆ O := fun y hy => hRO (ball_subset_closedBall hy.1)
  have hmap : MapsTo χ.symm U Ω := fun y hy => ((hside y (hOt (huO hy))).1).2 hy.2
  have hUclosed : U ⊆ closedBall 0 R := fun _ hy => ball_subset_closedBall hy.1
  have hclO : closure U ⊆ O := (closure_minimal hUclosed isClosed_closedBall).trans hRO
  have hmapcl : MapsTo χ.symm (closure U) (closure Ω) :=
    hmap.closure_of_continuousOn (χ.continuousOn_symm.mono (hclO.trans hOt))
  have hinverse (y : E) (hy : y ∈ O) : χ (χ.symm y) = y := χ.right_inv (hOt hy)
  have hderiv (y : E) (hy : y ∈ O) : ∃ T : E ≃L[ℝ] E,
      fderiv ℝ χ.symm y = T.toContinuousLinearMap := by
    let L := fderiv ℝ χ.symm y
    have hχy := (hχ.contDiffAt (x := χ.symm y)).differentiableAt (by norm_num)
    have hφy := ((hφ y hy).contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by norm_num)
    have heq : (χ : E → E) ∘ χ.symm =ᶠ[𝓝 y] id :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) hinverse
    have h := heq.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp y hχy hφy, fderiv_id] at h
    have hL : Function.Injective L := fun a b hab => by
      have ha := congrArg (fun m : E →L[ℝ] E => m a) h
      have hb := congrArg (fun m : E →L[ℝ] E => m b) h
      change fderiv ℝ (χ : E → E) (χ.symm y) (L a) = a at ha
      change fderiv ℝ (χ : E → E) (χ.symm y) (L b) = b at hb
      rw [hab, hb] at ha
      exact ha.symm
    exact ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hL).toContinuousLinearEquiv, rfl⟩
  have hT (y : E) : ∃ T : E ≃L[ℝ] E, y ∈ O → fderiv ℝ χ.symm y = T.toContinuousLinearMap := by
    by_cases hy : y ∈ O
    · obtain ⟨T, h⟩ := hderiv y hy
      exact ⟨T, fun _ => h⟩
    · exact ⟨ContinuousLinearEquiv.refl ℝ E, fun h => (hy h).elim⟩
  choose T hT using hT
  let P := chartCurvatureCoeff (χ.symm : E → E) T
  let g (y : E) := (Matrix.of fun a i => fderiv ℝ χ.symm y (EuclideanSpace.single i 1) a).det ^ 2
  refine ⟨n, R, O, χ, T, g, ρ, hR, isOpen_ball, hRO, hOt, hsource, hcenter, hχ, hφ,
    fun y hy => (hside y hy).1, hT, hρ, hρH, hformula, hmap, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hφ₃ : ContDiffOn ℝ 3 (χ.symm : E → E) U := (hφ.of_le (by norm_num)).mono huO
    exact ContDiffOn.comp hsmooth hφ₃ hmap
  · exact hu.continuousOn.comp (χ.continuousOn_symm.mono (hclO.trans hOt)) hmapcl
  · intro y hy hnormal
    have hfront := (hside y (hOt (hRO (ball_subset_closedBall hy)))).2.2 hnormal
    exact hu.eq_zero_of_mem_frontier _ hfront
  · exact contDiffOn_chartCurvatureCoeff isOpen_ball isOpen_univ hχ.contDiffOn hφ
      (fun _ _ => mem_univ _) hinverse T hT
  · exact contDiffOn_chartJacobian_det_sq isOpen_ball hφ
  · intro y hy
    have hUy := huO hy
    have hus := (hu.contDiffOn _ (hmap hy)).contDiffAt (hΩ.isOpen.mem_nhds (hmap hy))
    have hφs := ((hφ y hUy).contDiffAt (isOpen_ball.mem_nhds hUy)).of_le
      (show (2 : WithTop ℕ∞) ≤ 4 by norm_num)
    exact chartCorrectedHessian_det_of_comp hus hφs T (hT y hUy) (hu.det_hessian _ (hmap hy))

/-- The homogeneous Dirichlet solution in a flattened chart. -/
theorem IsUniformlyConvexDomain.exists_flattened_dirichlet_equation {Ω : Set E} {α : ℝ≥0}
    (hΩ : IsUniformlyConvexDomain 4 α Ω) {x₀ : E} (hx₀ : x₀ ∈ frontier Ω)
    {u : E → ℝ} (hu : IsConvexDirichletSolution Ω (fun _ => 1) u)
    (hsmooth : ContDiffOn ℝ 3 u Ω) :
    ∃ (n : Fin d) (R : ℝ) (O : Set E) (χ : OpenPartialHomeomorph E E)
      (T : E → E ≃L[ℝ] E) (g : E → ℝ),
      0 < R ∧ IsOpen O ∧ closedBall 0 R ⊆ O ∧ O ⊆ χ.target ∧
      x₀ ∈ χ.source ∧ χ x₀ = 0 ∧ ContDiff ℝ 4 χ ∧ ContDiffOn ℝ 4 χ.symm O ∧
      (∀ y ∈ χ.target, χ.symm y ∈ Ω ↔ 0 < y n) ∧
      (∀ y ∈ O, fderiv ℝ χ.symm y = (T y).toContinuousLinearMap) ∧
      let U : Set E := ball 0 R ∩ {y | 0 < y n}
      let f := u ∘ χ.symm
      let P := chartCurvatureCoeff (χ.symm : E → E) T
      MapsTo χ.symm U Ω ∧ ContDiffOn ℝ 3 f U ∧ ContinuousOn f (closure U) ∧
      (∀ y ∈ ball 0 R, y n = 0 → f y = 0) ∧
      (∀ i j k, ContDiffOn ℝ 2 (fun y => P y k i j) O) ∧ ContDiffOn ℝ 2 g O ∧
      ∀ y ∈ U, (chartCorrectedHessian P f y).det = g y := by
  obtain ⟨n, R, O, χ, T, g, -, hR, hO, hRO, hOt, hx, hzero, hχ, hφ, hside, hT, _, _, _,
    hmap, hsmooth, hfc, hflat, hP, hg, hdet⟩ :=
    hΩ.exists_flattened_dirichlet_equation_with_formula hx₀ hu hsmooth
  exact ⟨n, R, O, χ, T, g, hR, hO, hRO, hOt, hx, hzero, hχ, hφ, hside, hT,
    hmap, hsmooth, hfc, hflat, hP, hg.of_le (by norm_num), hdet⟩

end MongeAmpere

end
