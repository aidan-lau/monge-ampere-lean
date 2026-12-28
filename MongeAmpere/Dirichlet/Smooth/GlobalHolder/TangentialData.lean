/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorW2p.IsSmoothUniformlyConvexDomain
public import MongeAmpere.Basic.Hessian
public import MongeAmpere.Dirichlet.Smooth.Estimate.TangentField
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.PathC2Bound
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.BoundaryAuxiliary
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.FirstOrderExpression
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.KrylovBoundaryEstimate
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.KrylovTools
import MongeAmpere.Dirichlet.Smooth.Estimate.GradientBound
import MongeAmpere.Dirichlet.Smooth.Estimate.LogDensityLowerBound
import MongeAmpere.Dirichlet.Smooth.Domain.Basic
import MongeAmpere.Dirichlet.Smooth.Estimate.TangentialDerivative
import MongeAmpere.Dirichlet.Smooth.Estimate.BoundaryBarrier
import MongeAmpere.Viscosity.ClassicalSolution
import MongeAmpere.Elliptic.EvansKrylov.Linearization
import MongeAmpere.Elliptic.EvansKrylov.InteriorC11
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Data of the tangential functions along the continuity path

Step B2 of the global `C^{2,α}` estimate along the continuity path.

`tangFn ρ g w e = D(w - g)(·)(τ_e ·)` with `τ_e = tangentField ρ e = |∇ρ|² e - ⟪e, ∇ρ⟫ ∇ρ`.
`exists_tangential_data` collects, uniformly in `t ∈ [0, 1]`, in the solution `w` and in
`|e| ≤ 1`:

* the bounds `μ ≤ D²w ≤ K` of G0 (`exists_continuityPath_C2_bound`);
* `|log det D²w(x) - log det D²w(y)| ≤ H |x - y|` on `closure U` and
  `D²(log det D²w) ≥ -H₂` in `U`;
* `|D tangFn| ≤ C₀` and the oscillation bound
  `‖D tangFn(y) - D tangFn(x)‖ ≤ T₀ ‖D²w(y) - D²w(x)‖ + L |y - x|` on `closure U`;
* the converse `|⟪(D²w(x) - D²w(x̄)) v, τ_e(x̄)⟫| ≤ (‖D tangFn(x) - D tangFn(x̄)‖ + L |x - x̄|) |v|`;
* the boundary Taylor expansion of B1 (`exists_boundary_taylor`) for `tangFn`, which vanishes on
  `∂U` and satisfies `|tr ((D²w)⁻¹ D² tangFn)| ≤ C₀` (`abs_sum_inv_mul_hessian_field_le`).
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace RealInnerProductSpace ContDiff

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The tangential function `D(w - g)(·)(τ_e ·)`. -/
@[expose] noncomputable def tangFn (ρ g w : E → ℝ) (e : E) : E → ℝ :=
  fun y => fderiv ℝ w y (levelSetTangentField ρ e y) - fderiv ℝ g y (levelSetTangentField ρ e y)

theorem tangFn_def (ρ g w : E → ℝ) (e y : E) :
    tangFn ρ g w e y = fderiv ℝ w y (levelSetTangentField ρ e y) - fderiv ℝ g y
        (levelSetTangentField ρ e y) :=
  rfl

/-- **B2 data.** Uniform bounds for the tangential functions along the continuity path. -/
theorem exists_tangential_data [NeZero n] {U : Set E}
    (hU : MongeAmpere.IsSmoothUniformlyConvexDomain U) {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    {S : Set E} (hS : IsOpen S) (hUS : closure U ⊆ S) {d : E → ℝ} (hd : ContDiffOn ℝ ∞ d S)
    {Λ Λ₁ Λ₂ : ℝ} (hΛ₁ : 0 < Λ₁)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closure U,
      Λ₁ ≤ (1 - t) * d x + t * Λ ∧ (1 - t) * d x + t * Λ ≤ Λ₂) :
    ∃ (ρ : E → ℝ) (μ K c H H₂ T0 L C₀ CT α : ℝ), 0 < μ ∧ μ ≤ K ∧ 0 < c ∧ 0 ≤ H ∧ 0 ≤ H₂ ∧
      0 ≤ T0 ∧ 0 ≤ L ∧ 0 ≤ C₀ ∧ 0 ≤ CT ∧ 0 < α ∧ α < 1 ∧
      (∀ x ∈ frontier U, c ≤ ‖gradient ρ x‖) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ (O : Set E) (w : E → ℝ), IsOpen O →
      closure U ⊆ O → ContDiffOn ℝ 4 w O → ConvexOn ℝ (closure U) w →
      (∀ x ∈ U, (fderiv ℝ (gradient w) x).det = (1 - t) * d x + t * Λ) →
      (∀ x ∈ frontier U, w x = g x) →
      (∀ x ∈ closure U, ‖hessian w x‖ ≤ K ∧ ∀ v : E,
        μ * ‖v‖ ^ 2 ≤ ⟪hessian w x v, v⟫ ∧ ⟪hessian w x v, v⟫ ≤ K * ‖v‖ ^ 2) ∧
      (∀ x ∈ closure U, ∀ y ∈ closure U,
        |Real.log (hessian w x).det - Real.log (hessian w y).det| ≤ H * ‖x - y‖) ∧
      (∀ x ∈ U, ∀ v : E, -(H₂ * ‖v‖ ^ 2) ≤
        ⟪hessian (fun y => Real.log (fderiv ℝ (gradient w) y).det) x v, v⟫) ∧
      ∀ e : E, ‖e‖ ≤ 1 →
        (∀ x ∈ closure U, DifferentiableAt ℝ (tangFn ρ g w e) x ∧
          ‖fderiv ℝ (tangFn ρ g w e) x‖ ≤ C₀) ∧
        (∀ x ∈ closure U, ∀ y ∈ closure U,
          ‖fderiv ℝ (tangFn ρ g w e) y - fderiv ℝ (tangFn ρ g w e) x‖ ≤
            T0 * ‖hessian w y - hessian w x‖ + L * ‖y - x‖) ∧
        (∀ x ∈ closure U, ∀ xb ∈ closure U, ∀ v : E,
          |⟪(hessian w x - hessian w xb) v, levelSetTangentField ρ e xb⟫| ≤
            (‖fderiv ℝ (tangFn ρ g w e) x - fderiv ℝ (tangFn ρ g w e) xb‖ +
              L * ‖x - xb‖) * ‖v‖) ∧
        (∀ xb ∈ frontier U, ∀ x ∈ closure U,
          |tangFn ρ g w e x - fderiv ℝ (tangFn ρ g w e) xb (x - xb)| ≤
            CT * ‖x - xb‖ ^ (1 + α)) := by
  have hUo : IsOpen U := hU.1
  have hUb : Bornology.IsBounded U := hU.2.2.1
  have hUc : Convex ℝ U := hU.2.2.2.1
  obtain ⟨z₀, hz₀⟩ := hU.2.1
  have hz₀c : z₀ ∈ closure U := subset_closure hz₀
  have hKc : IsCompact (closure U) := hUb.isCompact_closure
  have hCc : Convex ℝ (closure U) := hUc.closure
  have h2le : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have h3le : (3 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  obtain ⟨K₂, hK₂, hG0⟩ := exists_continuityPath_C2_bound hU hg hS hUS hd hΛ₁ hf
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = Λ₁ / (2 ^ n * K₂ ^ (n - 1)) := ⟨_, rfl⟩
  have hμ : 0 < μ := by rw [hμdef]; positivity
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = max K₂ μ := ⟨_, rfl⟩
  have hK₂K : K₂ ≤ K := hKdef ▸ le_max_left _ _
  have hμK : μ ≤ K := hKdef ▸ le_max_right _ _
  have hK0 : 0 < K := hμ.trans_le hμK
  obtain ⟨C₁, hC₁⟩ := exists_C1_bound hU hg Λ₂
  obtain ⟨K₁, KK₂, hK₁0, -, hKd⟩ := exists_fderiv_bounds_of_contDiffOn hS hKc hUS hd
  obtain ⟨CF, hCF0, hCF⟩ := exists_logPath_lowerBound hUb hS hUS hd hΛ₁
    (fun t ht x hx => (hf t ht x hx).1)
  obtain ⟨Oρ, ρ, hOρ, hUOρ, hρ, hUeq, -, hρ0, c, hc, hcg⟩ :=
    IsSmoothUniformlyConvexDomain.exists_uniform_definingFunction hU
  have hρ3 : ContDiffOn ℝ ((2 : ℕ) + 1) ρ Oρ := hρ.of_le (WithTop.coe_le_coe.2 le_top)
  have hρ1 : ContDiffOn ℝ 1 ρ Oρ := hρ.of_le (WithTop.coe_le_coe.2 le_top)
  have hν : ∀ x ∈ frontier U, gradient ρ x ≠ 0 := fun x hx =>
    norm_ne_zero_iff.1 (hc.trans_le (hcg x hx).1).ne'
  -- uniform bounds for `τ_e` and for `Dg(·)(τ_e ·)`
  obtain ⟨Tτ, hTτ⟩ := exists_bound_param hKc hUOρ (isCompact_closedBall (0 : E) 1)
    (F := fun e x => levelSetTangentField ρ e x)
    (fun e x hx => contDiffAt_tangentField hOρ hρ3 e hx)
  have hΦgj : ∀ (e : E), ∀ x ∈ Oρ, ContDiffAt ℝ 2
      (fun q : E × E => fderiv ℝ g q.2 (levelSetTangentField ρ q.1 q.2)) (e, x) := by
    intro e x hx
    have h1 : ContDiffAt ℝ 2 (fun q : E × E => fderiv ℝ g q.2) (e, x) :=
      ContDiffAt.comp (g := fderiv ℝ g) (e, x)
        (((hg.of_le h3le).fderiv_right (m := 2) (by norm_num)).contDiffAt) contDiffAt_snd
    exact h1.clm_apply (contDiffAt_tangentField hOρ hρ3 e hx)
  obtain ⟨Mg, hMg⟩ := exists_bound_param hKc hUOρ (isCompact_closedBall (0 : E) 1)
    (F := fun e x => fderiv ℝ g x (levelSetTangentField ρ e x)) hΦgj
  have h0B : (0 : E) ∈ closedBall (0 : E) 1 := mem_closedBall_self zero_le_one
  have hTτ0 : 0 ≤ Tτ := (norm_nonneg _).trans (hTτ 0 h0B z₀ hz₀c).1
  have hMg0 : 0 ≤ Mg := (norm_nonneg _).trans (hMg 0 h0B z₀ hz₀c).1
  obtain ⟨α, CB, hα0, hα1, hB1⟩ := exists_boundary_taylor hU (lam := K⁻¹) (Lam := μ⁻¹)
    (inv_pos.2 hK0) (inv_anti₀ hμ hμK)
  set C₁' : ℝ := max C₁ 0 with hC₁'
  have hC₁'0 : 0 ≤ C₁' := le_max_right _ _
  set H : ℝ := K₁ / Λ₁ with hH
  have hH0 : 0 ≤ H := by positivity
  set L : ℝ := 2 * K * Tτ + C₁' * Tτ + Mg with hL
  set C₀ : ℝ := C₁' * Tτ + K * Tτ + Mg +
    (H * Tτ + 2 * n * Tτ + C₁' * Tτ * (n * μ⁻¹) + n * μ⁻¹ * Mg) with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  refine ⟨ρ, μ, K, c, H, CF, Tτ, L, C₀, max CB 0 * C₀, α, hμ, hμK, hc, hH0, hCF0, hTτ0,
    by positivity, hC₀0, by positivity, hα0, hα1, fun x hx => (hcg x hx).1, ?_⟩
  intro t ht O w hO hUO hw hwc hdet hwg
  have hG := hG0 t ht O w hO hUO hw hwc hdet hwg
  have hUO' : U ⊆ O := subset_closure.trans hUO
  have hw2O : ContDiffOn ℝ 2 w O := hw.of_le (by norm_num)
  have hw2 : ∀ y ∈ O, ContDiffAt ℝ 2 w y := fun y hy => hw2O.contDiffAt (hO.mem_nhds hy)
  -- `D²w` bounds
  have hHK : ∀ x ∈ closure U, ‖hessian w x‖ ≤ K := fun x hx => (hG x hx).1.trans hK₂K
  have hquad : ∀ x ∈ closure U, ∀ v : E,
      μ * ‖v‖ ^ 2 ≤ ⟪hessian w x v, v⟫ ∧ ⟪hessian w x v, v⟫ ≤ K * ‖v‖ ^ 2 := by
    intro x hx v
    refine ⟨by rw [hμdef]; exact (hG x hx).2 v, ?_⟩
    calc ⟪hessian w x v, v⟫ ≤ ‖hessian w x v‖ * ‖v‖ := real_inner_le_norm _ _
      _ ≤ ‖hessian w x‖ * ‖v‖ * ‖v‖ :=
          mul_le_mul_of_nonneg_right ((hessian w x).le_opNorm v) (norm_nonneg _)
      _ ≤ K * ‖v‖ * ‖v‖ := by gcongr; exact hHK x hx
      _ = K * ‖v‖ ^ 2 := by ring
  -- `C¹` bound
  have hC1 := hC₁ w (hw2O.continuousOn.mono hUO) (hw2O.mono hUO') hwc
    (fun x hx => (hdet x hx).trans_le (hf t ht x (subset_closure hx)).2) hwg
    (fun x hx => (hw2 x (hUO (frontier_subset_closure hx))).differentiableAt (by norm_num))
  have hDw : ∀ x ∈ closure U, ‖fderiv ℝ w x‖ ≤ C₁' := fun x hx => by
    rw [← norm_gradient_eq_norm_fderiv]
    exact (le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hC1 x hx)).trans (le_max_left _ _)
  -- the right-hand side `f_t`
  set ft : E → ℝ := fun y => (1 - t) * d y + t * Λ with hft
  have hftd : ∀ y ∈ S, DifferentiableAt ℝ ft y := fun y hy =>
    (((hd.contDiffAt (hS.mem_nhds hy)).differentiableAt (by simp)).const_mul _).add_const _
  have hlogft : ∀ y ∈ closure U, ‖fderiv ℝ (fun y => Real.log (ft y)) y‖ ≤ H := fun y hy =>
    norm_fderiv_log_path_le hS hd ht hΛ₁ (hUS hy) (hf t ht y hy).1 (hKd y hy).1
  have hlogU : ∀ x ∈ U,
      ‖fderiv ℝ (fun y => Real.log (fderiv ℝ (gradient w) y).det) x‖ ≤ H := by
    intro x hx
    have hev : (fun y => Real.log (fderiv ℝ (gradient w) y).det) =ᶠ[𝓝 x]
        fun y => Real.log (ft y) := by
      filter_upwards [hUo.mem_nhds hx] with y hy
      rw [hdet y hy]
    rw [hev.fderiv_eq]
    exact hlogft x (subset_closure hx)
  have hHc : ContinuousOn (hessian w) O :=
    (MongeAmpere.contDiffOn_hessian_of_four hO hw).continuousOn
  have hdetcl : ∀ x ∈ closure U, (hessian w x).det = ft x := by
    have hc1 : ContinuousOn (fun y => (hessian w y).det) (closure U) :=
      (ContinuousLinearMap.continuous_det.comp_continuousOn hHc).mono hUO
    have hc2 : ContinuousOn ft (closure U) :=
      ((continuousOn_const.mul hd.continuousOn).add continuousOn_const).mono hUS
    exact Set.EqOn.of_subset_closure (fun y hy => hdet y hy) hc1 hc2 subset_closure le_rfl
  have hloglip : ∀ x ∈ closure U, ∀ y ∈ closure U,
      |Real.log (hessian w x).det - Real.log (hessian w y).det| ≤ H * ‖x - y‖ := by
    intro x hx y hy
    rw [hdetcl x hx, hdetcl y hy, ← Real.norm_eq_abs]
    refine hCc.norm_image_sub_le_of_norm_fderiv_le (f := fun y => Real.log (ft y)) ?_ hlogft hy hx
    intro z hz
    exact (hftd z (hUS hz)).log (hΛ₁.trans_le (hf t ht z hz).1).ne'
  have hlogH2 : ∀ x ∈ U, ∀ v : E, -(CF * ‖v‖ ^ 2) ≤
      ⟪hessian (fun y => Real.log (fderiv ℝ (gradient w) y).det) x v, v⟫ := by
    intro x hx v
    have hev : (fun y => Real.log (fderiv ℝ (gradient w) y).det) =ᶠ[𝓝 x]
        fun y => Real.log (ft y) := by
      filter_upwards [hUo.mem_nhds hx] with y hy
      rw [hdet y hy]
    rw [hessian_congr hev]
    have h1 : ∀ e : E, ‖e‖ = 1 → ⟪(-hessian (fun y => Real.log (ft y)) x) e, e⟫ ≤ CF := by
      intro e he
      rw [neg_apply, inner_neg_left, hessian_inner]
      have := hCF t ht x hx e he
      linarith
    have h2 := MongeAmpere.inner_le_mul_norm_sq_of_unit h1 v
    rw [neg_apply, inner_neg_left] at h2
    linarith
  refine ⟨fun x hx => ⟨hHK x hx, hquad x hx⟩, hloglip, hlogH2, ?_⟩
  -- the tangential functions
  intro e he
  have he' : e ∈ closedBall (0 : E) 1 := by rwa [mem_closedBall, dist_zero_right]
  set V : Set E := O ∩ Oρ with hVdef
  have hV : IsOpen V := hO.inter hOρ
  have hUV : closure U ⊆ V := subset_inter hUO hUOρ
  have hw3 : ContDiffOn ℝ 3 w V := (hw.of_le (by norm_num)).mono inter_subset_left
  have hwV2 : ContDiffOn ℝ 2 w V := (hw.of_le (by norm_num)).mono inter_subset_left
  have hg3 : ContDiffOn ℝ 3 g V := (hg.of_le h3le).contDiffOn
  have hg2 : ContDiffOn ℝ 2 g V := (hg.of_le h2le).contDiffOn
  set τ : E → E := levelSetTangentField ρ e with hτdef
  have hτ2 : ContDiffOn ℝ 2 τ V := fun x hx =>
    (contDiffAt_tangentField_right hOρ hρ3 e hx.2).contDiffWithinAt
  set Φw : E → ℝ := fun y => fderiv ℝ w y (τ y) with hΦw
  set Φg : E → ℝ := fun y => fderiv ℝ g y (τ y) with hΦg
  have hφeq : tangFn ρ g w e = Φw - Φg := rfl
  have hΦw2 : ContDiffOn ℝ 2 Φw V := contDiffOn_fderiv_apply_field hV hw3 hτ2
  have hΦg2 : ContDiffOn ℝ 2 Φg V := contDiffOn_fderiv_apply_field hV hg3 hτ2
  have hφ2 : ContDiffOn ℝ 2 (tangFn ρ g w e) V := by rw [hφeq]; exact hΦw2.sub hΦg2
  have hdΦw : ∀ x ∈ V, DifferentiableAt ℝ Φw x := fun x hx =>
    (hΦw2.contDiffAt (hV.mem_nhds hx)).differentiableAt (by norm_num)
  have hdΦg : ∀ x ∈ V, DifferentiableAt ℝ Φg x := fun x hx =>
    (hΦg2.contDiffAt (hV.mem_nhds hx)).differentiableAt (by norm_num)
  have hDφ : ∀ x ∈ V, fderiv ℝ (tangFn ρ g w e) x = fderiv ℝ Φw x - fderiv ℝ Φg x :=
    fun x hx => by rw [hφeq]; exact fderiv_sub (hdΦw x hx) (hdΦg x hx)
  have hT0 : ∀ x ∈ closure U, ‖τ x‖ ≤ Tτ := fun x hx => (hTτ e he' x hx).1
  have hT1 : ∀ x ∈ closure U, ‖fderiv ℝ τ x‖ ≤ Tτ := fun x hx => (hTτ e he' x hx).2.1
  have hT2 : ∀ x ∈ closure U, ‖fderiv ℝ (fderiv ℝ τ) x‖ ≤ Tτ := fun x hx =>
    (hTτ e he' x hx).2.2
  have hA2 : ∀ x ∈ closure U, ‖fderiv ℝ (fderiv ℝ w) x‖ ≤ K := fun x hx => by
    rw [← norm_hessian_eq]; exact hHK x hx
  have hMg1 : ∀ x ∈ closure U, ‖fderiv ℝ Φg x‖ ≤ Mg := fun x hx => (hMg e he' x hx).2.1
  have hMg2 : ∀ x ∈ closure U, ‖fderiv ℝ (fderiv ℝ Φg) x‖ ≤ Mg := fun x hx =>
    (hMg e he' x hx).2.2
  have hΦglip : ∀ x ∈ closure U, ∀ y ∈ closure U,
      ‖fderiv ℝ Φg y - fderiv ℝ Φg x‖ ≤ Mg * ‖y - x‖ := fun x hx y hy =>
    hCc.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => differentiableAt_fderiv_of_contDiffOn hV hΦg2 (hUV hz)) hMg2 hx hy
  -- gradient bound
  have hgradφ : ∀ x ∈ closure U, ‖fderiv ℝ (tangFn ρ g w e) x‖ ≤ C₀ := by
    intro x hx
    rw [hDφ x (hUV hx)]
    have h1 := norm_fderiv_field_le hV hwV2 hτ2 (hUV hx) (hDw x hx) (hA2 x hx) (hT0 x hx)
      (hT1 x hx)
    have h2 := norm_sub_le (fderiv ℝ Φw x) (fderiv ℝ Φg x)
    have h3 := hMg1 x hx
    have : 0 ≤ H * Tτ + 2 * n * Tτ + C₁' * Tτ * (n * μ⁻¹) + n * μ⁻¹ * Mg := by positivity
    rw [hC₀]
    linarith
  refine ⟨fun x hx => ⟨(hφ2.contDiffAt (hV.mem_nhds (hUV hx))).differentiableAt (by norm_num),
    hgradφ x hx⟩, ?_, ?_, ?_⟩
  · -- oscillation
    intro x hx y hy
    rw [hDφ x (hUV hx), hDφ y (hUV hy)]
    have h1 := norm_fderiv_field_sub_le hV hUV hCc hwV2 hτ2 hDw hA2 hT0 hT1 hT2 hx hy
    rw [← norm_hessian_sub] at h1
    have h2 := hΦglip x hx y hy
    have h3 : fderiv ℝ Φw y - fderiv ℝ Φg y - (fderiv ℝ Φw x - fderiv ℝ Φg x) =
        (fderiv ℝ Φw y - fderiv ℝ Φw x) - (fderiv ℝ Φg y - fderiv ℝ Φg x) := by abel
    rw [h3]
    refine (norm_sub_le _ _).trans ?_
    have h4 : (2 * K * Tτ + C₁' * Tτ) * ‖y - x‖ + Mg * ‖y - x‖ = L * ‖y - x‖ := by
      rw [hL]; ring
    linarith
  · -- converse bound
    intro x hx xb hxb v
    have h1 := abs_fderiv_fderiv_field_sub_le hV hUV hCc hwV2 hτ2 hDw hA2 hT1 hT2 hx hxb v
    have heq : ⟪(hessian w x - hessian w xb) v, τ xb⟫ =
        fderiv ℝ (fderiv ℝ w) x v (τ xb) - fderiv ℝ (fderiv ℝ w) xb v (τ xb) := by
      rw [sub_apply, inner_sub_left, hessian_inner, hessian_inner]
    rw [heq]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [hDφ x (hUV hx), hDφ xb (hUV hxb)]
    have h2 := hΦglip xb hxb x hx
    have h3 : fderiv ℝ Φw x - fderiv ℝ Φw xb =
        (fderiv ℝ Φw x - fderiv ℝ Φg x - (fderiv ℝ Φw xb - fderiv ℝ Φg xb)) +
          (fderiv ℝ Φg x - fderiv ℝ Φg xb) := by abel
    have h4 := norm_add_le (fderiv ℝ Φw x - fderiv ℝ Φg x - (fderiv ℝ Φw xb - fderiv ℝ Φg xb))
      (fderiv ℝ Φg x - fderiv ℝ Φg xb)
    rw [← h3] at h4
    have h5 : (2 * K * Tτ + C₁' * Tτ) * ‖x - xb‖ + Mg * ‖x - xb‖ = L * ‖x - xb‖ := by
      rw [hL]; ring
    linarith
  · -- boundary Taylor expansion (B1)
    intro xb hxb x hx
    have hell : ∀ x ∈ U, MongeAmpere.EllipticCoeff K⁻¹ μ⁻¹ (Ring.inverse (hessian w x)) := by
      intro x hx
      have hxc := subset_closure hx
      obtain ⟨b, lam, -, -, hell, -⟩ := exists_inverse_elliptic
        (hessian_inner_symm (hw2 x (hUO hxc))) hμ (fun v => (hquad x hxc v).1)
        (fun v => (hquad x hxc v).2)
      exact hell
    have htr : ∀ x ∈ U,
        |MongeAmpere.traceComp (Ring.inverse (hessian w x)) (hessian (tangFn ρ g w e) x)| ≤ C₀ := by
      intro x hx
      have hxc := subset_closure hx
      have hxV := hUV hxc
      obtain ⟨b, lam, hb, hlamb, hellx, htrx⟩ := exists_inverse_elliptic
        (hessian_inner_symm (hw2 x (hUO hxc))) hμ (fun v => (hquad x hxc v).1)
        (fun v => (hquad x hxc v).2)
      have hlpos : ∀ i, 0 < lam i := fun i => hμ.trans_le (hlamb i).1
      have hΦwx : ContDiffAt ℝ 2 Φw x := hΦw2.contDiffAt (hV.mem_nhds hxV)
      have hΦgx : ContDiffAt ℝ 2 Φg x := hΦg2.contDiffAt (hV.mem_nhds hxV)
      rw [hφeq, hessian_sub hΦwx hΦgx, MongeAmpere.traceComp_sub_right, htrx]
      have hdetx : 0 < (hessian w x).det := hΛ₁.trans_le ((hf t ht x hxc).1.trans_eq (hdet x hx).symm)
      have h1 := abs_sum_inv_mul_hessian_field_le hV hw3 hτ2 hxV hdetx hb hlpos
      have hsum : ∑ i, (lam i)⁻¹ ≤ n * μ⁻¹ := by
        calc ∑ i, (lam i)⁻¹ ≤ ∑ _i : Fin n, μ⁻¹ :=
              Finset.sum_le_sum fun i _ => inv_anti₀ hμ (hlamb i).1
          _ = n * μ⁻¹ := by simp
      have hsum0 : 0 ≤ ∑ i, (lam i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.2 (hlpos i)).le
      have b1 : ‖fderiv ℝ (fun y => Real.log (hessian w y).det) x‖ * ‖τ x‖ ≤ H * Tτ :=
        mul_le_mul (hlogU x hx) (hT0 x hxc) (norm_nonneg _) hH0
      have b2 : 2 * n * ‖fderiv ℝ τ x‖ ≤ 2 * n * Tτ :=
        mul_le_mul_of_nonneg_left (hT1 x hxc) (by positivity)
      have b3 : ‖fderiv ℝ w x‖ * ‖fderiv ℝ (fderiv ℝ τ) x‖ * ∑ i, (lam i)⁻¹ ≤
          C₁' * Tτ * (n * μ⁻¹) :=
        mul_le_mul (mul_le_mul (hDw x hxc) (hT2 x hxc) (ContinuousLinearMap.opNorm_nonneg _) hC₁'0) hsum hsum0
          (by positivity)
      have h2 := abs_traceComp_le (inv_nonneg.2 hK0.le) hellx (isSelfAdjoint_hessian hΦgx)
      rw [norm_hessian_eq] at h2
      have h3 : (n : ℝ) * μ⁻¹ * ‖fderiv ℝ (fderiv ℝ Φg) x‖ ≤ n * μ⁻¹ * Mg :=
        mul_le_mul_of_nonneg_left (hMg2 x hxc) (by positivity)
      have h4 := abs_sub (∑ i, (lam i)⁻¹ * ⟪hessian Φw x (b i), b i⟫)
        (MongeAmpere.traceComp (Ring.inverse (hessian w x)) (hessian Φg x))
      have h5 : 0 ≤ C₁' * Tτ + K * Tτ + Mg := by positivity
      rw [hC₀]
      linarith
    have hzero : ∀ x ∈ frontier U, tangFn ρ g w e x = 0 := fun x hx =>
      fderiv_sub_apply_tangentField_eq_zero hOρ hUo hUeq hρ1 hUOρ hρ0 hν hx
        ((hw2 x (hUO (frontier_subset_closure hx))).of_le (by norm_num))
        ((hg.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt) hwg e
    have hgrad : ∀ x ∈ closure U, ‖gradient (tangFn ρ g w e) x‖ ≤ C₀ := fun x hx => by
      rw [norm_gradient_eq_norm_fderiv]; exact hgradφ x hx
    have := hB1 (fun x => Ring.inverse (hessian w x)) (tangFn ρ g w e) V C₀ hV hUV hφ2 hell htr
      hzero hgrad xb hxb x hx
    rw [inner_gradient_left'] at this
    refine this.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hC₀0) (by positivity))

end MongeAmpere

end
