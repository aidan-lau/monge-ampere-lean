/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pogorelov.MixedDerivativeBound
import MongeAmpere.Boundary.Pogorelov.AnisotropicBarrierOperator
import MongeAmpere.Dirichlet.Smooth.Estimate.BoundaryLinearAlgebra
import MongeAmpere.Dirichlet.Smooth.Estimate.TangentialDerivative
import MongeAmpere.Dirichlet.Smooth.Estimate.Comparison
import MongeAmpere.Dirichlet.Smooth.Domain.ConvexDefiningFunction
import MongeAmpere.Viscosity.ClassicalSolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Module

/-!
# [S] Prop. 6.1, Step 2: `|D²u| ≤ C` on the face

Source: O. Savin, JAMS 2013 (arXiv 1101.5436), §6, Prop. 6.1, Step 2 (with Rem. 6.3). At a
face point `x₀` (`ρ_δ(x₀) = 0`) with `|x₀| ≤ k/4`, for `0 ≤ δ ≤ min(1/2, δ₁(n, k))`:
`0 ≤ D²u(x₀)[v, v] ≤ C(n, k) |v|²` (`HalfDomainSetting.inner_hessian_le`).

* tangential–tangential: `T_τ u = T_τ g` on the face gives
  `D²u(x₀)[t, t] = (1 - δ⟪x₀, e⟫)²|τ|² - μ ⟪ν₀, DT_τ t⟫` for `t = T_τ(x₀)`
  (`inner_hessian_tangentField_eq`), hence `|t|²/4 ≤ D²u(x₀)[t, t] ≤ 2|t|²` once
  `|μ| δ ≤ 1/8` (`μ = ∂_ν(u - g)(x₀)`, `|μ| ≤ C + 1`);
* mixed: `|D²u(x₀)[ν₀, t]| ≤ 3 C_H |t|` from Step 2's barrier (`abs_fderiv_tangentPhi_le`);
* normal–normal: `det D²u(x₀) = 1` (by continuity) and the library's Schur-complement bound
  `inner_normal_le_of_det`; assembly by `inner_le_of_tangential_normal`.

Every `t ⊥ ν₀` is `T_τ(x₀)` for a `τ ⊥ e` with `|τ| ≤ 3|t|` (`exists_tangentField_eq`).
-/

public section

open Set Metric Filter Topology
open scoped InnerProductSpace

namespace MongeAmpere.HalfDomainPogorelov

open MongeAmpere ContinuousLinearMap

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The bound `C_H = C_mix + C + 2` on `|D²u(x₀)[ν₀, T_τ(x₀)]|` for `|τ| ≤ 1`. -/
@[expose] noncomputable def hessMixConst (n : ℕ) (k : ℝ) : ℝ := mixConst n k + lipConst n k + 2

/-- The smallness `δ₁ = 1/(8(C + 1))` of the curvature (`|μ| δ ≤ 1/8`). -/
@[expose] noncomputable def deltaSmall (n : ℕ) (k : ℝ) : ℝ := 1 / (8 * (lipConst n k + 1))

/-- The bound on `D²u(x₀)[ν₀, ν₀]`: `2β²/μ + (2/μ)^(n-1)` with `β = 3 C_H`, `μ = 1/4`. -/
@[expose] noncomputable def normalConst (n : ℕ) (k : ℝ) : ℝ :=
  2 * (3 * hessMixConst n k) ^ 2 / (1 / 4) + (2 / (1 / 4)) ^ (n - 1) * 1

/-- The final bound `C_{D²} = 2 max(2, normalConst)`. -/
@[expose] noncomputable def hessConst (n : ℕ) (k : ℝ) : ℝ := 2 * max 2 (normalConst n k)

theorem tangentField_smul (δ : ℝ) (e τ y : E) (c : ℝ) :
    tangentField δ e (c • τ) y = c • tangentField δ e τ y := by
  simp only [tangentField_def, real_inner_smul_right]
  module

theorem tangentField_zero (δ : ℝ) (e y : E) : tangentField δ e 0 y = 0 := by
  simp [tangentField_def]

/-- **Every tangent vector is a value of a field `T_τ`.** -/
theorem exists_tangentField_eq {δ : ℝ} (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {e x₀ : E} (he : ‖e‖ = 1)
    (hx₀ : ‖x₀‖ ≤ 1 / 4) {t : E} (ht : ⟪faceNormal δ e x₀, t⟫_ℝ = 0) :
    ∃ τ : E, ⟪τ, e⟫_ℝ = 0 ∧ tangentField δ e τ x₀ = t ∧ ‖τ‖ ≤ 3 * ‖t‖ := by
  have ha : |⟪x₀, e⟫_ℝ| ≤ 1 / 4 :=
    (abs_real_inner_le_norm x₀ e).trans (by rw [he, mul_one]; exact hx₀)
  have hδa : |δ * ⟪x₀, e⟫_ℝ| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_nonneg hδ]
    calc δ * |⟪x₀, e⟫_ℝ| ≤ 1 / 2 * (1 / 4) := mul_le_mul hδ2 ha (abs_nonneg _) (by norm_num)
      _ = 1 / 8 := by norm_num
  have hw : 7 / 8 ≤ 1 - δ * ⟪x₀, e⟫_ℝ := by linarith [(abs_le.1 hδa).2]
  have hw0 : 1 - δ * ⟪x₀, e⟫_ℝ ≠ 0 := by linarith
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have ht' : ⟪e, t⟫_ℝ = δ * ⟪x₀, t⟫_ℝ := by
    rw [faceNormal_def, inner_sub_left, real_inner_smul_left] at ht; linarith
  refine ⟨(1 - δ * ⟪x₀, e⟫_ℝ)⁻¹ • (t - ⟪t, e⟫_ℝ • e), ?_, ?_, ?_⟩
  · rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, hee]; ring
  · have hc : δ * ⟪x₀, (1 - δ * ⟪x₀, e⟫_ℝ)⁻¹ • (t - ⟪t, e⟫_ℝ • e)⟫_ℝ = ⟪t, e⟫_ℝ := by
      have ht'' : ⟪t, e⟫_ℝ = δ * ⟪x₀, t⟫_ℝ := by rw [real_inner_comm]; exact ht'
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, ht'']
      field_simp
    rw [tangentField_def, hc, smul_smul, mul_inv_cancel₀ hw0, one_smul, sub_add_cancel]
  · have h1 : ‖t - ⟪t, e⟫_ℝ • e‖ ≤ 2 * ‖t‖ := by
      have h2 : |⟪t, e⟫_ℝ| ≤ ‖t‖ := (abs_real_inner_le_norm t e).trans (by rw [he, mul_one])
      calc ‖t - ⟪t, e⟫_ℝ • e‖ ≤ ‖t‖ + ‖⟪t, e⟫_ℝ • e‖ := norm_sub_le _ _
        _ = ‖t‖ + |⟪t, e⟫_ℝ| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
        _ ≤ 2 * ‖t‖ := by linarith
    have hw1 : 0 < 1 - δ * ⟪x₀, e⟫_ℝ := by linarith
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw1]
    calc (1 - δ * ⟪x₀, e⟫_ℝ)⁻¹ * ‖t - ⟪t, e⟫_ℝ • e‖ ≤ (8 / 7) * (2 * ‖t‖) := by
          apply mul_le_mul _ h1 (norm_nonneg _) (by norm_num)
          rw [inv_le_comm₀ hw1 (by norm_num)]; linarith
      _ ≤ 3 * ‖t‖ := by nlinarith [norm_nonneg t]

/-- `‖T_τ(x₀)‖² = (1 - δ⟪x₀, e⟫)² |τ|² + δ² ⟪x₀, τ⟫²` for `τ ⊥ e`. -/
theorem norm_sq_tangentField {δ : ℝ} {e τ x₀ : E} (he : ‖e‖ = 1) (hτe : ⟪τ, e⟫_ℝ = 0) :
    ‖tangentField δ e τ x₀‖ ^ 2 =
      (1 - δ * ⟪x₀, e⟫_ℝ) ^ 2 * ‖τ‖ ^ 2 + δ ^ 2 * ⟪x₀, τ⟫_ℝ ^ 2 := by
  rw [tangentField_def, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, hτe, he, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
    sq_abs]
  ring

/-- The algebra of the tangential bounds. -/
theorem tangential_bounds {δ a b T μ : ℝ} (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) (ha : |a| ≤ 1 / 4)
    (hT : 0 ≤ T) (hb : b ^ 2 ≤ T / 16) (hμ : |μ * δ| ≤ 1 / 8) :
    ((1 - δ * a) ^ 2 * T + δ ^ 2 * b ^ 2) / 4 ≤
        (1 - δ * a) ^ 2 * T - μ * (δ * (1 - δ * a) * T + δ ^ 3 * b ^ 2 -
          δ ^ 2 * (1 - δ * a) * a * T) ∧
      (1 - δ * a) ^ 2 * T - μ * (δ * (1 - δ * a) * T + δ ^ 3 * b ^ 2 -
          δ ^ 2 * (1 - δ * a) * a * T) ≤ 2 * ((1 - δ * a) ^ 2 * T + δ ^ 2 * b ^ 2) := by
  set w := 1 - δ * a
  have hδa : |δ * a| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_nonneg hδ]
    calc δ * |a| ≤ 1 / 2 * (1 / 4) := mul_le_mul hδ2 ha (abs_nonneg _) (by norm_num)
      _ = 1 / 8 := by norm_num
  have hw1 : 7 / 8 ≤ w := by linarith [(abs_le.1 hδa).2]
  have hw2 : w ≤ 9 / 8 := by linarith [(abs_le.1 hδa).1]
  have hw2l : 49 / 64 ≤ w ^ 2 := by nlinarith
  have hw2u : w ^ 2 ≤ 81 / 64 := by nlinarith
  have hδwa : |δ * w * a| ≤ 9 / 64 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hδ, abs_of_nonneg (by linarith : (0 : ℝ) ≤ w)]
    calc δ * w * |a| ≤ 1 / 2 * (9 / 8) * (1 / 4) :=
          mul_le_mul (mul_le_mul hδ2 hw2 (by linarith) (by norm_num)) ha (abs_nonneg _)
            (by norm_num)
      _ = 9 / 64 := by norm_num
  have hδb : δ ^ 2 * b ^ 2 ≤ T / 64 := by
    have hδ2' : δ ^ 2 ≤ 1 / 4 := by nlinarith
    calc δ ^ 2 * b ^ 2 ≤ 1 / 4 * (T / 16) := mul_le_mul hδ2' hb (sq_nonneg _) (by norm_num)
      _ = T / 64 := by ring
  have hδb0 : 0 ≤ δ ^ 2 * b ^ 2 := by positivity
  set E2 := w * T + δ ^ 2 * b ^ 2 - δ * w * a * T
  have hX : w ^ 2 * T - μ * (δ * w * T + δ ^ 3 * b ^ 2 - δ ^ 2 * w * a * T) =
      w ^ 2 * T - (μ * δ) * E2 := by simp only [E2]; ring
  have h1 : δ * w * a * T ≤ 9 / 64 * T := mul_le_mul_of_nonneg_right (abs_le.1 hδwa).2 hT
  have h1' : -(9 / 64 * T) ≤ δ * w * a * T := by
    have := mul_le_mul_of_nonneg_right (abs_le.1 hδwa).1 hT; linarith
  have h2 : 7 / 8 * T ≤ w * T := mul_le_mul_of_nonneg_right hw1 hT
  have h3 : w * T ≤ 9 / 8 * T := mul_le_mul_of_nonneg_right hw2 hT
  have hE0 : 0 ≤ E2 := by simp only [E2]; linarith
  have hE1 : E2 ≤ 13 / 10 * T := by simp only [E2]; linarith
  have h4 : |μ * δ * E2| ≤ 1 / 8 * E2 := by
    rw [abs_mul, abs_of_nonneg hE0]; exact mul_le_mul_of_nonneg_right hμ hE0
  have h5 := abs_le.1 h4
  have h6 : 49 / 64 * T ≤ w ^ 2 * T := mul_le_mul_of_nonneg_right hw2l hT
  have h7 : w ^ 2 * T ≤ 81 / 64 * T := mul_le_mul_of_nonneg_right hw2u hT
  rw [hX]
  constructor <;> nlinarith [h5.1, h5.2]

namespace HalfDomainSetting

variable {δ k : ℝ} {e : EuclideanSpace ℝ (Fin n)} {Ω V : Set (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → ℝ}

/-- `∂_v φ = D²u[v, T_τ] + Du(DT_τ v) - Dq_τ v`. -/
theorem fderiv_tangentPhi_apply (h : HalfDomainSetting δ k e Ω V u) {x : E}
    (hx : x ∈ closure Ω) (τ v : E) :
    fderiv ℝ (tangentPhi δ e τ u) x v = ⟪hessian u x v, tangentField δ e τ x⟫_ℝ +
      fderiv ℝ u x (tangentFieldDeriv δ e τ v) -
        ((1 - δ * ⟪x, e⟫_ℝ) * ⟪τ, v⟫_ℝ - δ * ⟪x, τ⟫_ℝ * ⟪e, v⟫_ℝ) := by
  have hu := h.contDiffAt hx
  have hu3 : ContDiffAt ℝ 3 (fderiv ℝ u) x := hu.fderiv_right (m := 3) (by norm_num)
  have hF : DifferentiableAt ℝ (fun z => fderiv ℝ u z (tangentField δ e τ z)) x :=
    (hu3.clm_apply (contDiff_tangentField δ e τ).contDiffAt).differentiableAt (by norm_num)
  have hq := hasFDerivAt_tangentData δ e τ x
  have hTd := hasFDerivAt_tangentField δ e τ x
  have h1 := fderiv_fderiv_apply_field (hu3.differentiableAt (by norm_num))
    hTd.differentiableAt v
  have hφ : tangentPhi δ e τ u =
      fun z => fderiv ℝ u z (tangentField δ e τ z) - tangentData δ e τ z := rfl
  rw [hφ, fderiv_fun_sub hF hq.differentiableAt, sub_apply, h1, hTd.fderiv, hq.fderiv,
    hessian_inner]
  simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

/-- `∂_v φ(x₀) = 0` for `v ⊥ ν₀` at a face point `|x₀| < k`. -/
theorem fderiv_tangentPhi_eq_zero (h : HalfDomainSetting δ k e Ω V u) {x₀ : E}
    (hx₀k : ‖x₀‖ < k) (hx₀ : rhoDelta δ e x₀ = 0) {τ : E} (hτe : ⟪τ, e⟫_ℝ = 0) {v : E}
    (hv : ⟪faceNormal δ e x₀, v⟫_ℝ = 0) : fderiv ℝ (tangentPhi δ e τ u) x₀ v = 0 := by
  have hx₀c : x₀ ∈ closure Ω :=
    frontier_subset_closure (h.mem_frontier_of_rhoDelta_eq_zero hx₀k hx₀)
  have hν := norm_faceNormal h.norm_e hx₀
  refine fderiv_eq_zero_of_eq_zero_on_level (O := ball 0 k) isOpen_ball
    (by rwa [mem_ball, dist_zero_right]) (contDiff_rhoDelta δ e).contDiffAt
    ((h.contDiffAt_tangentPhi τ hx₀c).of_le (by norm_num)) ?_ ?_ ?_
  · intro h0
    have := congrArg (fun L : E →L[ℝ] ℝ => L (faceNormal δ e x₀)) h0
    simp only [fderiv_rhoDelta_apply, zero_apply, real_inner_self_eq_norm_sq, hν] at this
    norm_num at this
  · intro x hx hx0
    rw [mem_ball, dist_zero_right] at hx
    rw [hx₀] at hx0
    exact h.tangentPhi_eq_zero hx hx0 hτe
  · rw [fderiv_rhoDelta_apply, hv, neg_zero]

/-- **Tangential–tangential identity** at a face point, for `t = T_τ(x₀)`, `τ ⊥ e`. -/
theorem inner_hessian_tangentField_eq (h : HalfDomainSetting δ k e Ω V u) {x₀ : E}
    (hx₀k : ‖x₀‖ < k) (hx₀ : rhoDelta δ e x₀ = 0) {τ : E} (hτe : ⟪τ, e⟫_ℝ = 0) :
    ⟪hessian u x₀ (tangentField δ e τ x₀), tangentField δ e τ x₀⟫_ℝ =
      (1 - δ * ⟪x₀, e⟫_ℝ) ^ 2 * ‖τ‖ ^ 2 -
        (fderiv ℝ u x₀ (faceNormal δ e x₀) - fderiv ℝ (faceQuad e) x₀ (faceNormal δ e x₀)) *
          (δ * (1 - δ * ⟪x₀, e⟫_ℝ) * ‖τ‖ ^ 2 + δ ^ 3 * ⟪x₀, τ⟫_ℝ ^ 2 -
            δ ^ 2 * (1 - δ * ⟪x₀, e⟫_ℝ) * ⟪x₀, e⟫_ℝ * ‖τ‖ ^ 2) := by
  have hx₀c : x₀ ∈ closure Ω :=
    frontier_subset_closure (h.mem_frontier_of_rhoDelta_eq_zero hx₀k hx₀)
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h.norm_e]; norm_num
  have heτ : ⟪e, τ⟫_ℝ = 0 := by rw [real_inner_comm]; exact hτe
  have h0 := h.fderiv_tangentPhi_eq_zero hx₀k hx₀ hτe (v := tangentField δ e τ x₀)
    (by rw [real_inner_comm]; exact inner_tangentField_faceNormal h.norm_e hτe x₀)
  rw [h.fderiv_tangentPhi_apply hx₀c, h.fderiv_eq_faceQuad_add hx₀k hx₀] at h0
  generalize fderiv ℝ u x₀ (faceNormal δ e x₀) - fderiv ℝ (faceQuad e) x₀ (faceNormal δ e x₀) =
    μ at h0 ⊢
  set t := tangentField δ e τ x₀ with ht
  have het : ⟪e, t⟫_ℝ = δ * ⟪x₀, τ⟫_ℝ := by
    rw [ht, tangentField_def, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      heτ, hee]; ring
  have hτt : ⟪τ, t⟫_ℝ = (1 - δ * ⟪x₀, e⟫_ℝ) * ‖τ‖ ^ 2 := by
    rw [ht, tangentField_def, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hτe, real_inner_self_eq_norm_sq]; ring
  rw [tangentFieldDeriv_apply, het, hτt, fderiv_faceQuad_apply] at h0
  simp only [faceNormal_def, inner_add_right, inner_sub_left, real_inner_smul_right,
    real_inner_smul_left, hee, heτ] at h0
  linear_combination h0

/-- The Hessian is positive semidefinite on `Ω̄`. -/
theorem inner_hessian_nonneg_of_mem_closure (h : HalfDomainSetting δ k e Ω V u) {x : E}
    (hx : x ∈ closure Ω) (v : E) : 0 ≤ ⟪hessian u x v, v⟫_ℝ := by
  have hc : ContinuousAt (fun y => fderiv ℝ (fderiv ℝ u) y v v) x :=
    ((((h.contDiffAt hx).fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2)
      (by norm_num)).continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const
  have : (𝓝[Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  rw [hessian_inner]
  refine ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ω)))
    (eventually_nhdsWithin_of_forall fun y hy => ?_)
  rw [← hessian_inner]
  exact inner_hessian_nonneg_of_convexOn h.isOpen h.convexOn_Ω hy
    ((h.contDiffAt (subset_closure hy)).of_le (by norm_num)) v

/-- `det D²u = 1` on `Ω̄`. -/
theorem det_hessian_eq_one_of_mem_closure (h : HalfDomainSetting δ k e Ω V u) {x : E}
    (hx : x ∈ closure Ω) : (hessian u x).det = 1 := by
  have hc2 : ContinuousAt (fderiv ℝ (fderiv ℝ u)) x :=
    (((h.contDiffAt hx).fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2)
      (by norm_num)).continuousAt
  have hm : ContinuousAt (fun y => Matrix.of fun i j : Fin n =>
      ⟪hessian u y (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ) x := by
    simp only [hessian_inner]
    exact continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
      (hc2.clm_apply continuousAt_const).clm_apply continuousAt_const
  have hd : ContinuousAt (fun y => (hessian u y).det) x := by
    simp only [det_hessian_eq_det_matrix]
    exact (continuous_id.matrix_det.continuousAt).comp hm
  have : (𝓝[Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  refine tendsto_nhds_unique (hd.tendsto.mono_left (nhdsWithin_le_nhds (s := Ω))) ?_
  exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy =>
    (h.det_eq y hy).symm)

/-- **Mixed derivatives** of `u` at a face point (unit fields): `|D²u(x₀)[ν₀, T_τ(x₀)]| ≤ C_H`. -/
theorem abs_inner_hessian_normal_tangentField_le (h : HalfDomainSetting δ k e Ω V u)
    (hδ2 : δ ≤ 1 / 2) {x₀ : E} (hx₀ : rhoDelta δ e x₀ = 0) (hx₀k : ‖x₀‖ ≤ k / 4) {τ : E}
    (hτe : ⟪τ, e⟫_ℝ = 0) (hτ : ‖τ‖ ≤ 1) :
    |⟪hessian u x₀ (faceNormal δ e x₀), tangentField δ e τ x₀⟫_ℝ| ≤ hessMixConst n k := by
  have hk := h.k_pos
  have hk1 := h.k_le_one
  have hδ := h.delta_nonneg
  have hν := norm_faceNormal h.norm_e hx₀
  have hx₀k' : ‖x₀‖ < k := by linarith [norm_nonneg x₀]
  have hx₀c : x₀ ∈ closure Ω :=
    frontier_subset_closure (h.mem_frontier_of_rhoDelta_eq_zero hx₀k' hx₀)
  have hx₀1 : ‖x₀‖ ≤ 1 := by linarith
  have hφ := h.abs_fderiv_tangentPhi_le hδ2 hx₀ hx₀k hτe hτ
  rw [h.fderiv_tangentPhi_apply hx₀c] at hφ
  have hg := h.norm_gradient_le hδ2 hx₀c (by linarith)
  rw [norm_gradient_eq_norm_fderiv] at hg
  have hDT : |fderiv ℝ u x₀ (tangentFieldDeriv δ e τ (faceNormal δ e x₀))| ≤ lipConst n k := by
    have h1 := norm_tangentFieldDeriv_le hδ h.norm_e (τ := τ) (faceNormal δ e x₀)
    rw [hν, mul_one] at h1
    have h2 : 2 * δ * ‖τ‖ ≤ 1 := by
      calc 2 * δ * ‖τ‖ ≤ 2 * (1 / 2) * 1 :=
            mul_le_mul (by linarith) hτ (norm_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    calc |fderiv ℝ u x₀ (tangentFieldDeriv δ e τ (faceNormal δ e x₀))| =
          ‖fderiv ℝ u x₀ (tangentFieldDeriv δ e τ (faceNormal δ e x₀))‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ u x₀‖ * ‖tangentFieldDeriv δ e τ (faceNormal δ e x₀)‖ := le_opNorm _ _
      _ ≤ lipConst n k * 1 := mul_le_mul hg (h1.trans h2) (norm_nonneg _) h.lipConst_nonneg
      _ = lipConst n k := mul_one _
  have hDq : |(1 - δ * ⟪x₀, e⟫_ℝ) * ⟪τ, faceNormal δ e x₀⟫_ℝ -
      δ * ⟪x₀, τ⟫_ℝ * ⟪e, faceNormal δ e x₀⟫_ℝ| ≤ 2 := by
    have a1 := abs_one_sub_le hδ hδ2 h.norm_e hx₀1
    have a2 : |⟪τ, faceNormal δ e x₀⟫_ℝ| ≤ 1 :=
      (abs_real_inner_le_norm _ _).trans (by rw [hν, mul_one]; exact hτ)
    have a3 : |⟪x₀, τ⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm _ _).trans
      (by calc ‖x₀‖ * ‖τ‖ ≤ 1 * 1 := mul_le_mul hx₀1 hτ (norm_nonneg _) (by norm_num)
            _ = 1 := by norm_num)
    have a4 : |⟪e, faceNormal δ e x₀⟫_ℝ| ≤ 1 :=
      (abs_real_inner_le_norm _ _).trans (by rw [hν, h.norm_e]; norm_num)
    have b1 : |(1 - δ * ⟪x₀, e⟫_ℝ) * ⟪τ, faceNormal δ e x₀⟫_ℝ| ≤ 3 / 2 := by
      rw [abs_mul]
      calc |1 - δ * ⟪x₀, e⟫_ℝ| * |⟪τ, faceNormal δ e x₀⟫_ℝ| ≤ 3 / 2 * 1 :=
            mul_le_mul a1 a2 (abs_nonneg _) (by norm_num)
        _ = 3 / 2 := by norm_num
    have b2 : |δ * ⟪x₀, τ⟫_ℝ * ⟪e, faceNormal δ e x₀⟫_ℝ| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hδ]
      calc δ * |⟪x₀, τ⟫_ℝ| * |⟪e, faceNormal δ e x₀⟫_ℝ| ≤ 1 / 2 * 1 * 1 :=
            mul_le_mul (mul_le_mul hδ2 a3 (abs_nonneg _) (by norm_num)) a4 (abs_nonneg _)
              (by norm_num)
        _ = 1 / 2 := by norm_num
    rw [abs_le] at b1 b2 ⊢
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  rw [hessMixConst]
  rw [abs_le] at hφ hDT hDq ⊢
  constructor <;> linarith [hφ.1, hφ.2, hDT.1, hDT.2, hDq.1, hDq.2]

/-- **Mixed derivatives** in every tangent direction: `|D²u(x₀)[ν₀, t]| ≤ 3 C_H |t|`. -/
theorem abs_inner_hessian_normal_le (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2)
    {x₀ : E} (hx₀ : rhoDelta δ e x₀ = 0) (hx₀k : ‖x₀‖ ≤ k / 4) {t : E}
    (ht : ⟪faceNormal δ e x₀, t⟫_ℝ = 0) :
    |⟪hessian u x₀ (faceNormal δ e x₀), t⟫_ℝ| ≤ 3 * hessMixConst n k * ‖t‖ := by
  have hk := h.k_pos
  have hk1 := h.k_le_one
  obtain ⟨τ, hτe, hτt, hτn⟩ :=
    exists_tangentField_eq h.delta_nonneg hδ2 h.norm_e (by linarith : ‖x₀‖ ≤ 1 / 4) ht
  rcases eq_or_ne τ 0 with h0 | h0
  · subst h0
    rw [tangentField_zero] at hτt
    subst hτt
    simp
  · have hs : 0 < ‖τ‖ := norm_pos_iff.2 h0
    set τ' := ‖τ‖⁻¹ • τ with hτ'
    have hτ'n : ‖τ'‖ = 1 := by
      rw [hτ', norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hs.ne']
    have hτ'e : ⟪τ', e⟫_ℝ = 0 := by rw [hτ', real_inner_smul_left, hτe, mul_zero]
    have hττ : τ = ‖τ‖ • τ' := by
      rw [hτ', smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    have hC := h.abs_inner_hessian_normal_tangentField_le hδ2 hx₀ hx₀k hτ'e hτ'n.le
    have hTT : tangentField δ e τ x₀ = ‖τ‖ • tangentField δ e τ' x₀ := by
      conv_lhs => rw [hττ]
      exact tangentField_smul δ e τ' x₀ ‖τ‖
    have hval : ⟪hessian u x₀ (faceNormal δ e x₀), t⟫_ℝ =
        ‖τ‖ * ⟪hessian u x₀ (faceNormal δ e x₀), tangentField δ e τ' x₀⟫_ℝ := by
      rw [← hτt, hTT, real_inner_smul_right]
    rw [hval, abs_mul, abs_of_pos hs]
    have hC0 : 0 ≤ hessMixConst n k := (abs_nonneg _).trans hC
    calc ‖τ‖ * |⟪hessian u x₀ (faceNormal δ e x₀), tangentField δ e τ' x₀⟫_ℝ| ≤
          ‖τ‖ * hessMixConst n k := mul_le_mul_of_nonneg_left hC hs.le
      _ ≤ 3 * ‖t‖ * hessMixConst n k := mul_le_mul_of_nonneg_right hτn hC0
      _ = 3 * hessMixConst n k * ‖t‖ := by ring

/-- **Tangential–tangential bounds**: `|t|²/4 ≤ D²u(x₀)[t, t] ≤ 2|t|²` for `t ⊥ ν₀`, when
`δ ≤ δ₁ = 1/(8(C + 1))`. -/
theorem tangential_inner_hessian_bounds (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2)
    (hδs : δ ≤ deltaSmall n k) {x₀ : E} (hx₀ : rhoDelta δ e x₀ = 0) (hx₀k : ‖x₀‖ ≤ k / 4)
    {t : E} (ht : ⟪faceNormal δ e x₀, t⟫_ℝ = 0) :
    1 / 4 * ‖t‖ ^ 2 ≤ ⟪hessian u x₀ t, t⟫_ℝ ∧ ⟪hessian u x₀ t, t⟫_ℝ ≤ 2 * ‖t‖ ^ 2 := by
  have hk := h.k_pos
  have hk1 := h.k_le_one
  have hδ := h.delta_nonneg
  have hx₀k' : ‖x₀‖ < k := by linarith [norm_nonneg x₀]
  obtain ⟨τ, hτe, hτt, -⟩ :=
    exists_tangentField_eq hδ hδ2 h.norm_e (by linarith : ‖x₀‖ ≤ 1 / 4) ht
  subst hτt
  rw [h.inner_hessian_tangentField_eq hx₀k' hx₀ hτe, norm_sq_tangentField h.norm_e hτe]
  have hμ := h.abs_faceSlope_le hδ2 hx₀ hx₀k
  have hC := h.lipConst_nonneg (n := n)
  have hμδ : |(fderiv ℝ u x₀ (faceNormal δ e x₀) - fderiv ℝ (faceQuad e) x₀
      (faceNormal δ e x₀)) * δ| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_nonneg hδ]
    rw [deltaSmall] at hδs
    calc _ ≤ (lipConst n k + 1) * (1 / (8 * (lipConst n k + 1))) :=
          mul_le_mul hμ hδs hδ (by linarith)
      _ = 1 / 8 := by field_simp
  have ha : |⟪x₀, e⟫_ℝ| ≤ 1 / 4 :=
    (abs_real_inner_le_norm _ _).trans (by rw [h.norm_e, mul_one]; linarith)
  have hb : ⟪x₀, τ⟫_ℝ ^ 2 ≤ ‖τ‖ ^ 2 / 16 := by
    have h1 : |⟪x₀, τ⟫_ℝ| ≤ ‖τ‖ / 4 := (abs_real_inner_le_norm _ _).trans
      (by nlinarith [norm_nonneg τ, norm_nonneg x₀])
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    linarith
  obtain ⟨h1, h2⟩ := tangential_bounds hδ hδ2 ha (sq_nonneg ‖τ‖) hb hμδ
  constructor <;> linarith

/-- **[S] Prop. 6.1, Step 2: `|D²u| ≤ C` on the face.** At a face point `x₀`
(`ρ_δ(x₀) = 0`) with `|x₀| ≤ k/4`, if `0 ≤ δ ≤ min(1/2, δ₁(n, k))`, then
`D²u(x₀)[v, v] ≤ C(n, k) |v|²` for all `v` (and `D²u(x₀) ≥ 0`). -/
theorem inner_hessian_le (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2)
    (hδs : δ ≤ deltaSmall n k) {x₀ : E} (hx₀ : rhoDelta δ e x₀ = 0) (hx₀k : ‖x₀‖ ≤ k / 4)
    (v : E) : ⟪hessian u x₀ v, v⟫_ℝ ≤ hessConst n k * ‖v‖ ^ 2 := by
  have hn : n ≠ 0 := by
    rintro rfl
    have := h.norm_e
    rw [EuclideanSpace.norm_eq] at this
    simp at this
  have : NeZero n := ⟨hn⟩
  have hk := h.k_pos
  have hx₀k' : ‖x₀‖ < k := by linarith [norm_nonneg x₀]
  have hx₀c : x₀ ∈ closure Ω :=
    frontier_subset_closure (h.mem_frontier_of_rhoDelta_eq_zero hx₀k' hx₀)
  have hν := norm_faceNormal h.norm_e hx₀
  have hu2 : ContDiffAt ℝ 2 u x₀ := (h.contDiffAt hx₀c).of_le (by norm_num)
  have hsymm := hessian_inner_symm hu2
  have hpsd := h.inner_hessian_nonneg_of_mem_closure hx₀c
  have hTN : ∀ t, ⟪faceNormal δ e x₀, t⟫_ℝ = 0 →
      |⟪hessian u x₀ (faceNormal δ e x₀), t⟫_ℝ| ≤ 3 * hessMixConst n k * ‖t‖ :=
    fun t ht => h.abs_inner_hessian_normal_le hδ2 hx₀ hx₀k ht
  have hTl : ∀ t, ⟪faceNormal δ e x₀, t⟫_ℝ = 0 → 1 / 4 * ‖t‖ ^ 2 ≤ ⟪hessian u x₀ t, t⟫_ℝ :=
    fun t ht => (h.tangential_inner_hessian_bounds hδ2 hδs hx₀ hx₀k ht).1
  have hTu : ∀ t, ⟪faceNormal δ e x₀, t⟫_ℝ = 0 → ⟪hessian u x₀ t, t⟫_ℝ ≤ 2 * ‖t‖ ^ 2 :=
    fun t ht => (h.tangential_inner_hessian_bounds hδ2 hδs hx₀ hx₀k ht).2
  have hN := inner_normal_le_of_det hsymm hpsd hν (by norm_num : (0 : ℝ) < 1 / 4) hTl hTN
  rw [h.det_hessian_eq_one_of_mem_closure hx₀c] at hN
  have := inner_le_of_tangential_normal hsymm hpsd hν hTu hN v
  rw [hessConst, normalConst]
  exact this

end HalfDomainSetting

end MongeAmpere.HalfDomainPogorelov

end
