/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Smooth.Continuity.HolderAlgebra
public import MongeAmpere.Elliptic.LinearDirichlet.DomainExistence
public import MongeAmpere.Basic.Hessian
import MongeAmpere.Dirichlet.Smooth.InteriorRegularity.MongeAmpereBootstrap
import MongeAmpere.Elliptic.LinearDirichlet.HalfBallConstantCoefficients
import MongeAmpere.Elliptic.LinearDirichlet.OddReflection
import MongeAmpere.Viscosity.Stability
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# The linearized operator at a convex solution

Part of the openness step of the continuity method for (F7). For `w₀` `C⁴` on an open
`O ⊇ closure U`, convex on `closure U` with `det D²w₀ ≥ Λ₁ > 0` in `U`, the Hessian matrix
`d2Mat w₀` is positive definite on `closure U` uniformly (`μ`), and the coefficients of the
linearization of `det` at `D²w₀`, `cofCoeff w₀ x i j = adj(D²w₀ x)ⱼᵢ`, are symmetric, uniformly
elliptic and `C^α` on `closure U`: exactly the hypotheses of `exists_linear_dirichlet_domain`
(`Elliptic/LinearDirichlet/DomainExistence.lean`).

## Main results

* `d2Mat`, `det_fderiv_gradient_eq_det_d2Mat`, `sum_d2Mat_mul_mul`.
* `exists_cAlphaBound_closure_open`, `exists_hasC2AlphaBound_open_of_contDiffOn`: `C¹`
  (resp. `C³`) functions near the compact convex set `closure U` are `C^α` (resp. `C^{2,α}`).
* `adjugate_quad_pos`, `exists_quad_lower`.
* `exists_open_coeff`: the coefficient package used by the Newton iteration.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology MongeAmpere
open scoped InnerProductSpace ContDiff

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-! ### Regularity near a compact convex set -/

theorem le_rpow_mul_rpow_open {d D α : ℝ} (hd : 0 ≤ d) (hdD : d ≤ D) (hα : α ≤ 1) :
    d ≤ D ^ (1 - α) * d ^ α := by
  rcases hd.eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg (Real.rpow_nonneg (hd.trans hdD) _) (Real.rpow_nonneg le_rfl _)
  · calc d = d ^ (1 - α) * d ^ α := by rw [← Real.rpow_add h0, sub_add_cancel, Real.rpow_one]
      _ ≤ D ^ (1 - α) * d ^ α :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd hdD (by linarith))
          (Real.rpow_nonneg hd _)

/-- A `C¹` function near the compact convex set `closure U` is `C^α` on it. -/
theorem exists_cAlphaBound_closure_open {U : Set E} (hUb : Bornology.IsBounded U)
    (hUc : Convex ℝ U) {O : Set E} (hUO : closure U ⊆ O) {f : E → ℝ}
    (hf : ContDiffOn ℝ 1 f O) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    ∃ K, 0 ≤ K ∧ CAlphaBound (closure U) f α K := by
  have hK : IsCompact (closure U) := hUb.isCompact_closure
  obtain ⟨L, hL⟩ := (hf.mono hUO).exists_lipschitzOnWith one_ne_zero hUc.closure hK
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hf.continuousOn.mono hUO)
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.1 hUb.closure
  have h := CAlphaBound.of_lipschitz (s := closure U) (f := f) hα₀ hα₁ L.2
    (fun x hx => by rw [← Real.norm_eq_abs]; exact hM x hx)
    (fun x hx y hy => by rw [← Real.dist_eq]; exact hL.dist_le_mul x hx y hy)
    (fun x hx y hy => hD hx hy)
  exact ⟨max (max M (L * D ^ (1 - α))) 0, le_max_right _ _, h.mono (le_max_left _ _)⟩

/-- A `C³` function near the compact convex set `closure U` has a `C^{2,α}(U)` bound. -/
theorem exists_hasC2AlphaBound_open_of_contDiffOn {U : Set E} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) {O : Set E} (hO : IsOpen O)
    (hUO : closure U ⊆ O) {w : E → ℝ} (hw : ContDiffOn ℝ 3 w O) {α : ℝ} (hα₁ : α ≤ 1) :
    ∃ K, MongeAmpere.HasC2AlphaBound U w α K := by
  have hK : IsCompact (closure U) := hUb.isCompact_closure
  have hf1 : ContDiffOn ℝ 2 (fderiv ℝ w) O := hw.fderiv_of_isOpen hO (by norm_num)
  have hf2 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ w)) O := hf1.fderiv_of_isOpen hO (by norm_num)
  obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn (hw.continuousOn.mono hUO)
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn (hf1.continuousOn.mono hUO)
  obtain ⟨K3, hK3⟩ := (hf2.mono hUO).exists_lipschitzOnWith one_ne_zero hUc.closure hK
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.1 hUb.closure
  rcases U.eq_empty_or_nonempty with hU0 | ⟨x₀, hx₀⟩
  · exact ⟨0, hUo, by rw [hU0]; exact contDiffOn_empty,
      fun x hx => by rw [hU0] at hx; exact hx.elim⟩
  set C2 : ℝ := ‖fderiv ℝ (fderiv ℝ w) x₀‖ + K3 * D
  have hC2 : ∀ x ∈ closure U, ‖fderiv ℝ (fderiv ℝ w) x‖ ≤ C2 := fun x hx => by
    have h1 := hK3.dist_le_mul x hx x₀ (subset_closure hx₀)
    rw [dist_eq_norm] at h1
    have h3 := norm_le_insert' (fderiv ℝ (fderiv ℝ w) x) (fderiv ℝ (fderiv ℝ w) x₀)
    have h4 : (K3 : ℝ) * dist x x₀ ≤ K3 * D :=
      mul_le_mul_of_nonneg_left (hD hx (subset_closure hx₀)) K3.2
    simp only [C2]
    linarith
  refine ⟨max C0 (max C1 (max C2 ((K3 : ℝ) * D ^ (1 - α)))), hUo,
    (hw.mono (subset_closure.trans hUO)).of_le (by norm_num), fun x hx y hy => ?_⟩
  have hxK : x ∈ closure U := subset_closure hx
  have hyK : y ∈ closure U := subset_closure hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Real.norm_eq_abs _ ▸ hC0 x hxK).trans (le_max_left _ _)
  · exact (hC1 x hxK).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hC2 x hxK).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · have hlip : ‖fderiv ℝ (fderiv ℝ w) x - fderiv ℝ (fderiv ℝ w) y‖ ≤ K3 * dist x y := by
      have := hK3.dist_le_mul x hxK y hyK
      rwa [dist_eq_norm] at this
    have hd0 : 0 ≤ dist x y := dist_nonneg
    calc ‖fderiv ℝ (fderiv ℝ w) x - fderiv ℝ (fderiv ℝ w) y‖ ≤ K3 * dist x y := hlip
      _ ≤ K3 * (D ^ (1 - α) * dist x y ^ α) :=
          mul_le_mul_of_nonneg_left (le_rpow_mul_rpow_open hd0 (hD hxK hyK) hα₁) K3.2
      _ = (K3 * D ^ (1 - α)) * dist x y ^ α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
          (Real.rpow_nonneg hd0 _)

/-! ### The Hessian matrix -/

/-- The matrix of second derivatives `D²w x eᵢ eⱼ`. -/
@[expose] noncomputable def d2Mat (w : E → ℝ) (x : E) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => fderiv ℝ (fderiv ℝ w) x (stdE i) (stdE j)

theorem d2Mat_apply (w : E → ℝ) (x : E) (i j : Fin n) :
    d2Mat w x i j = fderiv ℝ (fderiv ℝ w) x (stdE i) (stdE j) := rfl

theorem det_fderiv_gradient_eq_det_d2Mat (w : E → ℝ) (x : E) :
    (fderiv ℝ (gradient w) x).det = (d2Mat w x).det := by
  rw [← det_hessian_def, det_hessian_eq_det_matrix, ← Matrix.det_transpose (d2Mat w x)]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.transpose_apply, d2Mat_apply, hessian_inner, stdE]

theorem sum_d2Mat_mul_mul (w : E → ℝ) (x ξ : E) :
    ∑ i, ∑ j, d2Mat w x i j * ξ i * ξ j = fderiv ℝ (fderiv ℝ w) x ξ ξ := by
  conv_rhs => rw [← sum_smul_stdE ξ]
  rw [bilin_sum_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [d2Mat_apply]; ring

/-- The entries of `d2Mat w` are `C¹` on `O` for `w ∈ C³(O)`. -/
theorem contDiffOn_d2Mat_apply {O : Set E} (hO : IsOpen O) {w : E → ℝ}
    (hw : ContDiffOn ℝ 3 w O) (i j : Fin n) : ContDiffOn ℝ 1 (fun x => d2Mat w x i j) O := by
  have hf2 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ w)) O :=
    ((hw.fderiv_of_isOpen hO (m := 2) (by norm_num)).fderiv_of_isOpen hO (by norm_num))
  exact (hf2.clm_apply contDiffOn_const).clm_apply contDiffOn_const

/-- The entries of the adjugate of a matrix field with `C¹` entries are `C¹`. -/
theorem contDiffOn_adjugate_apply {O : Set E} {A : E → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x => A x i j) O) (i j : Fin n) :
    ContDiffOn ℝ 1 (fun x => (A x).adjugate i j) O := by
  simp_rw [Matrix.adjugate_apply, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun k _ => ?_)
  by_cases h : σ k = j
  · simp only [Matrix.updateRow_apply, h, ite_true]; exact contDiffOn_const
  · simp only [Matrix.updateRow_apply, h, ite_false]; exact hA _ _

/-! ### Positivity -/

/-- The adjugate of a symmetric positive definite matrix is positive definite. -/
theorem adjugate_quad_pos {A : Matrix (Fin n) (Fin n) ℝ} (hsym : A.transpose = A)
    (hpos : ∀ ξ : E, ξ ≠ 0 → 0 < ∑ i, ∑ j, A i j * ξ i * ξ j) {ξ : E} (hξ : ξ ≠ 0) :
    0 < ∑ i, ∑ j, A.adjugate i j * ξ i * ξ j := by
  have hquad : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
      dotProduct (star v) (B.mulVec v) = ∑ i, ∑ j, B i j * v i * v j := by
    intro B v
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hA : A.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hsym]
    · rw [hquad]
      exact hpos (WithLp.toLp 2 v) (by simpa using hv)
  have hdet := hA.det_pos
  have hadj : A.adjugate = A.det • A⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ hdet.ne', one_smul]
  have hP : A.adjugate.PosDef := hadj ▸ hA.inv.smul hdet
  have h := (Matrix.posDef_iff_dotProduct_mulVec.1 hP).2 (x := WithLp.ofLp ξ)
    (by simpa using hξ)
  rw [hquad] at h
  exact h

/-- Uniform lower bound of a continuous field of positive definite quadratic forms on a compact
set. -/
theorem exists_quad_lower {K : Set E} (hK : IsCompact K) {A : E → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContinuousOn (fun x => A x i j) K)
    (hpos : ∀ x ∈ K, ∀ ξ : E, ξ ≠ 0 → 0 < ∑ i, ∑ j, A x i j * ξ i * ξ j) :
    ∃ μ > 0, ∀ x ∈ K, ∀ ξ : E, μ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A x i j * ξ i * ξ j := by
  set F : E × E → ℝ := fun p => ∑ i, ∑ j, A p.1 i j * p.2 i * p.2 j with hFdef
  have hKs : IsCompact (K ×ˢ sphere (0 : E) 1) := hK.prod (isCompact_sphere 0 1)
  have hcoord : ∀ i : Fin n, Continuous fun p : E × E => p.2 i := fun i =>
    (PiLp.continuous_apply 2 _ i).comp continuous_snd
  have hF : ContinuousOn F (K ×ˢ sphere 0 1) := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    exact (((hA i j).comp continuousOn_fst fun p (hp : p ∈ K ×ˢ sphere (0 : E) 1) => hp.1).mul
      (hcoord i).continuousOn).mul (hcoord j).continuousOn
  have hunit : ∀ ξ : E, ξ ≠ 0 → ‖ξ‖⁻¹ • ξ ∈ sphere (0 : E) 1 := fun ξ hξ => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hξ)]
  have hscale : ∀ x ξ, ξ ≠ 0 → F (x, ‖ξ‖⁻¹ • ξ) =
      (‖ξ‖ ^ 2)⁻¹ * ∑ i, ∑ j, A x i j * ξ i * ξ j := fun x ξ hξ => by
    simp only [hFdef, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← inv_pow]; ring
  rcases (K ×ˢ sphere (0 : E) 1).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x hx ξ => ?_⟩
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    · exfalso
      have : (x, ‖ξ‖⁻¹ • ξ) ∈ K ×ˢ sphere (0 : E) 1 := ⟨hx, hunit ξ hξ⟩
      rw [he] at this; exact this
  obtain ⟨p, hp, hmin⟩ := hKs.exists_isMinOn (f := F) hne hF
  have hp' : p.1 ∈ K ∧ p.2 ∈ sphere (0 : E) 1 := hp
  have hp0 : p.2 ≠ 0 := ne_zero_of_mem_unit_sphere ⟨p.2, hp'.2⟩
  refine ⟨F p, hpos p.1 hp'.1 p.2 hp0, fun x hx ξ => ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  have h1 : F p ≤ F (x, ‖ξ‖⁻¹ • ξ) := hmin ⟨hx, hunit ξ hξ⟩
  rw [hscale x ξ hξ] at h1
  have hn : 0 < ‖ξ‖ ^ 2 := by positivity
  rw [le_inv_mul_iff₀ hn] at h1
  linarith [h1]

/-! ### The coefficient package -/

/-- Coefficients of the linearization of `det` at `D²w₀ x`: `adj(D²w₀ x)ⱼᵢ`. -/
@[expose] noncomputable def cofCoeff (w : E → ℝ) (x : E) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (d2Mat w x).adjugate j i

theorem cofCoeff_apply (w : E → ℝ) (x : E) (i j : Fin n) :
    cofCoeff w x i j = (d2Mat w x).adjugate j i := rfl

/-- **Coefficient package for the openness step.** -/
theorem exists_open_coeff {U : Set E} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUc : Convex ℝ U) {O : Set E} (hO : IsOpen O) (hUO : closure U ⊆ O) {w₀ : E → ℝ}
    (hw₀ : ContDiffOn ℝ 4 w₀ O) (hconv : ConvexOn ℝ (closure U) w₀) {Λ₁ : ℝ} (hΛ₁ : 0 < Λ₁)
    (hdet : ∀ x ∈ U, Λ₁ ≤ (fderiv ℝ (gradient w₀) x).det) {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) :
    ∃ μ θ M₀ : ℝ, 0 < μ ∧ 0 < θ ∧ 0 ≤ M₀ ∧
      (∀ x ∈ closure U, ∀ ξ : E, μ * ‖ξ‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ w₀) x ξ ξ) ∧
      (∀ x ∈ closure U, (cofCoeff w₀ x).IsSymm) ∧
      (∀ x ∈ closure U, ∀ ξ : E, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, cofCoeff w₀ x i j * ξ i * ξ j) ∧
      (∀ i j, CAlphaBound (closure U) (fun x => cofCoeff w₀ x i j) α θ⁻¹) ∧
      (∀ i j, HolAlg U (fun x => d2Mat w₀ x i j) α M₀) := by
  have hK : IsCompact (closure U) := hUb.isCompact_closure
  have hw3 : ContDiffOn ℝ 3 w₀ O := hw₀.of_le (by norm_num)
  have hent : ∀ i j, ContDiffOn ℝ 1 (fun x => d2Mat w₀ x i j) O :=
    contDiffOn_d2Mat_apply hO hw3
  have hat : ∀ x ∈ O, ContDiffAt ℝ 2 w₀ x := fun x hx =>
    (hw₀.contDiffAt (hO.mem_nhds hx)).of_le (by norm_num)
  have hsymO : ∀ x ∈ O, (d2Mat w₀ x).transpose = d2Mat w₀ x := fun x hx => by
    ext i j
    simp only [Matrix.transpose_apply, d2Mat_apply]
    exact ((hat x hx).isSymmSndFDerivAt (by simp)).eq _ _
  -- the second derivative quadratic form is continuous on `closure U`
  have hf2 : ContinuousOn (fderiv ℝ (fderiv ℝ w₀)) O :=
    ((hw3.fderiv_of_isOpen hO (m := 2) (by norm_num)).fderiv_of_isOpen hO
      (m := 1) (by norm_num)).continuousOn
  have hquadc : ∀ ξ : E, ContinuousOn (fun x => fderiv ℝ (fderiv ℝ w₀) x ξ ξ) (closure U) :=
    fun ξ => ((hf2.clm_apply continuousOn_const).clm_apply continuousOn_const).mono hUO
  -- positive semidefinite on `closure U`
  have hpsd : ∀ x ∈ closure U, ∀ ξ : E, 0 ≤ fderiv ℝ (fderiv ℝ w₀) x ξ ξ := by
    intro x hx ξ
    refine le_on_closure (f := fun _ => (0 : ℝ)) (fun y hy => ?_) continuousOn_const
      (hquadc ξ) hx
    have := hessian_inner_nonneg_of_convexOn (hat y (hUO (subset_closure hy)))
      ⟨U, hUo.mem_nhds hy, hconv.subset subset_closure hUc⟩ ξ
    rwa [hessian_inner] at this
  -- determinant bound on `closure U`
  have hdetc : ContinuousOn (fun x => (d2Mat w₀ x).det) (closure U) := by
    have : ContinuousOn (fun x => d2Mat w₀ x) (closure U) :=
      continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ((hent i j).continuousOn.mono hUO)
    exact (continuous_id.matrix_det).comp_continuousOn this
  have hdetU : ∀ x ∈ closure U, Λ₁ ≤ (d2Mat w₀ x).det := fun x hx =>
    le_on_closure (f := fun _ => Λ₁) (fun y hy => by
      rw [← det_fderiv_gradient_eq_det_d2Mat]; exact hdet y hy) continuousOn_const hdetc hx
  -- positive definite on `closure U`
  have hpd : ∀ x ∈ closure U, ∀ ξ : E, ξ ≠ 0 → 0 < ∑ i, ∑ j, d2Mat w₀ x i j * ξ i * ξ j := by
    intro x hx ξ hξ
    rw [sum_d2Mat_mul_mul, ← hessian_inner]
    refine inner_pos_of_nonneg_of_det_ne_zero (fun u v => hessian_inner_symm (hat x (hUO hx)) u v)
      (fun η => by rw [hessian_inner]; exact hpsd x hx η) ?_ hξ
    rw [det_hessian_def, det_fderiv_gradient_eq_det_d2Mat]
    exact (hΛ₁.trans_le (hdetU x hx)).ne'
  obtain ⟨μ, hμ, hμb⟩ := exists_quad_lower hK (A := d2Mat w₀)
    (fun i j => (hent i j).continuousOn.mono hUO) hpd
  -- the cofactor coefficients
  have hcof : ∀ i j, ContDiffOn ℝ 1 (fun x => cofCoeff w₀ x i j) O := fun i j =>
    contDiffOn_adjugate_apply hent j i
  have hcofpd : ∀ x ∈ closure U, ∀ ξ : E, ξ ≠ 0 →
      0 < ∑ i, ∑ j, cofCoeff w₀ x i j * ξ i * ξ j := by
    intro x hx ξ hξ
    have h := adjugate_quad_pos (hsymO x (hUO hx)) (hpd x hx) hξ
    calc (0 : ℝ) < ∑ i, ∑ j, (d2Mat w₀ x).adjugate i j * ξ i * ξ j := h
      _ = ∑ j, ∑ i, (d2Mat w₀ x).adjugate i j * ξ i * ξ j := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
          rw [cofCoeff_apply]; ring
  obtain ⟨θ₁, hθ₁, hθ₁b⟩ := exists_quad_lower hK (A := cofCoeff w₀)
    (fun i j => (hcof i j).continuousOn.mono hUO) hcofpd
  choose Kc hKc0 hKc using fun i j =>
    exists_cAlphaBound_closure_open hUb hUc hUO (hcof i j) hα₀ hα₁
  choose Kd hKd0 hKd using fun i j =>
    exists_cAlphaBound_closure_open hUb hUc hUO (hent i j) hα₀ hα₁
  set Kmax := ∑ i, ∑ j, Kc i j with hKmax
  have hKle : ∀ i j, Kc i j ≤ Kmax := fun i j => by
    have h1 : Kc i j ≤ ∑ j', Kc i j' :=
      Finset.single_le_sum (f := fun j' => Kc i j') (fun j' _ => hKc0 i j') (Finset.mem_univ j)
    have h2 : ∑ j', Kc i j' ≤ Kmax :=
      Finset.single_le_sum (f := fun i' => ∑ j', Kc i' j')
        (fun i' _ => Finset.sum_nonneg fun j' _ => hKc0 i' j') (Finset.mem_univ i)
    linarith
  have hKmax0 : 0 ≤ Kmax := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hKc0 i j
  set θ := min θ₁ (Kmax + 1)⁻¹ with hθdef
  have hθ : 0 < θ := lt_min hθ₁ (by positivity)
  have hθinv : Kmax + 1 ≤ θ⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hθ]; exact min_le_right _ _
  set Md := ∑ i, ∑ j, Kd i j with hMd
  have hMdle : ∀ i j, Kd i j ≤ Md := fun i j => by
    have h1 : Kd i j ≤ ∑ j', Kd i j' :=
      Finset.single_le_sum (f := fun j' => Kd i j') (fun j' _ => hKd0 i j') (Finset.mem_univ j)
    have h2 : ∑ j', Kd i j' ≤ Md :=
      Finset.single_le_sum (f := fun i' => ∑ j', Kd i' j')
        (fun i' _ => Finset.sum_nonneg fun j' _ => hKd0 i' j') (Finset.mem_univ i)
    linarith
  have hMd0 : 0 ≤ Md := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hKd0 i j
  refine ⟨μ, θ, 2 * Md, hμ, hθ, by positivity, fun x hx ξ => ?_, fun x hx => ?_,
    fun x hx ξ => ?_, fun i j => ?_, fun i j => ?_⟩
  · rw [← sum_d2Mat_mul_mul]; exact hμb x hx ξ
  · rw [Matrix.IsSymm]
    ext i j
    simp only [Matrix.transpose_apply, cofCoeff_apply]
    have h := congrArg (fun M => M i j) (Matrix.adjugate_transpose (d2Mat w₀ x))
    simp only [Matrix.transpose_apply] at h
    rw [h, hsymO x (hUO hx)]
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hθ₁b x hx ξ)
  · exact (hKc i j).mono ((hKle i j).trans (by linarith))
  · exact ((HolAlg.of_cAlphaBound (((hKd i j).mono (hMdle i j)).mono_set subset_closure)
      hMd0))

end MongeAmpere

end
