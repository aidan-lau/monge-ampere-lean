/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Smooth.InteriorRegularity.LinearBootstrap
public import MongeAmpere.Dirichlet.Smooth.InteriorRegularity.AveragedInverse
public import MongeAmpere.Basic.Hessian
import MongeAmpere.Viscosity.Stability
import MongeAmpere.Elliptic.EvansKrylov.AleksandrovBakelmanPucci
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.BoundaryAuxiliary
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Interior `C^∞` regularity of `C^{2,α}` convex solutions of `det D²v = f`

The interior regularity step of the proof of (F7).
Let `U` be open, `f ∈ C^∞(U)`, `f > 0`, and let `v` be convex on `U`, `C^{2,α}` near every point
of `U` (`0 < α < 1`), with `det D²v = f` in `U`. Then `v ∈ C^∞(U)`.

Route. Write `g = log f` and `H(x) = D²v(x)` (positive definite: convexity and `det H = f > 0`).
For `s > 0` the difference quotient `dq v e s` solves
`∑ a^s_ij D_ij (dq v e s) = dq g e s` with `a^s(x) = ∫₀¹ (H(x) + σ (H(x + s e) - H(x)))⁻¹ dσ`
(`regCoeff_sum_mul_eq`), uniformly elliptic with uniformly `C^α` coefficients near each point;
`exists_dir_of_dq` gives `∂_e v ∈ C^{2,α}_loc(U)` and, in the limit `s → 0`,
`∑ (H⁻¹)_ij D_ij ∂_e v = ∂_e g`. The coefficients `H⁻¹ = adj(H) / f` lie in `C^{k,α}_loc` when
`v ∈ C^{k+2,α}_loc`, so the linear bootstrap `holLoc_of_linear` gives `v ∈ C^{k+2,α}_loc` for all
`k`.

## Main results

* `inner_pos_of_nonneg_of_det_ne_zero`, `inner_ringInverse_eq_adjugate`, `HolLoc.det`.
* `fderiv_hasC2AlphaBound_of_det_hessian_eq`: the first derivative.
* `contDiffOn_of_det_hessian_eq`: interior `C^∞` regularity.
* `contDiffOn_of_hasC2AlphaBound_of_det_hessian_eq`: the same with one global `C^{2,α}(U)`
  bound.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology MongeAmpere
open scoped InnerProductSpace ContDiff

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-! ### Linear algebra -/

/-- A symmetric positive semidefinite operator with nonzero determinant is positive definite. -/
theorem inner_pos_of_nonneg_of_det_ne_zero {H : (E n) →L[ℝ] (E n)}
    (hsym : ∀ u w, ⟪H u, w⟫_ℝ = ⟪u, H w⟫_ℝ) (hnn : ∀ ξ, 0 ≤ ⟪H ξ, ξ⟫_ℝ) (hdet : H.det ≠ 0)
    {ξ : E n} (hξ : ξ ≠ 0) : 0 < ⟪H ξ, ξ⟫_ℝ := by
  refine lt_of_le_of_ne (hnn ξ) fun h0 => hξ ?_
  set w := H ξ with hw
  set a := ⟪w, w⟫_ℝ with ha
  set c := ⟪H w, w⟫_ℝ with hc
  have hc0 : 0 ≤ c := hnn w
  have hq : ∀ t : ℝ, ⟪H (ξ + t • w), ξ + t • w⟫_ℝ = 2 * t * a + t ^ 2 * c := fun t => by
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real]
    rw [← h0, hsym w ξ, ← hw]
    ring
  have h1 := hnn (ξ + (-a / (c + 1)) • w)
  rw [hq] at h1
  have hc1 : 0 < c + 1 := by linarith
  have h2 : 0 ≤ -(a ^ 2 * (c + 2)) := by
    have : 2 * (-a / (c + 1)) * a + (-a / (c + 1)) ^ 2 * c =
        -(a ^ 2 * (c + 2)) / (c + 1) ^ 2 := by field_simp; ring
    rw [this] at h1
    exact (div_nonneg_iff.1 h1).elim (fun h => h.1) fun h => by
      exfalso; have := h.2; nlinarith [sq_pos_of_pos hc1]
  have ha0 : a = 0 := by
    have : a ^ 2 * (c + 2) ≤ 0 := by linarith
    have h3 : a ^ 2 ≤ 0 := by nlinarith [sq_nonneg a]
    nlinarith [sq_nonneg a]
  have hw0 : w = 0 := by rw [ha] at ha0; exact inner_self_eq_zero.1 ha0
  obtain ⟨B, hBH, -⟩ := exists_mul_eq_one_of_det_ne_zero hdet
  have : B (H ξ) = ξ := by simpa using congrArg (fun T : (E n) →L[ℝ] (E n) => T ξ) hBH
  rw [← this, ← hw, hw0, map_zero]

/-- The matrix of an operator in the standard basis, `M k l = ⟪A e_l, e_k⟫`. -/
noncomputable def opMat (A : (E n) →L[ℝ] (E n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l => ⟪A (EuclideanSpace.single l 1), EuclideanSpace.single k 1⟫_ℝ

theorem opMat_eq_toMatrix (A : (E n) →L[ℝ] (E n)) :
    opMat A = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (A : (E n) →ₗ[ℝ] (E n)) := by
  ext k l
  simp [opMat, LinearMap.toMatrix_apply, EuclideanSpace.inner_single_right]

theorem det_opMat (A : (E n) →L[ℝ] (E n)) : (opMat A).det = A.det := by
  rw [opMat_eq_toMatrix, LinearMap.det_toMatrix]

/-- Entries of the inverse through the adjugate:
`⟪A⁻¹ e_i, e_j⟫ = (det A)⁻¹ adj(M_A)_ji`. -/
theorem inner_ringInverse_eq_adjugate {A : (E n) →L[ℝ] (E n)} (hdet : A.det ≠ 0) (i j : Fin n) :
    ⟪Ring.inverse A (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
      A.det⁻¹ * (opMat A).adjugate j i := by
  obtain ⟨B, hBA, hAB⟩ := exists_mul_eq_one_of_det_ne_zero hdet
  rw [ring_inverse_eq hBA hAB]
  have hmul : opMat B * opMat A = 1 := by
    rw [opMat_eq_toMatrix, opMat_eq_toMatrix, ← LinearMap.toMatrix_mul,
      ← ContinuousLinearMap.toLinearMap_mul, hBA, ContinuousLinearMap.toLinearMap_one,
      LinearMap.toMatrix_one]
  have hinv : (opMat A)⁻¹ = opMat B := Matrix.inv_eq_left_inv hmul
  have h1 : ⟪B (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = opMat B j i := by
    simp [opMat]
  rw [h1, ← hinv, Matrix.inv_def, det_opMat, Matrix.smul_apply, smul_eq_mul,
    Ring.inverse_eq_inv']

/-! ### Hölder classes of determinants -/

variable {U : Set (E n)} {α : ℝ}

theorem HolLoc.det (hU : IsOpen U) (hα₀ : 0 < α) (hα₁ : α ≤ 1) {k : ℕ}
    {M : (E n) → Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i j, HolLoc U α k (fun x => M x i j)) :
    HolLoc U α k (fun x => (M x).det) := by
  have h : ∀ σ : Equiv.Perm (Fin n), HolLoc U α k
      (fun x => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M x (σ i) i) := fun σ =>
    (HolLoc.prod hU hα₀ hα₁ _ fun i _ => hM (σ i) i).const_mul hU hα₀ hα₁ _
  refine (HolLoc.sum hU Finset.univ fun σ _ => h σ).congr' fun x => ?_
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]

theorem HolLoc.adjugate (hU : IsOpen U) (hα₀ : 0 < α) (hα₁ : α ≤ 1) {k : ℕ}
    {M : (E n) → Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i j, HolLoc U α k (fun x => M x i j))
    (i j : Fin n) : HolLoc U α k (fun x => (M x).adjugate i j) := by
  classical
  have h := HolLoc.det hU hα₀ hα₁ (M := fun x => (M x).updateRow j (Pi.single i 1))
    fun k' l => by
      by_cases hk : k' = j
      · subst hk
        exact (HolLoc.const ((Pi.single i (1 : ℝ) : Fin n → ℝ) l)).congr' fun x => by simp
      · exact (hM k' l).congr' fun x => by simp [Matrix.updateRow_apply, hk]
  exact h.congr' fun x => (Matrix.adjugate_apply _ _ _).symm

/-! ### The first derivative of a solution -/

theorem isEllipticOp_of_sum_bounds {H : (E n) →L[ℝ] (E n)} {θ : ℝ}
    (hsym : ∀ u w, ⟪H u, w⟫_ℝ = ⟪u, H w⟫_ℝ)
    (hb : ∀ ξ : E n, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, ⟪H (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ * ξ i * ξ j ∧
      ∑ i, ∑ j, ⟪H (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ * ξ i * ξ j ≤
        θ⁻¹ * ‖ξ‖ ^ 2) : IsEllipticOp θ H :=
  ⟨hsym, fun ξ => by rw [← sum_inner_single_mul_mul]; exact hb ξ⟩

theorem div_rpow_le_of_le {a d K α : ℝ} (hK : 0 ≤ K) (h : a ≤ K * d ^ α) (hd : 0 ≤ d) :
    a / d ^ α ≤ K := by
  rcases (Real.rpow_nonneg hd α).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; exact hK
  · rw [div_le_iff₀ hpos]; exact h

/-- **First derivative.** Near `x₀ ∈ U`, `∂_e v ∈ C^{2,α}`, and at `x₀`
`∑ (D²v)⁻¹_ij D_ij ∂_e v = ∂_e log f`. -/
theorem fderiv_hasC2AlphaBound_of_det_hessian_eq [NeZero n] (hU : IsOpen U) (hα₀ : 0 < α)
    (hα₁ : α < 1) {v g : (E n) → ℝ}
    (hv : HolLoc U α 2 v) (hpd : ∀ x ∈ U, ∀ ξ : E n, ξ ≠ 0 → 0 < ⟪hessian v x ξ, ξ⟫_ℝ)
    (hg : HolLoc U α 1 g) (hdet : ∀ x ∈ U, Real.log (hessian v x).det = g x) (e : E n)
    {x₀ : E n} (hx₀ : x₀ ∈ U) :
    (∃ r > 0, ∃ C, MongeAmpere.HasC2AlphaBound (ball x₀ r) (fun x => fderiv ℝ v x e) α C) ∧
      ∑ i, ∑ j, ⟪Ring.inverse (hessian v x₀) (stdE i), stdE j⟫_ℝ *
        fderiv ℝ (fderiv ℝ (fun x => fderiv ℝ v x e)) x₀ (stdE i) (stdE j) =
        fderiv ℝ g x₀ e := by
  have hα₁' : α ≤ 1 := hα₁.le
  have hc2 : ContDiffOn ℝ 2 v U := hv.contDiffOn hU hα₀
  have hc2at : ∀ x ∈ U, ContDiffAt ℝ 2 v x := fun x hx => hc2.contDiffAt (hU.mem_nhds hx)
  have hHc : ContinuousAt (hessian v) x₀ := MongeAmpere.continuousAt_hessian_of_contDiffAt
      (hc2at x₀ hx₀)
  -- uniform ellipticity of the Hessian near `x₀`
  have hca : ∀ i j, ContinuousAt (fun x => ⟪hessian v x (stdE i), stdE j⟫_ℝ) x₀ := fun i j =>
    ((hHc.clm_apply continuousAt_const).inner continuousAt_const)
  obtain ⟨θ, hθ, hell⟩ := exists_elliptic_near (a := fun x i j => ⟪hessian v x (stdE i), stdE j⟫_ℝ)
    hca fun ξ hξ => by
      simp only
      rw [sum_inner_single_mul_mul]; exact hpd x₀ hx₀ ξ hξ
  have hellU : ∀ᶠ y in 𝓝 x₀, IsEllipticOp θ (hessian v y) := by
    filter_upwards [hell, hU.mem_nhds hx₀] with y hy hyU
    exact isEllipticOp_of_sum_bounds (hessian_inner_symm (hc2at y hyU)) hy
  obtain ⟨R, ⟨⟨⟨⟨⟨hRU, ⟨Cv, hCv⟩⟩, hellR⟩, ⟨Kg, hKg⟩⟩, hR1⟩, hR0⟩⟩ :=
    ((((((eventually_ball_subset_of_isOpen hU hx₀).and
    (hv.eventually_hasC2AlphaBound hU hα₀ hα₁' hx₀)).and
      (eventually_ball_of_eventually hellU)).and (hg.2 e x₀ hx₀)).and
      (Ioo_mem_nhdsGT one_pos)).and eventually_pos).exists
  have hCv0 : 0 ≤ Cv := (abs_nonneg _).trans (hCv.2.2 x₀ (mem_ball_self hR0) x₀
    (mem_ball_self hR0)).1
  have hdv : ∀ y ∈ ball x₀ R, DifferentiableAt ℝ v y := fun y hy => hv.1 y (hRU hy)
  have hdg : ∀ y ∈ ball x₀ R, DifferentiableAt ℝ g y := fun y hy => hg.1 y (hRU hy)
  set r : ℝ := R / 2 with hr
  set s₀ : ℝ := R / (8 * (‖e‖ + 1)) with hs₀
  have hs₀0 : 0 < s₀ := by positivity
  have hse : ∀ s ∈ Ioo 0 s₀, 3 / 4 * r + s * ‖e‖ ≤ R := fun s hs => by
    have h1 : s * ‖e‖ ≤ s₀ * (‖e‖ + 1) :=
      mul_le_mul hs.2.le (by linarith) (norm_nonneg _) hs₀0.le
    have h2 : s₀ * (‖e‖ + 1) = R / 8 := by
      rw [hs₀]; field_simp
    rw [hr]; linarith
  have hmem : ∀ s ∈ Ioo 0 s₀, ∀ x ∈ ball x₀ (3 / 4 * r), x + s • e ∈ ball x₀ R :=
    fun s hs x hx => mem_ball_of_dir hx (right_mem_Icc.2 hs.1.le) (hse s hs)
  have hsub : ball x₀ (3 / 4 * r) ⊆ ball x₀ R := ball_subset_ball (by rw [hr]; linarith)
  -- coefficients
  set A : ℝ → (E n) → Matrix (Fin n) (Fin n) ℝ :=
    fun s x => regCoeff (hessian v x) (hessian v (x + s • e)) with hA
  set Θ : ℝ := θ⁻¹ + θ⁻¹ * θ⁻¹ * (2 * Cv) with hΘ
  have hΘ0 : 0 < Θ := by positivity
  set θ' : ℝ := min θ Θ⁻¹ with hθ'
  have hθ'0 : 0 < θ' := lt_min hθ (by positivity)
  have hθ'inv : θ⁻¹ ≤ θ'⁻¹ ∧ Θ ≤ θ'⁻¹ := by
    constructor
    · exact inv_anti₀ hθ'0 (min_le_left _ _)
    · rw [le_inv_comm₀ hΘ0 hθ'0]; exact min_le_right _ _
  have hnormH : ∀ y ∈ ball x₀ R, ∀ z ∈ ball x₀ R,
      ‖hessian v y - hessian v z‖ ≤ Cv * dist y z ^ α := fun y hy z hz => by
    rw [norm_hessian_sub]; exact (hCv.2.2 y hy z hz).2.2.2
  -- the equation of the difference quotients
  have heqdq : ∀ s ∈ Ioo 0 s₀, ∀ x ∈ ball x₀ (3 / 4 * r),
      ∑ i, ∑ j, A s x i j * fderiv ℝ (fderiv ℝ (dq v e s)) x (stdE i) (stdE j) =
        dq g e s x := by
    intro s hs x hx
    have hxR := hsub hx
    have hxs := hmem s hs x hx
    have key := regCoeff_sum_mul_eq (hellR x hxR) (hellR _ hxs) hθ
    rw [hdet _ (hRU hxs), hdet _ (hRU hxR)] at key
    rw [fderiv_fderiv_dq hs.1 (hse s hs) hCv.2.1 hx, dq, ← key, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [inner_sub_left, hessian_inner, smul_apply,
      sub_apply, smul_eq_mul, hA]
    ring
  -- the difference-quotient step
  have hr0 : 0 < r := by positivity
  obtain ⟨⟨C', hC'⟩, σ, hσmem, hσlim, hconv⟩ := exists_dir_of_dq (u := v) (e := e) (x₀ := x₀)
    (a := A) (F := fun s => dq g e s) (M := Cv * ‖e‖) (Ff := Kg) hα₀ hα₁ hθ'0 hr0
    (by rw [hr]; linarith) hs₀0 (fun y hy => hdv y (ball_subset_ball (by rw [hr]; linarith) hy))
    (fun s hs x hx => regCoeff_isSymm (hellR x (hsub hx)) (hellR _ (hmem s hs x hx)) hθ)
    (fun s hs x hx ξ => by
      obtain ⟨h1, h2⟩ := regCoeff_elliptic (hellR x (hsub hx)) (hellR _ (hmem s hs x hx)) hθ ξ
      have hξ := sq_nonneg ‖ξ‖
      constructor
      · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hξ) h1
      · exact h2.trans (mul_le_mul_of_nonneg_right hθ'inv.1 hξ))
    (fun s hs i j x hx y hy z hz => by
      have h1 := abs_regCoeff_le (hellR x (hsub hx)) (hellR _ (hmem s hs x hx)) hθ i j
      have h2 := abs_regCoeff_sub_le (hellR y (hsub hy)) (hellR _ (hmem s hs y hy))
        (hellR z (hsub hz)) (hellR _ (hmem s hs z hz)) hθ i j
      have h3 := hnormH y (hsub hy) z (hsub hz)
      have h4 := hnormH _ (hmem s hs y hy) _ (hmem s hs z hz)
      rw [show dist (y + s • e) (z + s • e) = dist y z by
        rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub]] at h4
      have h5 : |A s y i j - A s z i j| ≤ θ⁻¹ * θ⁻¹ * (2 * Cv) * dist y z ^ α := by
        refine h2.trans ?_
        have : θ⁻¹ * θ⁻¹ * (‖hessian v y - hessian v z‖ +
            ‖hessian v (y + s • e) - hessian v (z + s • e)‖) ≤
            θ⁻¹ * θ⁻¹ * (Cv * dist y z ^ α + Cv * dist y z ^ α) :=
          mul_le_mul_of_nonneg_left (add_le_add h3 h4) (by positivity)
        linarith
      have h6 := div_rpow_le_of_le (by positivity) h5 dist_nonneg
      linarith [hθ'inv.2])
    (fun s hs t ht => ⟨_, hasC2AlphaBound_dq hs.1 (by linarith [hse s hs]) hCv⟩)
    heqdq
    (fun s hs p hp q hq => by
      have := (cAlphaBound_dq hs.1 (hse s hs) hdg hKg p hp q hq).2
      rwa [dist_eq_norm] at this)
    (hKg.nonneg (mem_ball_self hR0))
    (fun s hs x hx => abs_dq_le hs.1 (hse s hs) hdv (fun y hy => by
      have := (hCv.2.2 y hy y hy).2.1
      calc |fderiv ℝ v y e| ≤ ‖fderiv ℝ v y‖ * ‖e‖ := by
            rw [← Real.norm_eq_abs]; exact (fderiv ℝ v y).le_opNorm e
        _ ≤ Cv * ‖e‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)) hx)
  refine ⟨⟨r / 4, by positivity, C', hC'⟩, ?_⟩
  -- the limit at `x₀`
  have hx₀b : x₀ ∈ ball x₀ (3 / 4 * r) := mem_ball_self (by positivity)
  have hσ0 : ∀ k, σ k ≠ 0 := fun k => (hσmem k).1.ne'
  have hpt : Tendsto (fun k => x₀ + σ k • e) atTop (𝓝 x₀) := by
    have := (hσlim.smul_const e).const_add x₀
    simpa using this
  have hAlim : ∀ i j, Tendsto (fun k => A (σ k) x₀ i j) atTop
      (𝓝 ⟪Ring.inverse (hessian v x₀) (stdE i), stdE j⟫_ℝ) := by
    intro i j
    rw [← regCoeff_self]
    have hH : Tendsto (fun k => ‖hessian v (x₀ + σ k • e) - hessian v x₀‖) atTop (𝓝 0) := by
      have := ((hHc.tendsto.comp hpt).sub_const (hessian v x₀)).norm
      simpa using this
    have hb : ∀ k, |A (σ k) x₀ i j - regCoeff (hessian v x₀) (hessian v x₀) i j| ≤
        θ⁻¹ * θ⁻¹ * (‖hessian v x₀ - hessian v x₀‖ +
          ‖hessian v (x₀ + σ k • e) - hessian v x₀‖) := fun k =>
      abs_regCoeff_sub_le (hellR x₀ (hsub hx₀b)) (hellR _ (hmem _ (hσmem k) x₀ hx₀b))
        (hellR x₀ (hsub hx₀b)) (hellR x₀ (hsub hx₀b)) hθ i j
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => (Real.norm_eq_abs _).trans_le (hb k)) ?_
    simpa using hH.const_mul (θ⁻¹ * θ⁻¹)
  have hlhs : Tendsto (fun k => ∑ i, ∑ j, A (σ k) x₀ i j *
      fderiv ℝ (fderiv ℝ (dq v e (σ k))) x₀ (stdE i) (stdE j)) atTop
      (𝓝 (∑ i, ∑ j, ⟪Ring.inverse (hessian v x₀) (stdE i), stdE j⟫_ℝ *
        fderiv ℝ (fderiv ℝ (fun x => fderiv ℝ v x e)) x₀ (stdE i) (stdE j))) := by
    have h2 := hconv x₀ (mem_ball_self (by positivity))
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    refine (hAlim i j).mul ?_
    have hev : Continuous fun B : (E n) →L[ℝ] (E n) →L[ℝ] ℝ => B (stdE i) (stdE j) := by
      fun_prop
    exact (hev.tendsto _).comp h2
  have heqk : ∀ k, ∑ i, ∑ j, A (σ k) x₀ i j *
      fderiv ℝ (fderiv ℝ (dq v e (σ k))) x₀ (stdE i) (stdE j) = dq g e (σ k) x₀ := fun k =>
    heqdq _ (hσmem k) x₀ hx₀b
  simp_rw [heqk] at hlhs
  exact tendsto_nhds_unique hlhs (tendsto_dq (hg.1 x₀ hx₀) hσlim hσ0)

/-! ### Interior `C^∞` regularity -/

/-- **Interior regularity.** A convex solution of `det D²v = f` in an open set `U`, `C^{2,α}`
near every point (`0 < α < 1`), with `f ∈ C^∞(U)` positive, is `C^∞` in `U`. -/
theorem contDiffOn_of_det_hessian_eq [NeZero n] (hU : IsOpen U) {f v : (E n) → ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hf : ContDiffOn ℝ ∞ f U) (hfpos : ∀ x ∈ U, 0 < f x)
    (hv : ∀ x ∈ U, ∃ r > 0, ∃ C, MongeAmpere.HasC2AlphaBound (ball x r) v α C)
    (hconv : ConvexOn ℝ U v) (hdet : ∀ x ∈ U, (fderiv ℝ (gradient v) x).det = f x) :
    ContDiffOn ℝ ∞ v U := by
  have hα₁' : α ≤ 1 := hα₁.le
  have hv2 : HolLoc U α 2 v := holLoc_two_of_local hv
  have hc2 : ContDiffOn ℝ 2 v U := hv2.contDiffOn hU hα₀
  have hc2at : ∀ x ∈ U, ContDiffAt ℝ 2 v x := fun x hx => hc2.contDiffAt (hU.mem_nhds hx)
  have hsym : ∀ x ∈ U, ∀ u w : E n, ⟪hessian v x u, w⟫_ℝ = ⟪u, hessian v x w⟫_ℝ :=
    fun x hx => hessian_inner_symm (hc2at x hx)
  have hdetne : ∀ x ∈ U, (hessian v x).det ≠ 0 := fun x hx => by
    rw [hessian_def, hdet x hx]; exact (hfpos x hx).ne'
  have hpd : ∀ x ∈ U, ∀ ξ : E n, ξ ≠ 0 → 0 < ⟪hessian v x ξ, ξ⟫_ℝ := fun x hx ξ hξ =>
    inner_pos_of_nonneg_of_det_ne_zero (hsym x hx)
      (hessian_inner_nonneg_of_convexOn (hc2at x hx) ⟨U, hU.mem_nhds hx, hconv⟩)
      (hdetne x hx) hξ
  -- `g = log f`
  set g : (E n) → ℝ := fun x => Real.log (f x) with hg_def
  have hgs : ContDiffOn ℝ ∞ g U := hf.log fun x hx => (hfpos x hx).ne'
  have hg : ∀ k, HolLoc U α k g := HolLoc.of_contDiffOn_infty hU hα₀ hα₁' hgs
  have hlog : ∀ x ∈ U, Real.log (hessian v x).det = g x := fun x hx => by
    rw [hessian_def, hdet x hx]
  -- first derivatives
  have hstep : ∀ e : E n, HolLoc U α 2 (fun x => fderiv ℝ v x e) ∧
      ∀ x ∈ U, ∑ i, ∑ j, ⟪Ring.inverse (hessian v x) (stdE i), stdE j⟫_ℝ *
        fderiv ℝ (fderiv ℝ (fun x => fderiv ℝ v x e)) x (stdE i) (stdE j) =
        fderiv ℝ g x e := fun e =>
    ⟨holLoc_two_of_local fun _ hx => (fderiv_hasC2AlphaBound_of_det_hessian_eq hU hα₀ hα₁ hv2 hpd
        (hg 1) hlog e hx).1,
      fun _ hx => (fderiv_hasC2AlphaBound_of_det_hessian_eq hU hα₀ hα₁ hv2 hpd (hg 1) hlog e hx).2⟩
  have hv3 : HolLoc U α 3 v := ⟨hv2.1, fun e => (hstep e).1⟩
  -- the coefficients `a = (D²v)⁻¹`
  set a : (E n) → Matrix (Fin n) (Fin n) ℝ :=
    fun x i j => ⟪Ring.inverse (hessian v x) (stdE i), stdE j⟫_ℝ with ha_def
  have hinvs : ∀ x ∈ U, ∃ B : (E n) →L[ℝ] (E n), B * hessian v x = 1 ∧
      hessian v x * B = 1 ∧ Ring.inverse (hessian v x) = B := fun x hx => by
    obtain ⟨B, hBA, hAB⟩ := exists_mul_eq_one_of_det_ne_zero (hdetne x hx)
    exact ⟨B, hBA, hAB, ring_inverse_eq hBA hAB⟩
  have hasym : ∀ x ∈ U, (a x).IsSymm := fun x hx => by
    obtain ⟨B, hBA, hAB, hB⟩ := hinvs x hx
    refine Matrix.IsSymm.ext fun i j => ?_
    simp only [ha_def, hB]
    rw [inner_inv_symm (hsym x hx) hBA hAB, real_inner_comm]
  have hapd : ∀ x ∈ U, ∀ ξ : E n, ξ ≠ 0 → 0 < ∑ i, ∑ j, a x i j * ξ i * ξ j := by
    intro x hx ξ hξ
    obtain ⟨B, hBA, hAB, hB⟩ := hinvs x hx
    simp only [ha_def, hB]
    rw [sum_inner_single_mul_mul]
    have h2 : hessian v x (B ξ) = ξ := by
      simpa using congrArg (fun T : (E n) →L[ℝ] (E n) => T ξ) hAB
    have hBξ : B ξ ≠ 0 := fun h0 => hξ (by rw [← h2, h0, map_zero])
    have h1 := hpd x hx _ hBξ
    rw [h2, real_inner_comm] at h1
    exact h1
  have hfinv : ∀ k, HolLoc U α k (fun x => (f x)⁻¹) := fun k =>
    HolLoc.of_contDiffOn_infty hU hα₀ hα₁' (hf.inv fun x hx => (hfpos x hx).ne') k
  have hacoef : ∀ k, HolLoc U α (k + 2) v → ∀ i j, HolLoc U α k (fun x => a x i j) := by
    intro k hvk i j
    have hM : ∀ k' l, HolLoc U α k (fun x => opMat (hessian v x) k' l) := fun k' l =>
      (hvk.fderiv_fderiv hU hα₀ (stdE l) (stdE k')).congr' fun x => by
        simp only [opMat, Matrix.of_apply]
        rw [hessian_inner]
    refine ((hfinv k).mul hU hα₀ hα₁' (HolLoc.adjugate hU hα₀ hα₁' hM j i)).congr hU
      fun x hx => ?_
    simp only [ha_def]
    rw [inner_ringInverse_eq_adjugate (hdetne x hx), hessian_def, hdet x hx]
  -- the bootstrap
  have hall : ∀ k, HolLoc U α (k + 3) v := by
    intro k
    induction k with
    | zero => exact hv3
    | succ k ih =>
      refine ⟨hv2.1, fun e => ?_⟩
      have := holLoc_of_linear hU hα₀ hα₁ hasym hapd (k + 1)
        (fun i j => hacoef (k + 1) ih i j) (ih.2 e |>.mono hU hα₀ hα₁' (by omega))
        ((hg (k + 2)).2 e) (hstep e).2
      exact this
  refine contDiffOn_infty.2 fun m => ?_
  exact ((hall m).contDiffOn hU hα₀).of_le (by exact_mod_cast (by omega : m ≤ m + 3))

/-- Interior regularity with one global `C^{2,α}(U)` bound (the form produced by the linear
theory and the continuity method). -/
theorem contDiffOn_of_hasC2AlphaBound_of_det_hessian_eq [NeZero n] {f v : (E n) → ℝ}
    {K : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hf : ContDiffOn ℝ ∞ f U) (hfpos : ∀ x ∈ U, 0 < f x)
    (hv : MongeAmpere.HasC2AlphaBound U v α K) (hconv : ConvexOn ℝ U v)
    (hdet : ∀ x ∈ U, (fderiv ℝ (gradient v) x).det = f x) : ContDiffOn ℝ ∞ v U := by
  refine contDiffOn_of_det_hessian_eq hv.1 hα₀ hα₁ hf hfpos (fun x hx => ?_) hconv hdet
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hv.1 x hx
  exact ⟨r, hr, K, hasC2AlphaBound_mono isOpen_ball hrU hv⟩

end MongeAmpere

end
