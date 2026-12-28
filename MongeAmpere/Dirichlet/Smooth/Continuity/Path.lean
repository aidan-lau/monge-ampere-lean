/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorW2p.IsSmoothUniformlyConvexDomain
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import MongeAmpere.Dirichlet.Smooth.Domain.ConvexDefiningFunction
import MongeAmpere.Dirichlet.Smooth.Estimate.Comparison
import MongeAmpere.Viscosity.ClassicalSolution
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Data of the continuity path for (F7)

* `contDiff_det_euclidean`, `contDiffOn_det_hessian`: `x ↦ det D²w(x)` is `C^∞` where `w` is.
* `exists_continuityPath_data`: the starting point `w₀ = g + K ρ` (uniformly convex on an open
  convex `S ⊇ closure U`, equal to `g` on `∂U`) and two-sided bounds `0 < Λ₁ ≤ f_t ≤ Λ₂` on
  `closure U` for `f_t = (1 - t) det D²w₀ + t Λ`, `t ∈ [0, 1]`. Since `f_t` is affine in `t`,
  its `C^k(closure U)` norms are bounded by those of `det D²w₀` and `Λ` uniformly in `t`.
-/

public section

namespace MongeAmpere

open Set Filter Topology Metric
open scoped InnerProductSpace ContDiff

variable {n : ℕ}

/-- The determinant of an endomorphism of `ℝⁿ` as the determinant of its matrix of inner
products in the standard basis. -/
theorem det_eq_det_of_inner_single
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    A.det = Matrix.det (Matrix.of fun i j : Fin n =>
      ⟪A (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  congr 1
  ext i j
  simp [LinearMap.toMatrix_apply, EuclideanSpace.inner_single_right]

/-- The determinant is a smooth function of the endomorphism. -/
theorem contDiff_det_euclidean {m : WithTop ℕ∞} :
    ContDiff ℝ m fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => A.det := by
  simp_rw [det_eq_det_of_inner_single, Matrix.det_apply, Matrix.of_apply, Units.smul_def,
    zsmul_eq_mul]
  refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ?_)
  exact (contDiff_id.clm_apply contDiff_const).inner ℝ contDiff_const

/-- `x ↦ det D²w(x)` is `C^∞` on an open set where `w` is `C^∞`. -/
theorem contDiffOn_det_hessian {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsOpen S)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiffOn ℝ ∞ w S) :
    ContDiffOn ℝ ∞ (fun x => (fderiv ℝ (gradient w) x).det) S := by
  let e : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
  have h1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ w y) S := hw.fderiv_of_isOpen hS le_rfl
  have h2 : ContDiffOn ℝ ∞ (gradient w) S := by
    have : gradient w = fun y => e (fderiv ℝ w y) := rfl
    rw [this]
    exact e.contDiff.comp_contDiffOn h1
  exact contDiff_det_euclidean.comp_contDiffOn (h2.fderiv_of_isOpen hS le_rfl)

/-- **Data of the continuity path.** For a smooth uniformly convex domain `U`, `Λ > 0` and
smooth `g` there are an open convex `S ⊇ closure U` and `w₀ ∈ C^∞(S)` with `w₀ = g` on `∂U` and
`D²w₀ ≥ 1` on `S` (so `w₀` is convex on `closure U`), such that `x ↦ det D²w₀(x)` is `C^∞` on `S`
and the right-hand sides `f_t = (1 - t) det D²w₀ + t Λ`, `t ∈ [0, 1]`, satisfy
`0 < Λ₁ ≤ f_t ≤ Λ₂` on `closure U`. -/
theorem exists_continuityPath_data [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : MongeAmpere.IsSmoothUniformlyConvexDomain U) {Λ : ℝ} (hΛ : 0 < Λ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ (S : Set (EuclideanSpace ℝ (Fin n))) (w₀ : EuclideanSpace ℝ (Fin n) → ℝ) (Λ₁ Λ₂ : ℝ),
      IsOpen S ∧ Convex ℝ S ∧ closure U ⊆ S ∧ ContDiffOn ℝ ∞ w₀ S ∧
      (∀ x ∈ frontier U, w₀ x = g x) ∧
      (∀ x ∈ S, ∀ v, ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient w₀) x v, v⟫_ℝ) ∧
      ConvexOn ℝ (closure U) w₀ ∧
      ContDiffOn ℝ ∞ (fun x => (fderiv ℝ (gradient w₀) x).det) S ∧ 0 < Λ₁ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closure U,
        Λ₁ ≤ (1 - t) * (fderiv ℝ (gradient w₀) x).det + t * Λ ∧
        (1 - t) * (fderiv ℝ (gradient w₀) x).det + t * Λ ≤ Λ₂ := by
  have hUb : Bornology.IsBounded U := hU.2.2.1
  have hUc : Convex ℝ U := hU.2.2.2.1
  have hKc : IsCompact (closure U) := hUb.isCompact_closure
  obtain ⟨O, ρ, c, hc, hO, hUO, hρ, -, hρ0, -, hρH⟩ := exists_uniformlyConvex_definingFunction hU
  obtain ⟨η, hη, hηO⟩ := hKc.exists_cthickening_subset_open hO hUO
  set S := thickening η (closure U) with hS
  have hSo : IsOpen S := isOpen_thickening
  have hSc : Convex ℝ S := hUc.closure.thickening η
  have hSO : S ⊆ O := (thickening_subset_cthickening _ _).trans hηO
  have hUS : closure U ⊆ S := self_subset_thickening hη _
  have h2le : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  obtain ⟨Mg, hMg⟩ : ∃ Mg, ∀ x ∈ cthickening η (closure U),
      ‖fderiv ℝ (gradient g) x‖ ≤ Mg :=
    hKc.cthickening.exists_bound_of_continuousOn fun x _ =>
      (continuousAt_gradient_and_fderiv_gradient_of_contDiffAt hg.contDiffAt).2.continuousWithinAt
  have hMg0 : 0 ≤ Mg := by
    obtain ⟨x₀, hx₀⟩ := hU.2.1
    exact (norm_nonneg _).trans (hMg x₀ (self_subset_cthickening _ (subset_closure hx₀)))
  set K : ℝ := (Mg + 1) / c with hK
  have hKc' : K * c = Mg + 1 := by rw [hK, div_mul_cancel₀ _ hc.ne']
  have hK0 : 0 ≤ K := div_nonneg (by linarith) hc.le
  set w₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => g y + K * ρ y with hw₀
  have hw₀C : ContDiffOn ℝ ∞ w₀ S := (hg.contDiffOn.add (contDiffOn_const.mul hρ)).mono hSO
  have hH : ∀ x ∈ S, ∀ v, ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient w₀) x v, v⟫_ℝ := by
    intro x hx v
    have hxO := hSO hx
    have hg2 : ContDiffAt ℝ 2 g x := hg.contDiffAt.of_le h2le
    have hρ2 : ContDiffAt ℝ 2 ρ x := (hρ.contDiffAt (hO.mem_nhds hxO)).of_le h2le
    have e2 : (fun y => K * ρ y) = fun y => K * ρ y + 0 := by simp
    have h1 : fderiv ℝ (gradient w₀) x =
        fderiv ℝ (gradient g) x + fderiv ℝ (gradient (fun y => K * ρ y)) x :=
      hessian_add_of_contDiffAt hg2 (contDiffAt_const.mul hρ2)
    have h3 : fderiv ℝ (gradient (fun y => K * ρ y)) x = K • fderiv ℝ (gradient ρ) x := by
      rw [e2]; exact hessian_const_mul_add hρ2 K 0
    rw [h1, h3, add_apply, smul_apply, inner_add_left, real_inner_smul_left]
    have h4 := abs_real_inner_le_norm (fderiv ℝ (gradient g) x v) v
    have h5 : ‖fderiv ℝ (gradient g) x v‖ ≤ Mg * ‖v‖ :=
      ((fderiv ℝ (gradient g) x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hMg x (thickening_subset_cthickening _ _ hx))
          (norm_nonneg _))
    have h6 := neg_abs_le ⟪fderiv ℝ (gradient g) x v, v⟫_ℝ
    have h7 : K * (c * ‖v‖ ^ 2) ≤ K * ⟪fderiv ℝ (gradient ρ) x v, v⟫_ℝ :=
      mul_le_mul_of_nonneg_left (hρH x hxO v) hK0
    nlinarith [norm_nonneg v]
  have hconv : ConvexOn ℝ (closure U) w₀ :=
    (convexOn_of_hessian_nonneg hSo hSc (hw₀C.of_le h2le)
      fun x hx v => le_trans (sq_nonneg _) (hH x hx v)).subset hUS hUc.closure
  have hdetC := contDiffOn_det_hessian hSo hw₀C
  have hdet1 : ∀ x ∈ S, 1 ≤ (fderiv ℝ (gradient w₀) x).det := by
    intro x hx
    have hw2 : ContDiffAt ℝ 2 w₀ x := (hw₀C.contDiffAt (hSo.mem_nhds hx)).of_le h2le
    have := pow_le_det_of_inner_ge (hessian_inner_symm hw2) zero_le_one
      fun v => by rw [one_mul]; exact hH x hx v
    rwa [one_pow] at this
  obtain ⟨D, hD⟩ := hKc.exists_bound_of_continuousOn (hdetC.continuousOn.mono hUS)
  refine ⟨S, w₀, min 1 Λ, max D Λ, hSo, hSc, hUS, hw₀C, fun x hx => by simp [hw₀, hρ0 x hx],
    hH, hconv, hdetC, lt_min one_pos hΛ, fun t ht x hx => ⟨?_, ?_⟩⟩
  · have h1 := hdet1 x (hUS hx)
    have h2 : min 1 Λ ≤ (fderiv ℝ (gradient w₀) x).det := (min_le_left _ _).trans h1
    have h3 : min 1 Λ ≤ Λ := min_le_right _ _
    nlinarith [ht.1, ht.2]
  · have h1 := hD x hx
    rw [Real.norm_eq_abs] at h1
    have h2 : (fderiv ℝ (gradient w₀) x).det ≤ max D Λ := (le_abs_self _).trans (h1.trans
      (le_max_left _ _))
    have h3 : Λ ≤ max D Λ := le_max_right _ _
    nlinarith [ht.1, ht.2]

end MongeAmpere

end
