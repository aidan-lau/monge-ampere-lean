/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Analysis.Convex.Basic

/-!
# Affine changes of variables for the Caffarelli adapter

Elementary facts about `T x = A x + b` (`A` a continuous linear equivalence of `ℝ^n`) used to
transport the library's normalized Theorem 2 to a `D`-normalized domain:

* `isHomeomorph_affine`, `convex_affine_image`: `T` is a homeomorphism and preserves convexity;
* `norm_le_two_mul_of_ball`: a linear map sending `B_1` into `B_R` has norm `≤ 2R`;
* `abs_det_le`: `|det L| ≤ n! ‖L‖ⁿ`;
* `div_le_infDist_affine_image`: `infDist (T x) (T '' s) ≥ infDist x s / ‖A⁻¹‖`;
* `fderiv_fderiv_comp_affine_apply`, `norm_fderiv_fderiv_comp_affine_le`,
  `norm_fderiv_fderiv_comp_affine_sub_le`: `D²(Ṽ ∘ T)(x) = Aᵀ D²Ṽ(T x) A` and the norm bounds.
-/

public section

open Set Metric

namespace MongeAmpere.InteriorC2Alpha

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

theorem isHomeomorph_affine (A : (E n) ≃L[ℝ] (E n)) (b : E n) :
    IsHomeomorph fun x => A x + b :=
  (A.toHomeomorph.trans (Homeomorph.addRight b)).isHomeomorph

theorem convex_affine_image (A : (E n) ≃L[ℝ] (E n)) (b : E n) {s : Set (E n)}
    (hs : Convex ℝ s) : Convex ℝ ((fun x => A x + b) '' s) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ α β hα hβ hαβ
  refine ⟨α • x + β • y, hs hx hy hα hβ hαβ, ?_⟩
  obtain rfl : α = 1 - β := by linarith
  simp only [map_add, map_smul]
  module

/-- A linear map sending the open unit ball into `B_R` has operator norm at most `2R`. -/
theorem norm_le_two_mul_of_ball (L : (E n) →L[ℝ] (E n)) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ v : E n, ‖v‖ < 1 → ‖L v‖ < R) : ‖L‖ ≤ 2 * R := by
  refine L.opNorm_le_of_unit_norm (by positivity) fun x hx => ?_
  have h1 := h ((1 / 2 : ℝ) • x) (by rw [norm_smul, hx]; norm_num)
  rw [map_smul, norm_smul] at h1
  norm_num at h1
  linarith

/-- `|det L| ≤ n! ‖L‖ⁿ`. -/
theorem abs_det_le (L : (E n) →L[ℝ] (E n)) :
    |(L : (E n) →L[ℝ] (E n)).det| ≤ n.factorial * ‖L‖ ^ n := by
  set b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hdet : (L : (E n) →L[ℝ] (E n)).det =
      (LinearMap.toMatrix b b (L : (E n) →ₗ[ℝ] (E n))).det :=
    (LinearMap.det_toMatrix b _).symm
  have hentry : ∀ i j, AbsoluteValue.abs (LinearMap.toMatrix b b (L : (E n) →ₗ[ℝ] (E n)) i j)
      ≤ ‖L‖ := by
    intro i j
    rw [LinearMap.toMatrix_apply]
    simp only [b, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe,
      AbsoluteValue.abs_apply]
    calc |L (EuclideanSpace.single j 1) i| = ‖L (EuclideanSpace.single j 1) i‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ‖L (EuclideanSpace.single j 1)‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖L‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ := L.le_opNorm _
      _ = ‖L‖ := by simp
  have := Matrix.det_le hentry
  rw [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at this
  rw [hdet]
  exact this

/-- `‖x - y‖ ≤ ‖A⁻¹‖ ‖A x - A y‖`. -/
theorem norm_sub_le_mul_norm_map_sub (A : (E n) ≃L[ℝ] (E n)) (x y : E n) :
    ‖x - y‖ ≤ ‖(A.symm : (E n) →L[ℝ] (E n))‖ * ‖A x - A y‖ := by
  calc ‖x - y‖ = ‖(A.symm : (E n) →L[ℝ] (E n)) (A x - A y)‖ := by
        rw [← map_sub]; simp
    _ ≤ _ := ContinuousLinearMap.le_opNorm _ _

/-- Distances to the boundary shrink by at most `‖A⁻¹‖` under `T`. -/
theorem div_le_infDist_affine_image (A : (E n) ≃L[ℝ] (E n)) (b : E n) {s : Set (E n)}
    (hs : s.Nonempty) (x : E n) (hA : 0 < ‖(A.symm : (E n) →L[ℝ] (E n))‖) :
    infDist x s / ‖(A.symm : (E n) →L[ℝ] (E n))‖ ≤
      infDist (A x + b) ((fun y => A y + b) '' s) := by
  refine (le_infDist (hs.image _)).2 ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [div_le_iff₀ hA, dist_eq_norm, add_sub_add_right_eq_sub, mul_comm]
  exact (infDist_le_dist_of_mem hz).trans ((dist_eq_norm x z).trans_le
    (norm_sub_le_mul_norm_map_sub A x z))

/-- First derivative of `x ↦ Ṽ (A x + b)`. -/
theorem fderiv_comp_affine_eq (A : (E n) ≃L[ℝ] (E n)) (b : E n) (W : (E n) → ℝ) (x : E n) :
    fderiv ℝ (fun x => W (A x + b)) x =
      (fderiv ℝ W (A x + b)).comp (A : (E n) →L[ℝ] (E n)) := by
  have h : (fun x => W (A x + b)) = (fun y => W (y + b)) ∘ A := rfl
  rw [h, A.comp_right_fderiv, fderiv_comp_add_right]

/-- Precomposition with `A` on linear forms. -/
@[expose] noncomputable def precomp (A : (E n) ≃L[ℝ] (E n)) :
    ((E n) →L[ℝ] ℝ) →L[ℝ] ((E n) →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ (E n) (E n) ℝ).flip (A : (E n) →L[ℝ] (E n))

theorem precomp_apply (A : (E n) ≃L[ℝ] (E n)) (L : (E n) →L[ℝ] ℝ) :
    precomp A L = L.comp (A : (E n) →L[ℝ] (E n)) := by
  simp [precomp]

theorem norm_precomp_le (A : (E n) ≃L[ℝ] (E n)) :
    ‖precomp A‖ ≤ ‖(A : (E n) →L[ℝ] (E n))‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun L => by
    rw [precomp_apply, mul_comm]
    exact ContinuousLinearMap.opNorm_comp_le _ _

/-- Second derivative of `x ↦ Ṽ (A x + b)` where `DṼ` is differentiable at `A x + b`. -/
theorem fderiv_fderiv_comp_affine_apply (A : (E n) ≃L[ℝ] (E n)) (b : E n) (W : (E n) → ℝ)
    {x : E n} (hd : DifferentiableAt ℝ (fderiv ℝ W) (A x + b)) :
    fderiv ℝ (fderiv ℝ fun x => W (A x + b)) x =
      (precomp A).comp ((fderiv ℝ (fderiv ℝ W) (A x + b)).comp (A : (E n) →L[ℝ] (E n))) := by
  have hT : HasFDerivAt (fun x : E n => A x + b) (A : (E n) →L[ℝ] (E n)) x :=
    (A : (E n) →L[ℝ] (E n)).hasFDerivAt.add_const b
  have h1 := (precomp A).hasFDerivAt.comp x (hd.hasFDerivAt.comp x hT)
  have heq : (fderiv ℝ fun x => W (A x + b)) = fun x => precomp A (fderiv ℝ W (A x + b)) :=
    funext fun x => fderiv_comp_affine_eq A b W x
  rw [heq]
  exact h1.fderiv

theorem norm_fderiv_fderiv_comp_affine_le (A : (E n) ≃L[ℝ] (E n)) (b : E n) (W : (E n) → ℝ)
    {x : E n} (hd : DifferentiableAt ℝ (fderiv ℝ W) (A x + b)) :
    ‖fderiv ℝ (fderiv ℝ fun x => W (A x + b)) x‖ ≤
      ‖(A : (E n) →L[ℝ] (E n))‖ ^ 2 * ‖fderiv ℝ (fderiv ℝ W) (A x + b)‖ := by
  rw [fderiv_fderiv_comp_affine_apply A b W hd]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul (norm_precomp_le A) (ContinuousLinearMap.opNorm_comp_le _ _)
    (norm_nonneg _) (norm_nonneg _)).trans_eq ?_
  ring

theorem norm_fderiv_fderiv_comp_affine_sub_le (A : (E n) ≃L[ℝ] (E n)) (b : E n)
    (W : (E n) → ℝ) {x y : E n} (hdx : DifferentiableAt ℝ (fderiv ℝ W) (A x + b))
    (hdy : DifferentiableAt ℝ (fderiv ℝ W) (A y + b)) :
    ‖fderiv ℝ (fderiv ℝ fun x => W (A x + b)) x - fderiv ℝ (fderiv ℝ fun x => W (A x + b)) y‖ ≤
      ‖(A : (E n) →L[ℝ] (E n))‖ ^ 2 *
        ‖fderiv ℝ (fderiv ℝ W) (A x + b) - fderiv ℝ (fderiv ℝ W) (A y + b)‖ := by
  rw [fderiv_fderiv_comp_affine_apply A b W hdx, fderiv_fderiv_comp_affine_apply A b W hdy,
    ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul (norm_precomp_le A) (ContinuousLinearMap.opNorm_comp_le _ _)
    (norm_nonneg _) (norm_nonneg _)).trans_eq ?_
  ring

end MongeAmpere.InteriorC2Alpha

end
