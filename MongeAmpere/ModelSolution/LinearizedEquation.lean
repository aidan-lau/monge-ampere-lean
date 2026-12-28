/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Basic.Hessian
public import MongeAmpere.Basic.JacobiFormula
public import MongeAmpere.Basic.EllipticInverse
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Lemma M, Step 5: the linearized equation `a_ik D_ik (D_e w) = 0`

For `φ` of class `C³` on an open set with `det D²φ = 1` there, put `h = D_e φ` and
`a = (D²φ)⁻¹`. Differentiating `det D²φ = 1` in the direction `e` (Jacobi's formula,
`trace_mul_fderiv_eq_zero_of_det_eq_one`) gives `tr (a · D_e D²φ) = 0`, and by the symmetry of
third derivatives `D_e D²φ = D²h`; in the standard basis this is
`∑_{i,k} a_ik D_ik h = 0` (`w2p:lemM:step5`), in the form used by (F9).

## Main results

* `fderiv_fderiv_fderiv_apply_comm_left`, `fderiv_fderiv_fderiv_apply_comm_right`: symmetries
  of `D³φ`.
* `fderiv_fderiv_dir_apply`: `D²(D_e φ)(x)[u, v] = D³φ(x)[e, u, v]`.
* `inner_fderiv_hessian_apply`: `⟪(D_e D²φ)(x) u, v⟫ = D³φ(x)[e, u, v]`.
* `isUnit_hessian_of_det_eq_one`: the Hessian is invertible where its determinant is `1`.
* `sum_inv_hessian_mul_fderiv_fderiv_dir_eq_zero`: `∑_{i,k} a_ik D_ik (D_e φ) = 0`.
-/

public section

namespace MongeAmpere

open Set Filter Topology InnerProductSpace
open scoped InnerProductSpace

section General

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- Derivative of `y ↦ k y v` for an operator-valued `k`. -/
theorem fderiv_apply_const {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k : F → G →L[ℝ] H} {x : F} (hk : DifferentiableAt ℝ k x) (v : G) (u : F) :
    fderiv ℝ (fun y => k y v) x u = fderiv ℝ k x u v := by
  rw [(hk.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv]
  simp

/-- Derivative of `y ↦ g y a b` for a bilinear-form-valued `g`. -/
theorem fderiv_apply_apply_const {g : F → G →L[ℝ] G →L[ℝ] ℝ} {x : F}
    (hg : DifferentiableAt ℝ g x) (a b : G) (c : F) :
    fderiv ℝ (fun y => g y a b) x c = fderiv ℝ g x c a b := by
  have hga : DifferentiableAt ℝ (fun y => g y a) x :=
    (hg.hasFDerivAt.clm_apply (hasFDerivAt_const a x)).differentiableAt
  rw [fderiv_apply_const hga b c, fderiv_apply_const hg a c]

end General

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- `D³φ` is symmetric in its first two arguments. -/
theorem fderiv_fderiv_fderiv_apply_comm_left {φ : E → ℝ} {x : E} (hφ : ContDiffAt ℝ 3 φ x)
    (a b c : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x a b c = fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x b a c := by
  have h2 : ContDiffAt ℝ 2 (fderiv ℝ φ) x := hφ.fderiv_right (m := 2) (by norm_num)
  rw [(h2.isSymmSndFDerivAt (by simp)).eq a b]

/-- `D³φ` is symmetric in its last two arguments. -/
theorem fderiv_fderiv_fderiv_apply_comm_right {φ : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hφ : ContDiffOn ℝ 3 φ U) {x : E} (hx : x ∈ U) (a b c : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x c a b = fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x c b a := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ φ)) x :=
    (((hφ.fderiv_of_isOpen hU (m := 2) (by norm_num)).fderiv_of_isOpen hU (m := 1)
      (by norm_num)).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hev : (fun y => fderiv ℝ (fderiv ℝ φ) y a b) =ᶠ[𝓝 x]
      fun y => fderiv ℝ (fderiv ℝ φ) y b a := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact ((hφ.contDiffAt (hU.mem_nhds hy)).isSymmSndFDerivAt (by simp; norm_num)).eq a b
  rw [← fderiv_apply_apply_const hd, ← fderiv_apply_apply_const hd, hev.fderiv_eq]

/-- `D²(D_e φ)(x)[u, v] = D³φ(x)[e, u, v]` for `φ` of class `C³` near `x`. -/
theorem fderiv_fderiv_dir_apply {φ : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hφ : ContDiffOn ℝ 3 φ U) {x : E} (hx : x ∈ U) (e u v : E) :
    fderiv ℝ (fderiv ℝ fun y => fderiv ℝ φ y e) x u v =
      fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x e u v := by
  have hφ1 : ContDiffOn ℝ 2 (fderiv ℝ φ) U := hφ.fderiv_of_isOpen hU (by norm_num)
  have hh : ContDiffOn ℝ 2 (fun y => fderiv ℝ φ y e) U := hφ1.clm_apply contDiffOn_const
  have hdh : DifferentiableAt ℝ (fderiv ℝ fun y => fderiv ℝ φ y e) x :=
    ((hh.fderiv_of_isOpen hU (m := 1) (by norm_num)).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ φ)) x :=
    (((hφ1.fderiv_of_isOpen hU (m := 1) (by norm_num))).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
  have hev : (fun y => fderiv ℝ (fun y => fderiv ℝ φ y e) y v) =ᶠ[𝓝 x]
      fun y => fderiv ℝ (fderiv ℝ φ) y v e := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hd1 : DifferentiableAt ℝ (fderiv ℝ φ) y :=
      (hφ1.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    exact fderiv_apply_const hd1 e v
  rw [← fderiv_apply_const hdh v u, hev.fderiv_eq, fderiv_apply_apply_const hd2 v e u,
    fderiv_fderiv_fderiv_apply_comm_right hU hφ hx v e u,
    fderiv_fderiv_fderiv_apply_comm_left (hφ.contDiffAt (hU.mem_nhds hx)) u e v]

/-- The Hessian of a `C³` function is differentiable. -/
theorem differentiableAt_hessian {φ : E → ℝ} {x : E} (hφ : ContDiffAt ℝ 3 φ x) :
    DifferentiableAt ℝ (hessian φ) x := by
  let Φ : StrongDual ℝ E ≃ₗᵢ[ℝ] E := (toDual ℝ E).symm
  have hg : ContDiffAt ℝ 2 (gradient φ) x :=
    Φ.contDiff.contDiffAt.comp x (hφ.fderiv_right (m := 2) (by norm_num))
  exact (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)

/-- `⟪(D_e D²φ)(x) u, v⟫ = D³φ(x)[e, u, v]`, where `D_e D²φ` is the derivative of the Hessian in
the direction `e`. -/
theorem inner_fderiv_hessian_apply {φ : E → ℝ} {x : E} (hφ : ContDiffAt ℝ 3 φ x) (e u v : E) :
    ⟪fderiv ℝ (hessian φ) x e u, v⟫_ℝ = fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x e u v := by
  let ℓ : (E →L[ℝ] E) →L[ℝ] ℝ := (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ E u)
  have hℓ : ∀ A : E →L[ℝ] E, ℓ A = ⟪A u, v⟫_ℝ := fun A => by
    simp [ℓ, real_inner_comm]
  have hfun : (fun y => ℓ (hessian φ y)) = fun y => fderiv ℝ (fderiv ℝ φ) y u v := by
    ext y
    rw [hℓ, hessian_inner]
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ φ)) x :=
    ((hφ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by simp)
  have h1 : fderiv ℝ (fun y => ℓ (hessian φ y)) x e = ℓ (fderiv ℝ (hessian φ) x e) := by
    have := (ℓ.hasFDerivAt).comp x (differentiableAt_hessian hφ).hasFDerivAt
    rw [show (fun y => ℓ (hessian φ y)) = ℓ ∘ hessian φ from rfl, this.fderiv]
    rfl
  rw [← hℓ, ← h1, hfun, fderiv_apply_apply_const hd2 u v e]

/-- Where the Hessian has determinant `1`, it is invertible, with inverse `Ring.inverse`. -/
theorem isUnit_hessian_of_det_eq_one {φ : E → ℝ} {x : E} (h : (hessian φ x).det = 1) :
    IsUnit (hessian φ x) := by
  obtain ⟨B, hBA, hAB⟩ := exists_mul_eq_one_of_det_ne_zero (h ▸ one_ne_zero)
  exact ⟨⟨hessian φ x, B, hAB, hBA⟩, rfl⟩

/-- **The linearized equation** (`w2p:lemM:step5`). If `φ` is `C³` on an open set `U` with
`det D²φ = 1` there, `p ∈ U`, `a = (D²φ(p))⁻¹` and `h = D_e φ`, then `∑_{i,k} a_ik D_ik h(p) = 0`.
-/
theorem sum_inv_hessian_mul_fderiv_fderiv_dir_eq_zero {φ : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hφ : ContDiffOn ℝ 3 φ U) (hdet : ∀ y ∈ U, (hessian φ y).det = 1) {p : E} (hp : p ∈ U)
    (e : E) :
    ∑ i, ∑ j, ⟪Ring.inverse (hessian φ p) (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ *
      fderiv ℝ (fderiv ℝ fun y => fderiv ℝ φ y e) p (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) = 0 := by
  have hφp : ContDiffAt ℝ 3 φ p := hφ.contDiffAt (hU.mem_nhds hp)
  have hu := isUnit_hessian_of_det_eq_one (hdet p hp)
  set B := Ring.inverse (hessian φ p)
  have hBA : B * hessian φ p = 1 := Ring.inverse_mul_cancel _ hu
  have hAB : hessian φ p * B = 1 := Ring.mul_inverse_cancel _ hu
  have hsymA : ∀ u v, ⟪hessian φ p u, v⟫_ℝ = ⟪u, hessian φ p v⟫_ℝ :=
    hessian_inner_symm (hφp.of_le (by norm_num))
  have hsymB := inner_inv_symm hsymA hBA hAB
  set M := fderiv ℝ (hessian φ) p e
  have hJ : LinearMap.trace ℝ E ((B * M : E →L[ℝ] E) : E →ₗ[ℝ] E) = 0 :=
    trace_mul_fderiv_eq_zero_of_det_eq_one (differentiableAt_hessian hφp)
      (Filter.eventually_of_mem (hU.mem_nhds hp) hdet) hBA hAB e
  rw [trace_mul_eq_sum_inner hsymB, ← sum_inner_single_mul_inner_single] at hJ
  rw [← hJ]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_fderiv_dir_apply hU hφ hp, inner_fderiv_hessian_apply hφp]

end MongeAmpere

end
