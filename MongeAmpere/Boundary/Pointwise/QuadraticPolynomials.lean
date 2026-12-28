/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Basic.Hessian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Quadratic polynomials for Savin's Lemma 7.6

Source: O. Savin, *Pointwise `C^{2,α}` estimates at the boundary for the Monge–Ampère
equation*, JAMS 26 (2013), arXiv 1101.5436, §7, Lemma 7.6 (pp. 33–36).

Savin's homogeneous convex quadratic polynomials `P(x)` are written `quadP A x = ⟪A x, x⟫ / 2`
with `A` a symmetric operator (`D²P = A`); the normal direction `e_n` is a unit vector `e`
(`x_n = ⟪x, e⟫`), and `eProj e = e ⊗ e` is the operator `v ↦ ⟪e, v⟫ e` (`D²(x_n²/2)`).

* `QuadClass lam Lam A`: `A` symmetric, `lam |ξ|² ≤ ⟪A ξ, ξ⟫ ≤ Lam |ξ|²`, `det A = 1`
  (Savin: `det D²P_m = 1`, `‖D²P_m‖ ≤ 2C₀`; the lower bound follows from these two);
* `hessian_quadP_add`: `D²(quadP H + ⟪p, ·⟫ + c) = H` for symmetric `H`;
* `quadP_sub`, `quadP_eProj`: algebra.
-/

public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryPointwise

open MongeAmpere

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The quadratic polynomial `P(x) = ⟪A x, x⟫ / 2`. -/
@[expose] noncomputable def quadP (A : E →L[ℝ] E) (x : E) : ℝ := ⟪A x, x⟫ / 2

/-- The rank-one operator `e ⊗ e : v ↦ ⟪e, v⟫ e`. -/
@[expose] noncomputable def eProj (e : E) : E →L[ℝ] E := (innerSL ℝ e).smulRight e

/-- `A` is symmetric: `⟪A v, w⟫ = ⟪v, A w⟫`. -/
@[expose] def IsSymmOp (A : E →L[ℝ] E) : Prop := ∀ v w : E, ⟪A v, w⟫ = ⟪v, A w⟫

/-- **Savin's class of quadratic polynomials** `P_m` (Lemma 7.6): `D²P = A` symmetric with
`lam |ξ|² ≤ ⟪A ξ, ξ⟫ ≤ Lam |ξ|²` and `det A = 1`. -/
structure QuadClass (lam Lam : ℝ) (A : E →L[ℝ] E) : Prop where
  symm : IsSymmOp A
  lower : ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ ⟪A ξ, ξ⟫
  upper : ∀ ξ : E, ⟪A ξ, ξ⟫ ≤ Lam * ‖ξ‖ ^ 2
  det_eq : A.det = 1

theorem quadP_def (A : E →L[ℝ] E) (x : E) : quadP A x = ⟪A x, x⟫ / 2 := rfl

theorem eProj_apply (e v : E) : eProj e v = ⟪e, v⟫ • e := rfl

theorem inner_eProj_left (e v w : E) : ⟪eProj e v, w⟫ = ⟪e, v⟫ * ⟪e, w⟫ := by
  rw [eProj_apply, real_inner_smul_left]

theorem isSymmOp_eProj (e : E) : IsSymmOp (eProj e) := fun v w => by
  rw [inner_eProj_left, eProj_apply, real_inner_smul_right, real_inner_comm e v]
  ring

theorem isSymmOp_id : IsSymmOp (ContinuousLinearMap.id ℝ E) := fun _ _ => rfl

theorem IsSymmOp.add {A B : E →L[ℝ] E} (hA : IsSymmOp A) (hB : IsSymmOp B) : IsSymmOp (A + B) :=
  fun v w => by simp only [ContinuousLinearMap.add_apply, inner_add_left, inner_add_right, hA v w,
    hB v w]

theorem IsSymmOp.smul {A : E →L[ℝ] E} (hA : IsSymmOp A) (c : ℝ) : IsSymmOp (c • A) :=
  fun v w => by simp only [ContinuousLinearMap.smul_apply, real_inner_smul_left,
    real_inner_smul_right, hA v w]

theorem IsSymmOp.sub {A B : E →L[ℝ] E} (hA : IsSymmOp A) (hB : IsSymmOp B) : IsSymmOp (A - B) :=
  fun v w => by simp only [ContinuousLinearMap.sub_apply, inner_sub_left, inner_sub_right,
    hA v w, hB v w]

theorem IsSymmOp.comp {A B : E →L[ℝ] E} (hA : IsSymmOp A) (hB : IsSymmOp B) :
    IsSymmOp (B ∘L A ∘L B) := fun v w => by
  simp only [ContinuousLinearMap.comp_apply]
  rw [hB, hA, hB]

theorem IsSymmOp.isSelfAdjoint {A : E →L[ℝ] E} (hA : IsSymmOp A) : IsSelfAdjoint A :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 hA

theorem quadP_eProj (e x : E) : quadP (eProj e) x = ⟪x, e⟫ ^ 2 / 2 := by
  rw [quadP_def, inner_eProj_left, real_inner_comm x e]; ring

theorem quadP_add (A B : E →L[ℝ] E) (x : E) : quadP (A + B) x = quadP A x + quadP B x := by
  simp only [quadP_def, ContinuousLinearMap.add_apply, inner_add_left]; ring

theorem quadP_sub_op (A B : E →L[ℝ] E) (x : E) : quadP (A - B) x = quadP A x - quadP B x := by
  simp only [quadP_def, ContinuousLinearMap.sub_apply, inner_sub_left]; ring

theorem quadP_smul (c : ℝ) (A : E →L[ℝ] E) (x : E) : quadP (c • A) x = c * quadP A x := by
  simp only [quadP_def, ContinuousLinearMap.smul_apply, real_inner_smul_left]; ring

/-- `P(x - y) = P(x) - ⟪A y, x⟫ + P(y)` for symmetric `A`. -/
theorem quadP_sub {A : E →L[ℝ] E} (hA : IsSymmOp A) (x y : E) :
    quadP A (x - y) = quadP A x - ⟪A y, x⟫ + quadP A y := by
  simp only [quadP_def, map_sub, inner_sub_left, inner_sub_right]
  rw [hA x y, real_inner_comm (A y) x]; ring

theorem continuous_quadP (A : E →L[ℝ] E) : Continuous (quadP A) := by
  unfold quadP; fun_prop

theorem abs_quadP_le (A : E →L[ℝ] E) (x : E) : |quadP A x| ≤ ‖A‖ * ‖x‖ ^ 2 / 2 := by
  rw [quadP_def, abs_div, abs_two]
  gcongr
  calc |⟪A x, x⟫| ≤ ‖A x‖ * ‖x‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖A‖ * ‖x‖ * ‖x‖ := by gcongr; exact A.le_opNorm x
    _ = ‖A‖ * ‖x‖ ^ 2 := by ring

/-! ### Calculus -/

/-- The derivative of `quadP A + ⟪p, ·⟫ + c` for symmetric `A`. -/
theorem hasGradientAt_quadP_add {A : E →L[ℝ] E} (hA : IsSymmOp A) (p : E) (c : ℝ) (x : E) :
    HasGradientAt (fun y => quadP A y + ⟪p, y⟫ + c) (A x + p) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun y : E => ⟪A y, y⟫)
      ((fderivInnerCLM ℝ (A x, x)).comp ((A : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E))) x :=
    (A.hasFDerivAt).inner ℝ (hasFDerivAt_id x)
  have h2 : HasFDerivAt (fun y : E => ⟪p, y⟫) (innerSL ℝ p) x := (innerSL ℝ p).hasFDerivAt
  have h3 := HasFDerivAt.add (HasFDerivAt.add (HasFDerivAt.const_smul h1 (1 / 2 : ℝ)) h2)
    (hasFDerivAt_const c x)
  have hfun : (fun y => quadP A y + ⟪p, y⟫ + c) =
      fun y => (1 / 2 : ℝ) • ⟪A y, y⟫ + ⟪p, y⟫ + c := by
    funext y; rw [quadP_def, smul_eq_mul]; ring
  rw [hfun]
  convert h3 using 1
  ext v
  simp only [map_add, ContinuousLinearMap.add_apply, InnerProductSpace.toDual_apply_apply,
    ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_id', id_eq, fderivInnerCLM_apply, innerSL_apply_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [hA v x, real_inner_comm (A x) v]
  simp only [ContinuousLinearMap.zero_apply]
  ring

theorem gradient_quadP_add {A : E →L[ℝ] E} (hA : IsSymmOp A) (p : E) (c : ℝ) :
    gradient (fun y => quadP A y + ⟪p, y⟫ + c) = fun x => A x + p :=
  funext fun x => (hasGradientAt_quadP_add hA p c x).gradient

/-- **Hessian of a quadratic polynomial**: `D²(quadP H + ⟪p, ·⟫ + c) = H` for symmetric `H`. -/
theorem hessian_quadP_add {A : E →L[ℝ] E} (hA : IsSymmOp A) (p : E) (c : ℝ) (x : E) :
    hessian (fun y => quadP A y + ⟪p, y⟫ + c) x = A := by
  rw [hessian_def, gradient_quadP_add hA p c]
  exact ((A.hasFDerivAt).add_const p).fderiv

theorem contDiff_quadP_add (A : E →L[ℝ] E) (p : E) (c : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun y => quadP A y + ⟪p, y⟫ + c) := by
  unfold quadP
  have h1 : ContDiff ℝ k fun y : E => ⟪A y, y⟫ := A.contDiff.inner ℝ contDiff_id
  exact ((h1.div_const 2).add (contDiff_const.inner ℝ contDiff_id)).add contDiff_const

end MongeAmpere.BoundaryPointwise

end
