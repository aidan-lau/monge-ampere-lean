/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pogorelov.HalfDomainSetting
import MongeAmpere.Boundary.Pogorelov.AnisotropicBarrierOperator
import MongeAmpere.Dirichlet.Smooth.Estimate.LinearizedOperatorField
import MongeAmpere.Dirichlet.Smooth.Estimate.TangentialDerivative
import MongeAmpere.Dirichlet.Smooth.Estimate.Comparison
import MongeAmpere.Dirichlet.Smooth.Domain.ConvexDefiningFunction
import MongeAmpere.Viscosity.ClassicalSolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Calculus for [S] Prop. 6.1, Step 2

Source: O. Savin, JAMS 2013 (arXiv 1101.5436), §6, Prop. 6.1, Step 2 and Rem. 6.3: the
tangential derivatives `T_τ u` (`T_τ = (1 - δ x_n) ∂_τ + δ x_τ ∂_n`, `τ ⊥ e`) satisfy
`L (T_τ u) = 0` and `T_τ u = T_τ g` on the face.

* derivatives of `ρ_δ`, `g`, `T_τ` and of `q_τ = T_τ g = ⟪y, τ⟫ (1 - δ ⟪y, e⟫)`
  (`hasFDerivAt_rhoDelta`, `hasFDerivAt_faceQuad`, `hasFDerivAt_tangentField`,
  `inner_hessian_tangentData`);
* `inner_tangentField_faceNormal`: `T_τ ⊥ ν` (Savin's fields are tangent to `∂B^δ`);
* `fderiv_eq_zero_of_eq_zero_on_level`: a local Lagrange-multiplier lemma (adapted from the
  library's `fderiv_eq_zero_of_frontier`, which needs `F = 0` on the whole boundary);
* `HalfDomainSetting.fderiv_tangentField_eq`: `Du(y)(T_τ y) = q_τ(y)` at face points `|y| < k`;
* `HalfDomainSetting.sum_inv_mul_hessian_tangentField`: `L (Du · T_τ) = 0` in `Ω`, from the
  library identity `sum_inv_mul_hessian_field_eq` (`det D²u ≡ 1`, `D T_τ` antisymmetric,
  `D² T_τ = 0`);
* `inner_hessian_lin4`: linearity of the Hessian form.
-/

public section

open Set Metric Filter Topology
open scoped InnerProductSpace

namespace MongeAmpere.HalfDomainPogorelov

open MongeAmpere ContinuousLinearMap

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The boundary values `q_τ = T_τ g = ⟪y, τ⟫ (1 - δ ⟪y, e⟫)` of `T_τ u` on the face. -/
@[expose] noncomputable def tangentData (δ : ℝ) (e τ y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪y, τ⟫_ℝ * (1 - δ * ⟪y, e⟫_ℝ)

theorem tangentData_def (δ : ℝ) (e τ y : E) :
    tangentData δ e τ y = ⟪y, τ⟫_ℝ * (1 - δ * ⟪y, e⟫_ℝ) := rfl

/-! ### Derivatives of the explicit functions -/

theorem hasFDerivAt_rhoDelta (δ : ℝ) (e y : E) :
    HasFDerivAt (rhoDelta δ e) (δ • innerSL ℝ y - innerSL ℝ e) y := by
  have h1 := ((hasFDerivAt_id y).norm_sq).const_mul (δ / 2)
  have h2 : HasFDerivAt (fun x : E => ⟪e, x⟫_ℝ) (innerSL ℝ e) y := (innerSL ℝ e).hasFDerivAt
  have hf : rhoDelta δ e = fun x : E => δ / 2 * ‖id x‖ ^ 2 - ⟪e, x⟫_ℝ := by
    funext x; rw [rhoDelta_def, real_inner_comm]; rfl
  rw [hf]
  convert h1.sub h2 using 1
  ext v
  simp only [sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, comp_apply,
    ContinuousLinearMap.id_apply, id]
  norm_num
  ring

theorem contDiff_rhoDelta (δ : ℝ) (e : E) {m : WithTop ℕ∞} : ContDiff ℝ m (rhoDelta δ e) := by
  have hf : rhoDelta δ e = fun x : E => δ / 2 * ‖x‖ ^ 2 - ⟪x, e⟫_ℝ := by
    funext x; rw [rhoDelta_def]
  rw [hf]
  exact (contDiff_const.mul (contDiff_id.norm_sq ℝ)).sub (contDiff_id.inner ℝ contDiff_const)

/-- `Dρ_δ(y) v = -⟪e - δ y, v⟫`. -/
theorem fderiv_rhoDelta_apply (δ : ℝ) (e y v : E) :
    fderiv ℝ (rhoDelta δ e) y v = -⟪faceNormal δ e y, v⟫_ℝ := by
  rw [(hasFDerivAt_rhoDelta δ e y).fderiv, faceNormal_def]
  simp only [sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, inner_sub_left,
    real_inner_smul_left]
  ring

theorem gradient_rhoDelta (δ : ℝ) (e y : E) :
    gradient (rhoDelta δ e) y = -faceNormal δ e y := by
  refine ext_inner_right ℝ fun v => ?_
  rw [← fderiv_eq_inner_gradient, fderiv_rhoDelta_apply, inner_neg_left]

theorem hasFDerivAt_faceQuad (e y : E) :
    HasFDerivAt (faceQuad e) (innerSL ℝ y - ⟪y, e⟫_ℝ • innerSL ℝ e) y := by
  have h1 := (hasFDerivAt_id y).norm_sq
  have h2 : HasFDerivAt (fun x : E => ⟪e, x⟫_ℝ) (innerSL ℝ e) y := (innerSL ℝ e).hasFDerivAt
  have h3 := h2.mul h2
  have hf : faceQuad e = fun x : E => (1 / 2) * (‖id x‖ ^ 2 - ⟪e, x⟫_ℝ * ⟪e, x⟫_ℝ) := by
    funext x; rw [faceQuad_def, real_inner_comm]; simp only [id]; ring
  rw [hf]
  convert (h1.sub h3).const_mul (1 / 2) using 1
  ext v
  simp only [sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, comp_apply,
    ContinuousLinearMap.id_apply, id, add_apply]
  rw [real_inner_comm e y]
  ring

/-- `Dg(y) v = ⟪y, v⟫ - ⟪y, e⟫⟪e, v⟫`. -/
theorem fderiv_faceQuad_apply (e y v : E) :
    fderiv ℝ (faceQuad e) y v = ⟪y, v⟫_ℝ - ⟪y, e⟫_ℝ * ⟪e, v⟫_ℝ := by
  rw [(hasFDerivAt_faceQuad e y).fderiv]
  simp

theorem contDiff_faceQuad (e : E) {m : WithTop ℕ∞} : ContDiff ℝ m (faceQuad e) := by
  have hf : faceQuad e = fun x : E => (‖x‖ ^ 2 - ⟪x, e⟫_ℝ ^ 2) / 2 := by
    funext x; rw [faceQuad_def]
  rw [hf]
  exact ((contDiff_id.norm_sq ℝ).sub ((contDiff_id.inner ℝ contDiff_const).pow 2)).div_const 2

/-- The derivative of the affine field `T_τ`. -/
@[expose] noncomputable def tangentFieldDeriv (δ : ℝ) (e τ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (-δ) • (innerSL ℝ e).smulRight τ + δ • (innerSL ℝ τ).smulRight e

theorem tangentFieldDeriv_apply (δ : ℝ) (e τ v : E) :
    tangentFieldDeriv δ e τ v = (-δ * ⟪e, v⟫_ℝ) • τ + (δ * ⟪τ, v⟫_ℝ) • e := by
  simp only [tangentFieldDeriv, add_apply, smul_apply, smulRight_apply, innerSL_apply_apply,
    smul_smul]

theorem hasFDerivAt_tangentField (δ : ℝ) (e τ y : E) :
    HasFDerivAt (tangentField δ e τ) (tangentFieldDeriv δ e τ) y := by
  have h1 : HasFDerivAt (fun x : E => 1 - δ * ⟪e, x⟫_ℝ) (-(δ • innerSL ℝ e)) y :=
    (((innerSL ℝ e).hasFDerivAt (x := y)).const_mul δ).const_sub 1
  have h2 : HasFDerivAt (fun x : E => δ * ⟪τ, x⟫_ℝ) (δ • innerSL ℝ τ) y :=
    ((innerSL ℝ τ).hasFDerivAt (x := y)).const_mul δ
  have hf : tangentField δ e τ = fun x : E => (1 - δ * ⟪e, x⟫_ℝ) • τ + (δ * ⟪τ, x⟫_ℝ) • e := by
    funext x; rw [tangentField_def, real_inner_comm e x, real_inner_comm τ x]
  rw [hf]
  convert (h1.smul_const τ).add (h2.smul_const e) using 1
  refine ContinuousLinearMap.ext fun v => ?_
  rw [tangentFieldDeriv_apply]
  simp only [add_apply, smulRight_apply, neg_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul, neg_mul]

theorem fderiv_tangentField (δ : ℝ) (e τ : E) :
    fderiv ℝ (tangentField δ e τ) = fun _ => tangentFieldDeriv δ e τ :=
  funext fun y => (hasFDerivAt_tangentField δ e τ y).fderiv

theorem contDiff_tangentField (δ : ℝ) (e τ : E) {m : WithTop ℕ∞} :
    ContDiff ℝ m (tangentField δ e τ) := by
  have hf : tangentField δ e τ = fun x : E => (1 - δ * ⟪x, e⟫_ℝ) • τ + (δ * ⟪x, τ⟫_ℝ) • e := by
    funext x; rw [tangentField_def]
  rw [hf]
  exact ((contDiff_const.sub (contDiff_const.mul (contDiff_id.inner ℝ contDiff_const))).smul
    contDiff_const).add ((contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)).smul
    contDiff_const)

/-- `⟪D T_τ v, v⟫ = 0`: the derivative of `T_τ` is antisymmetric. -/
theorem inner_tangentFieldDeriv_self (δ : ℝ) (e τ v : E) :
    ⟪tangentFieldDeriv δ e τ v, v⟫_ℝ = 0 := by
  rw [tangentFieldDeriv_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm v τ, real_inner_comm v e]
  ring

/-- `|D T_τ v| ≤ 2 δ |τ| |v|`. -/
theorem norm_tangentFieldDeriv_le {δ : ℝ} (hδ : 0 ≤ δ) {e τ : E} (he : ‖e‖ = 1) (v : E) :
    ‖tangentFieldDeriv δ e τ v‖ ≤ 2 * δ * ‖τ‖ * ‖v‖ := by
  rw [tangentFieldDeriv_apply]
  have h1 : |⟪e, v⟫_ℝ| ≤ ‖v‖ := by
    have := abs_real_inner_le_norm e v; rwa [he, one_mul] at this
  have h2 : |⟪τ, v⟫_ℝ| ≤ ‖τ‖ * ‖v‖ := abs_real_inner_le_norm τ v
  calc ‖(-δ * ⟪e, v⟫_ℝ) • τ + (δ * ⟪τ, v⟫_ℝ) • e‖
      ≤ ‖(-δ * ⟪e, v⟫_ℝ) • τ‖ + ‖(δ * ⟪τ, v⟫_ℝ) • e‖ := norm_add_le _ _
    _ = δ * |⟪e, v⟫_ℝ| * ‖τ‖ + δ * |⟪τ, v⟫_ℝ| := by
        rw [norm_smul, norm_smul, he, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_neg, abs_of_nonneg hδ]; ring
    _ ≤ δ * ‖v‖ * ‖τ‖ + δ * (‖τ‖ * ‖v‖) := by gcongr
    _ = 2 * δ * ‖τ‖ * ‖v‖ := by ring

/-- `T_τ(y) ⊥ ν(y) = e - δ y` for `τ ⊥ e`. -/
theorem inner_tangentField_faceNormal {δ : ℝ} {e τ : E} (he : ‖e‖ = 1) (hτ : ⟪τ, e⟫_ℝ = 0)
    (y : E) : ⟪tangentField δ e τ y, faceNormal δ e y⟫_ℝ = 0 := by
  have h1 : ⟪τ, y⟫_ℝ = ⟪y, τ⟫_ℝ := real_inner_comm y τ
  have h2 : ⟪e, y⟫_ℝ = ⟪y, e⟫_ℝ := real_inner_comm y e
  simp only [tangentField_def, faceNormal_def, inner_add_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he, h1, h2, hτ]
  ring

/-- `Dg(y)(T_τ y) = q_τ(y)` for `τ ⊥ e`, `|e| = 1`. -/
theorem fderiv_faceQuad_tangentField {δ : ℝ} {e τ : E} (he : ‖e‖ = 1) (hτ : ⟪τ, e⟫_ℝ = 0)
    (y : E) : fderiv ℝ (faceQuad e) y (tangentField δ e τ y) = tangentData δ e τ y := by
  have h3 : ⟪e, τ⟫_ℝ = 0 := by rw [real_inner_comm]; exact hτ
  simp only [fderiv_faceQuad_apply, tangentField_def, tangentData_def, inner_add_right,
    real_inner_smul_right, h3, real_inner_self_eq_norm_sq, he]
  ring

theorem hasFDerivAt_tangentData (δ : ℝ) (e τ y : E) :
    HasFDerivAt (tangentData δ e τ)
      ((1 - δ * ⟪y, e⟫_ℝ) • innerSL ℝ τ + (-(δ * ⟪y, τ⟫_ℝ)) • innerSL ℝ e) y := by
  have h1 : HasFDerivAt (fun x : E => ⟪τ, x⟫_ℝ) (innerSL ℝ τ) y := (innerSL ℝ τ).hasFDerivAt
  have h2 : HasFDerivAt (fun x : E => 1 - δ * ⟪e, x⟫_ℝ) (-(δ • innerSL ℝ e)) y :=
    (((innerSL ℝ e).hasFDerivAt (x := y)).const_mul δ).const_sub 1
  have hf : tangentData δ e τ = fun x : E => ⟪τ, x⟫_ℝ * (1 - δ * ⟪e, x⟫_ℝ) := by
    funext x; rw [tangentData_def, real_inner_comm τ x, real_inner_comm e x]
  rw [hf]
  convert h1.mul h2 using 1
  ext v
  simp only [add_apply, smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul]
  rw [real_inner_comm y e, real_inner_comm y τ]
  ring

theorem contDiff_tangentData (δ : ℝ) (e τ : E) {m : WithTop ℕ∞} :
    ContDiff ℝ m (tangentData δ e τ) := by
  have hf : tangentData δ e τ = fun x : E => ⟪x, τ⟫_ℝ * (1 - δ * ⟪x, e⟫_ℝ) := by
    funext x; rw [tangentData_def]
  rw [hf]
  exact (contDiff_id.inner ℝ contDiff_const).mul
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)))

/-! ### Linearity of the Hessian form -/

theorem inner_hessian_const_mul {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (a : ℝ) (v : E) :
    ⟪hessian (fun z => a * f z) y v, v⟫_ℝ = a * ⟪hessian f y v, v⟫_ℝ := by
  have h := hessian_const_mul_add hf a 0
  simp only [add_zero] at h
  rw [h, smul_apply, real_inner_smul_left]

theorem inner_hessian_add {f g : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y)
    (hg : ContDiffAt ℝ 2 g y) (v : E) :
    ⟪hessian (fun z => f z + g z) y v, v⟫_ℝ = ⟪hessian f y v, v⟫_ℝ + ⟪hessian g y v, v⟫_ℝ := by
  rw [hessian_add_of_contDiffAt hf hg, add_apply, inner_add_left]

/-- `D²(a₁f₁ + a₂f₂ + a₃f₃ + a₄f₄ + ⟪p, ·⟫ + c)[v, v] = ∑ aᵢ D²fᵢ[v, v]`. -/
theorem inner_hessian_lin4 {f₁ f₂ f₃ f₄ : E → ℝ} {y : E} (h₁ : ContDiffAt ℝ 2 f₁ y)
    (h₂ : ContDiffAt ℝ 2 f₂ y) (h₃ : ContDiffAt ℝ 2 f₃ y) (h₄ : ContDiffAt ℝ 2 f₄ y)
    (a₁ a₂ a₃ a₄ c : ℝ) (p v : E) :
    ⟪hessian (fun z => a₁ * f₁ z + a₂ * f₂ z + a₃ * f₃ z + a₄ * f₄ z + (⟪p, z⟫_ℝ + c)) y v,
      v⟫_ℝ = a₁ * ⟪hessian f₁ y v, v⟫_ℝ + a₂ * ⟪hessian f₂ y v, v⟫_ℝ +
        a₃ * ⟪hessian f₃ y v, v⟫_ℝ + a₄ * ⟪hessian f₄ y v, v⟫_ℝ := by
  have c₁ : ContDiffAt ℝ 2 (fun z => a₁ * f₁ z) y := contDiffAt_const.mul h₁
  have c₂ : ContDiffAt ℝ 2 (fun z => a₂ * f₂ z) y := contDiffAt_const.mul h₂
  have c₃ : ContDiffAt ℝ 2 (fun z => a₃ * f₃ z) y := contDiffAt_const.mul h₃
  have c₄ : ContDiffAt ℝ 2 (fun z => a₄ * f₄ z) y := contDiffAt_const.mul h₄
  have cA : ContDiffAt ℝ 2 (fun z : E => ⟪p, z⟫_ℝ + c) y :=
    ((contDiff_const.inner ℝ contDiff_id).add contDiff_const).contDiffAt
  rw [inner_hessian_add (((c₁.add c₂).add c₃).add c₄) cA,
    inner_hessian_add ((c₁.add c₂).add c₃) c₄, inner_hessian_add (c₁.add c₂) c₃,
    inner_hessian_add c₁ c₂, inner_hessian_const_mul h₁, inner_hessian_const_mul h₂,
    inner_hessian_const_mul h₃, inner_hessian_const_mul h₄, hessian_affine]
  simp

/-- `D²q_τ[v, v] = -2δ ⟪τ, v⟫⟪e, v⟫`. -/
theorem inner_hessian_tangentData (δ : ℝ) (e τ x v : E) :
    ⟪hessian (tangentData δ e τ) x v, v⟫_ℝ = -2 * δ * ⟪τ, v⟫_ℝ * ⟪e, v⟫_ℝ := by
  have hf : tangentData δ e τ = fun z : E =>
      (-δ / 4) * (⟪τ + e, z⟫_ℝ + 0) ^ 2 + (δ / 4) * (⟪τ - e, z⟫_ℝ + 0) ^ 2 +
        0 * (⟪τ + e, z⟫_ℝ + 0) ^ 2 + 0 * (⟪τ + e, z⟫_ℝ + 0) ^ 2 + (⟪τ, z⟫_ℝ + 0) := by
    funext z
    rw [tangentData_def, inner_add_left, inner_sub_left, real_inner_comm τ z,
      real_inner_comm e z]
    ring
  have hq : ∀ w : E, ContDiffAt ℝ 2 (fun z : E => (⟪w, z⟫_ℝ + 0) ^ 2) x := fun w =>
    (((contDiff_const.inner ℝ contDiff_id).add contDiff_const).pow 2).contDiffAt
  rw [hf, inner_hessian_lin4 (hq _) (hq _) (hq _) (hq _), inner_hessian_sq_inner_add,
    inner_hessian_sq_inner_add, inner_add_left, inner_sub_left]
  ring

/-! ### A local Lagrange-multiplier lemma -/

/-- If `F` is `C¹` at `x₀` and vanishes on the level set `{ρ = ρ(x₀)}` near `x₀`, with
`Dρ(x₀) ≠ 0`, then `DF(x₀) v = 0` for every `v` with `Dρ(x₀) v = 0`. (Adapted from the
library's `fderiv_eq_zero_of_frontier`.) -/
theorem fderiv_eq_zero_of_eq_zero_on_level {O : Set E} (hO : IsOpen O) {ρ F : E → ℝ} {x₀ : E}
    (hx₀O : x₀ ∈ O) (hρ : ContDiffAt ℝ 1 ρ x₀) (hF : ContDiffAt ℝ 1 F x₀)
    (hne : fderiv ℝ ρ x₀ ≠ 0) (hF0 : ∀ x ∈ O, ρ x = ρ x₀ → F x = 0) {v : E}
    (hv : fderiv ℝ ρ x₀ v = 0) : fderiv ℝ F x₀ v = 0 := by
  have hext : IsLocalExtrOn F {x | ρ x = ρ x₀} x₀ := by
    refine IsMaxFilter.isExtrFilter ?_
    change ∀ᶠ x in 𝓝[{x | ρ x = ρ x₀}] x₀, F x ≤ F x₀
    filter_upwards [nhdsWithin_le_nhds (hO.mem_nhds hx₀O), self_mem_nhdsWithin] with x hx hxs
    rw [hF0 x hx hxs, hF0 x₀ hx₀O rfl]
  have hρs := hρ.hasStrictFDerivAt (hρ.differentiableAt (by simp)).hasFDerivAt (by simp)
  have hFs := hF.hasStrictFDerivAt (hF.differentiableAt (by simp)).hasFDerivAt (by simp)
  obtain ⟨a, b, hab, hsum⟩ := hext.exists_multipliers_of_hasStrictFDerivAt_1d hρs hFs
  have hsv := congrArg (fun L : StrongDual ℝ E => L v) hsum
  simp only [add_apply, smul_apply, smul_eq_mul, zero_apply] at hsv
  rw [hv, mul_zero, zero_add] at hsv
  by_cases hb : b = 0
  · exfalso
    have ha : a ≠ 0 := by
      intro ha
      exact hab (by simp [ha, hb])
    rw [hb, zero_smul, add_zero] at hsum
    exact hne ((smul_eq_zero.1 hsum).resolve_left ha)
  · exact (mul_eq_zero.1 hsv).resolve_left hb

namespace HalfDomainSetting

variable {δ k : ℝ} {e : EuclideanSpace ℝ (Fin n)} {Ω V : Set (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → ℝ}

/-- At a face point `|y| < k`, `D(u - g)(y)` vanishes on the tangent space `ν(y)^⊥`. -/
theorem fderiv_sub_faceQuad_eq_zero (h : HalfDomainSetting δ k e Ω V u) {y : E}
    (hyk : ‖y‖ < k) (hy0 : rhoDelta δ e y = 0) {v : E} (hv : ⟪faceNormal δ e y, v⟫_ℝ = 0) :
    fderiv ℝ (fun z => u z - faceQuad e z) y v = 0 := by
  have hyc : y ∈ closure Ω :=
    frontier_subset_closure (h.mem_frontier_of_rhoDelta_eq_zero hyk hy0)
  have hν := norm_faceNormal h.norm_e hy0
  refine fderiv_eq_zero_of_eq_zero_on_level (O := ball 0 k) isOpen_ball
    (by rwa [mem_ball, dist_zero_right]) (contDiff_rhoDelta δ e).contDiffAt
    (((h.contDiffAt hyc).of_le (by norm_num)).sub (contDiff_faceQuad e).contDiffAt) ?_ ?_ ?_
  · intro h0
    have := congrArg (fun L : E →L[ℝ] ℝ => L (faceNormal δ e y)) h0
    simp only [fderiv_rhoDelta_apply, zero_apply, real_inner_self_eq_norm_sq, hν] at this
    norm_num at this
  · intro x hx hx0
    rw [mem_ball, dist_zero_right] at hx
    rw [hy0] at hx0
    have hxf := h.mem_frontier_of_rhoDelta_eq_zero hx hx0
    rw [h.face_of_lt hxf hx, sub_self]
  · rw [fderiv_rhoDelta_apply, hv, neg_zero]

/-- **`T_τ u = q_τ` on the face**: `Du(y)(T_τ y) = ⟪y, τ⟫(1 - δ⟪y, e⟫)` at face points
`|y| < k`, for `τ ⊥ e`. -/
theorem fderiv_tangentField_eq (h : HalfDomainSetting δ k e Ω V u) {y : E} (hyk : ‖y‖ < k)
    (hy0 : rhoDelta δ e y = 0) {τ : E} (hτ : ⟪τ, e⟫_ℝ = 0) :
    fderiv ℝ u y (tangentField δ e τ y) = tangentData δ e τ y := by
  have hyc : y ∈ closure Ω :=
    frontier_subset_closure (h.mem_frontier_of_rhoDelta_eq_zero hyk hy0)
  have hd : DifferentiableAt ℝ u y := (h.contDiffAt hyc).differentiableAt (by norm_num)
  have hg : DifferentiableAt ℝ (faceQuad e) y := (hasFDerivAt_faceQuad e y).differentiableAt
  have h0 := h.fderiv_sub_faceQuad_eq_zero hyk hy0 (v := tangentField δ e τ y)
    (by rw [real_inner_comm]; exact inner_tangentField_faceNormal h.norm_e hτ y)
  rw [fderiv_fun_sub hd hg, sub_apply, fderiv_faceQuad_tangentField h.norm_e hτ] at h0
  linarith

/-- At a face point `x₀`, `|x₀| < k`: `Du(x₀) v = Dg(x₀) v + μ ⟪ν, v⟫` with
`μ = Du(x₀) ν - Dg(x₀) ν`. -/
theorem fderiv_eq_faceQuad_add (h : HalfDomainSetting δ k e Ω V u) {x₀ : E} (hx₀k : ‖x₀‖ < k)
    (hx₀ : rhoDelta δ e x₀ = 0) (v : E) :
    fderiv ℝ u x₀ v = fderiv ℝ (faceQuad e) x₀ v +
      (fderiv ℝ u x₀ (faceNormal δ e x₀) - fderiv ℝ (faceQuad e) x₀ (faceNormal δ e x₀)) *
        ⟪faceNormal δ e x₀, v⟫_ℝ := by
  have hx₀c : x₀ ∈ closure Ω :=
    frontier_subset_closure (h.mem_frontier_of_rhoDelta_eq_zero hx₀k hx₀)
  have hd : DifferentiableAt ℝ u x₀ := (h.contDiffAt hx₀c).differentiableAt (by norm_num)
  have hg : DifferentiableAt ℝ (faceQuad e) x₀ := (hasFDerivAt_faceQuad e x₀).differentiableAt
  have hν := norm_faceNormal h.norm_e hx₀
  have hν0 : faceNormal δ e x₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hν; exact zero_ne_one hν
  have key := apply_eq_of_vanish_perp (L := fderiv ℝ u x₀ - fderiv ℝ (faceQuad e) x₀) hν0
    (fun w hw => by
      have := h.fderiv_sub_faceQuad_eq_zero hx₀k hx₀ hw
      rwa [fderiv_fun_sub hd hg] at this) v
  simp only [sub_apply, hν, one_pow, div_one] at key
  linarith

/-- **`L (Du · T_τ) = 0`** ([S] Step 2: "`L u_i = 0`"; with Rem. 6.3's fields). In the
eigenbasis `bᵢ`, `λᵢ` of `D²u(y)`, `y ∈ Ω`: `∑ λᵢ⁻¹ D²(Du · T_τ)[bᵢ, bᵢ] = 0`. -/
theorem sum_inv_mul_hessian_tangentField (h : HalfDomainSetting δ k e Ω V u) {y : E}
    (hy : y ∈ Ω) (τ : E) {b : OrthonormalBasis (Fin n) ℝ E} {lam : Fin n → ℝ}
    (hb : ∀ i, hessian u y (b i) = lam i • b i) (hlam : ∀ i, 0 < lam i) :
    ∑ i, (lam i)⁻¹ *
      ⟪hessian (fun z => fderiv ℝ u z (tangentField δ e τ z)) y (b i), b i⟫_ℝ = 0 := by
  have hu3 : ContDiffOn ℝ 3 u Ω :=
    (h.contDiffOn.mono (subset_closure.trans h.closure_subset)).of_le (by norm_num)
  have hdet : 0 < (hessian u y).det := by rw [h.det_eq y hy]; norm_num
  rw [sum_inv_mul_hessian_field_eq h.isOpen hu3 (contDiff_tangentField δ e τ).contDiffOn hy hdet
    hb fun i => (hlam i).ne']
  have h1 : fderiv ℝ (fun z => Real.log (hessian u z).det) y = 0 := by
    have hev : (fun z => Real.log (hessian u z).det) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [h.isOpen.mem_nhds hy] with z hz
      rw [h.det_eq z hz, Real.log_one]
    rw [hev.fderiv_eq, fderiv_const_apply]
  have h2 : fderiv ℝ (fderiv ℝ (tangentField δ e τ)) y = 0 := by
    rw [fderiv_tangentField, fderiv_const_apply]
  rw [h1, h2]
  simp only [zero_apply, map_zero, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
  rw [fderiv_tangentField]
  simp only [inner_tangentFieldDeriv_self, Finset.sum_const_zero, mul_zero]

end HalfDomainSetting

end MongeAmpere.HalfDomainPogorelov

end
