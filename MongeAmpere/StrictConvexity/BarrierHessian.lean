/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Basic.Hessian
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The barrier of Lemma 1A: calculus

The barrier of Lemma 1A (`lem:1A`) is, in the source's coordinates `x = (x', y)`, the function
`h(x) = (|x'|² - C) y ^ β`. Here it is written without coordinates: for a base point `p` and a unit
vector `ν`,

`barrier p ν C β x = (‖x - p‖ ^ 2 - ⟪ν, x - p⟫ ^ 2 - C) * ⟪ν, x - p⟫ ^ β`,

so that `y = ⟪ν, x - p⟫` and `|x'|² = ‖x - p‖ ^ 2 - y ^ 2`.

## Main results

* `inner_rankTwo_nonneg`, `det_rankTwo`: positivity and determinant of an operator of the form
  `α + ν ⊗ ((c - α) ν + b ξ) + b ξ ⊗ ν` with `ν` a unit vector and `ξ ⊥ ν` (the Schur complement
  computation of `lem:1A#barrier-hessian`, in a form that needs no coordinates and covers
  `n = 1`).
* `continuous_barrier`, `contDiffAt_barrier`, `gradient_barrier`, `hessian_barrier_apply`.
* `hessian_barrier_inner_nonneg`: the Hessian of the barrier is positive semidefinite.
* `det_hessian_barrier`: `det D²h = (2 y ^ β) ^ n * (β (1 - β) (C - |x'|²) - 2 β² |x'|²) / (2 y²)`
  (`lem:1A#barrier-hessian`).
* `two_le_det_hessian_barrier`: `det D²h ≥ 2` on `{|x'|² ≤ 4, 0 < y ≤ 2}`
  (`lem:1A#barrier-det-bound`).
-/

@[expose] public section

namespace MongeAmpere

open Topology Set Filter InnerProductSpace
open scoped RealInnerProductSpace

variable {n : ℕ}

/-! ### Rank-two perturbations of a multiple of the identity -/

/-- The quadratic form of `α + ν ⊗ ((c - α) ν + b ξ) + b ξ ⊗ ν`, with `ν` a unit vector and
`ξ ⊥ ν`, is nonnegative when `0 < α` and `b² ‖ξ‖² ≤ α c` (nonnegative Schur complement). -/
theorem inner_rankTwo_nonneg {α b c : ℝ} {ν ξ : EuclideanSpace ℝ (Fin n)} (hα : 0 < α)
    (hν : ‖ν‖ = 1) (hνξ : ⟪ν, ξ⟫ = 0) (hbc : b ^ 2 * ‖ξ‖ ^ 2 ≤ α * c)
    (v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪α • v + ⟪ν, v⟫ • ((c - α) • ν + b • ξ) + (b * ⟪ξ, v⟫) • ν, v⟫ := by
  set a := ⟪ν, v⟫ with ha
  set s := ⟪ξ, v⟫ with hs
  have hνν : ⟪ν, ν⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  have hξν : ⟪ξ, ν⟫ = 0 := by rw [real_inner_comm, hνξ]
  have hvν : ⟪v, ν⟫ = a := real_inner_comm _ _
  have hw1 : ⟪ξ, v - a • ν⟫ = s := by
    rw [inner_sub_right, real_inner_smul_right, hξν, mul_zero, sub_zero]
  have hw2 : ‖v - a • ν‖ ^ 2 = ‖v‖ ^ 2 - a ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, hvν, norm_smul, mul_pow, hν, Real.norm_eq_abs,
      sq_abs]
    ring
  have hCS : s ^ 2 ≤ ‖ξ‖ ^ 2 * (‖v‖ ^ 2 - a ^ 2) := by
    have h1 := abs_real_inner_le_norm ξ (v - a • ν)
    rw [hw1] at h1
    have h2 := pow_le_pow_left₀ (abs_nonneg s) h1 2
    rwa [sq_abs, mul_pow, hw2] at h2
  have hW : 0 ≤ ‖v‖ ^ 2 - a ^ 2 := by
    rw [← hw2]
    positivity
  have hexp : ⟪α • v + a • ((c - α) • ν + b • ξ) + (b * s) • ν, v⟫ =
      α * (‖v‖ ^ 2 - a ^ 2) + c * a ^ 2 + 2 * a * b * s := by
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, ← ha, ← hs]
    ring
  rw [hexp]
  set W := ‖v‖ ^ 2 - a ^ 2 with hWdef
  set X := ‖ξ‖ ^ 2 with hXdef
  have hX : 0 ≤ X := by positivity
  have hc : 0 ≤ c := by
    have : 0 ≤ α * c := le_trans (by positivity) hbc
    exact nonneg_of_mul_nonneg_right this hα
  rcases eq_or_lt_of_le hX with hX0 | hXpos
  · have hs0 : s = 0 := by
      have : s ^ 2 ≤ 0 := by simpa [← hX0] using hCS
      exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg s))
    rw [hs0]
    have := mul_nonneg hα.le hW
    have := mul_nonneg hc (sq_nonneg a)
    linarith
  · have h1 : 0 ≤ X * (α * (α * W + c * a ^ 2 + 2 * a * b * s)) := by
      nlinarith [sq_nonneg (α * s + a * b * X), mul_nonneg (sq_nonneg α) (sub_nonneg.2 hCS),
        mul_nonneg (mul_nonneg hX (sq_nonneg a)) (sub_nonneg.2 hbc)]
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h1 hXpos) hα

private theorem sum_mul_eq_inner (x y : EuclideanSpace ℝ (Fin n)) :
    ∑ i, x i * y i = ⟪x, y⟫ := by
  simp [PiLp.inner_apply, mul_comm]

/-- The determinant of `L = α + ν ⊗ ((c - α) ν + b ξ) + b ξ ⊗ ν`, with `ν` a unit vector and
`ξ ⊥ ν`, is `α ^ n * (c / α - b² ‖ξ‖² / α²)`: the block `α` on `ν^⊥` times the Schur complement
`c - b² ‖ξ‖² / α` (`lem:1A#barrier-hessian`). -/
theorem det_rankTwo {α b c : ℝ} {ν ξ : EuclideanSpace ℝ (Fin n)} (hα : α ≠ 0) (hν : ‖ν‖ = 1)
    (hνξ : ⟪ν, ξ⟫ = 0) (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hL : ∀ v, L v = α • v + ⟪ν, v⟫ • ((c - α) • ν + b • ξ) + (b * ⟪ξ, v⟫) • ν) :
    L.det = α ^ n * (c / α - b ^ 2 * ‖ξ‖ ^ 2 / α ^ 2) := by
  have hνν : ∑ i, ν i * ν i = 1 := by
    rw [sum_mul_eq_inner, real_inner_self_eq_norm_sq, hν, one_pow]
  have hνξ' : ∑ i, ν i * ξ i = 0 := by rw [sum_mul_eq_inner, hνξ]
  have hξξ : ∑ i, ξ i * ξ i = ‖ξ‖ ^ 2 := by rw [sum_mul_eq_inner, real_inner_self_eq_norm_sq]
  set A : Matrix (Fin n) (Fin 2) ℝ :=
    Matrix.of fun i k => α⁻¹ * (if k = 0 then (c - α) * ν i + b * ξ i else b * ν i) with hA
  set B : Matrix (Fin 2) (Fin n) ℝ := Matrix.of fun k j => if k = 0 then ν j else ξ j with hB
  have hM : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = α • (1 + A * B) := by
    ext i j
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe, hL, Matrix.smul_apply,
      Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, hA, hB, Matrix.of_apply,
      Matrix.one_apply, EuclideanSpace.inner_single_right, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp
      field_simp
      ring
    · simp [hij]
      field_simp
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis, hM, Matrix.det_smul,
    Fintype.card_fin, Matrix.det_one_add_mul_comm, Matrix.det_fin_two]
  have e00 : (B * A) 0 0 = α⁻¹ * (c - α) := by
    simp only [Matrix.mul_apply, hA, hB, Matrix.of_apply, ite_true]
    calc ∑ j, ν j * (α⁻¹ * ((c - α) * ν j + b * ξ j))
        = α⁻¹ * ((c - α) * ∑ j, ν j * ν j + b * ∑ j, ν j * ξ j) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = α⁻¹ * (c - α) := by rw [hνν, hνξ']; ring
  have e01 : (B * A) 0 1 = α⁻¹ * b := by
    simp only [Matrix.mul_apply, hA, hB, Matrix.of_apply, ite_true, one_ne_zero, ite_false]
    calc ∑ j, ν j * (α⁻¹ * (b * ν j)) = α⁻¹ * (b * ∑ j, ν j * ν j) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = α⁻¹ * b := by rw [hνν]; ring
  have e10 : (B * A) 1 0 = α⁻¹ * (b * ‖ξ‖ ^ 2) := by
    simp only [Matrix.mul_apply, hA, hB, Matrix.of_apply, ite_true, one_ne_zero, ite_false]
    calc ∑ j, ξ j * (α⁻¹ * ((c - α) * ν j + b * ξ j))
        = α⁻¹ * ((c - α) * ∑ j, ν j * ξ j + b * ∑ j, ξ j * ξ j) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = α⁻¹ * (b * ‖ξ‖ ^ 2) := by rw [hνξ', hξξ]; ring
  have e11 : (B * A) 1 1 = 0 := by
    simp only [Matrix.mul_apply, hA, hB, Matrix.of_apply, one_ne_zero, ite_false]
    calc ∑ j, ξ j * (α⁻¹ * (b * ν j)) = α⁻¹ * (b * ∑ j, ν j * ξ j) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hνξ']; ring
  congr 1
  simp only [Matrix.add_apply, e00, e01, e10, e11]
  simp
  field_simp
  ring

/-! ### The barrier -/

/-- The barrier of Lemma 1A (`lem:1A`): `h(x) = (|x'|² - C) y ^ β`, with `y = ⟪ν, x - p⟫` and
`|x'|² = ‖x - p‖ ^ 2 - y ^ 2`. -/
noncomputable def barrier (p ν : EuclideanSpace ℝ (Fin n)) (C β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (‖x - p‖ ^ 2 - ⟪ν, x - p⟫ ^ 2 - C) * ⟪ν, x - p⟫ ^ β

theorem barrier_def (p ν : EuclideanSpace ℝ (Fin n)) (C β : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    barrier p ν C β x = (‖x - p‖ ^ 2 - ⟪ν, x - p⟫ ^ 2 - C) * ⟪ν, x - p⟫ ^ β := rfl

/-- The barrier is continuous on the whole space when `0 ≤ β`. -/
theorem continuous_barrier (p ν : EuclideanSpace ℝ (Fin n)) (C : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    Continuous (barrier p ν C β) := by
  have hy : Continuous fun x : EuclideanSpace ℝ (Fin n) => ⟪ν, x - p⟫ := by fun_prop
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin n) => ‖x - p‖ ^ 2 - ⟪ν, x - p⟫ ^ 2 - C := by
    fun_prop
  exact h1.mul ((Real.continuous_rpow_const hβ).comp hy)

/-- The barrier is smooth on the half-space `{y > 0}` (`lem:1A#barrier-hessian`). -/
theorem contDiffAt_barrier (p ν : EuclideanSpace ℝ (Fin n)) (C β : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hy : 0 < ⟪ν, x - p⟫) {m : WithTop ℕ∞} :
    ContDiffAt ℝ m (barrier p ν C β) x := by
  have hz : ContDiffAt ℝ m (fun x : EuclideanSpace ℝ (Fin n) => x - p) x :=
    contDiffAt_id.sub contDiffAt_const
  have hY : ContDiffAt ℝ m (fun x : EuclideanSpace ℝ (Fin n) => ⟪ν, x - p⟫) x :=
    ContDiffAt.inner ℝ contDiffAt_const hz
  exact (((hz.norm_sq ℝ).sub (hY.pow 2)).sub contDiffAt_const).mul (hY.rpow_const_of_ne hy.ne')

private theorem hasFDerivAt_height (p ν x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => ⟪ν, x - p⟫) (innerSL ℝ ν) x :=
  (innerSL ℝ ν).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p)

private theorem hasFDerivAt_rho (p ν : EuclideanSpace ℝ (Fin n)) (C : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => ‖x - p‖ ^ 2 - ⟪ν, x - p⟫ ^ 2 - C)
      (2 • (innerSL ℝ (x - p)) - (2 * ⟪ν, x - p⟫) • innerSL ℝ ν) x := by
  have h := ((((hasFDerivAt_id x).sub_const p).norm_sq).sub
    ((hasFDerivAt_height p ν x).pow 2)).sub_const C
  refine h.congr_fderiv ?_
  ext v
  simp

/-- The gradient of the barrier on `{y > 0}`:
`∇h = y ^ β (2 (x - p) - 2 y ν) + β (|x'|² - C) y ^ (β - 1) ν`. -/
theorem gradient_barrier (p ν : EuclideanSpace ℝ (Fin n)) (C β : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hy : 0 < ⟪ν, x - p⟫) :
    gradient (barrier p ν C β) x =
      ⟪ν, x - p⟫ ^ β • ((2 : ℝ) • (x - p) - (2 * ⟪ν, x - p⟫) • ν) +
        (β * (‖x - p‖ ^ 2 - ⟪ν, x - p⟫ ^ 2 - C) * ⟪ν, x - p⟫ ^ (β - 1)) • ν := by
  have h := (hasFDerivAt_rho p ν C x).mul
    ((hasFDerivAt_height p ν x).rpow_const (p := β) (Or.inl hy.ne'))
  refine ext_inner_right ℝ fun w => ?_
  have h2 : fderiv ℝ (barrier p ν C β) x = _ := h.fderiv
  rw [inner_gradient_left, h2]
  simp [inner_add_left, inner_sub_left, real_inner_smul_left]
  ring

/-- The Hessian of the barrier on `{y > 0}` (`lem:1A#barrier-hessian`), in the rank-two form
`α + ν ⊗ ((c - α) ν + b ξ) + b ξ ⊗ ν` with `α = 2 y ^ β`, `b = 2 β y ^ β / y`,
`c = β (β - 1) (|x'|² - C) y ^ β / y²` and `ξ = x - p - y ν` (the component of `x - p`
orthogonal to `ν`). In the source's coordinates: `D_{ij}h = α δ_{ij}`, `D_{in}h = b x_i`,
`D_{nn}h = c`. -/
theorem hessian_barrier_apply (p ν : EuclideanSpace ℝ (Fin n)) (C β : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hy : 0 < ⟪ν, x - p⟫) (v : EuclideanSpace ℝ (Fin n)) :
    hessian (barrier p ν C β) x v =
      (2 * ⟪ν, x - p⟫ ^ β) • v +
        ⟪ν, v⟫ • ((β * (β - 1) * (‖x - p‖ ^ 2 - ⟪ν, x - p⟫ ^ 2 - C) * ⟪ν, x - p⟫ ^ β /
              ⟪ν, x - p⟫ ^ 2 - 2 * ⟪ν, x - p⟫ ^ β) • ν +
            (2 * β * ⟪ν, x - p⟫ ^ β / ⟪ν, x - p⟫) • (x - p - ⟪ν, x - p⟫ • ν)) +
        (2 * β * ⟪ν, x - p⟫ ^ β / ⟪ν, x - p⟫ * ⟪x - p - ⟪ν, x - p⟫ • ν, v⟫) • ν := by
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin n) => ⟪ν, z - p⟫ := by fun_prop
  have hopen : ∀ᶠ z in 𝓝 x, 0 < ⟪ν, z - p⟫ := hcont.continuousAt.eventually (lt_mem_nhds hy)
  have hev : gradient (barrier p ν C β) =ᶠ[𝓝 x] fun x =>
      ⟪ν, x - p⟫ ^ β • ((2 : ℝ) • (x - p) - (2 * ⟪ν, x - p⟫) • ν) +
        (β * (‖x - p‖ ^ 2 - ⟪ν, x - p⟫ ^ 2 - C) * ⟪ν, x - p⟫ ^ (β - 1)) • ν := by
    filter_upwards [hopen] with z hz using gradient_barrier p ν C β hz
  have hY := hasFDerivAt_height p ν x
  have hT := hY.rpow_const (p := β) (Or.inl hy.ne')
  have hV := (((hasFDerivAt_id x).sub_const p).const_smul (2 : ℝ)).sub
    ((hY.const_mul 2).smul_const ν)
  have hS := ((hasFDerivAt_rho p ν C x).const_mul β).mul
    (hY.rpow_const (p := β - 1) (Or.inl hy.ne'))
  have hG := (hT.smul hV).add (hS.smul_const ν)
  have hG' : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) =>
      ⟪ν, x - p⟫ ^ β • ((2 : ℝ) • (x - p) - (2 * ⟪ν, x - p⟫) • ν) +
        (β * (‖x - p‖ ^ 2 - ⟪ν, x - p⟫ ^ 2 - C) * ⟪ν, x - p⟫ ^ (β - 1)) • ν) x = _ := hG.fderiv
  rw [hessian_def, hev.fderiv_eq, hG']
  have e1 : ⟪ν, x - p⟫ ^ (β - 1 - 1) = ⟪ν, x - p⟫ ^ β / ⟪ν, x - p⟫ / ⟪ν, x - p⟫ := by
    rw [Real.rpow_sub_one hy.ne', Real.rpow_sub_one hy.ne']
  have e2 : ⟪ν, x - p⟫ ^ (β - 1) = ⟪ν, x - p⟫ ^ β / ⟪ν, x - p⟫ := Real.rpow_sub_one hy.ne' β
  simp [e1, e2, inner_sub_left, real_inner_smul_left]
  module

/-! ### Positivity and determinant of the Hessian of the barrier -/

private theorem inner_perp {p ν x : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    ⟪ν, x - p - ⟪ν, x - p⟫ • ν⟫ = 0 := by
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hν]
  ring

private theorem norm_perp_sq {p ν x : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    ‖x - p - ⟪ν, x - p⟫ • ν‖ ^ 2 = ‖x - p‖ ^ 2 - ⟪ν, x - p⟫ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm ν (x - p), norm_smul, hν,
    Real.norm_eq_abs, mul_one, sq_abs]
  ring

/-- The Hessian of the barrier is positive semidefinite at a point of `{y > 0}` where the Schur
complement bracket `β (1 - β) (C - |x'|²) - 2 β² |x'|²` is nonnegative (`lem:1A`, 'Since the
Schur complement is positive there, `D²h > 0`'). -/
theorem hessian_barrier_inner_nonneg {p ν : EuclideanSpace ℝ (Fin n)} {C β : ℝ} (hν : ‖ν‖ = 1)
    {x : EuclideanSpace ℝ (Fin n)} (hy : 0 < ⟪ν, x - p⟫)
    (hB : 2 * β ^ 2 * (‖x - p‖ ^ 2 - ⟪ν, x - p⟫ ^ 2) ≤
      β * (1 - β) * (C - (‖x - p‖ ^ 2 - ⟪ν, x - p⟫ ^ 2)))
    (v : EuclideanSpace ℝ (Fin n)) : 0 ≤ ⟪hessian (barrier p ν C β) x v, v⟫ := by
  rw [hessian_barrier_apply p ν C β hy v]
  have ht : 0 < ⟪ν, x - p⟫ ^ β := Real.rpow_pos_of_pos hy β
  refine inner_rankTwo_nonneg (by positivity) hν (inner_perp hν) ?_ v
  rw [norm_perp_sq hν]
  set y := ⟪ν, x - p⟫
  set t := y ^ β
  set ρ := ‖x - p‖ ^ 2 - y ^ 2
  have key : 2 * t * (β * (β - 1) * (ρ - C) * t / y ^ 2) - (2 * β * t / y) ^ 2 * ρ =
      2 * t ^ 2 / y ^ 2 * (β * (1 - β) * (C - ρ) - 2 * β ^ 2 * ρ) := by
    field_simp
    ring
  have h2 : 0 ≤ 2 * t ^ 2 / y ^ 2 * (β * (1 - β) * (C - ρ) - 2 * β ^ 2 * ρ) :=
    mul_nonneg (by positivity) (sub_nonneg.2 hB)
  linarith

/-- The Hessian determinant of the barrier on `{y > 0}` (`lem:1A#barrier-hessian`):
`det D²h = (2 y ^ β) ^ n * (β (1 - β) (C - |x'|²) - 2 β² |x'|²) / (2 y²)`, which is the source's
`2 ^ (n - 1) y ^ (n β - 2) [β (1 - β) (C - |x'|²) - 2 β² |x'|²]`. -/
theorem det_hessian_barrier {p ν : EuclideanSpace ℝ (Fin n)} (C β : ℝ) (hν : ‖ν‖ = 1)
    {x : EuclideanSpace ℝ (Fin n)} (hy : 0 < ⟪ν, x - p⟫) :
    (hessian (barrier p ν C β) x).det =
      (2 * ⟪ν, x - p⟫ ^ β) ^ n *
        ((β * (1 - β) * (C - (‖x - p‖ ^ 2 - ⟪ν, x - p⟫ ^ 2)) -
            2 * β ^ 2 * (‖x - p‖ ^ 2 - ⟪ν, x - p⟫ ^ 2)) / (2 * ⟪ν, x - p⟫ ^ 2)) := by
  have ht : 0 < ⟪ν, x - p⟫ ^ β := Real.rpow_pos_of_pos hy β
  rw [det_rankTwo (by positivity) hν (inner_perp hν) _
    (fun v => hessian_barrier_apply p ν C β hy v), norm_perp_sq hν]
  congr 1
  field_simp
  ring

/-- The determinant bound of Lemma 1A (`lem:1A#barrier-det-bound`): on
`{|x'|² ≤ 4, 0 < y ≤ 2}`, if `n β ≤ 2` and the constant `C` satisfies
`2 ^ (4 - n - n β) ≤ β (1 - β) (C - 4) - 8 β²`, then `det D²h ≥ 2`. -/
theorem two_le_det_hessian_barrier {p ν : EuclideanSpace ℝ (Fin n)} {C β : ℝ} (hν : ‖ν‖ = 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hnβ : (n : ℝ) * β ≤ 2)
    (hC : (2 : ℝ) ^ ((4 : ℝ) - n - n * β) ≤ β * (1 - β) * (C - 4) - 8 * β ^ 2)
    {x : EuclideanSpace ℝ (Fin n)} (hy : 0 < ⟪ν, x - p⟫) (hy2 : ⟪ν, x - p⟫ ≤ 2)
    (hρ : ‖x - p‖ ^ 2 - ⟪ν, x - p⟫ ^ 2 ≤ 4) :
    2 ≤ (hessian (barrier p ν C β) x).det := by
  rw [det_hessian_barrier C β hν hy]
  set y := ⟪ν, x - p⟫
  set ρ := ‖x - p‖ ^ 2 - y ^ 2
  set K := (2 : ℝ) ^ ((4 : ℝ) - n - n * β) with hK
  have hKpos : 0 < K := Real.rpow_pos_of_pos two_pos _
  have hBr : K ≤ β * (1 - β) * (C - ρ) - 2 * β ^ 2 * ρ := by
    have h1 : 0 ≤ (4 - ρ) * (β * (1 - β) + 2 * β ^ 2) :=
      mul_nonneg (sub_nonneg.2 hρ)
        (add_nonneg (mul_nonneg hβ0.le (sub_nonneg.2 hβ1.le)) (by positivity))
    nlinarith
  have hpow : (y ^ β) ^ n = y ^ (β * n - 2) * y ^ 2 := by
    rw [← Real.rpow_natCast (y ^ β), ← Real.rpow_mul hy.le, ← Real.rpow_two,
      ← Real.rpow_add hy]
    congr 1
    ring
  have hexp : (2 : ℝ) ^ (β * n - 2) ≤ y ^ (β * n - 2) :=
    Real.rpow_le_rpow_of_nonpos hy hy2 (by linarith)
  have h2pos : 0 < (2 : ℝ) ^ (β * n - 2) := Real.rpow_pos_of_pos two_pos _
  have htwo : (2 : ℝ) ^ n * (2 : ℝ) ^ (β * n - 2) * K = 4 := by
    rw [hK, ← Real.rpow_natCast 2 n, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    have : (n : ℝ) + (β * n - 2) + (4 - n - n * β) = 2 := by ring
    rw [this, Real.rpow_two]
    norm_num
  have h2n : 0 < (2 : ℝ) ^ n := by positivity
  have hfin : (2 * y ^ β) ^ n * ((β * (1 - β) * (C - ρ) - 2 * β ^ 2 * ρ) / (2 * y ^ 2)) =
      (2 : ℝ) ^ n * y ^ (β * n - 2) * (β * (1 - β) * (C - ρ) - 2 * β ^ 2 * ρ) / 2 := by
    rw [mul_pow, hpow]
    field_simp
  rw [hfin]
  have h3 : (2 : ℝ) ^ n * (2 : ℝ) ^ (β * n - 2) * K ≤
      (2 : ℝ) ^ n * y ^ (β * n - 2) * (β * (1 - β) * (C - ρ) - 2 * β ^ 2 * ρ) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hexp h2n.le) hBr hKpos.le
      (mul_nonneg h2n.le (Real.rpow_nonneg hy.le _))
  linarith

end MongeAmpere

end
