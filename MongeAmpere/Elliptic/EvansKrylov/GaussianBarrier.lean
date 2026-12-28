/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.EvansKrylov.Supergradient
public import MongeAmpere.Basic.Hessian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Evans–Krylov: the barrier

The barrier of [CC, Lemma 4.1], in a ball
version. Instead of the classical `|x|^{-α}` glued to a smooth cap, the barrier is a Gaussian,
`φ(x) = K (e^{-4γ} - e^{-γ|x|²})`, which is smooth everywhere: with `g(x) = 2Kγ e^{-γ|x|²}`,
`D²φ(x) = g(x) (I - 2γ x ⊗ x)`, so `tr (a D²φ(x)) = g(x) (tr a - 2γ ⟪a x, x⟫)`, which is `≤ 0`
for `|x| ≥ 1/8` once `γ ≥ 32 n Lam / lam`, and `≤ 2Kγ n |Lam|` everywhere.

## Main results

* `traceComp_hessian_gaussianBarrier`: the formula for `tr (a D²φ)`.
* `exists_barrier`: the barrier.
-/

@[expose] public section

namespace MongeAmpere

open Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

variable {n : ℕ}

/-- The Gaussian barrier `φ(y) = K c - K e^{-γ |y|²}`. -/
noncomputable def gaussianBarrier (K c γ : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  K * c - K * Real.exp (-γ * ‖y‖ ^ 2)

theorem hasFDerivAt_exp_neg_mul_norm_sq (γ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => Real.exp (-γ * ‖z‖ ^ 2))
      (Real.exp (-γ * ‖y‖ ^ 2) • ((-γ) • (2 • innerSL ℝ y))) y :=
  ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (-γ)).exp

theorem gradient_gaussianBarrier (K c γ : ℝ) :
    gradient (gaussianBarrier (n := n) K c γ) =
      fun y => (2 * K * γ * Real.exp (-γ * ‖y‖ ^ 2)) • y := by
  funext y
  have h : HasFDerivAt (gaussianBarrier (n := n) K c γ)
      (-(K • (Real.exp (-γ * ‖y‖ ^ 2) • ((-γ) • (2 • innerSL ℝ y))))) y :=
    ((hasFDerivAt_exp_neg_mul_norm_sq γ y).const_mul K).const_sub (K * c)
  refine ext_inner_right ℝ fun p => ?_
  rw [inner_gradient_left, h.fderiv]
  simp only [neg_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul, nsmul_eq_mul, real_inner_smul_left, Nat.cast_ofNat]
  ring

theorem hessian_gaussianBarrier (K c γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hessian (gaussianBarrier (n := n) K c γ) x =
      (2 * K * γ * Real.exp (-γ * ‖x‖ ^ 2)) •
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
        (-(4 * K * γ ^ 2 * Real.exp (-γ * ‖x‖ ^ 2))) • rankOneSymm x := by
  rw [hessian_def, gradient_gaussianBarrier]
  have hg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => 2 * K * γ * Real.exp (-γ * ‖y‖ ^ 2))
      ((2 * K * γ) • (Real.exp (-γ * ‖x‖ ^ 2) • ((-γ) • (2 • innerSL ℝ x)))) x :=
    (hasFDerivAt_exp_neg_mul_norm_sq γ x).const_mul (2 * K * γ)
  have h := hg.smul (hasFDerivAt_id x)
  rw [show (fun y : EuclideanSpace ℝ (Fin n) => (2 * K * γ * Real.exp (-γ * ‖y‖ ^ 2)) • y) =
    (fun y : EuclideanSpace ℝ (Fin n) => 2 * K * γ * Real.exp (-γ * ‖y‖ ^ 2)) • id from rfl,
    h.fderiv]
  congr 1
  refine ContinuousLinearMap.ext fun p => ?_
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, id, rankOneSymm_apply, smul_smul,
    Nat.cast_ofNat]
  congr 1
  ring

theorem traceComp_id_le {lam Lam : ℝ} {a : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (ha : EllipticCoeff lam Lam a) :
    traceComp a (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) ≤ n * Lam := by
  rw [traceComp_eq_sum_inner a _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  calc ∑ k, ⟪EuclideanSpace.basisFun (Fin n) ℝ k,
        a ((ContinuousLinearMap.id ℝ _) (EuclideanSpace.basisFun (Fin n) ℝ k))⟫
      ≤ ∑ _k : Fin n, Lam := Finset.sum_le_sum fun k _ => by
        have h := (ha (EuclideanSpace.basisFun (Fin n) ℝ k)).2
        rw [(EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 k, one_pow, mul_one] at h
        rw [ContinuousLinearMap.id_apply, real_inner_comm]
        exact h
    _ = n * Lam := by simp

/-- `tr (a D²φ(x)) = g(x) (tr a - 2γ ⟪a x, x⟫)` with `g(x) = 2Kγ e^{-γ|x|²}`. -/
theorem traceComp_hessian_gaussianBarrier (K c γ : ℝ)
    (a : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    traceComp a (hessian (gaussianBarrier (n := n) K c γ) x) =
      2 * K * γ * Real.exp (-γ * ‖x‖ ^ 2) *
        (traceComp a (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) - 2 * γ * ⟪a x, x⟫) := by
  rw [hessian_gaussianBarrier, traceComp_add_right, traceComp_smul_right, traceComp_smul_right,
    traceComp_rankOne]
  ring

/-- **Barrier**: a `C²` (indeed smooth) function `φ` with `φ ≥ 0` for `|x| ≥ 2`,
`φ ≤ -2` on `B̄₁`, `φ ≥ -C`, `tr (a D²φ) ≤ C` everywhere and `tr (a D²φ) ≤ 0` for `|x| ≥ 1/8`, for
every coefficient `lam ≤ a ≤ Lam`. -/
theorem exists_barrier {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ, ∃ C : ℝ, ContDiff ℝ 2 φ ∧
      (∀ x, 2 ≤ ‖x‖ → 0 ≤ φ x) ∧ (∀ x, ‖x‖ ≤ 1 → φ x ≤ -2) ∧ (∀ x, -C ≤ φ x) ∧
      (∀ x a, EllipticCoeff lam Lam a → traceComp a (hessian φ x) ≤ C) ∧
      ∀ x a, 1 / 8 ≤ ‖x‖ → EllipticCoeff lam Lam a → traceComp a (hessian φ x) ≤ 0 := by
  set γ : ℝ := 32 * n * |Lam| / lam + 1 with hγ
  have hγ0 : 0 < γ := by positivity
  have hγlam : 32 * n * |Lam| ≤ γ * lam := by
    rw [hγ, add_mul, div_mul_cancel₀ _ hlam.ne']; linarith
  have hexp : Real.exp (-4 * γ) < Real.exp (-γ) := Real.exp_lt_exp.2 (by linarith)
  set K : ℝ := 2 / (Real.exp (-γ) - Real.exp (-4 * γ)) with hK
  have hK0 : 0 < K := div_pos two_pos (by linarith)
  have hKe : K * (Real.exp (-4 * γ) - Real.exp (-γ)) = -2 := by
    have hne : Real.exp (-γ) - Real.exp (-4 * γ) ≠ 0 := by linarith
    rw [hK, div_mul_eq_mul_div, div_eq_iff hne]; ring
  refine ⟨gaussianBarrier K (Real.exp (-4 * γ)) γ, K + 2 * K * γ * (n * |Lam|), ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · unfold gaussianBarrier
    exact contDiff_const.sub (contDiff_const.mul
      (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ))))
  · intro x hx
    simp only [gaussianBarrier]
    have h4 : 4 ≤ ‖x‖ ^ 2 := by nlinarith
    have : Real.exp (-γ * ‖x‖ ^ 2) ≤ Real.exp (-4 * γ) :=
      Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left h4 hγ0.le])
    nlinarith
  · intro x hx
    simp only [gaussianBarrier]
    have h1 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    have : Real.exp (-γ) ≤ Real.exp (-γ * ‖x‖ ^ 2) :=
      Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left h1 hγ0.le])
    nlinarith
  · intro x
    simp only [gaussianBarrier]
    have h1 : Real.exp (-γ * ‖x‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [norm_nonneg x])
    have h2 := Real.exp_pos (-4 * γ)
    have h3 : 0 ≤ 2 * K * γ * (n * |Lam|) := by positivity
    nlinarith
  · intro x a ha
    rw [traceComp_hessian_gaussianBarrier]
    have h1 : Real.exp (-γ * ‖x‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [norm_nonneg x])
    have h1' := Real.exp_pos (-γ * ‖x‖ ^ 2)
    have h2 : traceComp a (ContinuousLinearMap.id ℝ _) ≤ n * |Lam| :=
      (traceComp_id_le ha).trans (mul_le_mul_of_nonneg_left (le_abs_self Lam) (by positivity))
    have h3 : 0 ≤ ⟪a x, x⟫ := le_trans (by positivity) (ha x).1
    have h4 : traceComp a (ContinuousLinearMap.id ℝ _) - 2 * γ * ⟪a x, x⟫ ≤ n * |Lam| := by
      nlinarith
    have h5 : 0 ≤ 2 * K * γ := by positivity
    have h6 : 0 ≤ (n : ℝ) * |Lam| := by positivity
    calc 2 * K * γ * Real.exp (-γ * ‖x‖ ^ 2) *
          (traceComp a (ContinuousLinearMap.id ℝ _) - 2 * γ * ⟪a x, x⟫)
        ≤ 2 * K * γ * Real.exp (-γ * ‖x‖ ^ 2) * (n * |Lam|) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ ≤ 2 * K * γ * 1 * (n * |Lam|) := by gcongr
      _ ≤ K + 2 * K * γ * (n * |Lam|) := by linarith
  · intro x a hx ha
    rw [traceComp_hessian_gaussianBarrier]
    have h2 : traceComp a (ContinuousLinearMap.id ℝ _) ≤ n * |Lam| :=
      (traceComp_id_le ha).trans (mul_le_mul_of_nonneg_left (le_abs_self Lam) (by positivity))
    have h3 : lam * ‖x‖ ^ 2 ≤ ⟪a x, x⟫ := (ha x).1
    have h7 : 1 / 64 ≤ ‖x‖ ^ 2 := by nlinarith
    have h8 : (n : ℝ) * |Lam| ≤ 2 * γ * ⟪a x, x⟫ := by
      have e1 := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ 2 * γ * lam)
      have e2 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * γ)
      nlinarith
    have h5 : 0 ≤ 2 * K * γ * Real.exp (-γ * ‖x‖ ^ 2) := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos h5 (by linarith)

end MongeAmpere

end
