/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.LinearizedHarnack.MatrixInequalities
public import MongeAmpere.Basic.HessianAlgebra
public import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# The barrier of the doubling estimate

Calculus and matrix algebra for the barrier `w̃ = K Ṽ^{-m}` of [Le] (N. Q. Le,
arXiv:1603.04763) Lemma 4.2, (4.21)–(4.28), with `Ṽ = u - h_ε`:

* `hessianMatrix_comp_apply`: the chain rule `∂ᵢⱼ(g ∘ V) = g'(V) ∂ᵢⱼV + g''(V) ∂ᵢV ∂ⱼV`;
* `hessianMatrix_zpow_apply`: the case `g(s) = K s^{-m}`;
* `sum_adjugate_mul_hessianMatrix_zpow`: (4.21) in cofactor form,
  `(cof B)ᵀ : D²(K Ṽ^{-m}) = K m Ṽ^{-m-2} ((m + 1) DṼ · cof B DṼ - Ṽ tr(cof B D²Ṽ))`;
* `le_barrier_bracket`: the pointwise inequality making the bracket nonnegative
  (`Ṽ d det B ≤ (m + 1) DṼ · cof B DṼ + Ṽ tr(cof B D²h)`), on the bad set by [Le] 2.8(a)
  (`natCast_mul_rpow_le_trace_adjugate_mul`, with `det D²h ≥ det B`), off it by [Le] 2.8(c)
  (`det_mul_dotProduct_le_trace_mul_dotProduct_adjugate`, with `ε tr B < 1` and `|DṼ| ≥ c₀`).

Deviation from [Le]: the operator is `∑ᵢⱼ (cof D²u)ᵀᵢⱼ ∂ᵢⱼ`, i.e. `det D²u · uⁱʲ∂ᵢⱼ`; on the bad set
only `det D²h ≥ det D²u` is used (so the bracket is `≥ 0`, not `> 0`; [Le] takes `det D²h = 2ⁿΛ` to
get `≥ nmṼ^{-m-1}`).
-/

public section

open Matrix Set Filter
open scoped Topology

namespace MongeAmpere.LinearizedHarnack

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- The gradient vector `(∂ᵢV(x))ᵢ`. -/
@[expose] noncomputable def gradVec (V : E → ℝ) (x : E) : Fin d → ℝ :=
  fun i => fderiv ℝ V x (EuclideanSpace.single i 1)

/-- `DV(x) w = ∑ᵢ ∂ᵢV(x) wᵢ`. -/
theorem fderiv_apply_eq_sum (V : E → ℝ) (x w : E) :
    fderiv ℝ V x w = ∑ i, gradVec V x i * w i := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr w]
  simp only [map_sum, map_smul, smul_eq_mul, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr, gradVec]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- `(DV(x) w)² ≤ |DV(x)|² |w|²`, with `|DV(x)|² = gradVec ⬝ᵥ gradVec`. -/
theorem sq_fderiv_apply_le (V : E → ℝ) (x w : E) :
    fderiv ℝ V x w ^ 2 ≤ (gradVec V x ⬝ᵥ gradVec V x) * ‖w‖ ^ 2 := by
  rw [fderiv_apply_eq_sum, EuclideanSpace.norm_sq_eq]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (gradVec V x) (fun i => w i)
  simp only [dotProduct]
  convert h using 2
  · refine Finset.sum_congr rfl fun i _ => by ring
  · refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]

/-- **Chain rule for the Hessian**: if `V` is `C²` at `x`, `g` has derivative `g'` near `V x`
and `g'` has derivative `g''` at `V x`, then
`∂ᵢⱼ(g ∘ V)(x) = g'(V x) ∂ᵢⱼV(x) + g''(V x) ∂ᵢV(x) ∂ⱼV(x)`. -/
theorem hessianMatrix_comp_apply {V : E → ℝ} {x : E} (hV : ContDiffAt ℝ 2 V x)
    {g g' : ℝ → ℝ} {g'' : ℝ} (hg : ∀ᶠ a in 𝓝 (V x), HasDerivAt g (g' a) a)
    (hg' : HasDerivAt g' g'' (V x)) (i j : Fin d) :
    hessianMatrix (fun y => g (V y)) x i j =
      g' (V x) * hessianMatrix V x i j + g'' * (gradVec V x i * gradVec V x j) := by
  have hVd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ V y := by
    filter_upwards [hV.eventually (by simp)] with y hy
    exact hy.differentiableAt (by norm_num)
  have hgV : ∀ᶠ y in 𝓝 x, HasDerivAt g (g' (V y)) (V y) :=
    hV.continuousAt.tendsto.eventually hg
  have hev : fderiv ℝ (fun y => g (V y)) =ᶠ[𝓝 x] fun y => g' (V y) • fderiv ℝ V y := by
    filter_upwards [hVd, hgV] with y hy hgy
    exact (hgy.comp_hasFDerivAt y hy.hasFDerivAt).fderiv
  have hV2 : DifferentiableAt ℝ (fderiv ℝ V) x :=
    (hV.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hc : HasFDerivAt (fun y => g' (V y)) (g'' • fderiv ℝ V x) x :=
    hg'.comp_hasFDerivAt x (hV.differentiableAt (by norm_num)).hasFDerivAt
  have hD := hc.smul hV2.hasFDerivAt
  have hfd : fderiv ℝ (fderiv ℝ fun y => g (V y)) x =
      g' (V x) • fderiv ℝ (fderiv ℝ V) x + (g'' • fderiv ℝ V x).smulRight (fderiv ℝ V x) := by
    rw [hev.fderiv_eq]
    exact hD.fderiv
  simp only [hessianMatrix, hfd, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, gradVec]
  ring

/-- **Hessian of `K V^{-m}`** at a point where `V` is `C²` and `V x ≠ 0`. -/
theorem hessianMatrix_zpow_apply {V : E → ℝ} {x : E} (hV : ContDiffAt ℝ 2 V x) (hVx : V x ≠ 0)
    (K : ℝ) (m : ℕ) (i j : Fin d) :
    hessianMatrix (fun y => K * V y ^ (-(m : ℤ))) x i j =
      -(K * m * V x ^ (-(m : ℤ) - 1)) * hessianMatrix V x i j +
        K * m * (m + 1) * V x ^ (-(m : ℤ) - 2) * (gradVec V x i * gradVec V x j) := by
  have hg : ∀ᶠ a in 𝓝 (V x), HasDerivAt (fun s : ℝ => K * s ^ (-(m : ℤ)))
      (K * ((-(m : ℤ) : ℤ) * a ^ (-(m : ℤ) - 1))) a := by
    filter_upwards [isOpen_ne.mem_nhds hVx] with a ha
    exact (hasDerivAt_zpow _ a (Or.inl ha)).const_mul K
  have hg' : HasDerivAt (fun a : ℝ => K * ((-(m : ℤ) : ℤ) * a ^ (-(m : ℤ) - 1)))
      (K * ((-(m : ℤ) : ℤ) * (((-(m : ℤ) - 1 : ℤ) : ℝ) * V x ^ (-(m : ℤ) - 1 - 1)))) (V x) :=
    ((hasDerivAt_zpow _ (V x) (Or.inl hVx)).const_mul _).const_mul K
  rw [hessianMatrix_comp_apply hV hg hg' i j]
  have e : (-(m : ℤ) - 1 - 1 : ℤ) = -(m : ℤ) - 2 := by ring
  rw [e]
  push_cast
  ring

/-- `∑ᵢⱼ Pᵢⱼ bᵢ bⱼ = b ⬝ᵥ (Pᵀ b)`. -/
theorem sum_mul_mul_eq_dotProduct (P : Mat) (b : Fin d → ℝ) :
    ∑ i, ∑ j, P i j * (b i * b j) = b ⬝ᵥ (Pᵀ *ᵥ b) := by
  simp only [dotProduct, mulVec, transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **(4.21) in cofactor form**: for any `B`, at a point where `V` is `C²` and `V x ≠ 0`,
`(cof B)ᵀ : D²(K V^{-m}) = K m V^{-m-2} ((m + 1) DV · cof B DV - V tr(cof B D²V))`. -/
theorem sum_adjugate_mul_hessianMatrix_zpow (B : Mat) {V : E → ℝ} {x : E}
    (hV : ContDiffAt ℝ 2 V x) (hVx : V x ≠ 0) (K : ℝ) (m : ℕ) :
    ∑ i, ∑ j, B.adjugateᵀ i j * hessianMatrix (fun y => K * V y ^ (-(m : ℤ))) x i j =
      K * m * V x ^ (-(m : ℤ) - 2) *
        ((m + 1) * (gradVec V x ⬝ᵥ (B.adjugate *ᵥ gradVec V x)) -
          V x * (B.adjugate * hessianMatrix V x).trace) := by
  have hsplit : ∑ i, ∑ j, B.adjugateᵀ i j * hessianMatrix (fun y => K * V y ^ (-(m : ℤ))) x i j =
      ∑ i, ∑ j, (B.adjugateᵀ i j * (-(K * m * V x ^ (-(m : ℤ) - 1)) * hessianMatrix V x i j) +
        B.adjugateᵀ i j * (K * m * (m + 1) * V x ^ (-(m : ℤ) - 2) *
          (gradVec V x i * gradVec V x j))) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hessianMatrix_zpow_apply hV hVx K m]; ring
  rw [hsplit]
  simp only [Finset.sum_add_distrib]
  have h1 : ∑ i, ∑ j, B.adjugateᵀ i j * (-(K * m * V x ^ (-(m : ℤ) - 1)) *
      hessianMatrix V x i j) = -(K * m * V x ^ (-(m : ℤ) - 1)) *
        (B.adjugate * hessianMatrix V x).trace := by
    rw [← sum_adjugate_transpose_mul_eq_trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, ∑ j, B.adjugateᵀ i j * (K * m * (m + 1) * V x ^ (-(m : ℤ) - 2) *
      (gradVec V x i * gradVec V x j)) = K * m * (m + 1) * V x ^ (-(m : ℤ) - 2) *
        (gradVec V x ⬝ᵥ (B.adjugate *ᵥ gradVec V x)) := by
    rw [← transpose_transpose B.adjugate, ← sum_mul_mul_eq_dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [transpose_transpose]; ring
  rw [h1, h2]
  have hz : V x ^ (-(m : ℤ) - 1) = V x * V x ^ (-(m : ℤ) - 2) := by
    rw [show (-(m : ℤ) - 1) = 1 + (-(m : ℤ) - 2) by ring, zpow_add₀ hVx, zpow_one]
  rw [hz]
  ring

/-- `tr(cof B · B) = d det B`. -/
theorem trace_adjugate_mul_self (B : Mat) : (B.adjugate * B).trace = d * B.det := by
  rw [adjugate_mul, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
  ring

/-- `tr(cof B · H) ≥ 0` for `B, H ≥ 0`. -/
theorem trace_adjugate_mul_nonneg {B H : Mat} (hB : B.PosSemidef) (hH : H.PosSemidef) :
    0 ≤ (B.adjugate * H).trace := by
  refine le_trans ?_ (natCast_mul_rpow_le_trace_adjugate_mul hB hH)
  exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (mul_nonneg
    (pow_nonneg hB.det_nonneg _) hH.det_nonneg) _)

/-- **The bracket of (4.21) is nonnegative** ([Le] p. 14). Let `B > 0`, `H ≥ 0` (`D²u`, `D²h`),
`b` (`DṼ`), `0 < V ≤ 2`, `ε > 0`, and `2d ≤ (m + 1) ε c₀²`. If either `1 ≤ ε tr B` and
`det B ≤ det H` (the bad set) or `ε tr B < 1` and `c₀² ≤ |b|²`, then
`V d det B ≤ (m + 1) b · cof B b + V tr(cof B H)`. -/
theorem le_barrier_bracket (hd : 1 ≤ d) {B H : Mat} (hB : B.PosDef) (hH : H.PosSemidef)
    {b : Fin d → ℝ} {V ε c₀ : ℝ} {m : ℕ} (hV0 : 0 < V) (hV2 : V ≤ 2) (hε : 0 < ε)
    (hm : 2 * d ≤ (m + 1) * ε * c₀ ^ 2)
    (hcase : (1 ≤ ε * B.trace ∧ B.det ≤ H.det) ∨ (ε * B.trace < 1 ∧ c₀ ^ 2 ≤ b ⬝ᵥ b)) :
    V * (d * B.det) ≤ (m + 1) * (b ⬝ᵥ (B.adjugate *ᵥ b)) + V * (B.adjugate * H).trace := by
  have hdet := hB.det_pos
  have hq : 0 ≤ b ⬝ᵥ (B.adjugate *ᵥ b) := (PosDef.adjugate hB).posSemidef.dotProduct_mulVec_nonneg b
  have hT := trace_adjugate_mul_nonneg hB.posSemidef hH
  have hm1 : (0 : ℝ) ≤ m + 1 := by positivity
  rcases hcase with ⟨-, hdH⟩ | ⟨htr, hb⟩
  · -- the bad set: `tr(cof B H) ≥ d (det B^{d-1} det H)^{1/d} ≥ d det B`
    have h1 := natCast_mul_rpow_le_trace_adjugate_mul hB.posSemidef hH
    have hpow : B.det ^ d ≤ B.det ^ (d - 1) * H.det := by
      calc B.det ^ d = B.det ^ (d - 1) * B.det := by
            rw [← pow_succ, Nat.sub_add_cancel hd]
        _ ≤ _ := mul_le_mul_of_nonneg_left hdH (pow_nonneg hdet.le _)
    have hroot : B.det ≤ (B.det ^ (d - 1) * H.det) ^ ((1 : ℝ) / d) := by
      calc B.det = (B.det ^ d) ^ ((1 : ℝ) / d) := by
            rw [one_div, Real.pow_rpow_inv_natCast hdet.le (by omega)]
        _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hdet.le _) hpow (by positivity)
    have h2 : d * B.det ≤ (B.adjugate * H).trace :=
      (mul_le_mul_of_nonneg_left hroot (Nat.cast_nonneg _)).trans h1
    nlinarith
  · -- off the bad set: `b · cof B b ≥ ε det B |b|² ≥ ε det B c₀²`
    have hc := det_mul_dotProduct_le_trace_mul_dotProduct_adjugate hB b
    have hq' : ε * (B.det * (b ⬝ᵥ b)) ≤ b ⬝ᵥ (B.adjugate *ᵥ b) := by
      have : ε * (B.trace * (b ⬝ᵥ (B.adjugate *ᵥ b))) ≤ b ⬝ᵥ (B.adjugate *ᵥ b) := by
        rw [← mul_assoc]; nlinarith
      nlinarith
    have hq'' : ε * c₀ ^ 2 * B.det ≤ b ⬝ᵥ (B.adjugate *ᵥ b) := by
      have : ε * (B.det * c₀ ^ 2) ≤ ε * (B.det * (b ⬝ᵥ b)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hdet.le) hε.le
      nlinarith
    have h3 : 2 * d * B.det ≤ (m + 1) * (b ⬝ᵥ (B.adjugate *ᵥ b)) := by
      calc 2 * d * B.det ≤ (m + 1) * ε * c₀ ^ 2 * B.det :=
            mul_le_mul_of_nonneg_right hm hdet.le
        _ = (m + 1) * (ε * c₀ ^ 2 * B.det) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hq'' hm1
    have h4 : V * (d * B.det) ≤ 2 * d * B.det := by
      have : 0 ≤ (d : ℝ) * B.det := by positivity
      nlinarith
    nlinarith

end MongeAmpere.LinearizedHarnack

end
