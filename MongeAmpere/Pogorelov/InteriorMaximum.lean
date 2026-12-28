/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Basic.Hessian
public import Mathlib.Analysis.SpecialFunctions.Exp
import MongeAmpere.ModelSolution.LinearizedEquation
import MongeAmpere.Basic.JacobiFormula
import MongeAmpere.Pogorelov.MaximumPointAlgebra
import MongeAmpere.Pogorelov.Eigenbasis
import MongeAmpere.Pogorelov.FourthDerivativeCalculus
import MongeAmpere.Pogorelov.LineConditions
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Pogorelov's estimate at an interior maximum

Let `v ∈ C⁴(U)` with `det D²v = 1` and `D²v ≥ 0` on `U`, and let `x₀ ∈ U` be a local maximum of
`W = (-v - δ) ‖D²v‖ exp(|∇v|²/2)` with `-v(x₀) - δ > 0` and `|∇v(x₀)| ≤ M`. Then
`(-v(x₀) - δ) ‖D²v(x₀)‖ ≤ n + 2M² + M` (`pogorelov_interior`).

In an orthonormal eigenbasis `b` of `D²v(x₀)` with `b₀` a top eigenvector, the line conditions of
`pogorelov_line` in the directions `b_i`, the differentiated equation (`tr (B ∂_c D²v) = 0` and
`tr (B ∂_e∂_e D²v) = tr (B ∂_e D²v B ∂_e D²v)`) and the symmetry of `D³v`, `D⁴v` feed the
algebraic core `pogorelov_algebra`.
-/

public section

namespace MongeAmpere

open Set Filter Topology InnerProductSpace
open scoped InnerProductSpace

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- `⟪∇v(x), w⟫ = Dv(x)[w]`. -/
theorem inner_gradient_eq_fderiv_apply (v : E → ℝ) (x w : E) : ⟪gradient v x, w⟫_ℝ =
    fderiv ℝ v x w :=
  toDual_symm_apply

/-- **Pogorelov's estimate at an interior maximum.** -/
theorem mul_norm_hessian_le_of_isLocalMax [NeZero n] {v : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hv : ContDiffOn ℝ 4 v U) (hdet : ∀ y ∈ U, (hessian v y).det = 1)
    (hpsd : ∀ y ∈ U, ∀ w, 0 ≤ ⟪hessian v y w, w⟫_ℝ) {x₀ : E} (hx₀ : x₀ ∈ U) {δ M : ℝ}
    (hM : 0 ≤ M) (hgrad : ‖gradient v x₀‖ ≤ M) (ha : 0 < -v x₀ - δ)
    (hmax : ∀ᶠ y in 𝓝 x₀, (-v y - δ) * ‖hessian v y‖ * Real.exp (‖gradient v y‖ ^ 2 / 2) ≤
      (-v x₀ - δ) * ‖hessian v x₀‖ * Real.exp (‖gradient v x₀‖ ^ 2 / 2)) :
    (-v x₀ - δ) * ‖hessian v x₀‖ ≤ n + 2 * M ^ 2 + M := by
  have hvx : ContDiffAt ℝ 4 v x₀ := hv.contDiffAt (hU.mem_nhds hx₀)
  have hv3 : ContDiffOn ℝ 3 v U := hv.of_le (by norm_num)
  have hA : ∀ u w, ⟪hessian v x₀ u, w⟫_ℝ = ⟪u, hessian v x₀ w⟫_ℝ :=
    hessian_inner_symm (hvx.of_le (by norm_num))
  obtain ⟨b, lam, hanti, hb, hprod⟩ := exists_eigenbasis finrank_euclideanSpace_fin hA
  have hlam : ∀ i, 0 < lam i :=
    eigenvalues_pos hb (hpsd x₀ hx₀) (by rw [← hprod]; exact hdet x₀ hx₀)
  have hlam0 : ∀ i, lam i ≠ 0 := fun i => (hlam i).ne'
  have hnorm : ‖hessian v x₀‖ = lam 0 :=
    norm_eq_eigenvalue_zero hA hb hanti fun i => (hlam i).le
  have hu := isUnit_hessian_of_det_eq_one (hdet x₀ hx₀)
  set B := Ring.inverse (hessian v x₀)
  have hBA : B * hessian v x₀ = 1 := Ring.inverse_mul_cancel _ hu
  have hAB : hessian v x₀ * B = 1 := Ring.mul_inverse_cancel _ hu
  set e := b 0 with he
  set a := -v x₀ - δ with ha_def
  have hβ : fderiv ℝ (fderiv ℝ v) x₀ e e = lam 0 := by
    rw [← hessian_inner]; exact inner_apply_eigen hb 0
  -- the maximum hypothesis for `(-v - δ) v_{ee} exp(|∇v|²/2)`
  have hmax' : ∀ᶠ y in 𝓝 x₀, (-v y - δ) * fderiv ℝ (fderiv ℝ v) y e e *
      Real.exp (‖gradient v y‖ ^ 2 / 2) ≤
      (-v x₀ - δ) * fderiv ℝ (fderiv ℝ v) x₀ e e * Real.exp (‖gradient v x₀‖ ^ 2 / 2) := by
    have hαc : ContinuousAt (fun y => -v y - δ) x₀ :=
      (hvx.continuousAt.neg).sub continuousAt_const
    filter_upwards [hmax, hαc.eventually (lt_mem_nhds ha)] with y hy hpos
    rw [hβ, ← hnorm]
    refine le_trans ?_ hy
    have he1 : ‖e‖ = 1 := b.norm_eq_one 0
    have hle : fderiv ℝ (fderiv ℝ v) y e e ≤ ‖hessian v y‖ := by
      rw [← hessian_inner]
      calc ⟪hessian v y e, e⟫_ℝ ≤ ‖hessian v y e‖ * ‖e‖ := real_inner_le_norm _ _
        _ ≤ ‖hessian v y‖ * ‖e‖ * ‖e‖ := by gcongr; exact (hessian v y).le_opNorm e
        _ = ‖hessian v y‖ := by rw [he1]; ring
    gcongr
  have hline := fun i => pogorelov_line hU hv hx₀ e (b i) ha (by rw [hβ]; exact hlam 0) hmax'
  -- the scalar data
  set c := gradient v x₀ with hc
  set D3 := fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x₀ with hD3
  set D4 := fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) x₀ with hD4
  set Hd := fderiv ℝ (hessian v) x₀ with hHd
  let p : Fin n → ℝ := fun i => fderiv ℝ v x₀ (b i)
  let q : Fin n → ℝ := fun i => D3 (b i) e e
  let Q : Fin n → ℝ := fun i => D4 (b i) (b i) e e
  let r : Fin n → ℝ := fun i => ⟪c, Hd (b i) (b i)⟫_ℝ
  let T : Fin n → Fin n → ℝ := fun i j => ⟪Hd e (b i), b j⟫_ℝ
  have hD2b : ∀ i, fderiv ℝ (fderiv ℝ v) x₀ (b i) (b i) = lam i := fun i => by
    rw [← hessian_inner]; exact inner_apply_eigen hb i
  have hgb : ∀ i, ⟪c, hessian v x₀ (b i)⟫_ℝ = lam i * p i := fun i => by
    rw [hb i, real_inner_smul_right, hc, inner_gradient_eq_fderiv_apply]
  have hHb : ∀ i, ⟪hessian v x₀ (b i), hessian v x₀ (b i)⟫_ℝ = lam i ^ 2 := fun i => by
    rw [hb i, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      b.norm_eq_one]
    ring
  have h1 : ∀ i, -p i / a + q i / lam 0 + lam i * p i = 0 := fun i => by
    have h := (hline i).1
    rw [hβ, hgb i] at h
    exact h
  have h2 : ∀ i, -lam i / a - p i ^ 2 / a ^ 2 + Q i / lam 0 - q i ^ 2 / lam 0 ^ 2 +
      lam i ^ 2 + r i ≤ 0 := fun i => by
    have h := (hline i).2
    rw [hβ, hD2b i, hHb i] at h
    have hl := hlam 0
    have e1 : -lam i / a - p i ^ 2 / a ^ 2 + Q i / lam 0 - q i ^ 2 / lam 0 ^ 2 + lam i ^ 2 + r i =
        (-lam i * a - -p i * -p i) / a ^ 2 + (Q i * lam 0 - q i * q i) / lam 0 ^ 2 +
          (r i + lam i ^ 2) := by
      field_simp
      ring
    rw [e1]
    exact h
  -- `∑ r_i / λ_i = 0`
  have hdetev : ∀ᶠ y in 𝓝 x₀, (hessian v y).det = 1 :=
    Filter.eventually_of_mem (hU.mem_nhds hx₀) hdet
  have hHdiff : DifferentiableAt ℝ (hessian v) x₀ :=
    differentiableAt_hessian (hvx.of_le (by norm_num))
  have h3 : ∑ i, r i / lam i = 0 := by
    have hJ := trace_mul_fderiv_eq_zero_of_det_eq_one hHdiff hdetev hBA hAB c
    rw [trace_inv_mul_eq hA hb hlam0 hBA hAB] at hJ
    rw [← hJ]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [r]
    rw [real_inner_comm, inner_fderiv_hessian_apply (hvx.of_le (by norm_num)),
      inner_fderiv_hessian_apply (hvx.of_le (by norm_num)), fderiv3_rotate hU hv3 hx₀ (b i)]
    ring
  -- `∑ Q_i / λ_i = ∑_{i,j} T_ij² / (λ_i λ_j)`
  have hXsym : ∀ u w, ⟪Hd e u, w⟫_ℝ = ⟪u, Hd e w⟫_ℝ := fun u w => by
    rw [real_inner_comm (Hd e w) u, inner_fderiv_hessian_apply (hvx.of_le (by norm_num)),
      inner_fderiv_hessian_apply (hvx.of_le (by norm_num)),
      fderiv_fderiv_fderiv_apply_comm_right hU hv3 hx₀]
  have h4 : ∑ i, Q i / lam i = ∑ i, ∑ j, T i j ^ 2 / (lam i * lam j) := by
    have hJ := trace_inv_mul_fderiv_fderiv_hessian hU hv hdet hx₀ hBA hAB e
    rw [trace_inv_mul_eq hA hb hlam0 hBA hAB, trace_inv_mul_inv_mul_eq hA hb hlam0 hBA hAB hXsym]
      at hJ
    rw [← hJ]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Q]
    rw [inner_fderiv_fderiv_hessian_apply hU hv hx₀, fderiv4_symm hU hv hx₀]
    ring
  have h5 : ∀ j, T 0 j = q j := fun j => by
    simp only [T, q]
    rw [inner_fderiv_hessian_apply (hvx.of_le (by norm_num)), fderiv3_rotate hU hv3 hx₀ (b j),
      ← he, fderiv_fderiv_fderiv_apply_comm_right hU hv3 hx₀ e (b j) e]
  have h6 : ∀ i, T i 0 = q i := fun i => by
    simp only [T, q]
    rw [inner_fderiv_hessian_apply (hvx.of_le (by norm_num)), ← he,
      fderiv_fderiv_fderiv_apply_comm_left (hvx.of_le (by norm_num)) (b i) e e]
  have hp : ∑ i, p i ^ 2 ≤ M ^ 2 := by
    have hs := norm_sq_eq_sum_inner_sq (b := b) c
    have : ∑ i, p i ^ 2 = ‖c‖ ^ 2 := by
      rw [hs]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [p]
      rw [real_inner_comm, inner_gradient_eq_fderiv_apply]
    rw [this]
    exact pow_le_pow_left₀ (norm_nonneg _) hgrad 2
  have key := pogorelov_algebra hM ha lam p q Q r T hlam h1 h2 h3 h4 h5 h6 hp
  rw [hnorm]
  exact key

end MongeAmpere

end
