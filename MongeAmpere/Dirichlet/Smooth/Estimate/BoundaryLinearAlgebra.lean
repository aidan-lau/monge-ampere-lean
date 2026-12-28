/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.Determinant
import MongeAmpere.Dirichlet.Smooth.Continuity.Path
import MongeAmpere.Dirichlet.Smooth.Estimate.Comparison
import MongeAmpere.Viscosity.VariableDensity
import MongeAmpere.Viscosity.ClassicalSolution
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Linear algebra for the boundary `C²` estimate

For a symmetric positive semidefinite endomorphism `H` of `ℝⁿ` and a unit vector `ν`
(write `v = t + a ν` with `t ⊥ ν`):

* `det_smul_id_add_rankOne`: `det (α I + γ ν ⊗ ν) = α ^ (n - 1) (α + γ |ν|²)` for `|ν| = 1`;
* `inner_add_le_two_mul`: `H[a + b] ≤ 2 H[a] + 2 H[b]`;
* `inner_self_le_of_tangential_normal`: `H[v] ≤ 2 K_T |t|² + 2 a² H[ν]`-type bound;
* `inner_normal_le_of_det` (Schur complement): if `H[t] ≥ μ |t|²` and `|⟪H ν, t⟫| ≤ β |t|` for
  `t ⊥ ν`, then `H[ν] ≤ 2 β² / μ + (2 / μ) ^ (n - 1) det H`;
* `det_le_of_inner_le` (Hadamard type): if `H[v] ≤ K |v|²` then `det H ≤ 2ⁿ K ^ (n - 1) H[u]`
  for every unit `u`.
-/

public section

namespace MongeAmpere

open Set
open scoped InnerProductSpace

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The rank-one map `v ↦ ⟪ν, v⟫ ν`. -/
noncomputable abbrev rankOneSelf (ν : E) : E →L[ℝ] E := (innerSL ℝ ν).smulRight ν

theorem rankOneSelf_apply (ν v : E) : rankOneSelf ν v = ⟪ν, v⟫_ℝ • ν := rfl

theorem det_id_add_smul_rankOne (c : ℝ) (ν : E) :
    (ContinuousLinearMap.id ℝ E + c • rankOneSelf ν).det = 1 + c * ‖ν‖ ^ 2 := by
  rw [det_eq_det_of_inner_single]
  have hM : (Matrix.of fun i j : Fin n =>
      ⟪(ContinuousLinearMap.id ℝ E + c • rankOneSelf ν) (EuclideanSpace.single j 1),
        EuclideanSpace.single i 1⟫_ℝ) =
      1 + Matrix.replicateCol Unit (fun i => c * ν i) *
        Matrix.replicateRow Unit (fun j => ν j) := by
    ext i j
    simp only [Matrix.of_apply, add_apply, ContinuousLinearMap.id_apply, smul_apply,
      rankOneSelf_apply, inner_add_left, EuclideanSpace.inner_single_right, Matrix.add_apply,
      Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      Finset.univ_unique, Finset.sum_singleton, PiLp.single_apply, one_mul, conj_trivial]
    by_cases h : i = j
    · subst h; simp; ring
    · simp [h]; ring
  rw [hM, Matrix.det_one_add_replicateCol_mul_replicateRow, EuclideanSpace.real_norm_sq_eq,
    dotProduct, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `det (α I + γ ν ⊗ ν) = α ^ (n - 1) (α + γ |ν|²)` for `α ≠ 0`, `n ≥ 1`. -/
theorem det_smul_id_add_smul_rankOneSelf [NeZero n] {α : ℝ} (hα : α ≠ 0) (γ : ℝ) (ν : E) :
    (α • ContinuousLinearMap.id ℝ E + γ • rankOneSelf ν).det =
      α ^ (n - 1) * (α + γ * ‖ν‖ ^ 2) := by
  have h : α • ContinuousLinearMap.id ℝ E + γ • rankOneSelf ν =
      α • (ContinuousLinearMap.id ℝ E + (γ / α) • rankOneSelf ν) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hα]
  have hp : α ^ n = α ^ (n - 1) * α := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (NeZero.ne n))]
  rw [h, det_smul_euclidean, det_id_add_smul_rankOne, hp]
  field_simp

theorem inner_smul_id_add_rankOne (α γ : ℝ) (ν u v : E) :
    ⟪(α • ContinuousLinearMap.id ℝ E + γ • rankOneSelf ν) u, v⟫_ℝ =
      α * ⟪u, v⟫_ℝ + γ * (⟪ν, u⟫_ℝ * ⟪ν, v⟫_ℝ) := by
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, rankOneSelf_apply,
    inner_add_left, real_inner_smul_left]

theorem inner_smul_id_add_rankOne_symm (α γ : ℝ) (ν u v : E) :
    ⟪(α • ContinuousLinearMap.id ℝ E + γ • rankOneSelf ν) u, v⟫_ℝ =
      ⟪u, (α • ContinuousLinearMap.id ℝ E + γ • rankOneSelf ν) v⟫_ℝ := by
  rw [inner_smul_id_add_rankOne,
    real_inner_comm ((α • ContinuousLinearMap.id ℝ E + γ • rankOneSelf ν) v) u,
    inner_smul_id_add_rankOne,
    real_inner_comm u v]
  ring

/-- Orthogonal decomposition `v = t + ⟪ν, v⟫ ν` along a unit vector `ν`. -/
theorem inner_tangentPart {ν : E} (hν : ‖ν‖ = 1) (v : E) : ⟪ν, v - ⟪ν, v⟫_ℝ • ν⟫_ℝ = 0 := by
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hν]
  ring

theorem norm_sq_eq_tangentPart {ν : E} (hν : ‖ν‖ = 1) (v : E) :
    ‖v‖ ^ 2 = ‖v - ⟪ν, v⟫_ℝ • ν‖ ^ 2 + ⟪ν, v⟫_ℝ ^ 2 := by
  have h := inner_tangentPart hν v
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  set a := ⟪ν, v⟫_ℝ
  have h' : ⟪v - a • ν, ν⟫_ℝ = 0 := by rw [real_inner_comm]; exact h
  have hv : v = (v - a • ν) + a • ν := by abel
  conv_lhs => rw [hv]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h, h',
    real_inner_self_eq_norm_sq ν, hν]
  ring

section Quadratic

/-- `H[a + b] ≤ 2 H[a] + 2 H[b]` for symmetric positive semidefinite `H`. -/
theorem inner_add_le_two_mul {H : E →L[ℝ] E}
    (hH : ∀ u v, ⟪H u, v⟫_ℝ = ⟪u, H v⟫_ℝ)
    (hpsd : ∀ v, 0 ≤ ⟪H v, v⟫_ℝ) (a b : E) :
    ⟪H (a + b), a + b⟫_ℝ ≤ 2 * ⟪H a, a⟫_ℝ + 2 * ⟪H b, b⟫_ℝ := by
  have h := hpsd (a - b)
  have hab : ⟪H b, a⟫_ℝ = ⟪H a, b⟫_ℝ := by rw [hH, real_inner_comm]
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right] at h ⊢
  linarith

/-- Quadratic bound from bounds in the tangential directions `ν^⊥` and the normal `ν`. -/
theorem inner_le_of_tangential_normal {H : E →L[ℝ] E}
    (hH : ∀ u v, ⟪H u, v⟫_ℝ = ⟪u, H v⟫_ℝ)
    (hpsd : ∀ v, 0 ≤ ⟪H v, v⟫_ℝ) {ν : E} (hν : ‖ν‖ = 1) {KT KN : ℝ}
    (hT : ∀ t, ⟪ν, t⟫_ℝ = 0 → ⟪H t, t⟫_ℝ ≤ KT * ‖t‖ ^ 2) (hN : ⟪H ν, ν⟫_ℝ ≤ KN) (v : E) :
    ⟪H v, v⟫_ℝ ≤ 2 * max KT KN * ‖v‖ ^ 2 := by
  set a := ⟪ν, v⟫_ℝ
  set t := v - a • ν
  have hv : v = t + a • ν := by simp [t]
  have h1 := inner_add_le_two_mul hH hpsd t (a • ν)
  rw [← hv] at h1
  have h2 := hT t (inner_tangentPart hν v)
  have h3 : ⟪H (a • ν), a • ν⟫_ℝ ≤ KN * a ^ 2 := by
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    nlinarith [sq_nonneg a]
  have h4 := norm_sq_eq_tangentPart hν v
  have h5 : KT * ‖t‖ ^ 2 ≤ max KT KN * ‖t‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have h6 : KN * a ^ 2 ≤ max KT KN * a ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  rw [h4]
  linarith

/-- **Schur complement bound.** If `H ≥ 0` is symmetric, `H[t] ≥ μ |t|²` and
`|⟪H ν, t⟫| ≤ β |t|` for `t ⊥ ν` (`|ν| = 1`, `μ > 0`), then
`H[ν] ≤ 2 β² / μ + (2 / μ) ^ (n - 1) det H`. -/
theorem inner_normal_le_of_det {H : E →L[ℝ] E}
    [NeZero n] (hH : ∀ u v, ⟪H u, v⟫_ℝ = ⟪u, H v⟫_ℝ)
    (hpsd : ∀ v, 0 ≤ ⟪H v, v⟫_ℝ) {ν : E} (hν : ‖ν‖ = 1) {μ β : ℝ} (hμ : 0 < μ)
    (hT : ∀ t, ⟪ν, t⟫_ℝ = 0 → μ * ‖t‖ ^ 2 ≤ ⟪H t, t⟫_ℝ)
    (hTN : ∀ t, ⟪ν, t⟫_ℝ = 0 → |⟪H ν, t⟫_ℝ| ≤ β * ‖t‖) :
    ⟪H ν, ν⟫_ℝ ≤ 2 * β ^ 2 / μ + (2 / μ) ^ (n - 1) * H.det := by
  have hdet0 : 0 ≤ H.det := by
    have := pow_le_det_of_inner_ge hH le_rfl fun v => by rw [zero_mul]; exact hpsd v
    rwa [zero_pow (NeZero.ne n)] at this
  set c := ⟪H ν, ν⟫_ℝ
  set s := c - 2 * β ^ 2 / μ with hs
  by_cases hs0 : s ≤ 0
  · have : 0 ≤ (2 / μ) ^ (n - 1) * H.det := by positivity
    linarith
  push Not at hs0
  set D := (μ / 2) • ContinuousLinearMap.id ℝ E + (s - μ / 2) • rankOneSelf ν
  have hDsymm := inner_smul_id_add_rankOne_symm (μ / 2) (s - μ / 2) ν
  have hDq : ∀ v, ⟪D v, v⟫_ℝ = μ / 2 * ‖v - ⟪ν, v⟫_ℝ • ν‖ ^ 2 + s * ⟪ν, v⟫_ℝ ^ 2 := by
    intro v
    rw [inner_smul_id_add_rankOne, real_inner_self_eq_norm_sq, norm_sq_eq_tangentPart hν v]
    ring
  have hD0 : ∀ v, 0 ≤ ⟪D v, v⟫_ℝ := fun v => by rw [hDq]; positivity
  have hDH : ∀ v, ⟪D v, v⟫_ℝ ≤ ⟪H v, v⟫_ℝ := by
    intro v
    rw [hDq]
    set a := ⟪ν, v⟫_ℝ
    set t := v - a • ν
    have hv : v = t + a • ν := by simp [t]
    have ht0 : ⟪ν, t⟫_ℝ = 0 := inner_tangentPart hν v
    have hexp : ⟪H v, v⟫_ℝ = ⟪H t, t⟫_ℝ + 2 * a * ⟪H ν, t⟫_ℝ + a ^ 2 * c := by
      have hc : ⟪H t, ν⟫_ℝ = ⟪H ν, t⟫_ℝ := by rw [hH, real_inner_comm]
      rw [hv]
      simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, hc]
      ring
    rw [hexp]
    have h1 := hT t ht0
    have h2 := hTN t ht0
    have h3 : -(|a| * (β * ‖t‖)) ≤ a * ⟪H ν, t⟫_ℝ := by
      have := abs_mul a ⟪H ν, t⟫_ℝ
      have h4 : |a * ⟪H ν, t⟫_ℝ| ≤ |a| * (β * ‖t‖) := by
        rw [this]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg a)
      linarith [neg_abs_le (a * ⟪H ν, t⟫_ℝ)]
    have h5 : 0 ≤ (μ * ‖t‖ - 2 * |a| * β) ^ 2 := sq_nonneg _
    have h6 : 2 * (|a| * (β * ‖t‖)) ≤ μ / 2 * ‖t‖ ^ 2 + 2 * a ^ 2 * β ^ 2 / μ := by
      rw [← sq_abs a]
      have key : μ / 2 * ‖t‖ ^ 2 + 2 * |a| ^ 2 * β ^ 2 / μ - 2 * (|a| * (β * ‖t‖)) =
          (μ * ‖t‖ - 2 * |a| * β) ^ 2 / (2 * μ) := by
        field_simp
        ring
      have := div_nonneg h5 (by positivity : (0 : ℝ) ≤ 2 * μ)
      linarith
    have h7 : s * a ^ 2 = a ^ 2 * c - 2 * a ^ 2 * β ^ 2 / μ := by rw [hs]; ring
    nlinarith
  have hle := det_le_det_of_inner_le hH hDsymm hD0 hDH
  have hdetD : D.det = (μ / 2) ^ (n - 1) * s := by
    rw [det_smul_id_add_smul_rankOneSelf (by positivity) _ ν, hν]
    ring
  rw [hdetD] at hle
  have hp : (2 / μ) ^ (n - 1) * (μ / 2) ^ (n - 1) = 1 := by
    rw [← mul_pow, div_mul_div_comm, mul_comm 2 μ, div_self (by positivity), one_pow]
  have : s ≤ (2 / μ) ^ (n - 1) * H.det := by
    calc s = (2 / μ) ^ (n - 1) * ((μ / 2) ^ (n - 1) * s) := by rw [← mul_assoc, hp, one_mul]
      _ ≤ (2 / μ) ^ (n - 1) * H.det := mul_le_mul_of_nonneg_left hle (by positivity)
  linarith

/-- **Hadamard-type bound.** If `0 ≤ H[v] ≤ K |v|²` (`H` symmetric, `K > 0`) and `|u| = 1`, then
`det H ≤ 2ⁿ K ^ (n - 1) H[u]`. -/
theorem det_le_of_inner_le {H : E →L[ℝ] E}
    [NeZero n] (hH : ∀ u v, ⟪H u, v⟫_ℝ = ⟪u, H v⟫_ℝ)
    (hpsd : ∀ v, 0 ≤ ⟪H v, v⟫_ℝ) {K : ℝ} (hK : 0 < K) (hle : ∀ v, ⟪H v, v⟫_ℝ ≤ K * ‖v‖ ^ 2)
    {u : E} (hu : ‖u‖ = 1) : H.det ≤ 2 ^ n * K ^ (n - 1) * ⟪H u, u⟫_ℝ := by
  set m := ⟪H u, u⟫_ℝ
  set D := (2 * K) • ContinuousLinearMap.id ℝ E + (2 * m - 2 * K) • rankOneSelf u
  have hDsymm := inner_smul_id_add_rankOne_symm (2 * K) (2 * m - 2 * K) u
  have hDH : ∀ v, ⟪H v, v⟫_ℝ ≤ ⟪D v, v⟫_ℝ := by
    intro v
    rw [inner_smul_id_add_rankOne, real_inner_self_eq_norm_sq, norm_sq_eq_tangentPart hu v]
    set a := ⟪u, v⟫_ℝ
    set t := v - a • u
    have hv : v = t + a • u := by simp [t]
    have h1 := inner_add_le_two_mul hH hpsd t (a • u)
    rw [← hv] at h1
    have h2 := hle t
    have h3 : ⟪H (a • u), a • u⟫_ℝ = a ^ 2 * m := by
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    rw [h3] at h1
    nlinarith
  have hle' := det_le_det_of_inner_le hDsymm hH hpsd hDH
  have hdetD : D.det = 2 ^ n * K ^ (n - 1) * m := by
    rw [det_smul_id_add_smul_rankOneSelf (by positivity) _ u, hu]
    have hp : (2 : ℝ) ^ n = 2 ^ (n - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (NeZero.ne n))]
    rw [mul_pow, hp]
    ring
  rwa [hdetD] at hle'

end Quadratic

end MongeAmpere

end
