/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Viscosity.StrictComparison
import MongeAmpere.Viscosity.Stability
import Mathlib.Topology.Order.Compact

/-!
# Lemma 4A: comparison of viscosity solutions with classical convex functions

Lemma 4A (`w2p:lem:4A`), from the strict comparison principle Lemma B of the 1990 restatement
(`ext:1990:lem:B`, `MongeAmpere.le_of_detHessianLE`, `MongeAmpere.le_of_detHessianGE`). The
viscosity inequalities with constant right-hand sides are the 1990 predicates (V1)/(V2)
(`w2p:def:visc#constant-rhs`).

Instead of perturbing the classical function `q` as in the source (`q_t = (1 ± t) q ∓ t c`), the
proof rescales the viscosity solution `u` (Lemma A of the 1990 restatement), which avoids
computing the Hessian of `q_t`; the inequality obtained, `(1 + t) q ≤ u + t c` (resp.
`u ≤ (1 - t) q + t c`), is the same. The convexity of `u` (both parts) and of `q` (part (b))
is not used.

## Main results

* `le_of_detHessianLE_of_le_det`: Lemma 4A (a).
* `le_of_detHessianGE_of_det_le`: Lemma 4A (b).
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace

variable {n : ℕ}

private theorem le_of_forall_mem_Ioo {A B c : ℝ}
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, A - B ≤ t * c) : A ≤ B := by
  by_contra hlt
  push Not at hlt
  set d := A - B with hd
  have hd0 : 0 < d := by linarith
  set t := min (1 / 2 : ℝ) (d / (2 * (|c| + 1))) with ht
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h1 := h t ⟨ht0, ht1⟩
  have h2 : t * (|c| + 1) ≤ d / 2 := by
    calc t * (|c| + 1) ≤ d / (2 * (|c| + 1)) * (|c| + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = d / 2 := by field_simp
  have h3 : t * c ≤ t * (|c| + 1) :=
    mul_le_mul_of_nonneg_left (by linarith [le_abs_self c]) ht0.le
  linarith

/-- **Lemma 4A (a)** (`w2p:lem:4A`): let `U` be a bounded convex domain, `u` continuous on
`closure U` with `det D²u ≤ Lam` in `U` (viscosity sense, `Lam > 0`), and `q` continuous on
`closure U`, `C²` and convex in `U` with `det D²q ≥ Lam` in `U`. If `q ≤ u` on `∂U` then `q ≤ u`
in `U`. -/
theorem le_of_detHessianLE_of_le_det [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    {u q : EuclideanSpace ℝ (Fin n) → ℝ} {Lam : ℝ} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hu : ContinuousOn u (closure U))
    (hq : ContinuousOn q (closure U)) (hq2 : ContDiffOn ℝ 2 q U) (hqc : ConvexOn ℝ U q)
    (hLam : 0 < Lam) (hLE : DetHessianLE U u Lam)
    (hdet : ∀ x ∈ U, Lam ≤ (fderiv ℝ (gradient q) x).det)
    (hbd : ∀ x ∈ frontier U, q x ≤ u x) :
    ∀ x ∈ U, q x ≤ u x := by
  intro x hx
  obtain ⟨xm, -, hmax⟩ := hUb.isCompact_closure.exists_isMaxOn ⟨x, subset_closure hx⟩ hq
  set c := q xm
  refine le_of_forall_mem_Ioo (c := c - q x) fun t ht => ?_
  have h1t : 0 < 1 + t := by linarith [ht.1]
  set s := (1 + t)⁻¹ with hs
  have hs0 : 0 < s := inv_pos.2 h1t
  have hs1 : s < 1 := inv_lt_one_of_one_lt₀ (by linarith [ht.1])
  have hss : s * (1 + t) = 1 := inv_mul_cancel₀ h1t.ne'
  have hLE' := (hLE.const_mul hs0).add_affine 0 (s * (t * c))
  have hcont : ContinuousOn
      (fun y : EuclideanSpace ℝ (Fin n) => s * u y + (⟪(0 : EuclideanSpace ℝ (Fin n)), y⟫_ℝ +
        s * (t * c))) (closure U) :=
    (continuousOn_const.mul hu).add (Continuous.continuousOn (by fun_prop))
  have hpsd : ∀ y ∈ U, ∀ v, 0 ≤ ⟪hessian q y v, v⟫_ℝ := fun y hy v =>
    hessian_inner_nonneg_of_convexOn (hq2.contDiffAt (hUo.mem_nhds hy))
      ⟨U, hUo.mem_nhds hy, hqc⟩ v
  have hdet' : ∀ y ∈ U, Lam * s ^ n < (hessian q y).det := fun y hy =>
    lt_of_lt_of_le (mul_lt_of_lt_one_right hLam (pow_lt_one₀ hs0.le hs1 (NeZero.ne n)))
      (hdet y hy)
  have hbd' : ∀ y ∈ frontier U,
      q y ≤ s * u y + (⟪(0 : EuclideanSpace ℝ (Fin n)), y⟫_ℝ + s * (t * c)) := by
    intro y hy
    have h1 := hbd y hy
    have h2 : q y ≤ c := hmax (frontier_subset_closure hy)
    rw [inner_zero_left, zero_add, ← mul_add]
    calc q y = s * ((1 + t) * q y) := by rw [← mul_assoc, hss, one_mul]
      _ ≤ s * (u y + t * c) := by
        refine mul_le_mul_of_nonneg_left ?_ hs0.le
        nlinarith [ht.1]
  have key := le_of_detHessianLE hUo hUb hcont hq hq2 hLE' hpsd hdet' hbd' x hx
  rw [inner_zero_left, zero_add, ← mul_add] at key
  have h3 := mul_le_mul_of_nonneg_left key h1t.le
  rw [← mul_assoc, mul_comm (1 + t) s, hss, one_mul] at h3
  linarith

/-- **Lemma 4A (b)** (`w2p:lem:4A`): let `U` be a bounded convex domain, `u` continuous on
`closure U` with `det D²u ≥ lam` in `U` (viscosity sense, `lam > 0`), and `q` continuous on
`closure U` and `C²` in `U` with `det D²q ≤ lam` in `U`. If `q ≥ u` on `∂U` then `q ≥ u` in
`U`. -/
theorem le_of_detHessianGE_of_det_le [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    {u q : EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hu : ContinuousOn u (closure U))
    (hq : ContinuousOn q (closure U)) (hq2 : ContDiffOn ℝ 2 q U)
    (hlam : 0 < lam) (hGE : DetHessianGE U u lam)
    (hdet : ∀ x ∈ U, (fderiv ℝ (gradient q) x).det ≤ lam)
    (hbd : ∀ x ∈ frontier U, u x ≤ q x) :
    ∀ x ∈ U, u x ≤ q x := by
  intro x hx
  obtain ⟨xm, -, hmax⟩ := hUb.isCompact_closure.exists_isMaxOn ⟨x, subset_closure hx⟩ hq
  set c := q xm
  refine le_of_forall_mem_Ioo (c := c - q x) fun t ht => ?_
  have h1t : 0 < 1 - t := by linarith [ht.2]
  set s := (1 - t)⁻¹ with hs
  have hs1 : 1 < s := one_lt_inv_iff₀.2 ⟨h1t, by linarith [ht.1]⟩
  have hs0 : 0 < s := one_pos.trans hs1
  have hss : s * (1 - t) = 1 := inv_mul_cancel₀ h1t.ne'
  have hGE' := (hGE.const_mul hs0).add_affine 0 (-(s * (t * c)))
  have hcont : ContinuousOn
      (fun y : EuclideanSpace ℝ (Fin n) => s * u y + (⟪(0 : EuclideanSpace ℝ (Fin n)), y⟫_ℝ +
        -(s * (t * c)))) (closure U) :=
    (continuousOn_const.mul hu).add (Continuous.continuousOn (by fun_prop))
  have hdet' : ∀ y ∈ U, (hessian q y).det < lam * s ^ n := fun y hy =>
    lt_of_le_of_lt (hdet y hy) (lt_mul_of_one_lt_right hlam (one_lt_pow₀ hs1 (NeZero.ne n)))
  have hbd' : ∀ y ∈ frontier U,
      s * u y + (⟪(0 : EuclideanSpace ℝ (Fin n)), y⟫_ℝ + -(s * (t * c))) ≤ q y := by
    intro y hy
    have h1 := hbd y hy
    have h2 : q y ≤ c := hmax (frontier_subset_closure hy)
    rw [inner_zero_left, zero_add, ← sub_eq_add_neg, ← mul_sub]
    calc s * (u y - t * c) ≤ s * ((1 - t) * q y) := by
          refine mul_le_mul_of_nonneg_left ?_ hs0.le
          nlinarith [ht.1]
      _ = q y := by rw [← mul_assoc, hss, one_mul]
  have key := le_of_detHessianGE hUo hUb hcont hq hq2 hGE' hdet' hbd' x hx
  rw [inner_zero_left, zero_add, ← sub_eq_add_neg, ← mul_sub] at key
  have h3 := mul_le_mul_of_nonneg_left key h1t.le
  rw [← mul_assoc, mul_comm (1 - t) s, hss, one_mul] at h3
  nlinarith

end MongeAmpere

end
