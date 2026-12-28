/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# One-dimensional a priori bounds for `v'' = F`

For `v : ℝ → ℝ` continuous on `[a, b]`, `C²` on `(a, b)` with `|v''| ≤ K` there, the first
derivative and the function itself are bounded in terms of `a, b, K, v a, v b`.
-/

public section

open Set

namespace MongeAmpere.OneDim

/-- `v'` is differentiable on `(a,b)` and `v` is differentiable there, for `v` `C²` on `(a,b)`. -/
theorem differentiableAt_deriv_of_contDiffOn_two {a b : ℝ} {v : ℝ → ℝ}
    (hd : ContDiffOn ℝ 2 v (Ioo a b)) {x : ℝ} (hx : x ∈ Ioo a b) :
    DifferentiableAt ℝ v x ∧ DifferentiableAt ℝ (deriv v) x := by
  have h2 : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) v (Ioo a b) := by
    have : ((1 : WithTop ℕ∞) + 1) = 2 := by norm_num
    rw [this]; exact hd
  obtain ⟨h1, -, h3⟩ := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).1 h2
  exact ⟨(h1.differentiableAt (isOpen_Ioo.mem_nhds hx)),
    ((h3.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hx))⟩

/-- The a priori bounds: `|v'| ≤ |v b - v a|/(b-a) + K (b-a)` and
`|v| ≤ |v a| + (that) (b-a)` on `(a,b)`. -/
theorem bounds {a b K : ℝ} (hab : a < b) {v : ℝ → ℝ}
    (hcont : ContinuousOn v (Icc a b)) (hd : ContDiffOn ℝ 2 v (Ioo a b))
    (hF : ∀ x ∈ Ioo a b, |deriv (deriv v) x| ≤ K) :
    (∀ x ∈ Ioo a b, |deriv v x| ≤ |v b - v a| / (b - a) + K * (b - a)) ∧
    (∀ x ∈ Ioo a b,
      |v x| ≤ |v a| + (|v b - v a| / (b - a) + K * (b - a)) * (b - a)) := by
  have hdiff : ∀ x ∈ Ioo a b, DifferentiableAt ℝ v x := fun x hx =>
    (differentiableAt_deriv_of_contDiffOn_two hd hx).1
  have hdiff2 : ∀ x ∈ Ioo a b, DifferentiableAt ℝ (deriv v) x := fun x hx =>
    (differentiableAt_deriv_of_contDiffOn_two hd hx).2
  have hlip : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, |deriv v y - deriv v x| ≤ K * |y - x| := by
    intro x hx y hy
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv v) (C := K) hdiff2
      (fun z hz => by simpa using hF z hz) (convex_Ioo a b) hx hy
    simpa using this
  obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope v hab hcont
    (fun x hx => (hdiff x hx).differentiableWithinAt)
  have hM1 : ∀ x ∈ Ioo a b, |deriv v x| ≤ |v b - v a| / (b - a) + K * (b - a) := by
    intro x hx
    have h1 := hlip c hc x hx
    have hK : 0 ≤ K := le_trans (abs_nonneg _) (hF c hc)
    have h2 : |x - c| ≤ b - a := by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hc.1, hc.2]
    have h3 : |deriv v c| = |v b - v a| / (b - a) := by
      rw [hcd, abs_div, abs_of_pos (sub_pos.2 hab)]
    calc |deriv v x| = |deriv v c + (deriv v x - deriv v c)| := by ring_nf
      _ ≤ |deriv v c| + |deriv v x - deriv v c| := abs_add_le _ _
      _ ≤ |v b - v a| / (b - a) + K * (b - a) := by
        rw [h3]; nlinarith [mul_le_mul_of_nonneg_left h2 hK]
  refine ⟨hM1, fun x hx => ?_⟩
  have hax : a < x := hx.1
  obtain ⟨ξ, hξ, hξd⟩ := exists_deriv_eq_slope v hax
    (hcont.mono (Icc_subset_Icc le_rfl hx.2.le))
    (fun y hy => (hdiff y ⟨hy.1, hy.2.trans hx.2⟩).differentiableWithinAt)
  have hξ' : ξ ∈ Ioo a b := ⟨hξ.1, hξ.2.trans hx.2⟩
  have h4 : v x - v a = deriv v ξ * (x - a) := by
    rw [hξd]; field_simp
  have h5 := hM1 ξ hξ'
  have hM0 : 0 ≤ |v b - v a| / (b - a) + K * (b - a) := le_trans (abs_nonneg _) h5
  have h6 : |v x - v a| ≤ (|v b - v a| / (b - a) + K * (b - a)) * (b - a) := by
    rw [h4, abs_mul, abs_of_pos (sub_pos.2 hax)]
    exact mul_le_mul h5 (by linarith [hx.2]) (sub_pos.2 hax).le hM0
  calc |v x| = |v a + (v x - v a)| := by ring_nf
    _ ≤ |v a| + |v x - v a| := abs_add_le _ _
    _ ≤ _ := by linarith

end MongeAmpere.OneDim
