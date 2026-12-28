/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Calculus along lines for the Schauder estimate

Infrastructure for the interior Schauder estimate (F9) (`w2p:F:schauder`): second-order
Taylor-type bounds along segments for a function `u` which is `C²` on an open set `U`, and the
polarization bound for the norm of a symmetric bilinear map.

## Main results

* `abs_sub_sub_deriv_le`: one-dimensional second-order remainder bound
  `|k 1 - k 0 - k' 0| ≤ sup_{[0,1]} |k''|`.
* `abs_symmDiff_sub_le`: `|u(p+h) + u(p-h) - 2u(p) - D²u(p)(h,h)| ≤ K` when
  `|D²u(p+sh)(h,h) + D²u(p-sh)(h,h) - 2 D²u(p)(h,h)| ≤ K` on `[0,1]`.
* `abs_symmDiff_sub_symmDiff_le`: the analogous bound for the difference of the second
  differences at two base points.
* `abs_antiDiff_sub_le`: `|u(p+h) - u(p-h) - 2 Du(p) h| ≤ K` when
  `|D²u(p+sh)(h,h) - D²u(p-sh)(h,h)| ≤ K` on `[0,1]`.
* `norm_le_two_mul_of_isSymm`: `‖S‖ ≤ 2M` for a symmetric bilinear `S` with `|S e e| ≤ M` on
  unit vectors.
-/

public section

namespace MongeAmpere

open Set Metric

/-- One-dimensional second-order remainder bound. -/
theorem abs_sub_sub_deriv_le {k k₁ k₂ : ℝ → ℝ} {K : ℝ}
    (hk : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt k (k₁ s) s)
    (hk₁ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt k₁ (k₂ s) s)
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, |k₂ s| ≤ K) :
    |k 1 - k 0 - k₁ 0| ≤ K := by
  -- first: `|k₁ s - k₁ 0| ≤ K * s`
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1, ‖k₁ s - k₁ 0‖ ≤ K * (s - 0) :=
    norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs => (hk₁ s hs).hasDerivWithinAt)
      (fun s hs => by
        rw [Real.norm_eq_abs]; exact hK s (Ico_subset_Icc_self hs))
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 ⟨le_rfl, zero_le_one⟩)
  set m : ℝ → ℝ := fun s => k s - s * k₁ 0 with hm
  have hmd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt m (k₁ s - k₁ 0) (Icc 0 1) s := by
    intro s hs
    have h' : HasDerivAt (fun t : ℝ => t * k₁ 0) (k₁ 0) s := by
      simpa using (hasDerivAt_id s).mul_const (k₁ 0)
    exact ((hk s hs).sub h').hasDerivWithinAt
  have h2 := norm_image_sub_le_of_norm_deriv_le_segment' hmd
    (fun s hs => by
      have := h1 s (Ico_subset_Icc_self hs)
      calc ‖k₁ s - k₁ 0‖ ≤ K * (s - 0) := this
        _ ≤ K := by nlinarith [hs.1, hs.2]) 1 ⟨zero_le_one, le_rfl⟩
  simp only [hm, Real.norm_eq_abs] at h2
  convert h2 using 2 <;> ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Derivatives of `u` and of `Du · h` along the line `t ↦ p + t h`, at points inside an open set
on which `u` is `C²`. -/
theorem hasDerivAt_line_two {u : E → ℝ} {U : Set E} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (p h : E) {s : ℝ} (hs : p + s • h ∈ U) :
    HasDerivAt (fun t : ℝ => u (p + t • h)) (fderiv ℝ u (p + s • h) h) s ∧
      HasDerivAt (fun t : ℝ => fderiv ℝ u (p + t • h) h)
        (fderiv ℝ (fderiv ℝ u) (p + s • h) h h) s := by
  have hl : HasDerivAt (fun t : ℝ => p + t • h) h s := by
    simpa using ((hasDerivAt_id s).smul_const h).const_add p
  have hd : DifferentiableAt ℝ u (p + s • h) :=
    (hu.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hs)
  have hd' : DifferentiableAt ℝ (fderiv ℝ u) (p + s • h) :=
    ((hu.fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn
      (by norm_num)).differentiableAt (hU.mem_nhds hs)
  refine ⟨hd.hasFDerivAt.comp_hasDerivAt s hl, ?_⟩
  have h2 : HasFDerivAt (fun y => fderiv ℝ u y h) ((fderiv ℝ (fderiv ℝ u) (p + s • h)).flip h)
      (p + s • h) := by
    have := hd'.hasFDerivAt.clm_apply (hasFDerivAt_const h (p + s • h))
    simpa using this
  exact h2.comp_hasDerivAt s hl

/-- Derivatives of the symmetric sum `t ↦ u(p + t h) + u(p - t h)`. -/
theorem hasDerivAt_symm_line {u : E → ℝ} {U : Set E} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (p h : E) {s : ℝ} (hs₁ : p + s • h ∈ U) (hs₂ : p - s • h ∈ U) :
    HasDerivAt (fun t : ℝ => u (p + t • h) + u (p - t • h))
        (fderiv ℝ u (p + s • h) h - fderiv ℝ u (p - s • h) h) s ∧
      HasDerivAt (fun t : ℝ => fderiv ℝ u (p + t • h) h - fderiv ℝ u (p - t • h) h)
        (fderiv ℝ (fderiv ℝ u) (p + s • h) h h + fderiv ℝ (fderiv ℝ u) (p - s • h) h h) s := by
  have hs₂' : p + s • (-h) ∈ U := by rwa [smul_neg, ← sub_eq_add_neg]
  obtain ⟨a1, a2⟩ := hasDerivAt_line_two hU hu p h hs₁
  obtain ⟨b1, b2⟩ := hasDerivAt_line_two hU hu p (-h) hs₂'
  have e1 : ∀ t : ℝ, p + t • (-h) = p - t • h := fun t => by rw [smul_neg, ← sub_eq_add_neg]
  simp only [e1, map_neg, neg_apply, neg_neg] at b1 b2
  refine ⟨?_, ?_⟩
  · convert a1.add b1 using 1
  · convert a2.add b2 using 1

/-- Derivatives of the antisymmetric difference `t ↦ u(p + t h) - u(p - t h)`. -/
theorem hasDerivAt_anti_line {u : E → ℝ} {U : Set E} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (p h : E) {s : ℝ} (hs₁ : p + s • h ∈ U) (hs₂ : p - s • h ∈ U) :
    HasDerivAt (fun t : ℝ => u (p + t • h) - u (p - t • h))
        (fderiv ℝ u (p + s • h) h + fderiv ℝ u (p - s • h) h) s ∧
      HasDerivAt (fun t : ℝ => fderiv ℝ u (p + t • h) h + fderiv ℝ u (p - t • h) h)
        (fderiv ℝ (fderiv ℝ u) (p + s • h) h h - fderiv ℝ (fderiv ℝ u) (p - s • h) h h) s := by
  have hs₂' : p + s • (-h) ∈ U := by rwa [smul_neg, ← sub_eq_add_neg]
  obtain ⟨a1, a2⟩ := hasDerivAt_line_two hU hu p h hs₁
  obtain ⟨b1, b2⟩ := hasDerivAt_line_two hU hu p (-h) hs₂'
  have e1 : ∀ t : ℝ, p + t • (-h) = p - t • h := fun t => by rw [smul_neg, ← sub_eq_add_neg]
  simp only [e1, map_neg, neg_apply, neg_neg] at b1 b2
  refine ⟨?_, ?_⟩
  · convert a1.sub b1 using 1; ring
  · convert a2.sub b2 using 1
    funext t; simp [sub_eq_add_neg]

/-- **Second difference against the Hessian.** If `u` is `C²` on an open set containing the
segment `[p - h, p + h]` and `|D²u(p+sh)(h,h) + D²u(p-sh)(h,h) - 2 D²u(p)(h,h)| ≤ K` for
`s ∈ [0,1]`, then `|u(p+h) + u(p-h) - 2u(p) - D²u(p)(h,h)| ≤ K`. -/
theorem abs_symmDiff_sub_le {u : E → ℝ} {U : Set E} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    {p h : E} (hseg : ∀ s ∈ Icc (0 : ℝ) 1, p + s • h ∈ U ∧ p - s • h ∈ U) {K : ℝ}
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, |fderiv ℝ (fderiv ℝ u) (p + s • h) h h +
      fderiv ℝ (fderiv ℝ u) (p - s • h) h h - 2 * fderiv ℝ (fderiv ℝ u) p h h| ≤ K) :
    |u (p + h) + u (p - h) - 2 * u p - fderiv ℝ (fderiv ℝ u) p h h| ≤ K := by
  set c := fderiv ℝ (fderiv ℝ u) p h h
  have key := abs_sub_sub_deriv_le (k := fun t => u (p + t • h) + u (p - t • h) - t ^ 2 * c)
    (k₁ := fun t => fderiv ℝ u (p + t • h) h - fderiv ℝ u (p - t • h) h - 2 * t * c)
    (k₂ := fun t => fderiv ℝ (fderiv ℝ u) (p + t • h) h h +
      fderiv ℝ (fderiv ℝ u) (p - t • h) h h - 2 * c)
    (fun s hs => by
      have := ((hasDerivAt_symm_line hU hu p h (hseg s hs).1 (hseg s hs).2).1).sub
        ((hasDerivAt_pow 2 s).mul_const c)
      convert this using 1; norm_num)
    (fun s hs => by
      have := ((hasDerivAt_symm_line hU hu p h (hseg s hs).1 (hseg s hs).2).2).sub
        (((hasDerivAt_id s).const_mul 2).mul_const c)
      convert this using 1
      all_goals first | (funext t; simp) | norm_num)
    hK
  convert key using 2
  simp; ring

/-- **Difference of two second differences.** -/
theorem abs_symmDiff_sub_symmDiff_le {u : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) {p q h : E}
    (hp : ∀ s ∈ Icc (0 : ℝ) 1, p + s • h ∈ U ∧ p - s • h ∈ U)
    (hq : ∀ s ∈ Icc (0 : ℝ) 1, q + s • h ∈ U ∧ q - s • h ∈ U) {K : ℝ}
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, |fderiv ℝ (fderiv ℝ u) (p + s • h) h h +
      fderiv ℝ (fderiv ℝ u) (p - s • h) h h - (fderiv ℝ (fderiv ℝ u) (q + s • h) h h +
      fderiv ℝ (fderiv ℝ u) (q - s • h) h h)| ≤ K) :
    |(u (p + h) + u (p - h) - 2 * u p) - (u (q + h) + u (q - h) - 2 * u q)| ≤ K := by
  have key := abs_sub_sub_deriv_le
    (k := fun t => u (p + t • h) + u (p - t • h) - (u (q + t • h) + u (q - t • h)))
    (k₁ := fun t => fderiv ℝ u (p + t • h) h - fderiv ℝ u (p - t • h) h -
      (fderiv ℝ u (q + t • h) h - fderiv ℝ u (q - t • h) h))
    (k₂ := fun t => fderiv ℝ (fderiv ℝ u) (p + t • h) h h +
      fderiv ℝ (fderiv ℝ u) (p - t • h) h h - (fderiv ℝ (fderiv ℝ u) (q + t • h) h h +
      fderiv ℝ (fderiv ℝ u) (q - t • h) h h))
    (fun s hs => ((hasDerivAt_symm_line hU hu p h (hp s hs).1 (hp s hs).2).1).sub
        ((hasDerivAt_symm_line hU hu q h (hq s hs).1 (hq s hs).2).1))
    (fun s hs => ((hasDerivAt_symm_line hU hu p h (hp s hs).1 (hp s hs).2).2).sub
        ((hasDerivAt_symm_line hU hu q h (hq s hs).1 (hq s hs).2).2))
    hK
  convert key using 2
  simp; ring

/-- **First-order antisymmetric difference.** -/
theorem abs_antiDiff_sub_le {u : E → ℝ} {U : Set E} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    {p h : E} (hseg : ∀ s ∈ Icc (0 : ℝ) 1, p + s • h ∈ U ∧ p - s • h ∈ U) {K : ℝ}
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, |fderiv ℝ (fderiv ℝ u) (p + s • h) h h -
      fderiv ℝ (fderiv ℝ u) (p - s • h) h h| ≤ K) :
    |u (p + h) - u (p - h) - 2 * fderiv ℝ u p h| ≤ K := by
  have key := abs_sub_sub_deriv_le (k := fun t => u (p + t • h) - u (p - t • h))
    (k₁ := fun t => fderiv ℝ u (p + t • h) h + fderiv ℝ u (p - t • h) h)
    (k₂ := fun t => fderiv ℝ (fderiv ℝ u) (p + t • h) h h -
      fderiv ℝ (fderiv ℝ u) (p - t • h) h h)
    (fun s hs => (hasDerivAt_anti_line hU hu p h (hseg s hs).1 (hseg s hs).2).1)
    (fun s hs => (hasDerivAt_anti_line hU hu p h (hseg s hs).1 (hseg s hs).2).2)
    hK
  convert key using 2
  simp; ring

/-- `|S v v| ≤ M ‖v‖²` from the bound on unit vectors. -/
theorem abs_apply_self_le_of_unit {S : E →L[ℝ] E →L[ℝ] ℝ} {M : ℝ}
    (hM : ∀ e : E, ‖e‖ = 1 → |S e e| ≤ M) (v : E) : |S v v| ≤ M * ‖v‖ ^ 2 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  set e : E := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    simp only [e, norm_smul, norm_inv, norm_norm]; field_simp
  have hve : v = ‖v‖ • e := by simp only [e, smul_smul]; field_simp; simp
  have := hM e he
  rw [hve]
  simp only [map_smul, smul_apply, smul_eq_mul, norm_smul, norm_norm, he,
    mul_one]
  rw [abs_mul, abs_mul, abs_of_pos hn]
  nlinarith

/-- **Polarization.** A symmetric bilinear map with `|S e e| ≤ M` on unit vectors has norm at most
`2M`. -/
theorem norm_le_two_mul_of_isSymm {S : E →L[ℝ] E →L[ℝ] ℝ} (hS : ∀ v w, S v w = S w v) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ e : E, ‖e‖ = 1 → |S e e| ≤ M) : ‖S‖ ≤ 2 * M := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun a ha =>
    ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun b hb => ?_
  have hpol : S a b = (S (a + b) (a + b) - S (a - b) (a - b)) / 4 := by
    simp only [map_add, map_sub, add_apply, sub_apply]
    rw [hS b a]; ring
  have h1 := abs_apply_self_le_of_unit hM (a + b)
  have h2 := abs_apply_self_le_of_unit hM (a - b)
  have n1 : ‖a + b‖ ≤ 2 := (norm_add_le _ _).trans (by rw [ha, hb]; norm_num)
  have n2 : ‖a - b‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [ha, hb]; norm_num)
  have m1 : M * ‖a + b‖ ^ 2 ≤ M * 4 := by
    apply mul_le_mul_of_nonneg_left _ hM0; nlinarith [norm_nonneg (a + b)]
  have m2 : M * ‖a - b‖ ^ 2 ≤ M * 4 := by
    apply mul_le_mul_of_nonneg_left _ hM0; nlinarith [norm_nonneg (a - b)]
  rw [Real.norm_eq_abs, hpol, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  rw [div_le_iff₀ (by norm_num)]
  calc |S (a + b) (a + b) - S (a - b) (a - b)|
      ≤ |S (a + b) (a + b)| + |S (a - b) (a - b)| := abs_sub _ _
    _ ≤ 2 * M * 4 := by linarith

end MongeAmpere

end
