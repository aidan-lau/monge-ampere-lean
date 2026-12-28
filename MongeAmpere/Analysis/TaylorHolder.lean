/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Taylor remainder and norm of a symmetric form

* `norm_sub_taylor_two_le_of_holder`: the second-order Taylor remainder of a function whose second
  derivative is Hölder continuous, with the sharp constant `1 / ((1 + α)(2 + α))`;
* `norm_le_of_abs_apply_self_le`: a symmetric bilinear form with `|B(v, v)| ≤ c |v|²` has norm at
  most `c`.
-/

public section

open Set Metric
open scoped RealInnerProductSpace

namespace MongeAmpere

section Taylor

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Second-order Taylor remainder, Hölder case** (sharp constant): if `f` is `C²` on an open
set `U ⊇ K` with `K` convex, `x₀, x ∈ K`, `α ≥ 0` and
`‖D²f(y) - D²f(x₀)‖ ≤ H ‖y - x₀‖^α` for `y ∈ K`, then
`‖f x - (f x₀ + Df(x₀)h + ½ D²f(x₀)(h, h))‖ ≤ H / ((1 + α)(2 + α)) ‖h‖^{2+α}`, `h = x - x₀`. -/
theorem norm_sub_taylor_two_le_of_holder {f : E → F} {U K : Set E} {x₀ x : E} {H α : ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hKU : K ⊆ U) (hK : Convex ℝ K)
    (hx₀ : x₀ ∈ K) (hx : x ∈ K) (hα : 0 ≤ α)
    (hH : ∀ y ∈ K, ‖fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ f) x₀‖ ≤ H * ‖y - x₀‖ ^ α) :
    ‖f x - (f x₀ + fderiv ℝ f x₀ (x - x₀)
        + (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) x₀ (x - x₀) (x - x₀))‖
      ≤ H / ((1 + α) * (2 + α)) * ‖x - x₀‖ ^ (2 + α) := by
  have hcd : ∀ y ∈ U, ContDiffAt ℝ 2 f y := fun y hy => hf.contDiffAt (hU.mem_nhds hy)
  have hdiff : ∀ y ∈ U, DifferentiableAt ℝ f y := fun y hy =>
    (hcd y hy).differentiableAt (by norm_num)
  have hdiff2 : ∀ y ∈ U, DifferentiableAt ℝ (fderiv ℝ f) y := fun y hy =>
    ((hcd y hy).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  set h := x - x₀ with hh
  set D2 := fderiv ℝ (fderiv ℝ f) x₀
  set c := H * ‖h‖ ^ (2 + α) with hc
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t • h ∈ K := fun t ht => hK.add_smul_sub_mem hx₀ hx ht
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x₀ + s • h) h t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const h).const_add x₀
  -- first comparison: `ψ`
  let ψ : ℝ → F := fun t => fderiv ℝ f (x₀ + t • h) h - fderiv ℝ f x₀ h - t • D2 h h
  let ψ' : ℝ → F := fun t => fderiv ℝ (fderiv ℝ f) (x₀ + t • h) h h - D2 h h
  have hψ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := by
    intro t ht
    have h1 := (hdiff2 _ (hKU (hseg t ht))).hasFDerivAt.comp_hasDerivAt t (hline t)
    have h1' : HasDerivAt (fun s : ℝ => fderiv ℝ f (x₀ + s • h) h)
        (fderiv ℝ (fderiv ℝ f) (x₀ + t • h) h h) t := by
      simpa using h1.clm_apply (hasDerivAt_const t h)
    have h2 := (hasDerivAt_id t).smul_const (D2 h h)
    simpa [ψ, ψ'] using (h1'.sub_const (fderiv ℝ f x₀ h)).fun_sub h2
  have hψ'b : ∀ t ∈ Icc (0 : ℝ) 1, ‖ψ' t‖ ≤ c * t ^ α := by
    intro t ht
    calc ‖ψ' t‖ = ‖(fderiv ℝ (fderiv ℝ f) (x₀ + t • h) - D2) h h‖ := by simp [ψ']
      _ ≤ ‖fderiv ℝ (fderiv ℝ f) (x₀ + t • h) - D2‖ * ‖h‖ * ‖h‖ :=
          ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ H * ‖x₀ + t • h - x₀‖ ^ α * ‖h‖ * ‖h‖ := by
          gcongr
          exact hH _ (hseg t ht)
      _ = c * t ^ α := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1,
            Real.mul_rpow ht.1 (norm_nonneg h), hc, Real.rpow_add' (norm_nonneg h)
              (by linarith), Real.rpow_two]
          ring
  have hB1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => c * s ^ (1 + α) / (1 + α))
      (c * t ^ α) t := by
    intro t
    have h := ((Real.hasDerivAt_rpow_const (x := t) (p := 1 + α) (Or.inr (by linarith))).const_mul
      c).div_const (1 + α)
    convert h using 1
    rw [add_sub_cancel_left]
    field_simp
  have hψ1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖ψ t‖ ≤ c * t ^ (1 + α) / (1 + α) := by
    intro t ht
    have hcont : ContinuousOn ψ (Icc 0 t) := fun s hs =>
      (hψ s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary hcont
      (fun s hs => (hψ s ⟨hs.1, hs.2.le.trans ht.2⟩).hasDerivWithinAt)
      (by simp [ψ, Real.zero_rpow (by linarith : (1 + α) ≠ 0)])
      hB1
      (fun s hs => hψ'b s ⟨hs.1, hs.2.le.trans ht.2⟩) (right_mem_Icc.2 ht.1)
  -- second comparison: `φ`
  let φ : ℝ → F := fun t =>
    f (x₀ + t • h) - f x₀ - t • fderiv ℝ f x₀ h - (t ^ 2 / 2) • D2 h h
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (ψ t) t := by
    intro t ht
    have h1 := (hdiff _ (hKU (hseg t ht))).hasFDerivAt.comp_hasDerivAt t (hline t)
    have h2 := (hasDerivAt_id t).smul_const (fderiv ℝ f x₀ h)
    have h3 := (((hasDerivAt_pow 2 t).div_const 2)).smul_const (D2 h h)
    refine (((h1.sub_const (f x₀)).fun_sub h2).fun_sub h3).congr_deriv ?_
    simp only [ψ, one_smul]
    norm_num
  have hB2 : ∀ t : ℝ, HasDerivAt
      (fun s : ℝ => c * s ^ (2 + α) / ((1 + α) * (2 + α))) (c * t ^ (1 + α) / (1 + α)) t := by
    intro t
    have h := ((Real.hasDerivAt_rpow_const (x := t) (p := 2 + α) (Or.inr (by linarith))).const_mul
      c).div_const ((1 + α) * (2 + α))
    convert h using 1
    rw [show 2 + α - 1 = 1 + α by ring]
    field_simp
  have hcont : ContinuousOn φ (Icc 0 1) := fun t ht =>
    (hφ t ht).continuousAt.continuousWithinAt
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary hcont
    (fun t ht => (hφ t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [φ, Real.zero_rpow (by linarith : (2 + α) ≠ 0)])
    hB2 (fun t ht => hψ1 t (Ico_subset_Icc_self ht))
    (right_mem_Icc.2 zero_le_one)
  have hφ1 : φ 1 = f x - (f x₀ + fderiv ℝ f x₀ h + (1 / 2 : ℝ) • D2 h h) := by
    simp only [φ, one_smul, hh, add_sub_cancel, one_pow]
    abel
  rw [← hφ1]
  calc ‖φ 1‖ ≤ c * (1 : ℝ) ^ (2 + α) / ((1 + α) * (2 + α)) := key
    _ = H / ((1 + α) * (2 + α)) * ‖h‖ ^ (2 + α) := by
      rw [Real.one_rpow, hc]
      ring

end Taylor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A bilinear form `B` on a real inner product space with `B v w = B w v` and
`|B v v| ≤ c ‖v‖²` has norm at most `c` (polarization and the parallelogram law). -/
theorem norm_le_of_abs_apply_self_le {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : ∀ v w, B v w = B w v)
    {c : ℝ} (hc : 0 ≤ c) (hq : ∀ v, |B v v| ≤ c * ‖v‖ ^ 2) : ‖B‖ ≤ c := by
  -- the unit case
  have hunit : ∀ v w : E, ‖v‖ = 1 → ‖w‖ = 1 → |B v w| ≤ c := by
    intro v w hv hw
    have hpol : 4 * B v w = B (v + w) (v + w) - B (v - w) (v - w) := by
      simp only [map_add, map_sub, add_apply, sub_apply,
        hB w v]
      ring
    have hpar : ‖v + w‖ ^ 2 + ‖v - w‖ ^ 2 = 4 := by
      have := parallelogram_law_with_norm ℝ v w
      rw [hv, hw] at this
      nlinarith [this]
    have h1 := hq (v + w)
    have h2 := hq (v - w)
    rw [abs_le] at h1 h2 ⊢
    constructor <;> nlinarith
  refine ContinuousLinearMap.opNorm_le_bound₂ B hc fun v w => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h := hunit (‖v‖⁻¹ • v) (‖w‖⁻¹ • w) (by rw [norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ hv'.ne']) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw'.ne'])
  simp only [map_smul, smul_apply, smul_eq_mul, abs_mul,
    abs_inv, abs_norm] at h
  rw [mul_left_comm] at h
  rw [Real.norm_eq_abs]
  calc |B v w| = ‖v‖ * ‖w‖ * (‖v‖⁻¹ * (‖w‖⁻¹ * |B v w|)) := by field_simp
    _ ≤ ‖v‖ * ‖w‖ * c := by gcongr
    _ = c * ‖v‖ * ‖w‖ := by ring

end MongeAmpere
