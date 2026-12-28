/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Order.Filter.Basic

/-!
# The mean-value kernels for constant-coefficient operators

Infrastructure for the interior Schauder estimate (F9) (`w2p:F:schauder`). For a symmetric
operator `S` (in the application, the inverse of the frozen coefficient matrix) with
`θ |z|² ≤ ⟪S z, z⟫ ≤ θ⁻¹ |z|²` we use the quadratic form `Q z = ⟪S z, z⟫ / 2`, the kernel
`ρ = 2 (1 - Q)₊` and its "potential" `ψ = (1 - Q)₊²`, which satisfy `Dψ(z) = -ρ(z) ⟪S z, ·⟫`.
All bounds depend only on `θ` (and the dimension through Lebesgue measure of balls).

## Main results

* `kerQ`, `kerRho`, `kerPsi`: the quadratic form and the two kernels.
* `hasFDerivAt_kerPsi`: `Dψ(z) = -ρ(z) ⟪S z, ·⟫`.
* `kerRho_eq_zero_of_le`, `kerPsi_eq_zero_of_le`, `tsupport_kerRho_subset`,
  `tsupport_kerPsi_subset`: supports in `closedBall 0 (2 / θ)`.
* `integral_kerRho_ge`: `∫ ρ ≥ |B_θ|`.
* `integral_kerPsi_le`: `∫ ψ ≤ |B_{2/θ}|`.
* `abs_kerRho_sub_le`: `|ρ a - ρ b| ≤ θ⁻¹ ‖a - b‖ (‖a‖ + ‖b‖)`.
* `abs_integral_le_of_support`: `|∫ f| ≤ C |s|` for `f` supported in `s` with `|f| ≤ C`.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- The quadratic form `Q z = ⟪S z, z⟫ / 2`. -/
noncomputable def kerQ (S : (E n) →L[ℝ] (E n)) (z : E n) : ℝ := ⟪S z, z⟫_ℝ / 2

/-- The mean-value kernel `ρ = 2 (1 - Q)₊`. -/
noncomputable def kerRho (S : (E n) →L[ℝ] (E n)) (z : E n) : ℝ := 2 * max (1 - kerQ S z) 0

/-- The potential `ψ = (1 - Q)₊²`. -/
noncomputable def kerPsi (S : (E n) →L[ℝ] (E n)) (z : E n) : ℝ := (max (1 - kerQ S z) 0) ^ 2

/-- Symmetry and ellipticity of `S`. -/
def IsSymmElliptic (θ : ℝ) (S : (E n) →L[ℝ] (E n)) : Prop :=
  (∀ u v, ⟪S u, v⟫_ℝ = ⟪u, S v⟫_ℝ) ∧
    ∀ v, θ * ‖v‖ ^ 2 ≤ ⟪S v, v⟫_ℝ ∧ ⟪S v, v⟫_ℝ ≤ θ⁻¹ * ‖v‖ ^ 2

theorem hasDerivAt_max_sq (t : ℝ) : HasDerivAt (fun t : ℝ => (max t 0) ^ 2) (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have : (fun t : ℝ => (max t 0) ^ 2) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [eventually_lt_nhds ht] with s hs
      simp [max_eq_right hs.le]
    rw [max_eq_right ht.le, mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq this
  · simp only [max_self, mul_zero]
    rw [hasDerivAt_iff_isLittleO]
    simp only [max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      smul_zero]
    refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with s hs
    rw [mem_ball, Real.dist_eq, sub_zero] at hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    have h1 : |max s 0| ≤ |s| := by
      rcases le_total s 0 with h | h
      · simp [max_eq_right h]
      · simp [max_eq_left h]
    calc |max s 0| ^ 2 ≤ |s| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = |s| * |s| := sq _
      _ ≤ ε * |s| := mul_le_mul_of_nonneg_right hs.le (abs_nonneg _)
  · have hev : (fun t : ℝ => (max t 0) ^ 2) =ᶠ[𝓝 t] fun s => s ^ 2 := by
      filter_upwards [eventually_gt_nhds ht] with s hs
      simp [max_eq_left hs.le]
    rw [max_eq_left ht.le]
    have := hasDerivAt_pow 2 t
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at this
    exact this.congr_of_eventuallyEq hev

variable {θ : ℝ} {S : (E n) →L[ℝ] (E n)}

theorem hasFDerivAt_kerQ (hS : ∀ u v, ⟪S u, v⟫_ℝ = ⟪u, S v⟫_ℝ) (z : E n) :
    HasFDerivAt (kerQ S) (innerSL ℝ (S z)) z := by
  have h : HasFDerivAt (fun t => ⟪S t, t⟫_ℝ)
      ((fderivInnerCLM ℝ (S z, z)).comp (S.prod (ContinuousLinearMap.id ℝ _))) z :=
    HasFDerivAt.inner ℝ S.hasFDerivAt (hasFDerivAt_id z)
  have h2 := h.const_smul (1 / 2 : ℝ)
  have hfun : kerQ S = fun t => (1 / 2 : ℝ) • ⟪S t, t⟫_ℝ := by
    funext t; simp only [kerQ, smul_eq_mul]; ring
  rw [hfun]
  convert h2 using 1
  ext v
  simp only [innerSL_apply_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, id_eq,
    ContinuousLinearMap.coe_id', FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [hS v z, real_inner_comm v (S z)]
  ring

theorem kerQ_sub (hS : ∀ u v, ⟪S u, v⟫_ℝ = ⟪u, S v⟫_ℝ) (a b : E n) :
    kerQ S a - kerQ S b = ⟪S (a - b), a + b⟫_ℝ / 2 := by
  have h1 : ⟪S a, b⟫_ℝ = ⟪S b, a⟫_ℝ := by rw [hS, real_inner_comm]
  simp only [kerQ, map_sub, inner_sub_left, inner_add_right]
  rw [h1]; ring

theorem kerQ_ge (hS : IsSymmElliptic θ S) (z : E n) : θ * ‖z‖ ^ 2 / 2 ≤ kerQ S z := by
  unfold kerQ; linarith [(hS.2 z).1]

theorem kerQ_le (hS : IsSymmElliptic θ S) (z : E n) : kerQ S z ≤ θ⁻¹ * ‖z‖ ^ 2 / 2 := by
  unfold kerQ; linarith [(hS.2 z).2]

theorem kerQ_nonneg (hS : IsSymmElliptic θ S) (hθ : 0 < θ) (z : E n) : 0 ≤ kerQ S z :=
  le_trans (by positivity) (kerQ_ge hS z)

theorem one_le_kerQ (hS : IsSymmElliptic θ S) (hθ : 0 < θ) (hθ1 : θ ≤ 1) {z : E n}
    (hz : 2 / θ ≤ ‖z‖) : 1 ≤ kerQ S z := by
  have h0 : 0 ≤ 2 / θ := by positivity
  calc (1 : ℝ) ≤ 2 / θ := by rw [le_div_iff₀ hθ]; linarith
    _ = θ * (2 / θ) ^ 2 / 2 := by field_simp
    _ ≤ θ * ‖z‖ ^ 2 / 2 := by gcongr
    _ ≤ kerQ S z := kerQ_ge hS z

theorem kerRho_eq_zero_of_le (hS : IsSymmElliptic θ S) (hθ : 0 < θ) (hθ1 : θ ≤ 1) {z : E n}
    (hz : 2 / θ ≤ ‖z‖) : kerRho S z = 0 := by
  have := one_le_kerQ hS hθ hθ1 hz
  simp [kerRho, max_eq_right (by linarith : 1 - kerQ S z ≤ 0)]

theorem kerPsi_eq_zero_of_le (hS : IsSymmElliptic θ S) (hθ : 0 < θ) (hθ1 : θ ≤ 1) {z : E n}
    (hz : 2 / θ ≤ ‖z‖) : kerPsi S z = 0 := by
  have := one_le_kerQ hS hθ hθ1 hz
  simp [kerPsi, max_eq_right (by linarith : 1 - kerQ S z ≤ 0)]

theorem continuous_kerQ : Continuous (kerQ S) := by
  unfold kerQ
  exact (S.continuous.inner continuous_id).div_const 2

theorem continuous_kerRho : Continuous (kerRho S) := by
  unfold kerRho
  exact continuous_const.mul ((continuous_const.sub continuous_kerQ).max continuous_const)

theorem continuous_kerPsi : Continuous (kerPsi S) := by
  unfold kerPsi
  exact ((continuous_const.sub continuous_kerQ).max continuous_const).pow 2

theorem support_kerRho_subset (hS : IsSymmElliptic θ S) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    Function.support (kerRho S) ⊆ ball 0 (2 / θ) := by
  intro z hz
  rw [mem_ball, dist_zero_right]
  by_contra h
  exact hz (kerRho_eq_zero_of_le hS hθ hθ1 (not_lt.1 h))

theorem support_kerPsi_subset (hS : IsSymmElliptic θ S) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    Function.support (kerPsi S) ⊆ ball 0 (2 / θ) := by
  intro z hz
  rw [mem_ball, dist_zero_right]
  by_contra h
  exact hz (kerPsi_eq_zero_of_le hS hθ hθ1 (not_lt.1 h))

theorem tsupport_kerRho_subset (hS : IsSymmElliptic θ S) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    tsupport (kerRho S) ⊆ closedBall 0 (2 / θ) :=
  (closure_mono (support_kerRho_subset hS hθ hθ1)).trans closure_ball_subset_closedBall

theorem tsupport_kerPsi_subset (hS : IsSymmElliptic θ S) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    tsupport (kerPsi S) ⊆ closedBall 0 (2 / θ) :=
  (closure_mono (support_kerPsi_subset hS hθ hθ1)).trans closure_ball_subset_closedBall

theorem hasCompactSupport_kerRho (hS : IsSymmElliptic θ S) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    HasCompactSupport (kerRho S) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 / θ))
    ((support_kerRho_subset hS hθ hθ1).trans ball_subset_closedBall)

theorem hasCompactSupport_kerPsi (hS : IsSymmElliptic θ S) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    HasCompactSupport (kerPsi S) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 / θ))
    ((support_kerPsi_subset hS hθ hθ1).trans ball_subset_closedBall)

theorem kerRho_nonneg (z : E n) : 0 ≤ kerRho S z := by
  unfold kerRho; positivity

theorem kerPsi_nonneg (z : E n) : 0 ≤ kerPsi S z := by
  unfold kerPsi; positivity

theorem kerRho_le_two (hS : IsSymmElliptic θ S) (hθ : 0 < θ) (z : E n) : kerRho S z ≤ 2 := by
  have := kerQ_nonneg hS hθ z
  unfold kerRho
  have : max (1 - kerQ S z) 0 ≤ 1 := max_le (by linarith) zero_le_one
  linarith

theorem kerPsi_le_one (hS : IsSymmElliptic θ S) (hθ : 0 < θ) (z : E n) : kerPsi S z ≤ 1 := by
  have := kerQ_nonneg hS hθ z
  unfold kerPsi
  have h1 : max (1 - kerQ S z) 0 ≤ 1 := max_le (by linarith) zero_le_one
  have h0 : 0 ≤ max (1 - kerQ S z) 0 := le_max_right _ _
  nlinarith

theorem hasFDerivAt_kerPsi (hS : ∀ u v, ⟪S u, v⟫_ℝ = ⟪u, S v⟫_ℝ) (z : E n) :
    HasFDerivAt (kerPsi S) (-(kerRho S z) • innerSL ℝ (S z)) z := by
  have h1 : HasFDerivAt (fun z => 1 - kerQ S z) (-innerSL ℝ (S z)) z := by
    simpa using (hasFDerivAt_kerQ hS z).const_sub 1
  have h2 := (hasDerivAt_max_sq (1 - kerQ S z)).comp_hasFDerivAt z h1
  convert h2 using 1
  · rfl
  · change -(2 * max (1 - kerQ S z) 0) • _ = _
    rw [smul_neg, neg_smul]

/-- `|∫ f| ≤ C |s|` for `f` vanishing off `s` with `|f| ≤ C` on `s`. -/
theorem abs_integral_le_of_support {f : (E n) → ℝ} {s : Set (E n)} (hs : volume s < ⊤)
    (hf : ∀ z ∉ s, f z = 0) {C : ℝ} (hC : ∀ z ∈ s, |f z| ≤ C) :
    |∫ z, f z| ≤ C * volume.real s := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf]
  have := norm_setIntegral_le_of_norm_le_const hs (f := f) (C := C) (μ := volume)
    (fun z hz => by rw [Real.norm_eq_abs]; exact hC z hz)
  rwa [Real.norm_eq_abs] at this

theorem integral_kerPsi_le (hS : IsSymmElliptic θ S) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∫ z, kerPsi S z ≤ volume.real (closedBall (0 : E n) (2 / θ)) := by
  have := abs_integral_le_of_support (f := kerPsi S) (C := 1) (measure_closedBall_lt_top)
    (fun z hz => by
      by_contra h
      exact hz (ball_subset_closedBall (support_kerPsi_subset hS hθ hθ1 h)))
    (fun z _ => by rw [abs_of_nonneg (kerPsi_nonneg z)]; exact kerPsi_le_one hS hθ z)
  rw [one_mul] at this
  exact (le_abs_self _).trans this

theorem integral_kerRho_ge (hS : IsSymmElliptic θ S) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    volume.real (ball (0 : E n) θ) ≤ ∫ z, kerRho S z := by
  rw [← integral_indicator_one measurableSet_ball]
  refine integral_mono ?_ ((continuous_kerRho).integrable_of_hasCompactSupport
    (hasCompactSupport_kerRho hS hθ hθ1)) fun z => ?_
  · exact (integrable_indicator_iff measurableSet_ball).2
      (integrableOn_const measure_ball_lt_top.ne)
  · by_cases hz : z ∈ ball (0 : E n) θ
    · rw [indicator_of_mem hz, Pi.one_apply]
      rw [mem_ball, dist_zero_right] at hz
      have hq := kerQ_le hS z
      have : θ⁻¹ * ‖z‖ ^ 2 / 2 ≤ 1 / 2 := by
        have h2 : ‖z‖ ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz.le 2
        have h3 : θ⁻¹ * ‖z‖ ^ 2 ≤ θ⁻¹ * θ ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hθ.le)
        have h4 : θ⁻¹ * θ ^ 2 = θ := by field_simp
        linarith
      unfold kerRho
      have : (1 : ℝ) / 2 ≤ max (1 - kerQ S z) 0 := le_max_of_le_left (by linarith)
      linarith
    · rw [indicator_of_notMem hz]; exact kerRho_nonneg z

theorem abs_kerRho_sub_le (hS : ∀ u v, ⟪S u, v⟫_ℝ = ⟪u, S v⟫_ℝ) (hSn : ‖S‖ ≤ θ⁻¹)
    (a b : E n) : |kerRho S a - kerRho S b| ≤ θ⁻¹ * ‖a - b‖ * (‖a‖ + ‖b‖) := by
  have h1 : |max (1 - kerQ S a) 0 - max (1 - kerQ S b) 0| ≤ |kerQ S a - kerQ S b| := by
    have := abs_max_sub_max_le_abs (1 - kerQ S a) (1 - kerQ S b) 0
    rwa [show 1 - kerQ S a - (1 - kerQ S b) = -(kerQ S a - kerQ S b) by ring, abs_neg] at this
  have h2 : |⟪S (a - b), a + b⟫_ℝ| ≤ θ⁻¹ * ‖a - b‖ * (‖a‖ + ‖b‖) := by
    calc |⟪S (a - b), a + b⟫_ℝ| ≤ ‖S (a - b)‖ * ‖a + b‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖S‖ * ‖a - b‖) * (‖a‖ + ‖b‖) :=
          mul_le_mul (S.le_opNorm _) (norm_add_le _ _) (norm_nonneg _) (by positivity)
      _ ≤ (θ⁻¹ * ‖a - b‖) * (‖a‖ + ‖b‖) := by gcongr
  rw [kerQ_sub hS, abs_div, abs_two] at h1
  unfold kerRho
  rw [← mul_sub, abs_mul, abs_two]
  linarith

end MongeAmpere

end
