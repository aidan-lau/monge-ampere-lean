/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Smooth.Domain.SmoothGauge
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# A `C^∞` diffeomorphism of the space mapping `B̄` onto `closure U`

Step L9 of the linear Schauder theory used in the continuity method for (F7).
For a smooth uniformly convex domain `U`, `x₀ ∈ U` and `ball x₀ κ ⊆ U`, with `p` the gauge of
`U - x₀` (`Dirichlet/Smooth/Domain/SmoothGauge.lean`, `C^∞` away from `0`) and a monotone smooth
cutoff `cut` (`0` on `(-∞, 1/4]`, `1` on `[1/2, ∞)`):

`Ψ(y) = x₀ + λ(y) y`, `λ(y) = κ + cut(|y|²) (|y| / p(y) - κ)`.

`λ = κ` near `0` and `λ(y) = |y| / p(y)` for `|y|² ≥ 1/2`, so `Ψ` is `C^∞`; along a ray
`t ↦ t λ(t ω)` is strictly increasing (`strictMonoOn_diffeoRay`, as `|y| / p(y) ≥ κ`), so `Ψ` is
bijective, `p(Ψ y - x₀) < 1 ↔ |y| < 1` etc.; `DΨ(y) v = λ v + (Dλ(y) v) y` is injective because
the radial derivative `Dλ(y) y ≥ 0`. The inverse is `C^∞` by the local inverse function theorem
(`OpenPartialHomeomorph.contDiffAt_symm`).

## Main results

* `exists_diffeo_ball`: `∃ Ψ Φ`, both `C^∞` on the whole space, mutually inverse, `Ψ y ∈ U ↔
  |y| < 1`, `Ψ y ∈ closure U ↔ |y| ≤ 1`, `Ψ y ∈ ∂U ↔ |y| = 1`, `DΨ`, `DΦ` invertible.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology Function
open scoped InnerProductSpace ContDiff

variable {n : ℕ}

/-- Radial cutoff: `0` on `(-∞, 1/4]`, `1` on `[1/2, ∞)`, smooth and monotone. -/
@[expose] noncomputable def diffeoCut (s : ℝ) : ℝ := Real.smoothTransition (4 * s - 1)

/-- The radial profile `t ↦ t (κ + cut(t²) (m - κ))` of the diffeomorphism along a ray. -/
@[expose] noncomputable def diffeoRay (κ m t : ℝ) : ℝ := t * (κ + diffeoCut (t ^ 2) * (m - κ))

/-- The scalar factor `λ(y) = κ + cut(|y|²) (|y| / p(y) - κ)`, `p` the gauge of `U - x₀`. -/
@[expose] noncomputable def diffeoLam (U : Set (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (κ : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  κ + diffeoCut (‖y‖ ^ 2) * (‖y‖ / ugauge U x₀ y - κ)

/-- The diffeomorphism `Ψ(y) = x₀ + λ(y) y` of `E` mapping `closedBall 0 1` onto `closure U`. -/
@[expose] noncomputable def diffeoMap (U : Set (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (κ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  x₀ + diffeoLam U x₀ κ y • y

/-- Its inverse. -/
@[expose] noncomputable def diffeoInv (U : Set (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (κ : ℝ) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  Function.invFun (diffeoMap U x₀ κ)

section Cut

theorem diffeoCut_nonneg (s : ℝ) : 0 ≤ diffeoCut s := Real.smoothTransition.nonneg _

theorem diffeoCut_le_one (s : ℝ) : diffeoCut s ≤ 1 := Real.smoothTransition.le_one _

theorem diffeoCut_monotone : Monotone diffeoCut := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

theorem diffeoCut_of_le {s : ℝ} (hs : s ≤ 1 / 4) : diffeoCut s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem diffeoCut_of_ge {s : ℝ} (hs : 1 / 2 ≤ s) : diffeoCut s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem contDiff_diffeoCut : ContDiff ℝ ∞ diffeoCut :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp (by fun_prop)

theorem continuous_diffeoCut : Continuous diffeoCut :=
  Real.smoothTransition.continuous.comp (by fun_prop)

theorem diffeoRay_one (κ m : ℝ) : diffeoRay κ m 1 = m := by
  simp only [diffeoRay, one_pow, diffeoCut_of_ge (by norm_num : (1 / 2 : ℝ) ≤ 1)]; ring

theorem diffeoRay_zero (κ m : ℝ) : diffeoRay κ m 0 = 0 := by simp [diffeoRay]

theorem diffeoRay_of_ge {κ m t : ℝ} (ht : 1 / 2 ≤ t ^ 2) : diffeoRay κ m t = t * m := by
  simp only [diffeoRay, diffeoCut_of_ge ht]; ring

theorem continuous_diffeoRay (κ m : ℝ) : Continuous (diffeoRay κ m) := by
  unfold diffeoRay
  have := continuous_diffeoCut
  fun_prop

theorem diffeoRay_factor_mono {κ m : ℝ} (hm : κ ≤ m) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    κ + diffeoCut (a ^ 2) * (m - κ) ≤ κ + diffeoCut (b ^ 2) * (m - κ) := by
  have := diffeoCut_monotone (pow_le_pow_left₀ ha hab 2)
  nlinarith

theorem strictMonoOn_diffeoRay {κ m : ℝ} (hκ : 0 < κ) (hm : κ ≤ m) :
    StrictMonoOn (diffeoRay κ m) (Ici 0) := by
  intro a ha b hb hab
  have hA : 0 < κ + diffeoCut (a ^ 2) * (m - κ) := by
    have := diffeoCut_nonneg (a ^ 2)
    nlinarith
  have := diffeoRay_factor_mono hm (mem_Ici.1 ha) hab.le
  simp only [diffeoRay]
  calc a * (κ + diffeoCut (a ^ 2) * (m - κ)) < b * (κ + diffeoCut (a ^ 2) * (m - κ)) :=
        mul_lt_mul_of_pos_right hab hA
    _ ≤ b * (κ + diffeoCut (b ^ 2) * (m - κ)) :=
        mul_le_mul_of_nonneg_left this (le_trans (mem_Ici.1 ha) hab.le)

end Cut

variable {U : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} {κ : ℝ}

theorem diffeoLam_mul_norm (y : EuclideanSpace ℝ (Fin n)) :
    diffeoLam U x₀ κ y * ‖y‖ = diffeoRay κ (‖y‖ / ugauge U x₀ y) ‖y‖ := by
  simp only [diffeoLam, diffeoRay]; ring

theorem diffeoLam_zero : diffeoLam U x₀ κ 0 = κ := by
  simp [diffeoLam, diffeoCut_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)]

theorem norm_div_ugauge_smul {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin n)) :
    ‖t • y‖ / ugauge U x₀ (t • y) = ‖y‖ / ugauge U x₀ y := by
  rw [norm_smul, Real.norm_of_nonneg ht.le, ugauge_smul ht.le, mul_div_mul_left _ _ ht.ne']

theorem diffeoMap_zero : diffeoMap U x₀ κ 0 = x₀ := by simp [diffeoMap]

section Standing

variable (hU : MongeAmpere.IsSmoothUniformlyConvexDomain U) (hx₀ : x₀ ∈ U) (hκ : 0 < κ)
  (hκμ : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ 0 → κ ≤ ‖y‖ / ugauge U x₀ y)
include hU hx₀ hκ hκμ

omit hU hx₀ hκ in
theorem le_diffeoLam (y : EuclideanSpace ℝ (Fin n)) : κ ≤ diffeoLam U x₀ κ y := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [diffeoLam_zero]
  · have h1 := hκμ y hy
    have h2 := diffeoCut_nonneg (‖y‖ ^ 2)
    simp only [diffeoLam]
    nlinarith

omit hU hx₀ in
theorem diffeoLam_pos (y : EuclideanSpace ℝ (Fin n)) : 0 < diffeoLam U x₀ κ y :=
  hκ.trans_le (le_diffeoLam hκμ y)

/-- `p(λ(y) y) · m = ray(|y|)` with `m = |y| / p(y) = ray(1)`. -/
theorem ugauge_diffeoLam_mul {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    ugauge U x₀ (diffeoLam U x₀ κ y • y) * (‖y‖ / ugauge U x₀ y) =
      diffeoRay κ (‖y‖ / ugauge U x₀ y) ‖y‖ := by
  have hp := ugauge_pos hU.1 hx₀ hU.2.2.1 hy
  rw [ugauge_smul (diffeoLam_pos hκ hκμ y).le, ← diffeoLam_mul_norm]
  field_simp

theorem diffeo_gauge_cmp (y : EuclideanSpace ℝ (Fin n)) :
    (ugauge U x₀ (diffeoLam U x₀ κ y • y) < 1 ↔ ‖y‖ < 1) ∧
      (ugauge U x₀ (diffeoLam U x₀ κ y • y) = 1 ↔ ‖y‖ = 1) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [ugauge_def]
  set m := ‖y‖ / ugauge U x₀ y
  have hm : κ ≤ m := hκμ y hy
  have hm0 : 0 < m := hκ.trans_le hm
  have h := ugauge_diffeoLam_mul hU hx₀ hκ hκμ hy
  have hS := strictMonoOn_diffeoRay hκ hm
  have h0 : ‖y‖ ∈ Ici (0 : ℝ) := norm_nonneg y
  have h1 : (1 : ℝ) ∈ Ici (0 : ℝ) := zero_le_one
  set g := ugauge U x₀ (diffeoLam U x₀ κ y • y)
  constructor
  · rw [← mul_lt_iff_lt_one_left hm0, h, ← hS.lt_iff_lt h0 h1, diffeoRay_one]
  · rw [← hS.injOn.eq_iff h0 h1, diffeoRay_one, ← h]
    constructor
    · intro hg; rw [hg, one_mul]
    · intro hg
      exact (mul_eq_right₀ hm0.ne').1 hg

theorem diffeoMap_mem_iff (y : EuclideanSpace ℝ (Fin n)) : diffeoMap U x₀ κ y ∈ U ↔ ‖y‖ < 1 := by
  rw [diffeoMap, ← ugauge_lt_one_iff hU.1 hU.2.2.2.1 hx₀]
  exact (diffeo_gauge_cmp hU hx₀ hκ hκμ y).1

theorem diffeoMap_mem_frontier_iff (y : EuclideanSpace ℝ (Fin n)) :
    diffeoMap U x₀ κ y ∈ frontier U ↔ ‖y‖ = 1 := by
  rw [diffeoMap, ← ugauge_eq_one_iff hU.1 hU.2.2.2.1 hx₀]
  exact (diffeo_gauge_cmp hU hx₀ hκ hκμ y).2

theorem diffeoMap_mem_closure_iff (y : EuclideanSpace ℝ (Fin n)) :
    diffeoMap U x₀ κ y ∈ closure U ↔ ‖y‖ ≤ 1 := by
  rw [diffeoMap, ← ugauge_le_one_iff hU.1 hU.2.2.2.1 hx₀, le_iff_lt_or_eq, le_iff_lt_or_eq]
  have h := diffeo_gauge_cmp hU hx₀ hκ hκμ y
  rw [h.1, h.2]

omit hU hx₀ in
theorem diffeoMap_injective : Injective (diffeoMap U x₀ κ) := by
  intro y y' h
  have h' : diffeoLam U x₀ κ y • y = diffeoLam U x₀ κ y' • y' := add_left_cancel h
  have hl := diffeoLam_pos hκ hκμ y
  have hl' := diffeoLam_pos hκ hκμ y'
  rcases eq_or_ne y 0 with rfl | hy
  · rw [smul_zero, eq_comm, smul_eq_zero] at h'
    exact (h'.resolve_left hl'.ne').symm
  rcases eq_or_ne y' 0 with rfl | hy'
  · rw [smul_zero, smul_eq_zero] at h'
    exact h'.resolve_left hl.ne'
  set c := (diffeoLam U x₀ κ y')⁻¹ * diffeoLam U x₀ κ y
  have hc : 0 < c := by positivity
  have hyy : y' = c • y := by
    rw [mul_smul, h', smul_smul, inv_mul_cancel₀ hl'.ne', one_smul]
  have hμ : ‖y'‖ / ugauge U x₀ y' = ‖y‖ / ugauge U x₀ y := by
    rw [hyy, norm_div_ugauge_smul hc]
  have hn : diffeoLam U x₀ κ y * ‖y‖ = diffeoLam U x₀ κ y' * ‖y'‖ := by
    have := congrArg norm h'
    rwa [norm_smul, norm_smul, Real.norm_of_nonneg hl.le, Real.norm_of_nonneg hl'.le] at this
  rw [diffeoLam_mul_norm, diffeoLam_mul_norm, hμ] at hn
  have hnorm : ‖y‖ = ‖y'‖ :=
    (strictMonoOn_diffeoRay hκ (hκμ y hy)).injOn (norm_nonneg y) (norm_nonneg y') hn
  have hc1 : c = 1 := by
    have : ‖y'‖ = c * ‖y‖ := by rw [hyy, norm_smul, Real.norm_of_nonneg hc.le]
    rw [← hnorm] at this
    have hy0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
    field_simp at this
    linarith
  rw [hyy, hc1, one_smul]

omit hU hx₀ in
theorem diffeoMap_surjective : Surjective (diffeoMap U x₀ κ) := by
  intro z
  rcases eq_or_ne z x₀ with rfl | hz
  · exact ⟨0, diffeoMap_zero⟩
  set w := z - x₀
  have hw : w ≠ 0 := sub_ne_zero.2 hz
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  set v₁ := ‖w‖⁻¹ • w
  have hv₁ : ‖v₁‖ = 1 := norm_smul_inv_norm hw
  have hv₁0 : v₁ ≠ 0 := by rw [← norm_ne_zero_iff, hv₁]; norm_num
  set m := ‖v₁‖ / ugauge U x₀ v₁
  have hm : κ ≤ m := hκμ v₁ hv₁0
  set T := max 1 (‖w‖ / κ)
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT0 : (0 : ℝ) ≤ T := zero_le_one.trans hT1
  have hRT : diffeoRay κ m T = T * m := diffeoRay_of_ge (by nlinarith)
  have hwT : ‖w‖ ≤ diffeoRay κ m T := by
    rw [hRT]
    have h1 : ‖w‖ / κ ≤ T := le_max_right _ _
    rw [div_le_iff₀ hκ] at h1
    nlinarith
  obtain ⟨t, ⟨ht0, -⟩, ht⟩ := intermediate_value_Icc hT0 (continuous_diffeoRay κ m).continuousOn
    ⟨by rw [diffeoRay_zero]; exact hw0.le, hwT⟩
  have htpos : 0 < t := by
    rcases ht0.eq_or_lt with rfl | h
    · rw [diffeoRay_zero] at ht; exact absurd ht hw0.ne
    · exact h
  refine ⟨t • v₁, ?_⟩
  have hnt : ‖t • v₁‖ = t := by rw [norm_smul, hv₁, mul_one, Real.norm_of_nonneg ht0]
  have hlam : diffeoLam U x₀ κ (t • v₁) * t = ‖w‖ := by
    have := diffeoLam_mul_norm (U := U) (x₀ := x₀) (κ := κ) (t • v₁)
    rw [norm_div_ugauge_smul htpos, hnt] at this
    rw [this, ht]
  rw [diffeoMap, smul_smul, hlam, smul_smul, mul_inv_cancel₀ hw0.ne', one_smul,
    add_sub_cancel]

omit hκ hκμ in
theorem contDiff_diffeoLam : ContDiff ℝ ∞ (diffeoLam U x₀ κ) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  rcases eq_or_ne y 0 with rfl | hy
  · have hev : (fun _ => κ) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))] diffeoLam U x₀ κ := by
      filter_upwards [ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) (by norm_num : (0 : ℝ) < 1 / 2)]
        with z hz
      rw [mem_ball, dist_zero_right] at hz
      have : ‖z‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg z]
      simp [diffeoLam, diffeoCut_of_le this]
    exact contDiffAt_const.congr_of_eventuallyEq hev.symm
  · have hp := ugauge_pos hU.1 hx₀ hU.2.2.1 hy
    have h1 : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) => diffeoCut (‖z‖ ^ 2)) y :=
      (contDiff_diffeoCut.comp (contDiff_norm_sq ℝ)).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) => ‖z‖ / ugauge U x₀ z - κ) y :=
      ((contDiffAt_norm ℝ hy).div (contDiffAt_ugauge hU hx₀ hy) hp.ne').sub contDiffAt_const
    exact contDiffAt_const.add (h1.mul h2)

omit hκ hκμ in
theorem contDiff_diffeoMap : ContDiff ℝ ∞ (diffeoMap U x₀ κ) :=
  contDiff_const.add ((contDiff_diffeoLam hU hx₀).smul contDiff_id)

omit hκ hκμ in
theorem differentiable_diffeoLam : Differentiable ℝ (diffeoLam U x₀ κ) :=
  (contDiff_diffeoLam hU hx₀).differentiable (by simp)

omit hκ hκμ in
theorem hasFDerivAt_diffeoMap (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (diffeoMap U x₀ κ)
      (diffeoLam U x₀ κ y • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
        (fderiv ℝ (diffeoLam U x₀ κ) y).smulRight y) y := by
  have hl := (differentiable_diffeoLam hU hx₀ (κ := κ) y).hasFDerivAt
  have := (hl.smul (hasFDerivAt_id y)).const_add x₀
  exact this

omit hκ in
/-- The radial derivative of `λ` is nonnegative: `λ` is nondecreasing along rays. -/
theorem fderiv_diffeoLam_self_nonneg (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ fderiv ℝ (diffeoLam U x₀ κ) y y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  set g : ℝ → ℝ := fun t => diffeoLam U x₀ κ (t • y)
  have hmono : MonotoneOn g (Ioi 0) := by
    intro a ha b hb hab
    simp only [g, diffeoLam]
    rw [norm_div_ugauge_smul ha, norm_div_ugauge_smul hb, norm_smul, norm_smul,
      Real.norm_of_nonneg (le_of_lt ha), Real.norm_of_nonneg (le_of_lt hb)]
    exact diffeoRay_factor_mono (hκμ y hy) (mul_nonneg (le_of_lt ha) (norm_nonneg y))
      (mul_le_mul_of_nonneg_right hab (norm_nonneg y))
  have hl : HasFDerivAt (diffeoLam U x₀ κ) (fderiv ℝ (diffeoLam U x₀ κ) y) ((1 : ℝ) • y) := by
    rw [one_smul]; exact (differentiable_diffeoLam hU hx₀ y).hasFDerivAt
  have hd : HasDerivAt g (fderiv ℝ (diffeoLam U x₀ κ) y ((1 : ℝ) • y)) 1 :=
    HasFDerivAt.comp_hasDerivAt (l := diffeoLam U x₀ κ) (f := fun t : ℝ => t • y) 1 hl
      ((hasDerivAt_id' (1 : ℝ)).smul_const y)
  have h0 := hmono.derivWithin_nonneg (x := 1)
  rw [derivWithin_of_isOpen isOpen_Ioi (by norm_num : (1 : ℝ) ∈ Ioi 0), hd.deriv,
    one_smul] at h0
  exact h0

theorem fderiv_diffeoMap_injective (y : EuclideanSpace ℝ (Fin n)) :
    Injective (fderiv ℝ (diffeoMap U x₀ κ) y) := by
  rw [(hasFDerivAt_diffeoMap hU hx₀ y).fderiv, injective_iff_map_eq_zero]
  intro v hv
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply] at hv
  set l := diffeoLam U x₀ κ y
  set D := fderiv ℝ (diffeoLam U x₀ κ) y
  have hl : 0 < l := diffeoLam_pos hκ hκμ y
  rcases eq_or_ne y 0 with rfl | hy
  · rw [smul_zero, add_zero, smul_eq_zero] at hv
    exact hv.resolve_left hl.ne'
  set c := -(D v) / l
  have hvc : v = c • y := by
    have h1 : l • v = -(D v) • y := by rw [neg_smul, eq_neg_iff_add_eq_zero, hv]
    have h2 : c • y = l⁻¹ • (-(D v) • y) := by rw [smul_smul, ← div_eq_inv_mul]
    rw [h2, ← h1, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
  have hDv : D v = c * D y := by rw [hvc, map_smul, smul_eq_mul]
  rw [hDv, hvc, smul_smul, ← add_smul, smul_eq_zero] at hv
  have hc : c = 0 := by
    rcases hv with h | h
    · have h2 := fderiv_diffeoLam_self_nonneg hU hx₀ hκμ y
      have : c * (l + D y) = 0 := by linarith
      rcases mul_eq_zero.1 this with h3 | h3
      · exact h3
      · exact absurd h3 (by linarith)
    · exact absurd h hy
  rw [hvc, hc, zero_smul]

theorem isInvertible_fderiv_diffeoMap (y : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (diffeoMap U x₀ κ) y).IsInvertible :=
  isInvertible_of_injective_diffeo _ (fderiv_diffeoMap_injective hU hx₀ hκ hκμ y)

omit hU hx₀ in
theorem diffeoInv_diffeoMap (y : EuclideanSpace ℝ (Fin n)) :
    diffeoInv U x₀ κ (diffeoMap U x₀ κ y) = y :=
  Function.leftInverse_invFun (diffeoMap_injective hκ hκμ) y

omit hU hx₀ in
theorem diffeoMap_diffeoInv (z : EuclideanSpace ℝ (Fin n)) :
    diffeoMap U x₀ κ (diffeoInv U x₀ κ z) = z :=
  Function.invFun_eq (diffeoMap_surjective hκ hκμ z)

theorem contDiff_diffeoInv : ContDiff ℝ ∞ (diffeoInv U x₀ κ) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  obtain ⟨y, rfl⟩ := diffeoMap_surjective hκ hκμ z
  obtain ⟨e, he⟩ := isInvertible_fderiv_diffeoMap hU hx₀ hκ hκμ y
  have hf' : HasFDerivAt (diffeoMap U x₀ κ) (e : _ →L[ℝ] _) y := by
    rw [he]
    exact ((contDiff_diffeoMap hU hx₀).differentiable (by simp) y).hasFDerivAt
  have hf : ContDiffAt ℝ ∞ (diffeoMap U x₀ κ) y := (contDiff_diffeoMap hU hx₀).contDiffAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set P := hf.toOpenPartialHomeomorph (diffeoMap U x₀ κ) hf' hn
  have hPc : (P : _ → _) = diffeoMap U x₀ κ := hf.toOpenPartialHomeomorph_coe hf' hn
  have hyS : y ∈ P.source := hf.mem_toOpenPartialHomeomorph_source hf' hn
  have hzT : diffeoMap U x₀ κ y ∈ P.target := hf.image_mem_toOpenPartialHomeomorph_target hf' hn
  have hPy : P.symm (diffeoMap U x₀ κ y) = y := by
    have := P.left_inv hyS
    rwa [hPc] at this
  have hsymm : ContDiffAt ℝ ∞ P.symm (diffeoMap U x₀ κ y) := by
    refine P.contDiffAt_symm (f₀' := e) hzT ?_ ?_
    · rw [hPy, hPc]; exact hf'
    · rw [hPy, hPc]; exact hf
  have hev : (P.symm : _ → _) =ᶠ[𝓝 (diffeoMap U x₀ κ y)] diffeoInv U x₀ κ := by
    filter_upwards [P.open_target.mem_nhds hzT] with w hw
    have h1 : diffeoMap U x₀ κ (P.symm w) = w := by
      have := P.right_inv hw
      rwa [hPc] at this
    rw [← h1, diffeoInv_diffeoMap hκ hκμ, h1]
  exact hsymm.congr_of_eventuallyEq hev.symm

end Standing

/-- If `Φ ∘ Ψ = id`, `Ψ ∘ Φ = id` and both are differentiable, `DΦ(x)` is injective. -/
theorem injective_fderiv_of_rightInverse_diffeo
    {Ψ Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΨ : Differentiable ℝ Ψ) (hΦ : Differentiable ℝ Φ) (h : ∀ x, Ψ (Φ x) = x)
    (x : EuclideanSpace ℝ (Fin n)) : Injective (fderiv ℝ Φ x) := by
  have hc : HasFDerivAt (fun z => Ψ (Φ z)) ((fderiv ℝ Ψ (Φ x)).comp (fderiv ℝ Φ x)) x :=
    (hΨ (Φ x)).hasFDerivAt.comp x (hΦ x).hasFDerivAt
  have hid : HasFDerivAt (fun z => Ψ (Φ z)) (ContinuousLinearMap.id ℝ _) x := by
    have : (fun z => Ψ (Φ z)) = id := funext h
    rw [this]; exact hasFDerivAt_id x
  have heq := hc.unique hid
  intro v w hvw
  have := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L v) heq
  have h2 := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L w) heq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this h2
  rw [← this, ← h2, hvw]

/-- **L9: the diffeomorphism.** A smooth uniformly convex domain `U` is the image of the closed
unit ball under a `C^∞` diffeomorphism `Ψ` of the whole space (inverse `Φ`, also `C^∞`), with
`Ψ(B) = U`, `Ψ(∂B) = ∂U`, `Ψ(B̄) = closure U`, and invertible derivatives everywhere. -/
theorem exists_diffeo_ball (hU : MongeAmpere.IsSmoothUniformlyConvexDomain U) :
    ∃ Ψ Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ ∞ Ψ ∧ ContDiff ℝ ∞ Φ ∧ (∀ y, Φ (Ψ y) = y) ∧ (∀ x, Ψ (Φ x) = x) ∧
      (∀ y, Ψ y ∈ U ↔ ‖y‖ < 1) ∧ (∀ y, Ψ y ∈ closure U ↔ ‖y‖ ≤ 1) ∧
      (∀ y, Ψ y ∈ frontier U ↔ ‖y‖ = 1) ∧
      (∀ y, (fderiv ℝ Ψ y).IsInvertible) ∧ (∀ x, (fderiv ℝ Φ x).IsInvertible) := by
  obtain ⟨x₀, hx₀⟩ := hU.2.1
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU.1 x₀ hx₀
  have hκμ : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ 0 → δ ≤ ‖y‖ / ugauge U x₀ y := fun y hy => by
    have hp := ugauge_pos hU.1 hx₀ hU.2.2.1 hy
    have h := ugauge_le_of_ball_subset hδ hball y
    rw [le_div_iff₀ hδ] at h
    rw [le_div_iff₀ hp]
    linarith
  have hΨ := contDiff_diffeoMap (κ := δ) hU hx₀
  have hΦ := contDiff_diffeoInv hU hx₀ hδ hκμ
  have hd : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨diffeoMap U x₀ δ, diffeoInv U x₀ δ, hΨ, hΦ, diffeoInv_diffeoMap hδ hκμ,
    diffeoMap_diffeoInv hδ hκμ, diffeoMap_mem_iff hU hx₀ hδ hκμ,
    diffeoMap_mem_closure_iff hU hx₀ hδ hκμ, diffeoMap_mem_frontier_iff hU hx₀ hδ hκμ,
    isInvertible_fderiv_diffeoMap hU hx₀ hδ hκμ, fun x => ?_⟩
  exact isInvertible_of_injective_diffeo _ (injective_fderiv_of_rightInverse_diffeo
    (hΨ.differentiable hd) (hΦ.differentiable hd) (diffeoMap_diffeoInv hδ hκμ) x)

end MongeAmpere

end
