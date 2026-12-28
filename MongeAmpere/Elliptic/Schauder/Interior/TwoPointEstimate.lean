/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.Schauder.Interior.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Algebra.Support

/-!
# The two-point estimate for frozen constant-coefficient operators

Infrastructure for the interior Schauder estimate (F9) (`w2p:F:schauder`). For `u ∈ C²` on a
ball `B = B_{ρ₁}(x)` with `D²u` `β`-Hölder on `B` (constant `H`) and `L_T u` `β`-Hölder on `B`
(constant `F`), and a second point `y` with `δ = |x - y|`, we compare the second differences
`w = Δ²_h u` (`h = κ δ e`, `|e| = 1`) at `x` and `y` with the quantitative mean-value identity at
scale `R = δ / κ`. The outcome is

`|D²u(x)(e,e) - D²u(y)(e,e)| ≤ (C κ^{β-4} F + C κ^{1-β} H + 4 κ^β H) δ^β`,

with `C` depending only on `n` and `θ`.

## Main results

* `symmDiffFn`: `Δ²_h u (p) = u(p+h) + u(p-h) - 2u(p)`.
* `contDiffOn_symmDiffFn`, `opL_symmDiffFn`.
* `abs_sub_le_of_meanValue`, `abs_hess_hh_sub_le`: intermediate steps.
* `abs_hess_sub_le_twoPoint`: the two-point estimate.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- The second difference `Δ²_h u (p) = u(p+h) + u(p-h) - 2u(p)`. -/
noncomputable def symmDiffFn (u : (E n) → ℝ) (h : E n) (p : E n) : ℝ :=
  u (p + h) + u (p - h) - 2 * u p

theorem hasFDerivAt_comp_add_vec {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (E n) → F} {f' : (E n) →L[ℝ] F} {p h : E n} (hf : HasFDerivAt f f' (p + h)) :
    HasFDerivAt (fun q => f (q + h)) f' p := by
  have := hf.comp p ((hasFDerivAt_id p).add_const h)
  rw [ContinuousLinearMap.comp_id] at this
  exact this

theorem hasFDerivAt_comp_sub_vec {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (E n) → F} {f' : (E n) →L[ℝ] F} {p h : E n} (hf : HasFDerivAt f f' (p - h)) :
    HasFDerivAt (fun q => f (q - h)) f' p := by
  have := hf.comp p ((hasFDerivAt_id p).sub_const h)
  rw [ContinuousLinearMap.comp_id] at this
  exact this

theorem contDiffOn_symmDiffFn {u : (E n) → ℝ} {U U' : Set (E n)} (hu : ContDiffOn ℝ 2 u U)
    {h : E n} (hU' : ∀ p ∈ U', p + h ∈ U ∧ p - h ∈ U ∧ p ∈ U) :
    ContDiffOn ℝ 2 (symmDiffFn u h) U' := by
  have h1 : ContDiffOn ℝ 2 (fun p => u (p + h)) U' :=
    hu.comp (by fun_prop : ContDiff ℝ 2 fun p : E n => p + h).contDiffOn fun p hp => (hU' p hp).1
  have h2 : ContDiffOn ℝ 2 (fun p => u (p - h)) U' :=
    hu.comp (by fun_prop : ContDiff ℝ 2 fun p : E n => p - h).contDiffOn
      fun p hp => (hU' p hp).2.1
  have h3 : ContDiffOn ℝ 2 u U' := hu.mono fun p hp => (hU' p hp).2.2
  exact (h1.add h2).sub (contDiffOn_const.mul h3)

theorem fderiv_symmDiffFn {u : (E n) → ℝ} {U : Set (E n)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) {h p : E n} (hp : p + h ∈ U ∧ p - h ∈ U ∧ p ∈ U) :
    fderiv ℝ (symmDiffFn u h) p =
      fderiv ℝ u (p + h) + fderiv ℝ u (p - h) - (2 : ℝ) • fderiv ℝ u p := by
  have hd : ∀ q ∈ U, HasFDerivAt u (fderiv ℝ u q) q := fun q hq =>
    ((hu.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hq)).hasFDerivAt
  have h1 : HasFDerivAt (fun q => u (q + h)) (fderiv ℝ u (p + h)) p :=
    hasFDerivAt_comp_add_vec (hd _ hp.1)
  have h2 : HasFDerivAt (fun q => u (q - h)) (fderiv ℝ u (p - h)) p :=
    hasFDerivAt_comp_sub_vec (hd _ hp.2.1)
  exact ((h1.add h2).sub ((hd _ hp.2.2).const_mul 2)).fderiv.trans (by simp)

theorem fderiv_fderiv_symmDiffFn {u : (E n) → ℝ} {U U' : Set (E n)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) {h : E n} (hU'o : IsOpen U')
    (hU' : ∀ p ∈ U', p + h ∈ U ∧ p - h ∈ U ∧ p ∈ U) {p : E n} (hp : p ∈ U') :
    fderiv ℝ (fderiv ℝ (symmDiffFn u h)) p =
      fderiv ℝ (fderiv ℝ u) (p + h) + fderiv ℝ (fderiv ℝ u) (p - h) -
        (2 : ℝ) • fderiv ℝ (fderiv ℝ u) p := by
  have hev : fderiv ℝ (symmDiffFn u h) =ᶠ[𝓝 p]
      fun q => fderiv ℝ u (q + h) + fderiv ℝ u (q - h) - (2 : ℝ) • fderiv ℝ u q := by
    filter_upwards [hU'o.mem_nhds hp] with q hq
    exact fderiv_symmDiffFn hU hu (hU' q hq)
  rw [hev.fderiv_eq]
  have hd : ∀ q ∈ U, HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) q) q := fun q hq =>
    (((hu.fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn
      (by norm_num)).differentiableAt (hU.mem_nhds hq)).hasFDerivAt
  have h1 := hasFDerivAt_comp_add_vec (hd _ (hU' p hp).1)
  have h2 := hasFDerivAt_comp_sub_vec (hd _ (hU' p hp).2.1)
  exact ((h1.add h2).sub ((hd _ (hU' p hp).2.2).const_smul (2 : ℝ))).fderiv

theorem opL_symmDiffFn (T : (E n) →L[ℝ] (E n)) {u : (E n) → ℝ} {U U' : Set (E n)}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) {h : E n} (hU'o : IsOpen U')
    (hU' : ∀ p ∈ U', p + h ∈ U ∧ p - h ∈ U ∧ p ∈ U) {p : E n} (hp : p ∈ U') :
    opL T (symmDiffFn u h) p = opL T u (p + h) + opL T u (p - h) - 2 * opL T u p := by
  simp only [opL, fderiv_fderiv_symmDiffFn hU hu hU'o hU' hp]
  simp only [add_apply, sub_apply,
    smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum]

theorem abs_apply_apply_le (A : (E n) →L[ℝ] (E n) →L[ℝ] ℝ) (h : E n) :
    |A h h| ≤ ‖A‖ * ‖h‖ ^ 2 := by
  rw [← Real.norm_eq_abs]
  calc ‖A h h‖ ≤ ‖A h‖ * ‖h‖ := (A h).le_opNorm h
    _ ≤ (‖A‖ * ‖h‖) * ‖h‖ := mul_le_mul_of_nonneg_right (A.le_opNorm h) (norm_nonneg _)
    _ = ‖A‖ * ‖h‖ ^ 2 := by ring

/-- Hölder control of the combination of Hessians appearing in `abs_symmDiff_sub_symmDiff_le`. -/
theorem abs_hess_comb_sub_le {u : (E n) → ℝ} {B : Set (E n)} {H β : ℝ}
    (hH : ∀ p ∈ B, ∀ q ∈ B, ‖fderiv ℝ (fderiv ℝ u) p - fderiv ℝ (fderiv ℝ u) q‖ ≤
      H * ‖p - q‖ ^ β)
    {p q h : E n} {s : ℝ} (h1 : p + s • h ∈ B) (h2 : p - s • h ∈ B) (h3 : q + s • h ∈ B)
    (h4 : q - s • h ∈ B) :
    |fderiv ℝ (fderiv ℝ u) (p + s • h) h h + fderiv ℝ (fderiv ℝ u) (p - s • h) h h -
      (fderiv ℝ (fderiv ℝ u) (q + s • h) h h + fderiv ℝ (fderiv ℝ u) (q - s • h) h h)| ≤
      2 * (H * ‖p - q‖ ^ β) * ‖h‖ ^ 2 := by
  have e1 : (p + s • h) - (q + s • h) = p - q := by abel
  have e2 : (p - s • h) - (q - s • h) = p - q := by abel
  have a1 := abs_apply_apply_le (fderiv ℝ (fderiv ℝ u) (p + s • h) -
    fderiv ℝ (fderiv ℝ u) (q + s • h)) h
  have a2 := abs_apply_apply_le (fderiv ℝ (fderiv ℝ u) (p - s • h) -
    fderiv ℝ (fderiv ℝ u) (q - s • h)) h
  have b1 := hH _ h1 _ h3
  have b2 := hH _ h2 _ h4
  rw [e1] at b1; rw [e2] at b2
  simp only [sub_apply] at a1 a2
  have hh : 0 ≤ ‖h‖ ^ 2 := by positivity
  have c1 := mul_le_mul_of_nonneg_right b1 hh
  have c2 := mul_le_mul_of_nonneg_right b2 hh
  calc _ = |(fderiv ℝ (fderiv ℝ u) (p + s • h) h h - fderiv ℝ (fderiv ℝ u) (q + s • h) h h) +
        (fderiv ℝ (fderiv ℝ u) (p - s • h) h h - fderiv ℝ (fderiv ℝ u) (q - s • h) h h)| := by
          ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

/-- Hölder control of `D²u(p+sh)(h,h) + D²u(p-sh)(h,h) - 2 D²u(p)(h,h)`. -/
theorem abs_hess_comb_self_le {u : (E n) → ℝ} {B : Set (E n)} {H β : ℝ} (hH0 : 0 ≤ H)
    (hβ0 : 0 ≤ β)
    (hH : ∀ p ∈ B, ∀ q ∈ B, ‖fderiv ℝ (fderiv ℝ u) p - fderiv ℝ (fderiv ℝ u) q‖ ≤
      H * ‖p - q‖ ^ β)
    {p h : E n} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h1 : p + s • h ∈ B) (h2 : p - s • h ∈ B)
    (h3 : p ∈ B) :
    |fderiv ℝ (fderiv ℝ u) (p + s • h) h h + fderiv ℝ (fderiv ℝ u) (p - s • h) h h -
      2 * fderiv ℝ (fderiv ℝ u) p h h| ≤ 2 * (H * ‖h‖ ^ β) * ‖h‖ ^ 2 := by
  have e1 : ‖(p + s • h) - p‖ ≤ ‖h‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hs.2
  have e2 : ‖(p - s • h) - p‖ ≤ ‖h‖ := by
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hs.2
  have a1 := abs_apply_apply_le (fderiv ℝ (fderiv ℝ u) (p + s • h) - fderiv ℝ (fderiv ℝ u) p) h
  have a2 := abs_apply_apply_le (fderiv ℝ (fderiv ℝ u) (p - s • h) - fderiv ℝ (fderiv ℝ u) p) h
  have b1 := (hH _ h1 _ h3).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) e1 hβ0) hH0)
  have b2 := (hH _ h2 _ h3).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) e2 hβ0) hH0)
  simp only [sub_apply] at a1 a2
  have hh : 0 ≤ ‖h‖ ^ 2 := by positivity
  have c1 := mul_le_mul_of_nonneg_right b1 hh
  have c2 := mul_le_mul_of_nonneg_right b2 hh
  calc _ = |(fderiv ℝ (fderiv ℝ u) (p + s • h) h h - fderiv ℝ (fderiv ℝ u) p h h) +
        (fderiv ℝ (fderiv ℝ u) (p - s • h) h h - fderiv ℝ (fderiv ℝ u) p h h)| := by
          ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

/-- **Comparison of two mean values.** -/
theorem abs_sub_le_of_meanValue {θ : ℝ} {S T : (E n) →L[ℝ] (E n)}
    (hS : IsSymmElliptic θ S) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hSn : ‖S‖ ≤ θ⁻¹)
    (hTS : ∀ z, T (S z) = z) {w : (E n) → ℝ} {U' : Set (E n)} (hU'o : IsOpen U')
    (hw : ContDiffOn ℝ 2 w U') {x y : E n} {R κ G Λ : ℝ} (hR : 0 < R) (hκ0 : 0 < κ)
    (hκ1 : κ ≤ 1)
    (hxyR : ‖x - y‖ = κ * R)
    (hballx : ball x (2 * R * (2 / θ)) ⊆ U') (hbally : ball y (2 * R * (2 / θ)) ⊆ U')
    (hzball : ∀ z : E n, ‖z‖ ≤ 2 / θ + 1 → y + R • z ∈ U')
    (hLw : ∀ p ∈ U', |opL T w p| ≤ G) (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ z : E n, ‖z‖ ≤ 2 / θ + 1 → |w (y + R • z) - w y| ≤ Λ) :
    volume.real (ball (0 : E n) θ) * |w x - w y| ≤
      2 * (R ^ 2 * G * volume.real (closedBall (0 : E n) (2 / θ))) +
        Λ * (θ⁻¹ * κ * (2 * (2 / θ) + 3)) * volume.real (closedBall (0 : E n) (2 / θ + 1)) := by
  set r₀ : ℝ := 2 / θ with hr₀
  have hr₀2 : 2 ≤ r₀ := by rw [hr₀, le_div_iff₀ hθ]; linarith
  have hMVx := abs_integral_kerRho_mul_sub_le hS hθ hθ1 hSn hTS hU'o hw hR hballx
    (fun p hp => hLw p (hballx hp))
  have hMVy := abs_integral_kerRho_mul_sub_le hS hθ hθ1 hSn hTS hU'o hw hR hbally
    (fun p hp => hLw p (hbally hp))
  -- translation
  set ξ : E n := R⁻¹ • (x - y) with hξ
  have hξn : ‖ξ‖ = κ := by
    rw [hξ, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), hxyR]
    field_simp
  have htrans : ∫ z, w (x + R • z) * kerRho S z = ∫ z, w (y + R • z) * kerRho S (z - ξ) := by
    have := integral_sub_right_eq_self (μ := volume) (fun z => w (x + R • z) * kerRho S z) ξ
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    congr 2
    rw [hξ, smul_sub, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    abel
  have hρshift : ∫ z, kerRho S (z - ξ) = ∫ z, kerRho S z :=
    integral_sub_right_eq_self (μ := volume) (kerRho S) ξ
  -- integrability
  set V' : Set (E n) := (fun z => y + R • z) ⁻¹' U' with hV'
  have hV'o : IsOpen V' := hU'o.preimage (by fun_prop)
  have hgc : ContinuousOn (fun z => w (y + R • z)) V' :=
    hw.continuousOn.comp (by fun_prop : Continuous fun z : E n => y + R • z).continuousOn
      fun z hz => hz
  have hcB : closedBall (0 : E n) (r₀ + 1) ⊆ V' := fun z hz => by
    rw [mem_closedBall, dist_zero_right] at hz
    exact hzball z hz
  have hsupρ : Function.support (kerRho S) ⊆ closedBall (0 : E n) (r₀ + 1) :=
    (support_kerRho_subset hS hθ hθ1).trans (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith)))
  have hsupρξ : Function.support (fun z => kerRho S (z - ξ)) ⊆ closedBall (0 : E n) (r₀ + 1) := by
    intro z hz
    have := support_kerRho_subset hS hθ hθ1 hz
    rw [mem_ball, dist_zero_right] at this
    rw [mem_closedBall, dist_zero_right]
    have := norm_le_norm_add_norm_sub' z ξ
    rw [hξn] at this
    linarith
  have hcρξ : Continuous fun z => kerRho S (z - ξ) :=
    continuous_kerRho.comp (continuous_id.sub continuous_const)
  have hcsρ : HasCompactSupport (kerRho S) := hasCompactSupport_kerRho hS hθ hθ1
  have hcsρξ : HasCompactSupport fun z => kerRho S (z - ξ) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hsupρξ
  have iA : Integrable fun z => w (y + R • z) * kerRho S (z - ξ) :=
    (continuous_mul_of_tsupport hV'o hgc hcρξ
      ((closure_minimal hsupρξ isClosed_closedBall).trans hcB)).integrable_of_hasCompactSupport
      (hasCompactSupport_mul_of_right hcsρξ)
  have iB : Integrable fun z => w (y + R • z) * kerRho S z :=
    (continuous_mul_of_tsupport hV'o hgc continuous_kerRho
      ((closure_minimal hsupρ isClosed_closedBall).trans hcB)).integrable_of_hasCompactSupport
      (hasCompactSupport_mul_of_right hcsρ)
  have iC : Integrable fun z => kerRho S (z - ξ) := hcρξ.integrable_of_hasCompactSupport hcsρξ
  have iD : Integrable (kerRho S) := continuous_kerRho.integrable_of_hasCompactSupport hcsρ
  have hD : (∫ z, w (y + R • z) * kerRho S (z - ξ)) - ∫ z, w (y + R • z) * kerRho S z =
      ∫ z, (w (y + R • z) - w y) * (kerRho S (z - ξ) - kerRho S z) := by
    have e1 : (fun z => (w (y + R • z) - w y) * (kerRho S (z - ξ) - kerRho S z)) =
        fun z => (w (y + R • z) * kerRho S (z - ξ) - w (y + R • z) * kerRho S z) -
          (w y * kerRho S (z - ξ) - w y * kerRho S z) := by
      funext z; ring
    have i1 : Integrable fun z =>
        w (y + R • z) * kerRho S (z - ξ) - w (y + R • z) * kerRho S z := iA.sub iB
    have i2 : Integrable fun z => w y * kerRho S (z - ξ) - w y * kerRho S z :=
      (iC.const_mul (w y)).sub (iD.const_mul (w y))
    have i3 : Integrable fun z => w y * kerRho S (z - ξ) := iC.const_mul (w y)
    have i4 : Integrable fun z => w y * kerRho S z := iD.const_mul (w y)
    rw [e1, integral_sub i1 i2, integral_sub iA iB, integral_sub i3 i4, integral_const_mul,
      integral_const_mul, hρshift]
    ring
  -- bound on the difference of the averages
  set V₁ := volume.real (closedBall (0 : E n) (r₀ + 1)) with hV₁
  have habs : ∀ s ∈ Icc (0 : ℝ) 1, |s| ≤ 1 := fun s hs => abs_le.2 ⟨by linarith [hs.1], hs.2⟩
  have hDb : |∫ z, (w (y + R • z) - w y) * (kerRho S (z - ξ) - kerRho S z)| ≤
      (Λ * (θ⁻¹ * κ * (2 * r₀ + 3))) * V₁ := by
    refine abs_integral_le_of_support measure_closedBall_lt_top (fun z hz => ?_) (fun z hz => ?_)
    · rw [mem_closedBall, dist_zero_right, not_le] at hz
      have h1 : kerRho S z = 0 := kerRho_eq_zero_of_le hS hθ hθ1 (by linarith)
      have h2 : kerRho S (z - ξ) = 0 := kerRho_eq_zero_of_le hS hθ hθ1 (by
        have := norm_sub_norm_le z ξ; rw [hξn] at this; linarith)
      rw [h1, h2]; ring
    · rw [mem_closedBall, dist_zero_right] at hz
      have hp : y + R • z ∈ U' := hzball z hz
      have f1 := hΛ z hz
      have f2 : |kerRho S (z - ξ) - kerRho S z| ≤ θ⁻¹ * κ * (2 * r₀ + 3) := by
        have := abs_kerRho_sub_le hS.1 hSn (z - ξ) z
        rw [show z - ξ - z = -ξ by abel, norm_neg, hξn] at this
        have h3 : ‖z - ξ‖ ≤ r₀ + 2 := by
          have := norm_sub_le z ξ; rw [hξn] at this; linarith
        refine this.trans ?_
        have h9 : 0 ≤ θ⁻¹ * κ := by positivity
        have h10 : ‖z - ξ‖ + ‖z‖ ≤ 2 * r₀ + 3 := by linarith
        exact mul_le_mul_of_nonneg_left h10 h9
      rw [abs_mul]
      refine mul_le_mul f1 f2 (abs_nonneg _) ?_
      exact hΛ0
  rw [← hD, ← htrans] at hDb
  -- combine the mean-value identities
  set c := ∫ z, kerRho S z with hc
  set c₀ := volume.real (ball (0 : E n) θ) with hc₀
  have hc₀pos : 0 < c₀ := by
    rw [hc₀, measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume _ hθ).ne' measure_ball_lt_top.ne
  have hcc : c₀ ≤ c := integral_kerRho_ge hS hθ hθ1
  have hwxy : c₀ * |w x - w y| ≤ 2 * (R ^ 2 * G *
      volume.real (closedBall (0 : E n) (2 / θ))) +
      (Λ * (θ⁻¹ * κ * (2 * r₀ + 3))) * V₁ := by
    have h1 : c₀ * |w x - w y| ≤ c * |w x - w y| :=
      mul_le_mul_of_nonneg_right hcc (abs_nonneg _)
    have h2 : c * |w x - w y| = |c * w x - c * w y| := by
      rw [← mul_sub, abs_mul, abs_of_pos (hc₀pos.trans_le hcc)]
    have h3 := abs_sub_le (c * w x) (∫ z, w (x + R • z) * kerRho S z) (c * w y)
    have h4 := abs_sub_le (∫ z, w (x + R • z) * kerRho S z) (∫ z, w (y + R • z) * kerRho S z)
      (c * w y)
    rw [abs_sub_comm (∫ z, w (y + R • z) * kerRho S z)] at h4
    calc c₀ * |w x - w y| ≤ c * |w x - w y| := h1
      _ = |c * w x - c * w y| := h2
      _ ≤ |c * w x - ∫ z, w (x + R • z) * kerRho S z| +
          (|(∫ z, w (x + R • z) * kerRho S z) - ∫ z, w (y + R • z) * kerRho S z| +
            |c * w y - ∫ z, w (y + R • z) * kerRho S z|) := h3.trans (add_le_add_right h4 _)
      _ ≤ _ := add_le_add hMVx (add_le_add hDb hMVy)
      _ = _ := by ring
  exact hwxy

/-- Core of the two-point estimate: comparison of `D²u(·)(h,h)` at `x` and `y`. -/
theorem abs_hess_hh_sub_le {θ β : ℝ} {S T : (E n) →L[ℝ] (E n)}
    (hS : IsSymmElliptic θ S) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hSn : ‖S‖ ≤ θ⁻¹)
    (hTS : ∀ z, T (S z) = z) (hβ0 : 0 < β)
    {u : (E n) → ℝ} {U : Set (E n)} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    {x y h : E n} {ρ₁ H F κ R : ℝ} (hB : ball x ρ₁ ⊆ U) (hH0 : 0 ≤ H)
    (hH : ∀ p ∈ ball x ρ₁, ∀ q ∈ ball x ρ₁,
      ‖fderiv ℝ (fderiv ℝ u) p - fderiv ℝ (fderiv ℝ u) q‖ ≤ H * ‖p - q‖ ^ β)
    (hF : ∀ p ∈ ball x ρ₁, ∀ q ∈ ball x ρ₁, |opL T u p - opL T u q| ≤ F * ‖p - q‖ ^ β)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hR : 0 < R) (hxyR : ‖x - y‖ = κ * R)
    (hhn : ‖h‖ ≤ ‖x - y‖) (hρ : 4 * R * (2 / θ) ≤ ρ₁) :
    volume.real (ball (0 : E n) θ) *
        |fderiv ℝ (fderiv ℝ u) x h h - fderiv ℝ (fderiv ℝ u) y h h| ≤
      2 * (R ^ 2 * (2 * F * ‖h‖ ^ β) * volume.real (closedBall (0 : E n) (2 / θ))) +
        2 * (H * (R * (2 / θ + 1)) ^ β) * ‖h‖ ^ 2 * (θ⁻¹ * κ * (2 * (2 / θ) + 3)) *
          volume.real (closedBall (0 : E n) (2 / θ + 1)) +
        volume.real (ball (0 : E n) θ) * (2 * (2 * (H * ‖h‖ ^ β) * ‖h‖ ^ 2)) := by
  set δ := ‖x - y‖ with hδdef
  set τ := ‖h‖ with hτdef
  have hτ0 : 0 ≤ τ := norm_nonneg _
  have hh : ‖h‖ = τ := rfl
  set r₀ : ℝ := 2 / θ with hr₀
  have hr₀2 : 2 ≤ r₀ := by rw [hr₀, le_div_iff₀ hθ]; linarith
  have hRδ : δ ≤ R := by rw [hxyR]; nlinarith
  have hκδ : τ ≤ δ := hhn
  have hδ0 : 0 ≤ δ := norm_nonneg _
  set U' : Set (E n) := ball x (ρ₁ - τ) with hU'def
  have hseg : ∀ p ∈ U', ∀ t : ℝ, |t| ≤ 1 → p + t • h ∈ ball x ρ₁ := by
    intro p hp t ht
    rw [hU'def, mem_ball, dist_eq_norm] at hp
    rw [mem_ball, dist_eq_norm]
    have h1 : ‖t • h‖ ≤ τ := by
      rw [norm_smul, Real.norm_eq_abs, hh]
      exact mul_le_of_le_one_left hτ0 ht
    calc ‖p + t • h - x‖ = ‖(p - x) + t • h‖ := by congr 1; abel
      _ ≤ ‖p - x‖ + ‖t • h‖ := norm_add_le _ _
      _ < ρ₁ := by linarith
  have hseg' : ∀ p ∈ U', ∀ t : ℝ, |t| ≤ 1 → p - t • h ∈ ball x ρ₁ := fun p hp t ht => by
    have := hseg p hp (-t) (by rwa [abs_neg])
    rwa [neg_smul, ← sub_eq_add_neg] at this
  have hseg0 : ∀ p ∈ U', p ∈ ball x ρ₁ := fun p hp => by
    have := hseg p hp 0 (by norm_num); rwa [zero_smul, add_zero] at this
  have hU'3 : ∀ p ∈ U', p + h ∈ U ∧ p - h ∈ U ∧ p ∈ U := fun p hp =>
    ⟨hB (by have := hseg p hp 1 (by norm_num); rwa [one_smul] at this),
      hB (by have := hseg' p hp 1 (by norm_num); rwa [one_smul] at this), hB (hseg0 p hp)⟩
  set w := symmDiffFn u h with hwdef
  have hw : ContDiffOn ℝ 2 w U' := contDiffOn_symmDiffFn hu hU'3
  have hU'o : IsOpen U' := isOpen_ball
  have hLw : ∀ p ∈ U', |opL T w p| ≤ 2 * F * (τ) ^ β := by
    intro p hp
    rw [hwdef, opL_symmDiffFn T hU hu hU'o hU'3 hp]
    have hp0 := hseg0 p hp
    have a1 := hF _ (by have := hseg p hp 1 (by norm_num); rwa [one_smul] at this) _ hp0
    have a2 := hF _ (by have := hseg' p hp 1 (by norm_num); rwa [one_smul] at this) _ hp0
    rw [add_sub_cancel_left, hh] at a1
    rw [sub_sub_cancel_left, norm_neg, hh] at a2
    calc _ = |(opL T u (p + h) - opL T u p) + (opL T u (p - h) - opL T u p)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  -- geometry
  have h4 : 4 * R * r₀ ≤ ρ₁ := hρ
  have hRr : 2 * R ≤ R * r₀ := by nlinarith
  have hxyd : dist y x = δ := by rw [dist_comm, dist_eq_norm]
  have hballx : ball x (2 * R * (2 / θ)) ⊆ U' := by
    intro p hp
    rw [mem_ball] at hp ⊢
    nlinarith
  have hbally : ball y (2 * R * (2 / θ)) ⊆ U' := by
    intro p hp
    rw [mem_ball] at hp ⊢
    have := dist_triangle p y x
    nlinarith
  have hzball : ∀ z : E n, ‖z‖ ≤ r₀ + 1 → y + R • z ∈ U' := by
    intro z hz
    rw [hU'def, mem_ball]
    have h1 : dist (y + R • z) y = R * ‖z‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
    have := dist_triangle (y + R • z) y x
    have h2 : R * ‖z‖ ≤ R * (r₀ + 1) := mul_le_mul_of_nonneg_left hz hR.le
    nlinarith
  have hy' : y ∈ U' := by
    have := hzball 0 (by rw [norm_zero]; linarith); rwa [smul_zero, add_zero] at this
  have hx' : x ∈ U' := by
    rw [hU'def]; exact mem_ball_self (by nlinarith)
  have habs : ∀ s ∈ Icc (0 : ℝ) 1, |s| ≤ 1 := fun s hs => abs_le.2 ⟨by linarith [hs.1], hs.2⟩
  -- the Hölder bound on second differences along `y + R z`
  have hΛ : ∀ z : E n, ‖z‖ ≤ 2 / θ + 1 →
      |w (y + R • z) - w y| ≤ 2 * (H * (R * (2 / θ + 1)) ^ β) * τ ^ 2 := by
    intro z hz
    have hp : y + R • z ∈ U' := hzball z hz
    have key := abs_symmDiff_sub_symmDiff_le hU hu (p := y + R • z) (q := y) (h := h)
      (fun s hs => ⟨hB (hseg _ hp s (habs s hs)), hB (hseg' _ hp s (habs s hs))⟩)
      (fun s hs => ⟨hB (hseg _ hy' s (habs s hs)), hB (hseg' _ hy' s (habs s hs))⟩)
      (K := 2 * (H * (R * (r₀ + 1)) ^ β) * τ ^ 2) (fun s hs => by
        refine (abs_hess_comb_sub_le hH (hseg _ hp s (habs s hs))
          (hseg' _ hp s (habs s hs)) (hseg _ hy' s (habs s hs))
          (hseg' _ hy' s (habs s hs))).trans ?_
        have h5 : ‖y + R • z - y‖ ≤ R * (r₀ + 1) := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
          exact mul_le_mul_of_nonneg_left hz hR.le
        have h6 := Real.rpow_le_rpow (norm_nonneg _) h5 hβ0.le
        have h7 := mul_le_mul_of_nonneg_left h6 hH0
        have h8 : 0 ≤ τ ^ 2 := sq_nonneg _
        nlinarith)
    simp only [hwdef, symmDiffFn]
    exact key
  have hΛ0 : 0 ≤ 2 * (H * (R * (2 / θ + 1)) ^ β) * τ ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hH0 (Real.rpow_nonneg
      (mul_nonneg hR.le (by linarith)) _))) (sq_nonneg _)
  have hmv := abs_sub_le_of_meanValue hS hθ hθ1 hSn hTS hU'o hw hR hκ0 hκ1 hxyR hballx hbally
    hzball hLw hΛ0 hΛ
  have hpt : ∀ p ∈ U', |w p - fderiv ℝ (fderiv ℝ u) p h h| ≤ 2 * (H * τ ^ β) * τ ^ 2 := by
    intro p hp
    have hsg : ∀ s ∈ Icc (0 : ℝ) 1, p + s • h ∈ U ∧ p - s • h ∈ U := fun s hs =>
      ⟨hB (hseg p hp s (habs s hs)), hB (hseg' p hp s (habs s hs))⟩
    have hK : ∀ s ∈ Icc (0 : ℝ) 1, |fderiv ℝ (fderiv ℝ u) (p + s • h) h h +
        fderiv ℝ (fderiv ℝ u) (p - s • h) h h - 2 * fderiv ℝ (fderiv ℝ u) p h h| ≤
        2 * (H * τ ^ β) * τ ^ 2 := fun s hs =>
      abs_hess_comb_self_le hH0 hβ0.le hH hs (hseg p hp s (habs s hs))
        (hseg' p hp s (habs s hs)) (hseg0 p hp)
    have key := abs_symmDiff_sub_le hU hu hsg hK
    simp only [hwdef, symmDiffFn]
    exact key
  have h2 := hpt x hx'
  have h3 := hpt y hy'
  have hc0 : 0 ≤ volume.real (ball (0 : E n) θ) := measureReal_nonneg
  have h4 : |fderiv ℝ (fderiv ℝ u) x h h - fderiv ℝ (fderiv ℝ u) y h h| ≤
      |w x - w y| + (|w x - fderiv ℝ (fderiv ℝ u) x h h| +
        |w y - fderiv ℝ (fderiv ℝ u) y h h|) := by
    calc _ = |(w x - w y) + (-(w x - fderiv ℝ (fderiv ℝ u) x h h) +
          (w y - fderiv ℝ (fderiv ℝ u) y h h))| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add_right ((abs_add_le _ _).trans
          (by rw [abs_neg])) _)
  have h5 := mul_le_mul_of_nonneg_left h4 hc0
  have h6 : volume.real (ball (0 : E n) θ) * (|w x - fderiv ℝ (fderiv ℝ u) x h h| +
        |w y - fderiv ℝ (fderiv ℝ u) y h h|) ≤
      volume.real (ball (0 : E n) θ) * (2 * (2 * (H * τ ^ β) * τ ^ 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) hc0
  rw [mul_add] at h5
  linarith

/-- **Two-point estimate** for a frozen constant-coefficient operator. -/
theorem abs_hess_sub_le_twoPoint {θ β : ℝ} {S T : (E n) →L[ℝ] (E n)}
    (hS : IsSymmElliptic θ S) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hSn : ‖S‖ ≤ θ⁻¹)
    (hTS : ∀ z, T (S z) = z) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {u : (E n) → ℝ} {U : Set (E n)} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    {x y : E n} {ρ₁ H F κ : ℝ} (hB : ball x ρ₁ ⊆ U) (hH0 : 0 ≤ H)
    (hH : ∀ p ∈ ball x ρ₁, ∀ q ∈ ball x ρ₁,
      ‖fderiv ℝ (fderiv ℝ u) p - fderiv ℝ (fderiv ℝ u) q‖ ≤ H * ‖p - q‖ ^ β)
    (hF : ∀ p ∈ ball x ρ₁, ∀ q ∈ ball x ρ₁, |opL T u p - opL T u q| ≤ F * ‖p - q‖ ^ β)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hxy : x ≠ y)
    (hρ : 4 * (‖x - y‖ / κ) * (2 / θ) ≤ ρ₁) {e : E n} (he : ‖e‖ = 1) :
    |fderiv ℝ (fderiv ℝ u) x e e - fderiv ℝ (fderiv ℝ u) y e e| ≤
      (4 * volume.real (closedBall (0 : E n) (2 / θ)) / volume.real (ball (0 : E n) θ) *
          (κ ^ β / κ ^ 4) * F +
        (2 * volume.real (closedBall (0 : E n) (2 / θ + 1)) * θ⁻¹ * (2 * (2 / θ) + 3) *
          (2 / θ + 1) / volume.real (ball (0 : E n) θ) * (κ / κ ^ β) + 4 * κ ^ β) * H) *
        ‖x - y‖ ^ β := by
  set δ := ‖x - y‖ with hδdef
  have hδ : 0 < δ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  set R : ℝ := δ / κ with hRdef
  have hR : 0 < R := div_pos hδ hκ0
  have hxyR : δ = κ * R := by rw [hRdef]; field_simp
  set h : E n := (κ * δ) • e with hhdef
  have hh : ‖h‖ = κ * δ := by
    rw [hhdef, norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
  have hhn : ‖h‖ ≤ δ := by rw [hh]; nlinarith
  have hc := abs_hess_hh_sub_le hS hθ hθ1 hSn hTS hβ0 hU hu hB hH0 hH hF hκ0 hκ1 hR hxyR hhn hρ
  have hDh : ∀ p, fderiv ℝ (fderiv ℝ u) p h h = (κ * δ) ^ 2 * fderiv ℝ (fderiv ℝ u) p e e := by
    intro p
    simp only [hhdef, map_smul, smul_apply, smul_eq_mul]
    ring
  rw [hDh, hDh, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _), hh] at hc
  set r₀ : ℝ := 2 / θ with hr₀
  have hr₀1 : 1 ≤ r₀ + 1 := by
    have : 0 ≤ r₀ := by positivity
    linarith
  set c₀ := volume.real (ball (0 : E n) θ) with hc₀
  have hc₀pos : 0 < c₀ := by
    rw [hc₀, measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume _ hθ).ne' measure_ball_lt_top.ne
  set V := volume.real (closedBall (0 : E n) r₀)
  set V₁ := volume.real (closedBall (0 : E n) (r₀ + 1))
  have hV₁ : 0 ≤ V₁ := measureReal_nonneg
  set Δ := |fderiv ℝ (fderiv ℝ u) x e e - fderiv ℝ (fderiv ℝ u) y e e|
  have ha : 0 < κ ^ β := Real.rpow_pos_of_pos hκ0 _
  have hb : 0 < δ ^ β := Real.rpow_pos_of_pos hδ _
  rw [Real.mul_rpow hκ0.le hδ.le, Real.mul_rpow hR.le (by linarith),
    Real.div_rpow hδ.le hκ0.le] at hc
  have hq : (r₀ + 1) ^ β ≤ r₀ + 1 := by
    have := Real.rpow_le_rpow_of_exponent_le hr₀1 hβ1
    rwa [Real.rpow_one] at this
  have hθi : 0 ≤ θ⁻¹ * κ * (2 * r₀ + 3) := by positivity
  have hq' : 2 * (H * (δ ^ β / κ ^ β * (r₀ + 1) ^ β)) * (κ * δ) ^ 2 * (θ⁻¹ * κ * (2 * r₀ + 3)) * V₁
      ≤ 2 * (H * (δ ^ β / κ ^ β * (r₀ + 1))) * (κ * δ) ^ 2 * (θ⁻¹ * κ * (2 * r₀ + 3)) * V₁ := by
    have : 0 ≤ δ ^ β / κ ^ β := by positivity
    have h1 := mul_le_mul_of_nonneg_left hq this
    have h2 := mul_le_mul_of_nonneg_left h1 hH0
    have h3 : 0 ≤ 2 * (κ * δ) ^ 2 * (θ⁻¹ * κ * (2 * r₀ + 3)) * V₁ := by positivity
    nlinarith
  have hκδ : 0 < κ * δ := by positivity
  rw [← mul_le_mul_iff_of_pos_left (mul_pos hc₀pos (pow_pos hκδ 2))]
  calc c₀ * (κ * δ) ^ 2 * Δ = c₀ * ((κ * δ) ^ 2 * Δ) := by ring
    _ ≤ _ := hc
    _ ≤ 2 * (R ^ 2 * (2 * F * (κ ^ β * δ ^ β)) * V) +
        2 * (H * (δ ^ β / κ ^ β * (r₀ + 1))) * (κ * δ) ^ 2 * (θ⁻¹ * κ * (2 * r₀ + 3)) * V₁ +
        c₀ * (2 * (2 * (H * (κ ^ β * δ ^ β)) * (κ * δ) ^ 2)) := by linarith
    _ = _ := by
      rw [hRdef]
      field_simp
      ring

end MongeAmpere

end
