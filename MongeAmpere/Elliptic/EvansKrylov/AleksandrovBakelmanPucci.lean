/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.EvansKrylov.Defs
public import MongeAmpere.Basic.Hessian
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import MongeAmpere.Viscosity.VariableDensity
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Evans–Krylov: the Aleksandrov–Bakelman–Pucci estimate

The ABP maximum principle for classical
(`C²`) supersolutions, in the form of [GT, Lemma 9.2] (no convex envelope is needed for `C²`
functions).

Let `Ω ⊆ closedBall c R` be open, `w` continuous on `closure Ω`, `C²` in `Ω`, `w ≥ 0` on `∂Ω`, and
`x₀ ∈ Ω`. Every slope `p` with `|p| < -w(x₀) / (2R)` is the gradient of `w` at a point of the lower
contact set `abpSet Ω w = {x ∈ Ω | w x ≤ 0, D²w(x) ≥ 0}` (minimize `w - ⟪p, ·⟫` on `closure Ω`); the
area formula for the `C¹` map `∇w` then bounds the volume of that ball of slopes by
`∫_{abpSet} |det D²w|`. For a supersolution `tr (a D²w) ≤ f` with `a ≥ lam`, the pointwise step
`abs_det_le_of_isPositive` gives `|det D²w| ≤ (f / lam) ^ n` on the contact set.

## Main results

* `abpSet`, `measurableSet_abpSet`.
* `ball_subset_gradient_image_abpSet`: the ball of slopes lies in `∇w (abpSet Ω w)`.
* `volume_ball_le_lintegral_abs_det_hessian`: ABP, determinant form.
* `volume_ball_le_lintegral_of_pucciSuper`: ABP for supersolutions, `L^n` form.
* `abp_pucciSuper`: the same with the volume of the ball computed,
  `(-w x₀ / (2R)) ^ n |B₁| ≤ ∫_{abpSet} (f / lam) ^ n`.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory InnerProductSpace
open scoped InnerProductSpace RealInnerProductSpace ENNReal

variable {n : ℕ}

/-- The lower contact set of ABP: points of `Ω` where `w ≤ 0` and `D²w ≥ 0`. -/
def abpSet (Ω : Set (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x ∈ Ω ∧ w x ≤ 0 ∧ ∀ ξ, 0 ≤ ⟪hessian w x ξ, ξ⟫}

theorem abpSet_subset (Ω : Set (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ) :
    abpSet Ω w ⊆ Ω := fun _ hx => hx.1

/-- The Hessian of a function that is `C²` near `x` is continuous at `x`. -/
theorem continuousAt_hessian_of_contDiffAt {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hw : ContDiffAt ℝ 2 w x) : ContinuousAt (hessian w) x :=
  (ContDiffAt.fderiv_right (MongeAmpere.contDiffAt_gradient hw) (m := 0) (by norm_num)).continuousAt

/-- The contact set is measurable (it is relatively closed in the open set `Ω`). -/
theorem measurableSet_abpSet {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsOpen Ω) (hw : ContDiffOn ℝ 2 w Ω) :
    MeasurableSet (abpSet Ω w) := by
  have hU : IsOpen {x | x ∈ Ω ∧ (0 < w x ∨ ∃ ξ, ⟪hessian w x ξ, ξ⟫ < 0)} := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    have hwx : ContDiffAt ℝ 2 w x := hw.contDiffAt (hΩ.mem_nhds hx.1)
    have hΩx : ∀ᶠ y in 𝓝 x, y ∈ Ω := hΩ.mem_nhds hx.1
    rcases hx.2 with h | ⟨ξ, hξ⟩
    · have h1 : ∀ᶠ y in 𝓝 x, 0 < w y :=
        hwx.continuousAt.eventually (isOpen_Ioi.mem_nhds h)
      filter_upwards [hΩx, h1] with y hy1 hy2 using ⟨hy1, Or.inl hy2⟩
    · have hc : ContinuousAt (fun y => ⟪hessian w y ξ, ξ⟫) x := by
        have h0 : ContinuousAt (fun y => hessian w y ξ) x :=
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ξ).continuous.continuousAt).comp
            (continuousAt_hessian_of_contDiffAt hwx)
        exact h0.inner continuousAt_const
      have h1 : ∀ᶠ y in 𝓝 x, ⟪hessian w y ξ, ξ⟫ < 0 := hc.eventually (isOpen_Iio.mem_nhds hξ)
      filter_upwards [hΩx, h1] with y hy1 hy2 using ⟨hy1, Or.inr ⟨ξ, hy2⟩⟩
  have heq : abpSet Ω w = Ω \ {x | x ∈ Ω ∧ (0 < w x ∨ ∃ ξ, ⟪hessian w x ξ, ξ⟫ < 0)} := by
    ext x
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, fun h => ?_⟩
      rcases h.2 with h4 | ⟨ξ, hξ⟩
      · linarith
      · linarith [h3 ξ]
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_, fun ξ => ?_⟩
      · by_contra h4
        exact h2 ⟨h1, Or.inl (lt_of_not_ge h4)⟩
      · by_contra h4
        exact h2 ⟨h1, Or.inr ⟨ξ, lt_of_not_ge h4⟩⟩
  rw [heq]
  exact hΩ.measurableSet.diff hU.measurableSet

/-- **ABP, covering step** ([GT, Lemma 9.2]): every slope `p` with `|p| < -w(x₀) / (2R)` is
`∇w(x)` for some `x` in the contact set. -/
theorem ball_subset_gradient_image_abpSet {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsOpen Ω) {c : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hsub : Ω ⊆ closedBall c R) (hwc : ContinuousOn w (closure Ω)) (hw : ContDiffOn ℝ 2 w Ω)
    (hbd : ∀ x ∈ frontier Ω, 0 ≤ w x) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) :
    ball 0 (-w x₀ / (2 * R)) ⊆ gradient w '' abpSet Ω w := by
  intro p hp
  rw [mem_ball_zero_iff] at hp
  have hR0 : 0 ≤ R := le_trans dist_nonneg (mem_closedBall.1 (hsub hx₀))
  rcases hR0.eq_or_lt with hR | hR
  · subst hR
    simp only [mul_zero, div_zero] at hp
    exact absurd hp (not_lt.2 (norm_nonneg p))
  have hpR : ‖p‖ * (2 * R) < -w x₀ := (lt_div_iff₀ (by positivity)).1 hp
  have hcl : closure Ω ⊆ closedBall c R := closure_minimal hsub isClosed_closedBall
  have hK : IsCompact (closure Ω) :=
    isCompact_of_isClosed_isBounded isClosed_closure (isBounded_closedBall.subset hcl)
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun y => w y - ⟪p, y⟫ with hg
  have hgc : ContinuousOn g (closure Ω) := hwc.sub (by fun_prop)
  obtain ⟨x, hxK, hmin⟩ := hK.exists_isMinOn ⟨x₀, subset_closure hx₀⟩ hgc
  -- `w x < 0`
  have hwx : w x < 0 := by
    have h1 : g x ≤ g x₀ := hmin (subset_closure hx₀)
    have h2 : dist x x₀ ≤ 2 * R := by
      have := dist_triangle_right x x₀ c
      linarith [mem_closedBall.1 (hcl hxK), mem_closedBall.1 (hsub hx₀)]
    have h3 : ⟪p, x - x₀⟫ ≤ ‖p‖ * (2 * R) := by
      calc ⟪p, x - x₀⟫ ≤ ‖p‖ * ‖x - x₀‖ := real_inner_le_norm _ _
        _ ≤ ‖p‖ * (2 * R) := by
          rw [← dist_eq_norm]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg p)
    have h4 : ⟪p, x - x₀⟫ = ⟪p, x⟫ - ⟪p, x₀⟫ := inner_sub_right _ _ _
    simp only [hg] at h1
    linarith
  have hxΩ : x ∈ Ω := by
    by_contra hx
    have : x ∈ frontier Ω := by rw [hΩ.frontier_eq]; exact ⟨hxK, hx⟩
    linarith [hbd x this]
  have hwx2 : ContDiffAt ℝ 2 w x := hw.contDiffAt (hΩ.mem_nhds hxΩ)
  have hloc : IsLocalMin g x :=
    hmin.isLocalMin (mem_of_superset (hΩ.mem_nhds hxΩ) subset_closure)
  refine ⟨x, ⟨hxΩ, hwx.le, fun ξ => ?_⟩, ?_⟩
  · have hmax : IsLocalMax ((fun y : EuclideanSpace ℝ (Fin n) => ⟪p, y⟫ + 0) - w) x := by
      refine hloc.mono fun y hy => ?_
      simp only [hg, Pi.sub_apply, add_zero] at hy ⊢
      linarith
    have hℓ : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) => ⟪p, y⟫ + 0) x :=
      ((ContDiff.inner ℝ contDiff_const contDiff_id).add contDiff_const).contDiffAt
    have h := inner_hessian_le_of_isLocalMax hℓ hwx2 hmax ξ
    rwa [hessian_affine, zero_apply, inner_zero_left] at h
  · have hd : HasFDerivAt g (fderiv ℝ w x - innerSL ℝ p) x :=
      (hwx2.differentiableAt (by norm_num)).hasFDerivAt.sub (innerSL ℝ p).hasFDerivAt
    have h0 := hloc.hasFDerivAt_eq_zero hd
    refine ext_inner_right ℝ fun v => ?_
    rw [inner_gradient_left]
    have := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L v) h0
    simp only [sub_apply, innerSL_apply_apply,
      zero_apply] at this
    linarith

/-- **ABP, determinant form**: `|B_{-w(x₀)/(2R)}| ≤ ∫_{abpSet Ω w} |det D²w|`. -/
theorem volume_ball_le_lintegral_abs_det_hessian {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsOpen Ω) {c : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hsub : Ω ⊆ closedBall c R) (hwc : ContinuousOn w (closure Ω)) (hw : ContDiffOn ℝ 2 w Ω)
    (hbd : ∀ x ∈ frontier Ω, 0 ≤ w x) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) :
    volume (ball (0 : EuclideanSpace ℝ (Fin n)) (-w x₀ / (2 * R))) ≤
      ∫⁻ x in abpSet Ω w, ENNReal.ofReal |(hessian w x).det| := by
  refine (measure_mono (ball_subset_gradient_image_abpSet hΩ hsub hwc hw hbd hx₀)).trans ?_
  refine addHaar_image_le_lintegral_abs_det_fderiv volume (measurableSet_abpSet hΩ hw)
    fun x hx => ?_
  have hwx : ContDiffAt ℝ 2 w x := hw.contDiffAt (hΩ.mem_nhds hx.1)
  exact (differentiableAt_gradient hwx).hasFDerivAt.hasFDerivWithinAt

/-- On the contact set, the Hessian is a positive operator. -/
theorem isPositive_hessian_of_mem_abpSet {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsOpen Ω) (hw : ContDiffOn ℝ 2 w Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ abpSet Ω w) : (hessian w x).IsPositive := by
  have hwx : ContDiffAt ℝ 2 w x := hw.contDiffAt (hΩ.mem_nhds hx.1)
  refine ContinuousLinearMap.isPositive_def'.2 ⟨isSelfAdjoint_hessian hwx, fun ξ => ?_⟩
  simpa [ContinuousLinearMap.reApplyInnerSelf] using hx.2.2 ξ

/-- **ABP for supersolutions** (`L^n` form): if `tr (a(x) D²w(x)) ≤ f(x)` in `Ω` with
`lam ≤ a(x) ≤ Lam`, then `|B_{-w(x₀)/(2R)}| ≤ ∫_{abpSet Ω w} (f / lam) ^ n`. -/
theorem volume_ball_le_lintegral_of_pucciSuper {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w f : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam : ℝ} (hlam : 0 < lam) (hΩ : IsOpen Ω)
    {c : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hsub : Ω ⊆ closedBall c R) (hwc : ContinuousOn w (closure Ω)) (hw : ContDiffOn ℝ 2 w Ω)
    (hbd : ∀ x ∈ frontier Ω, 0 ≤ w x)
    (hsuper : ∀ x ∈ abpSet Ω w, PucciSuper lam Lam (hessian w x) (f x))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) :
    volume (ball (0 : EuclideanSpace ℝ (Fin n)) (-w x₀ / (2 * R))) ≤
      ∫⁻ x in abpSet Ω w, ENNReal.ofReal ((f x / lam) ^ n) := by
  refine (volume_ball_le_lintegral_abs_det_hessian hΩ hsub hwc hw hbd hx₀).trans ?_
  refine setLIntegral_mono' (measurableSet_abpSet hΩ hw) fun x hx => ?_
  obtain ⟨a, ha, htr⟩ := hsuper x hx
  exact ENNReal.ofReal_le_ofReal
    (abs_det_le_of_isPositive hlam (fun ξ => (ha ξ).1) (isPositive_hessian_of_mem_abpSet hΩ hw hx)
      htr)

/-- **ABP for supersolutions** ([GT, Lemma 9.2], [CC, Thm 3.2] for classical supersolutions):
`(-w(x₀) / (2R)) ^ n |B₁| ≤ ∫_{abpSet Ω w} (f / lam) ^ n`, for `w(x₀) ≤ 0`. -/
theorem abp_pucciSuper [NeZero n] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w f : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam : ℝ} (hlam : 0 < lam) (hΩ : IsOpen Ω)
    {c : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hsub : Ω ⊆ closedBall c R) (hwc : ContinuousOn w (closure Ω)) (hw : ContDiffOn ℝ 2 w Ω)
    (hbd : ∀ x ∈ frontier Ω, 0 ≤ w x)
    (hsuper : ∀ x ∈ abpSet Ω w, PucciSuper lam Lam (hessian w x) (f x))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) (hw₀ : w x₀ ≤ 0) :
    ENNReal.ofReal ((-w x₀ / (2 * R)) ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≤
      ∫⁻ x in abpSet Ω w, ENNReal.ofReal ((f x / lam) ^ n) := by
  have hR0 : 0 ≤ R := le_trans dist_nonneg (mem_closedBall.1 (hsub hx₀))
  have hr : 0 ≤ -w x₀ / (2 * R) := div_nonneg (by linarith) (by positivity)
  have h := volume_ball_le_lintegral_of_pucciSuper hlam hΩ hsub hwc hw hbd hsuper hx₀
  rwa [Measure.addHaar_ball _ _ hr, finrank_euclideanSpace_fin] at h

end MongeAmpere

end
