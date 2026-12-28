/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.EvansKrylov.AleksandrovBakelmanPucci
import MongeAmpere.Viscosity.VariableDensity
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Evans–Krylov: ABP with global contact

The ABP estimate of `MongeAmpere.Elliptic.EvansKrylov.AleksandrovBakelmanPucci`, with the
contact set replaced by `touchSet Ω w ρ`, the points of `abpSet Ω w` with `|∇w| < ρ` whose tangent
plane lies below `w` on all of `closure Ω` (the minimum point of `w - ⟪p, ·⟫` on `closure Ω` is a
global minimum). This is needed for the `W^{2,δ}` estimate, where contact points must be touched
from below by paraboloids on the whole domain.

## Main results

* `touchSet`, `measurableSet_touchSet`.
* `ball_subset_gradient_image_touchSet`, `abp_pucciSuper_touchSet`.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory InnerProductSpace
open scoped InnerProductSpace RealInnerProductSpace ENNReal

variable {n : ℕ}

/-- The contact set of ABP with *global* supporting planes of slope `< ρ`: points of
`abpSet Ω w` with `|∇w| < ρ` at which the tangent plane of `w` lies below `w` on `closure Ω`. -/
def touchSet (Ω : Set (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x ∈ abpSet Ω w ∧ ‖gradient w x‖ < ρ ∧
    ∀ y ∈ closure Ω, w x + ⟪gradient w x, y - x⟫ ≤ w y}

theorem touchSet_subset_abpSet (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ) : touchSet Ω w ρ ⊆ abpSet Ω w := fun _ hx => hx.1

/-- The gradient of a function that is `C²` near `x` is continuous at `x`. -/
theorem continuousAt_gradient_of_contDiffAt {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hw : ContDiffAt ℝ 2 w x) : ContinuousAt (gradient w) x :=
  (differentiableAt_gradient hw).continuousAt

/-- The global contact set is measurable. -/
theorem measurableSet_touchSet {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsOpen Ω) (hw : ContDiffOn ℝ 2 w Ω) (ρ : ℝ) :
    MeasurableSet (touchSet Ω w ρ) := by
  have hU : IsOpen (⋃ y ∈ closure Ω,
      {x | x ∈ Ω ∧ w y < w x + ⟪gradient w x, y - x⟫}) := by
    refine isOpen_biUnion fun y _ => isOpen_iff_mem_nhds.2 fun x hx => ?_
    have hwx : ContDiffAt ℝ 2 w x := hw.contDiffAt (hΩ.mem_nhds hx.1)
    have hc : ContinuousAt (fun z => w z + ⟪gradient w z, y - z⟫) x :=
      hwx.continuousAt.add ((continuousAt_gradient_of_contDiffAt hwx).inner
        (continuousAt_const.sub continuousAt_id))
    filter_upwards [hΩ.mem_nhds hx.1, hc.eventually (isOpen_Ioi.mem_nhds hx.2)] with z h1 h2
    exact ⟨h1, h2⟩
  have hV : IsOpen {x | x ∈ Ω ∧ ‖gradient w x‖ < ρ} := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    have hwx : ContDiffAt ℝ 2 w x := hw.contDiffAt (hΩ.mem_nhds hx.1)
    have hc : ContinuousAt (fun z => ‖gradient w z‖) x :=
      (continuousAt_gradient_of_contDiffAt hwx).norm
    filter_upwards [hΩ.mem_nhds hx.1, hc.eventually (isOpen_Iio.mem_nhds hx.2)] with z h1 h2
    exact ⟨h1, h2⟩
  have heq : touchSet Ω w ρ = (abpSet Ω w ∩ {x | x ∈ Ω ∧ ‖gradient w x‖ < ρ}) \ ⋃ y ∈ closure Ω,
      {x | x ∈ Ω ∧ w y < w x + ⟪gradient w x, y - x⟫} := by
    ext x
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h1.1, h2⟩, fun hU => ?_⟩
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hU
      exact absurd (h3 y hy) (not_le.2 hxy.2)
    · rintro ⟨⟨h1, -, h2⟩, h3⟩
      refine ⟨h1, h2, fun y hy => ?_⟩
      by_contra hc
      exact h3 (mem_iUnion₂.2 ⟨y, hy, h1.1, lt_of_not_ge hc⟩)
  rw [heq]
  exact ((measurableSet_abpSet hΩ hw).inter hV.measurableSet).diff hU.measurableSet

/-- **ABP, covering step with global contact**: every slope `p` with `|p| < -w(x₀) / (2R)` is
`∇w(x)` for some `x ∈ touchSet Ω w (-w(x₀) / (2R))`. -/
theorem ball_subset_gradient_image_touchSet {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsOpen Ω) {c : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hsub : Ω ⊆ closedBall c R) (hwc : ContinuousOn w (closure Ω)) (hw : ContDiffOn ℝ 2 w Ω)
    (hbd : ∀ x ∈ frontier Ω, 0 ≤ w x) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) :
    ball 0 (-w x₀ / (2 * R)) ⊆ gradient w '' touchSet Ω w (-w x₀ / (2 * R)) := by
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
  have hgrad : gradient w x = p := by
    have hd : HasFDerivAt g (fderiv ℝ w x - innerSL ℝ p) x :=
      (hwx2.differentiableAt (by norm_num)).hasFDerivAt.sub (innerSL ℝ p).hasFDerivAt
    have h0 := hloc.hasFDerivAt_eq_zero hd
    refine ext_inner_right ℝ fun v => ?_
    rw [inner_gradient_left]
    have := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L v) h0
    simp only [sub_apply, innerSL_apply_apply, zero_apply] at this
    linarith
  refine ⟨x, ⟨⟨hxΩ, hwx.le, fun ξ => ?_⟩, ?_, fun y hy => ?_⟩, hgrad⟩
  · have hmax : IsLocalMax ((fun y : EuclideanSpace ℝ (Fin n) => ⟪p, y⟫ + 0) - w) x := by
      refine hloc.mono fun y hy => ?_
      simp only [hg, Pi.sub_apply, add_zero] at hy ⊢
      linarith
    have hℓ : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) => ⟪p, y⟫ + 0) x :=
      ((ContDiff.inner ℝ contDiff_const contDiff_id).add contDiff_const).contDiffAt
    have h := inner_hessian_le_of_isLocalMax hℓ hwx2 hmax ξ
    rwa [hessian_affine, zero_apply, inner_zero_left] at h
  · rw [hgrad]; exact (mem_ball_zero_iff.1 (by rw [mem_ball_zero_iff]; exact hp))
  · have h1 : g x ≤ g y := hmin hy
    simp only [hg] at h1
    rw [hgrad, inner_sub_right]
    linarith

/-- **ABP with global contact**: `(-w(x₀) / (2R)) ^ n |B₁| ≤ ∫_{touchSet Ω w ρ} (f / lam) ^ n`
with `ρ = -w(x₀) / (2R)`. -/
theorem abp_pucciSuper_touchSet [NeZero n] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w f : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam : ℝ} (hlam : 0 < lam) (hΩ : IsOpen Ω)
    {c : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hsub : Ω ⊆ closedBall c R) (hwc : ContinuousOn w (closure Ω)) (hw : ContDiffOn ℝ 2 w Ω)
    (hbd : ∀ x ∈ frontier Ω, 0 ≤ w x) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω)
    (hw₀ : w x₀ ≤ 0)
    (hsuper : ∀ x ∈ touchSet Ω w (-w x₀ / (2 * R)), PucciSuper lam Lam (hessian w x) (f x)) :
    ENNReal.ofReal ((-w x₀ / (2 * R)) ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≤
      ∫⁻ x in touchSet Ω w (-w x₀ / (2 * R)), ENNReal.ofReal ((f x / lam) ^ n) := by
  have hR0 : 0 ≤ R := le_trans dist_nonneg (mem_closedBall.1 (hsub hx₀))
  have hr : 0 ≤ -w x₀ / (2 * R) := div_nonneg (by linarith) (by positivity)
  suffices h : volume (ball (0 : EuclideanSpace ℝ (Fin n)) (-w x₀ / (2 * R))) ≤
      ∫⁻ x in touchSet Ω w (-w x₀ / (2 * R)), ENNReal.ofReal ((f x / lam) ^ n) by
    rwa [Measure.addHaar_ball _ _ hr, finrank_euclideanSpace_fin] at h
  refine (measure_mono (ball_subset_gradient_image_touchSet hΩ hsub hwc hw hbd hx₀)).trans ?_
  refine (addHaar_image_le_lintegral_abs_det_fderiv volume (f' := fun x => hessian w x)
    (measurableSet_touchSet hΩ hw _) fun x hx => ?_).trans ?_
  · have hwx : ContDiffAt ℝ 2 w x := hw.contDiffAt (hΩ.mem_nhds hx.1.1)
    exact (differentiableAt_gradient hwx).hasFDerivAt.hasFDerivWithinAt
  refine setLIntegral_mono' (measurableSet_touchSet hΩ hw _) fun x hx => ?_
  obtain ⟨a, ha, htr⟩ := hsuper x hx
  exact ENNReal.ofReal_le_ofReal
    (abs_det_le_of_isPositive hlam (fun ξ => (ha ξ).1)
      (isPositive_hessian_of_mem_abpSet hΩ hw hx.1) htr)

end MongeAmpere

end
