/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.StrictConvexity.DetHessianGE
public import MongeAmpere.Statements.StrictConvexity.DetHessianLE
public import MongeAmpere.Statements.InteriorC1Alpha.IsAlexandrovMeasure
public import MongeAmpere.Basic.Hessian
import MongeAmpere.Viscosity.Stability
import MongeAmpere.AlexandrovMeasure.SubgradientImage
import MongeAmpere.AlexandrovMeasure.SmoothDensity
import MongeAmpere.Basic.DetPositive
import MongeAmpere.Viscosity.ClassicalSolution
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A weak solution of `det D²u = 1` is a viscosity solution

Lemma 3(a) (`w2p:lem:3`, proof `w2p:lem3:a`) in the case `MA_u = Lebesgue` used by Lemma M, Step 2
(`w2p:lemM:step2`): if `u` is convex on an open convex set `U` and its Monge–Ampère measure is
Lebesgue measure on `U`, then `1 ≤ det D²u ≤ 1` in `U` in the viscosity sense. The general
statements (Lemma 3(a) and the 1990 `prop:W`) are in
`Viscosity/Alexandrov/ViscosityOfAlexandrov.lean`.

The proof is the source's: after a quartic perturbation of the test function, Lemma E and the
area formula (`MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv` for the lower bound; the
density formula `isAlexandrovMeasure_withDensity_det_fderiv_gradient` of the 1991 strand for the
upper bound) contradict `MA_u(O) = |O|` on a small open set `O`.

## Main results

* `detHessianGE_detHessianLE_of_isAlexandrovMeasure_volume`.
-/

public section

namespace MongeAmpere

open Set Filter Topology Metric MeasureTheory
open scoped InnerProductSpace ENNReal

variable {n : ℕ}

/-! ### The perturbed test function `φ + s |x - x₀|⁴ + a` -/

private noncomputable def pertC (s a : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x => φ x + s * (‖x - x₀‖ ^ 2) ^ 2 + a

private theorem contDiffAt_pertC {s a : ℝ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ y : EuclideanSpace ℝ (Fin n)} (h : ContDiffAt ℝ 2 φ y) :
    ContDiffAt ℝ 2 (pertC s a φ x₀) y :=
  (h.add (contDiffAt_const.mul
    (((contDiff_id.sub contDiff_const).norm_sq ℝ).pow 2).contDiffAt)).add contDiffAt_const

private theorem hasFDerivAt_quartic (c : ℝ) (x₀ y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => c * (‖x - x₀‖ ^ 2) ^ 2)
      ((c * (4 * ‖y - x₀‖ ^ 2)) • innerSL ℝ (y - x₀)) y := by
  have h1 := ((((hasFDerivAt_id y).sub_const x₀).norm_sq).pow 2).const_mul c
  refine h1.congr_fderiv ?_
  ext w
  simp
  ring

private theorem gradient_pertC {s a : ℝ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ y : EuclideanSpace ℝ (Fin n)} (h : DifferentiableAt ℝ φ y) :
    gradient (pertC s a φ x₀) y = gradient φ y + (s * (4 * ‖y - x₀‖ ^ 2)) • (y - x₀) := by
  have h1 : HasFDerivAt (pertC s a φ x₀)
      (fderiv ℝ φ y + (s * (4 * ‖y - x₀‖ ^ 2)) • innerSL ℝ (y - x₀)) y :=
    (h.hasFDerivAt.add (hasFDerivAt_quartic s x₀ y)).add_const a
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_gradient_left, h1.fderiv, inner_add_left, inner_gradient_left, real_inner_smul_left]
  simp [inner_sub_left]

private theorem hessian_pertC_self {s a : ℝ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (h : ContDiffAt ℝ 2 φ x₀) :
    hessian (pertC s a φ x₀) x₀ = hessian φ x₀ := by
  have hev : gradient (pertC s a φ x₀) =ᶠ[𝓝 x₀]
      fun y => gradient φ y + (s * (4 * ‖y - x₀‖ ^ 2)) • (y - x₀) :=
    (eventually_differentiableAt h).mono fun y hy => gradient_pertC hy
  have hc := ((((hasFDerivAt_id x₀).sub_const x₀).norm_sq).const_mul 4).const_mul s
  have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => y - x₀)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x₀ := (hasFDerivAt_id x₀).sub_const x₀
  have h2 : HasFDerivAt (fun y => gradient φ y + (s * (4 * ‖y - x₀‖ ^ 2)) • (y - x₀)) _ x₀ :=
    (differentiableAt_gradient h).hasFDerivAt.add (hc.smul hf)
  rw [hessian_def, hev.fderiv_eq, h2.fderiv]
  simp

private theorem continuousAt_hessian' {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hψ : ContDiffAt ℝ 2 ψ x₀) :
    ContinuousAt (fun y => hessian ψ y) x₀ :=
  ((contDiffAt_gradient hψ).fderiv_right (m := 0) (by simp)).continuousAt

/-- Volume bookkeeping: an open nonempty bounded set `O` cannot satisfy
`|O| ≤ m |O|` with `m < 1`, nor `m |O| ≤ |O|` with `m > 1`. -/
private theorem volume_toReal_pos {O : Set (EuclideanSpace ℝ (Fin n))} (hOo : IsOpen O)
    (hOne : O.Nonempty) (hOb : Bornology.IsBounded O) :
    volume O ≠ 0 ∧ volume O ≠ ∞ :=
  ⟨(hOo.measure_pos volume hOne).ne', hOb.measure_lt_top.ne⟩

private theorem not_le_ofReal_mul {V : ℝ≥0∞} (hV0 : V ≠ 0) (hVt : V ≠ ∞) {m : ℝ} (hm : m < 1)
    (h : V ≤ ENNReal.ofReal m * V) : False := by
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVt) h
  rw [ENNReal.toReal_mul] at h1
  have hpos : 0 < V.toReal := ENNReal.toReal_pos hV0 hVt
  rcases le_or_gt m 0 with hm0 | hm0
  · rw [ENNReal.ofReal_of_nonpos hm0] at h1
    simp at h1
    linarith
  · rw [ENNReal.toReal_ofReal hm0.le] at h1
    nlinarith

private theorem not_ofReal_mul_le {V : ℝ≥0∞} (hV0 : V ≠ 0) (hVt : V ≠ ∞) {m : ℝ} (hm : 1 < m)
    (h : ENNReal.ofReal m * V ≤ V) : False := by
  have h1 := ENNReal.toReal_mono hVt h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at h1
  have hpos : 0 < V.toReal := ENNReal.toReal_pos hV0 hVt
  nlinarith

/-! ### Lemma 3(a) -/

/-- **Lemma 3(a)** (`w2p:lem:3`, lower bound) for `MA_u = Lebesgue`. -/
theorem detHessianGE_of_isAlexandrovMeasure_volume [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ} (hUo : IsOpen U)
    (hu : ConvexOn ℝ U u) (hμ : MongeAmpere.IsAlexandrovMeasure U u (volume.restrict U)) :
    DetHessianGE U u 1 := by
  intro x₀ hx₀ φ hφ hmax
  by_contra hlt
  rw [not_le] at hlt
  set d := (fderiv ℝ (gradient φ) x₀).det with hd
  set m := (1 + d) / 2 with hm
  have hm1 : m < 1 := by rw [hm]; linarith
  set a := u x₀ - φ x₀ with ha
  set ψ := pertC 1 a φ x₀ with hψ
  have hucont : ContinuousOn u U := hu.continuousOn hUo
  have hψx₀ : ψ x₀ = u x₀ := by simp [hψ, pertC, ha]
  have hHx₀ : hessian ψ x₀ = hessian φ x₀ := hessian_pertC_self hφ
  have hdetcont : ContinuousAt (fun y => (hessian ψ y).det) x₀ :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      (continuousAt_hessian' (contDiffAt_pertC hφ))
  have hev1 : ∀ᶠ y in 𝓝 x₀, (hessian ψ y).det < m := by
    have : (hessian ψ x₀).det < m := by
      rw [hHx₀]; change d < m; rw [hm]; linarith
    exact hdetcont.eventually (gt_mem_nhds this)
  have hmax' : ∀ᶠ y in 𝓝 x₀, (u - φ) y ≤ (u - φ) x₀ := hmax.isLocalMax (hUo.mem_nhds hx₀)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((((Filter.eventually_of_mem (hUo.mem_nhds hx₀) fun y hy => hy).and hmax').and
      (hφ.eventually (by simp))).and hev1)
  set r := ε / 2 with hr
  have hr0 : 0 < r := half_pos hε
  have hcb : closedBall x₀ r ⊆ ball x₀ ε := closedBall_subset_ball (half_lt_self hε)
  have hU' : ∀ y ∈ closedBall x₀ r, y ∈ U := fun y hy => (hball y (hcb hy)).1.1.1
  have hψC : ∀ y ∈ closedBall x₀ r, ContDiffAt ℝ 2 ψ y := fun y hy =>
    contDiffAt_pertC (hball y (hcb hy)).1.2
  have hstrict : ∀ y ∈ closedBall x₀ r, u y - ψ y ≤ -(‖y - x₀‖ ^ 2) ^ 2 := by
    intro y hy
    have h := (hball y (hcb hy)).1.1.2
    simp only [Pi.sub_apply] at h
    simp only [hψ, pertC, ha]
    linarith
  set e := r ^ 4 / 2 with he
  have he0 : 0 < e := by positivity
  set O := ball x₀ r ∩ (fun y => u y - ψ y) ⁻¹' Ioi (-e) with hO
  have hψcont : ContinuousOn ψ (closedBall x₀ r) := fun y hy =>
    (hψC y hy).continuousAt.continuousWithinAt
  have hOo : IsOpen O := by
    refine ContinuousOn.isOpen_inter_preimage ?_ isOpen_ball isOpen_Ioi
    exact (hucont.mono fun y hy => hU' y (ball_subset_closedBall hy)).sub
      (hψcont.mono ball_subset_closedBall)
  have hx₀O : x₀ ∈ O := ⟨mem_ball_self hr0, by simp [hψx₀, he0]⟩
  have hOU : O ⊆ U := fun y hy => hU' y (ball_subset_closedBall hy.1)
  -- the set where the Hessian of `ψ` is positive semidefinite
  set P : Set (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    {A | ∀ v, 0 ≤ ⟪A v, v⟫_ℝ} with hP
  have hPc : IsClosed P := by
    rw [hP, ofPred_forall]
    exact isClosed_iInter fun v =>
      isClosed_le continuous_const ((ContinuousLinearMap.apply ℝ _ v).continuous.inner
        continuous_const)
  set E := O ∩ (fun y => hessian ψ y) ⁻¹' P with hE
  have hEm : MeasurableSet E :=
    hOo.measurableSet.inter ((measurable_fderiv ℝ (gradient ψ)) hPc.measurableSet)
  -- Lemma E: `∂u(O) ⊆ ∇ψ(E)`
  have hsub : MongeAmpere.subgradientImage U u O ⊆ gradient ψ '' E := by
    rintro p ⟨x, ⟨hxO, hxU⟩, hp⟩
    set h : EuclideanSpace ℝ (Fin n) → ℝ := fun z => ψ z - (⟪p, z⟫_ℝ + (u x - ⟪p, x⟫_ℝ)) with hh
    have hhc : ContinuousOn h (closedBall x₀ r) :=
      hψcont.sub ((continuous_const.inner continuous_id).add continuous_const).continuousOn
    obtain ⟨y, hy, hymin⟩ := (isCompact_closedBall x₀ r).exists_isMinOn
      ⟨x, ball_subset_closedBall hxO.1⟩ hhc
    have hhx : h x < e := by
      have := hxO.2
      simp only [mem_preimage, mem_Ioi] at this
      simp only [hh]
      linarith
    have hsupp : ∀ z ∈ closedBall x₀ r, u x + ⟪p, z - x⟫_ℝ ≤ u z := fun z hz => hp z (hU' z hz)
    have hyball : y ∈ ball x₀ r := by
      by_contra hyb
      have hyr : ‖y - x₀‖ = r := by
        have h1 := mem_closedBall.1 hy
        have h2 : ¬ dist y x₀ < r := hyb
        rw [dist_eq_norm] at h1 h2
        linarith [not_lt.1 h2]
      have h1 := hstrict y hy
      have h2 := hsupp y hy
      have h3 : h y ≤ h x := hymin (ball_subset_closedBall hxO.1)
      rw [hyr] at h1
      rw [inner_sub_right] at h2
      simp only [hh] at h3
      have : (r ^ 2) ^ 2 = 2 * e := by rw [he]; ring
      linarith
    have hyO : y ∈ O := by
      refine ⟨hyball, ?_⟩
      have h2 := hsupp y hy
      have h3 : h y ≤ h x := hymin (ball_subset_closedBall hxO.1)
      rw [inner_sub_right] at h2
      simp only [hh] at h3
      simp only [mem_preimage, mem_Ioi]
      linarith
    have hyC : ContDiffAt ℝ 2 ψ y := hψC y hy
    have hloc : IsLocalMin h y :=
      (hymin.of_subset ball_subset_closedBall).isLocalMin (isOpen_ball.mem_nhds hyball)
    have hℓ : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) => ⟪p, z⟫_ℝ + (u x - ⟪p, x⟫_ℝ)) :=
      (contDiff_const.inner ℝ contDiff_id).add contDiff_const
    have hhC : ContDiffAt ℝ 2 h y := hyC.sub hℓ.contDiffAt
    -- `∇ψ(y) = p`
    have hgrad : gradient ψ y = p := by
      have h0 := hloc.fderiv_eq_zero
      have hd : HasFDerivAt h (fderiv ℝ ψ y - innerSL ℝ p) y :=
        (hyC.differentiableAt (by simp)).hasFDerivAt.sub
          (((innerSL ℝ p).hasFDerivAt).add_const _)
      rw [hd.fderiv] at h0
      refine ext_inner_right ℝ fun w => ?_
      rw [inner_gradient_left]
      have := congrArg (fun L => L w) h0
      simp only [sub_apply, innerSL_apply_apply, zero_apply] at this
      linarith
    -- `D²ψ(y) ≥ 0`
    have hpsd : hessian ψ y ∈ P := by
      intro v
      have h1 := hessian_inner_nonneg_of_isLocalMin hhC hloc v
      have h2 : hessian h y = hessian ψ y := by
        have := hessian_sub hyC hℓ.contDiffAt
        rw [show h = ψ - fun z => ⟪p, z⟫_ℝ + (u x - ⟪p, x⟫_ℝ) from rfl, this,
          hessian_affine, sub_zero]
      rwa [h2] at h1
    exact ⟨y, ⟨hyO, hpsd⟩, hgrad⟩
  -- the area formula
  have harea := addHaar_image_le_lintegral_abs_det_fderiv (volume : Measure _) hEm
    (f := gradient ψ) (f' := fun y => hessian ψ y)
    (fun y hy => (differentiableAt_gradient
      (hψC y (ball_subset_closedBall hy.1.1))).hasFDerivAt.hasFDerivWithinAt)
  have hint : ∫⁻ y in E, ENNReal.ofReal |(hessian ψ y).det| ≤ ENNReal.ofReal m * volume O := by
    calc ∫⁻ y in E, ENNReal.ofReal |(hessian ψ y).det| ≤ ∫⁻ _ in E, ENNReal.ofReal m :=
          setLIntegral_mono measurable_const fun y hy => by
            refine ENNReal.ofReal_le_ofReal ?_
            have hyC := hψC y (ball_subset_closedBall hy.1.1)
            have h0 : 0 ≤ (hessian ψ y).det :=
              det_nonneg_of_isPositive (isPositive_of_inner (isSelfAdjoint_hessian hyC) hy.2)
            rw [abs_of_nonneg h0]
            exact (hball y (hcb (ball_subset_closedBall hy.1.1))).2.le
      _ = ENNReal.ofReal m * volume E := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal m * volume O := by gcongr; exact inter_subset_left
  have hMA : volume O = volume (MongeAmpere.subgradientImage U u O) := by
    rw [← hμ O hOo.measurableSet, Measure.restrict_apply hOo.measurableSet,
      inter_eq_left.2 hOU]
  obtain ⟨hV0, hVt⟩ := volume_toReal_pos hOo ⟨x₀, hx₀O⟩ (isBounded_ball.subset inter_subset_left)
  exact not_le_ofReal_mul hV0 hVt hm1
    (hMA.le.trans ((measure_mono hsub).trans (harea.trans hint)))

/-- **Lemma 3(a)** (`w2p:lem:3`, upper bound) for `MA_u = Lebesgue`. -/
theorem detHessianLE_of_isAlexandrovMeasure_volume [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ} (hUo : IsOpen U)
    (hu : ConvexOn ℝ U u) (hμ : MongeAmpere.IsAlexandrovMeasure U u (volume.restrict U)) :
    DetHessianLE U u 1 := by
  intro x₀ hx₀ φ hφ hconv hmin
  by_contra hlt
  rw [not_le] at hlt
  set d := (fderiv ℝ (gradient φ) x₀).det with hd
  set m := (1 + d) / 2 with hm
  have hm1 : 1 < m := by rw [hm]; linarith
  have hφpsd := hessian_inner_nonneg_of_convexOn hφ hconv
  obtain ⟨κ, hκ, hκle⟩ := exists_pos_mul_le_inner_of_det_ne_zero (hessian_inner_symm hφ) hφpsd
    (by intro h0; change d = 0 at h0; linarith)
  set a := u x₀ - φ x₀ with ha
  set ψ := pertC (-1) a φ x₀ with hψ
  have hucont : ContinuousOn u U := hu.continuousOn hUo
  have hψx₀ : ψ x₀ = u x₀ := by simp [hψ, pertC, ha]
  have hHx₀ : hessian ψ x₀ = hessian φ x₀ := hessian_pertC_self hφ
  have hHcont := continuousAt_hessian' (contDiffAt_pertC (s := -1) (a := a) (x₀ := x₀) hφ)
  have hdetcont : ContinuousAt (fun y => (hessian ψ y).det) x₀ :=
    ContinuousLinearMap.continuous_det.continuousAt.comp hHcont
  have hev1 : ∀ᶠ y in 𝓝 x₀, m < (hessian ψ y).det := by
    have : m < (hessian ψ x₀).det := by
      rw [hHx₀]; change m < d; rw [hm]; linarith
    exact hdetcont.eventually (lt_mem_nhds this)
  have hev2 : ∀ᶠ y in 𝓝 x₀, ‖hessian ψ y - hessian ψ x₀‖ < κ := by
    have : Tendsto (fun y => hessian ψ y - hessian ψ x₀) (𝓝 x₀) (𝓝 0) := by
      have := hHcont.tendsto.sub_const (hessian ψ x₀)
      rwa [sub_self] at this
    exact this.norm.eventually (gt_mem_nhds (by simpa using hκ))
  have hmin' : ∀ᶠ y in 𝓝 x₀, (u - φ) x₀ ≤ (u - φ) y := hmin.isLocalMin (hUo.mem_nhds hx₀)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (((((Filter.eventually_of_mem (hUo.mem_nhds hx₀) fun y hy => hy).and hmin').and
      (hφ.eventually (by simp))).and hev1).and hev2)
  set B := ball x₀ ε with hB
  set r := ε / 2 with hr
  have hr0 : 0 < r := half_pos hε
  have hcb : closedBall x₀ r ⊆ B := closedBall_subset_ball (half_lt_self hε)
  have hBU : B ⊆ U := fun y hy => (hball y hy).1.1.1.1
  have hψCB : ∀ y ∈ B, ContDiffAt ℝ 2 ψ y := fun y hy => contDiffAt_pertC (hball y hy).1.1.2
  have hψpsd : ∀ y ∈ B, ∀ v, 0 ≤ ⟪hessian ψ y v, v⟫_ℝ := by
    intro y hy v
    have h1 := hκle v
    have h2 := (hball y hy).2
    have h3 : |⟪(hessian ψ y - hessian ψ x₀) v, v⟫_ℝ| ≤ ‖hessian ψ y - hessian ψ x₀‖ * ‖v‖ ^ 2 := by
      calc |⟪(hessian ψ y - hessian ψ x₀) v, v⟫_ℝ| ≤ ‖(hessian ψ y - hessian ψ x₀) v‖ * ‖v‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖hessian ψ y - hessian ψ x₀‖ * ‖v‖ * ‖v‖ := by
            gcongr; exact (hessian ψ y - hessian ψ x₀).le_opNorm v
        _ = _ := by ring
    have h4 : ⟪hessian ψ y v, v⟫_ℝ =
        ⟪hessian ψ x₀ v, v⟫_ℝ + ⟪(hessian ψ y - hessian ψ x₀) v, v⟫_ℝ := by
      rw [sub_apply, inner_sub_left]; ring
    rw [← hHx₀] at h1
    rw [h4]
    have h5 := (abs_le.1 h3).1
    have h6 : ‖hessian ψ y - hessian ψ x₀‖ * ‖v‖ ^ 2 ≤ κ * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right h2.le (sq_nonneg _)
    linarith
  have hψconv : ConvexOn ℝ B ψ :=
    MongeAmpere.convexOn_of_hessian_nonneg isOpen_ball (convex_ball _ _)
      (fun y hy => (hψCB y hy).contDiffWithinAt) hψpsd
  have hψC2 : ContDiffOn ℝ 2 ψ B := fun y hy => (hψCB y hy).contDiffWithinAt
  have hstrict : ∀ y ∈ closedBall x₀ r, (‖y - x₀‖ ^ 2) ^ 2 ≤ u y - ψ y := by
    intro y hy
    have h := (hball y (hcb hy)).1.1.1.2
    simp only [Pi.sub_apply] at h
    simp only [hψ, pertC, ha]
    linarith
  set e := r ^ 4 / 2 with he
  have he0 : 0 < e := by positivity
  set O := ball x₀ r ∩ (fun y => u y - ψ y) ⁻¹' Iio e with hO
  have hψcont : ContinuousOn ψ B := fun y hy => (hψCB y hy).continuousAt.continuousWithinAt
  have hOo : IsOpen O := by
    refine ContinuousOn.isOpen_inter_preimage ?_ isOpen_ball isOpen_Iio
    exact (hucont.mono fun y hy => hBU (hcb (ball_subset_closedBall hy))).sub
      (hψcont.mono fun y hy => hcb (ball_subset_closedBall hy))
  have hx₀O : x₀ ∈ O := ⟨mem_ball_self hr0, by simp [hψx₀, he0]⟩
  have hOB : O ⊆ B := fun y hy => hcb (ball_subset_closedBall hy.1)
  have hOU : O ⊆ U := hOB.trans hBU
  -- Lemma E: `∂ψ(O) ⊆ ∂u(O)`
  have hsub : MongeAmpere.subgradientImage B ψ O ⊆ MongeAmpere.subgradientImage U u O := by
    rintro p ⟨y, ⟨hyO, hyB⟩, hp⟩
    set k : EuclideanSpace ℝ (Fin n) → ℝ := fun z => u z - ⟪p, z⟫_ℝ with hk
    have hkc : ContinuousOn k (closedBall x₀ r) :=
      (hucont.mono fun z hz => hBU (hcb hz)).sub
        (continuous_const.inner continuous_id).continuousOn
    obtain ⟨x, hx, hxmin⟩ := (isCompact_closedBall x₀ r).exists_isMinOn
      ⟨y, ball_subset_closedBall hyO.1⟩ hkc
    have hky : k x ≤ k y := hxmin (ball_subset_closedBall hyO.1)
    have huy : u y - ψ y < e := hyO.2
    have hxball : x ∈ ball x₀ r := by
      by_contra hxb
      have hxr : ‖x - x₀‖ = r := by
        have h1 := mem_closedBall.1 hx
        have h2 : ¬ dist x x₀ < r := hxb
        rw [dist_eq_norm] at h1 h2
        linarith [not_lt.1 h2]
      have h1 := hstrict x hx
      have h2 := hp x (hcb hx)
      rw [hxr] at h1
      rw [inner_sub_right] at h2
      simp only [hk] at hky
      have : (r ^ 2) ^ 2 = 2 * e := by rw [he]; ring
      linarith
    have hxO : x ∈ O := by
      refine ⟨hxball, ?_⟩
      have h2 := hp x (hcb hx)
      rw [inner_sub_right] at h2
      simp only [hk] at hky
      simp only [mem_preimage, mem_Iio]
      linarith
    refine ⟨x, ⟨hxO, hOU hxO⟩, ?_⟩
    refine MongeAmpere.support_on_domain_of_support_on_open hu isOpen_ball
      (fun z hz => hBU (hcb (ball_subset_closedBall hz))) hxball fun z hz => ?_
    have := hxmin (ball_subset_closedBall hz)
    simp only [hk] at this
    rw [inner_sub_right]
    simp only [mem_ofPred_eq] at this
    linarith
  -- the density formula of the 1991 strand on `B`
  have hdens := MongeAmpere.Proofs.isAlexandrovMeasure_withDensity_det_fderiv_gradient
    isOpen_ball ⟨x₀, mem_ball_self hε⟩ hψconv hψC2 O hOo.measurableSet
  rw [withDensity_apply _ hOo.measurableSet, Measure.restrict_restrict hOo.measurableSet,
    inter_eq_left.2 hOB] at hdens
  have hint : ENNReal.ofReal m * volume O ≤
      ∫⁻ y in O, ENNReal.ofReal (LinearMap.det (fderiv ℝ (gradient ψ) y).toLinearMap) := by
    calc ENNReal.ofReal m * volume O = ∫⁻ _ in O, ENNReal.ofReal m := by rw [setLIntegral_const]
      _ ≤ _ := setLIntegral_mono' hOo.measurableSet fun y hy =>
          ENNReal.ofReal_le_ofReal (hball y (hOB hy)).1.2.le
  have hMA : volume O = volume (MongeAmpere.subgradientImage U u O) := by
    rw [← hμ O hOo.measurableSet, Measure.restrict_apply hOo.measurableSet,
      inter_eq_left.2 hOU]
  obtain ⟨hV0, hVt⟩ := volume_toReal_pos hOo ⟨x₀, hx₀O⟩ (isBounded_ball.subset inter_subset_left)
  exact not_ofReal_mul_le hV0 hVt hm1
    ((hint.trans (hdens.le.trans (measure_mono hsub))).trans hMA.ge)

/-- **Lemma 3(a)** (`w2p:lem:3`, proof `w2p:lem3:a`) for `MA_u = Lebesgue`: if `u` is convex on
the open set `U` and `MA_u(E) = |E|` for Borel `E ⊆ U`, then `1 ≤ det D²u ≤ 1` in `U` in the
viscosity sense. -/
theorem detHessianGE_detHessianLE_of_isAlexandrovMeasure_volume [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ} (hUo : IsOpen U)
    (hu : ConvexOn ℝ U u) (hμ : MongeAmpere.IsAlexandrovMeasure U u (volume.restrict U)) :
    DetHessianGE U u 1 ∧ DetHessianLE U u 1 :=
  ⟨detHessianGE_of_isAlexandrovMeasure_volume hUo hu hμ,
    detHessianLE_of_isAlexandrovMeasure_volume hUo hu hμ⟩

end MongeAmpere

end
