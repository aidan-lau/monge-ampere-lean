/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Smooth.BoundaryRegularity.MongeAmpereBootstrap
public import MongeAmpere.Elliptic.LinearDirichlet.SphereChart
public import MongeAmpere.Basic.Hessian
import MongeAmpere.Elliptic.LinearDirichlet.C2AlphaComposition
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.PathC2Bound
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Boundary charts of `U` and the chart equation

Part of the boundary regularity theory for (F7); see the outline in
`Dirichlet/Smooth/BoundaryRegularity/HolderClassAt.lean`. With `Ψ, Φ` the global diffeomorphisms of
`exists_diffeo_ball` (`Ψ (closedBall 0 1) = closure U`), `e` a unit vector and `R` a rotation with
`R (stdE p) = e`, the chart `X = Ψ ∘ bdryG e ∘ R` maps a neighbourhood of `0` in the half space
`{⟪y, stdE p⟫ ≥ 0}` onto a neighbourhood of `Ψ e` in `closure U`, the flat part onto `∂U`; its
inverse is `Y = R⁻¹ ∘ bdryF e ∘ Φ`.

For `w = v ∘ X` and `u = w - φ`, the fields `⟪Gₖ ξ, η⟫ = ⟪eₖ, DY(X) D²X(ξ, η)⟫` and
`P = D²φ - ∑ₖ ∂ₖφ Gₖ` give the chart identity `⟪qOpBreg u G P ξ, η⟫ = ⟪D²v(X) DX ξ, DX η⟫`
(`inner_qOpBreg_chart`), so `qOpBreg u G P = DXᵀ D²v(X) DX` and `det = det (DX)² det D²v(X)`.

## Main results

* `chartX`, `chartY`, `chartY_chartX`, `chartX_chartY`, `inner_chartY`, `chartX_mem_iff`,
  `chartX_mem_closure_iff`, `chartX_mem_frontier_iff`, `fderiv_chartY_comp_fderiv_chartX`.
* `chartG`, `chartP`, `inner_qOpBreg_chart`, `qOpBreg_chart_eq`, `det_adjoint_comp_breg`,
  `isEllipticOp_of_det_ge_breg`.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology InnerProductSpace
open scoped ContDiff RealInnerProductSpace

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- The boundary chart `X = Ψ ∘ bdryG e ∘ R`. -/
noncomputable def chartX (Ψ : (E n) → E n) (e : E n) (R : (E n) ≃ₗᵢ[ℝ] (E n)) (y : E n) : E n :=
  Ψ (bdryG e (R y))

/-- Its inverse `Y = R⁻¹ ∘ bdryF e ∘ Φ`. -/
noncomputable def chartY (Φ : (E n) → E n) (e : E n) (R : (E n) ≃ₗᵢ[ℝ] (E n)) (x : E n) : E n :=
  R.symm (bdryF e (Φ x))

section Geometry

variable {Ψ Φ : (E n) → E n} {e : E n} {R : (E n) ≃ₗᵢ[ℝ] (E n)}

theorem inner_rot_breg {p : Fin n} (hR : R (stdE p) = e) (y : E n) :
    inner ℝ (R y) e = inner ℝ y (stdE p) := by
  rw [← hR, LinearIsometryEquiv.inner_map_map]

theorem contDiffAt_bdryG_top (he : ‖e‖ = 1) {y : E n} (hy : ‖y‖ < 1 / 3) :
    ContDiffAt ℝ ∞ (bdryG e) y := by
  unfold bdryG
  exact contDiffAt_id.add ((((contDiff_bdryQ e).contDiffAt.of_le le_top).sqrt
    (bdryQ_pos he hy).ne').sub (contDiff_id.inner ℝ contDiff_const).contDiffAt |>.smul
    contDiffAt_const)

theorem norm_rot_lt_breg {y : E n} {r : ℝ} (hy : ‖y‖ < r) : ‖R y‖ < r := by
  rwa [LinearIsometryEquiv.norm_map]

theorem contDiffOn_chartX (hΨ : ContDiff ℝ ∞ Ψ) (he : ‖e‖ = 1) :
    ContDiffOn ℝ ∞ (chartX Ψ e R) (ball (0 : E n) (1 / 3)) := fun y hy => by
  have hy' : ‖R y‖ < 1 / 3 := norm_rot_lt_breg (by simpa using hy)
  exact (hΨ.contDiffAt.comp y ((contDiffAt_bdryG_top he hy').comp y
    R.contDiff.contDiffAt)).contDiffWithinAt

theorem contDiff_chartY (hΦ : ContDiff ℝ ∞ Φ) : ContDiff ℝ ∞ (chartY Φ e R) :=
  R.symm.contDiff.comp ((contDiff_bdryF.of_le le_top).comp hΦ)

theorem chartY_chartX (hΦΨ : ∀ y, Φ (Ψ y) = y) (he : ‖e‖ = 1) {y : E n} (hy : ‖y‖ < 1 / 3) :
    chartY Φ e R (chartX Ψ e R y) = y := by
  have hy' : ‖R y‖ < 1 / 3 := norm_rot_lt_breg hy
  simp only [chartY, chartX, hΦΨ, bdryF_bdryG he (bdryQ_pos he hy').le,
    LinearIsometryEquiv.symm_apply_apply]

theorem chartX_chartY (hΨΦ : ∀ x, Ψ (Φ x) = x) (he : ‖e‖ = 1) {x : E n}
    (hx : 0 ≤ inner ℝ (Φ x) e) : chartX Ψ e R (chartY Φ e R x) = x := by
  simp only [chartY, chartX, LinearIsometryEquiv.apply_symm_apply, bdryG_bdryF he hx, hΨΦ]

theorem inner_chartY {p : Fin n} (hR : R (stdE p) = e) (he : ‖e‖ = 1) (x : E n) :
    inner ℝ (chartY Φ e R x) (stdE p) = (1 - ‖Φ x‖ ^ 2) / 2 := by
  rw [chartY, ← inner_rot_breg hR, LinearIsometryEquiv.apply_symm_apply, inner_bdryF he]

theorem norm_sq_bdryG_rot {p : Fin n} (hR : R (stdE p) = e) (he : ‖e‖ = 1) {y : E n}
    (hy : ‖y‖ < 1 / 3) : ‖bdryG e (R y)‖ ^ 2 = 1 - 2 * inner ℝ y (stdE p) := by
  rw [norm_sq_bdryG he (bdryQ_pos he (norm_rot_lt_breg hy)).le, inner_rot_breg hR]

theorem chartX_mem_iff {U : Set (E n)} (hmem : ∀ y, Ψ y ∈ U ↔ ‖y‖ < 1) {p : Fin n}
    (hR : R (stdE p) = e) (he : ‖e‖ = 1) {y : E n} (hy : ‖y‖ < 1 / 3) :
    chartX Ψ e R y ∈ U ↔ 0 < inner ℝ y (stdE p) := by
  have h := norm_sq_bdryG_rot hR he hy
  have h0 := norm_nonneg (bdryG e (R y))
  rw [chartX, hmem]
  constructor
  · intro h1; nlinarith
  · intro h1; nlinarith

theorem chartX_mem_closure_iff {U : Set (E n)} (hcl : ∀ y, Ψ y ∈ closure U ↔ ‖y‖ ≤ 1)
    {p : Fin n} (hR : R (stdE p) = e) (he : ‖e‖ = 1) {y : E n} (hy : ‖y‖ < 1 / 3) :
    chartX Ψ e R y ∈ closure U ↔ 0 ≤ inner ℝ y (stdE p) := by
  have h := norm_sq_bdryG_rot hR he hy
  have h0 := norm_nonneg (bdryG e (R y))
  rw [chartX, hcl]
  constructor
  · intro h1; nlinarith
  · intro h1; nlinarith

theorem chartX_mem_frontier_iff {U : Set (E n)} (hfr : ∀ y, Ψ y ∈ frontier U ↔ ‖y‖ = 1)
    {p : Fin n} (hR : R (stdE p) = e) (he : ‖e‖ = 1) {y : E n} (hy : ‖y‖ < 1 / 3) :
    chartX Ψ e R y ∈ frontier U ↔ inner ℝ y (stdE p) = 0 := by
  have h := norm_sq_bdryG_rot hR he hy
  have h0 := norm_nonneg (bdryG e (R y))
  rw [chartX, hfr]
  constructor
  · intro h1; rw [h1] at h; linarith
  · intro h1
    rw [h1, mul_zero, sub_zero] at h
    nlinarith

theorem chartX_zero : chartX Ψ e R 0 = Ψ e := by
  simp [chartX, bdryG_zero]

theorem fderiv_chartY_comp_fderiv_chartX (hΨ : ContDiff ℝ ∞ Ψ) (hΦ : ContDiff ℝ ∞ Φ)
    (hΦΨ : ∀ y, Φ (Ψ y) = y) (he : ‖e‖ = 1) {y : E n} (hy : ‖y‖ < 1 / 3) :
    (fderiv ℝ (chartY Φ e R) (chartX Ψ e R y)).comp (fderiv ℝ (chartX Ψ e R) y) =
      ContinuousLinearMap.id ℝ (E n) := by
  have hyb : y ∈ ball (0 : E n) (1 / 3) := by simpa using hy
  have hX : DifferentiableAt ℝ (chartX Ψ e R) y :=
    ((contDiffOn_chartX hΨ he).contDiffAt (isOpen_ball.mem_nhds hyb)).differentiableAt
      (by simp)
  have hY : DifferentiableAt ℝ (chartY Φ e R) (chartX Ψ e R y) :=
    (contDiff_chartY hΦ).differentiable (by simp) _
  have h1 := hY.hasFDerivAt.comp y hX.hasFDerivAt
  have h2 : HasFDerivAt (chartY Φ e R ∘ chartX Ψ e R) (ContinuousLinearMap.id ℝ (E n)) y := by
    refine (hasFDerivAt_id y).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hyb] with z hz
    exact chartY_chartX hΦΨ he (by simpa using hz)
  exact h1.unique h2

end Geometry

/-- A left inverse of an endomorphism of `E` is a right inverse. -/
theorem comp_eq_id_of_comp_eq_id_breg {A B : (E n) →L[ℝ] (E n)}
    (h : B.comp A = ContinuousLinearMap.id ℝ (E n)) :
    A.comp B = ContinuousLinearMap.id ℝ (E n) := by
  have hBA : ∀ z, B (A z) = z := fun z => by
    have := congrArg (fun L : (E n) →L[ℝ] (E n) => L z) h
    simpa using this
  have hinj : Function.Injective A := fun a b hab => by
    rw [← hBA a, ← hBA b, hab]
  have hsurj : Function.Surjective A :=
    (LinearMap.injective_iff_surjective (f := (A : (E n) →ₗ[ℝ] (E n)))).1 hinj
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨z, rfl⟩ := hsurj x
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hBA]

/-! ### The chart fields and the chart identity -/

/-- The first-order fields of a chart: `⟪Gₖ(y) ξ, η⟫ = ⟪eₖ, DY(X y) D²X(y)(ξ, η)⟫`. -/
noncomputable def chartG (X Y : (E n) → E n) (k : Fin n) (y : E n) : (E n) →L[ℝ] (E n) :=
  (toDual ℝ (E n)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ (E n) (E n) ℝ
      ((innerSL ℝ (stdE k : E n)).comp (fderiv ℝ Y (X y)))).comp (fderiv ℝ (fderiv ℝ X) y))

theorem inner_chartG (X Y : (E n) → E n) (k : Fin n) (y ξ η : E n) :
    ⟪chartG X Y k y ξ, η⟫ = ⟪(stdE k : E n), fderiv ℝ Y (X y) (fderiv ℝ (fderiv ℝ X) y ξ η)⟫ := by
  simp [chartG]

/-- The zeroth-order field `P = D²φ - ∑ₖ ∂ₖφ Gₖ`. -/
noncomputable def chartP (X Y : (E n) → E n) (φ : (E n) → ℝ) (y : E n) : (E n) →L[ℝ] (E n) :=
  hessian φ y - ∑ k, fderiv ℝ φ y (stdE k) • chartG X Y k y

theorem inner_chartP (X Y : (E n) → E n) (φ : (E n) → ℝ) (y ξ η : E n) :
    ⟪chartP X Y φ y ξ, η⟫ = fderiv ℝ (fderiv ℝ φ) y ξ η -
      ∑ k, fderiv ℝ φ y (stdE k) * ⟪chartG X Y k y ξ, η⟫ := by
  simp [chartP, inner_sub_left, hessian_inner, sum_inner, real_inner_smul_left]

/-- **The chart identity** `⟪qOpBreg u G P ξ, η⟫ = ⟪D²v(X) DX ξ, DX η⟫` for `u = v ∘ X - φ`. -/
theorem inner_qOpBreg_chart {U V : Set (E n)} (hUo : IsOpen U) (hVo : IsOpen V)
    {v φ : (E n) → ℝ} {X Y : (E n) → E n} (hv : ContDiffOn ℝ 2 v U) (hX : ContDiffOn ℝ 2 X V)
    (hXV : MapsTo X V U) {y : E n} (hy : y ∈ V) (hφ : ContDiffAt ℝ 2 φ y)
    (hinv : (fderiv ℝ X y).comp (fderiv ℝ Y (X y)) = ContinuousLinearMap.id ℝ (E n))
    (ξ η : E n) :
    ⟪qOpBreg (fun z => v (X z) - φ z) (chartG X Y) (chartP X Y φ) y ξ, η⟫ =
      ⟪hessian v (X y) (fderiv ℝ X y ξ), fderiv ℝ X y η⟫ := by
  have hw : ContDiffAt ℝ 2 (fun z => v (X z)) y :=
    (hv.contDiffAt (hUo.mem_nhds (hXV hy))).comp y (hX.contDiffAt (hVo.mem_nhds hy))
  have hd1 : fderiv ℝ (fun z => v (X z) - φ z) =ᶠ[𝓝 y]
      fun z => fderiv ℝ (fun z => v (X z)) z - fderiv ℝ φ z := by
    filter_upwards [hw.eventually (by simp), hφ.eventually (by simp)] with z hz1 hz2
    exact fderiv_sub (hz1.differentiableAt (by simp)) (hz2.differentiableAt (by simp))
  have hD2 : fderiv ℝ (fderiv ℝ (fun z => v (X z) - φ z)) y =
      fderiv ℝ (fderiv ℝ (fun z => v (X z))) y - fderiv ℝ (fderiv ℝ φ) y := by
    rw [hd1.fderiv_eq]
    exact fderiv_sub (differentiableAt_fderiv hw) (differentiableAt_fderiv hφ)
  have hw2 := fderiv_fderiv_comp_apply hUo hVo hv hX hXV hy ξ η
  have hw1 : fderiv ℝ (fun z => v (X z)) y = (fderiv ℝ v (X y)).comp (fderiv ℝ X y) :=
    fderiv_comp_eq hUo hVo hv hX hXV hy
  have hsum : ∑ k, fderiv ℝ (fun z => v (X z)) y (stdE k) * ⟪chartG X Y k y ξ, η⟫ =
      fderiv ℝ v (X y) (fderiv ℝ (fderiv ℝ X) y ξ η) := by
    simp only [inner_chartG, inner_stdE]
    set z := fderiv ℝ Y (X y) (fderiv ℝ (fderiv ℝ X) y ξ η) with hzdef
    have hz : fderiv ℝ X y z = fderiv ℝ (fderiv ℝ X) y ξ η := by
      have := congrArg (fun L : (E n) →L[ℝ] (E n) => L (fderiv ℝ (fderiv ℝ X) y ξ η)) hinv
      simpa using this
    calc ∑ k, fderiv ℝ (fun z => v (X z)) y (stdE k) * z k
        = fderiv ℝ (fun z => v (X z)) y z := by
          rw [clm_apply_eq_sum_reg (fderiv ℝ (fun z => v (X z)) y) z]
          exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      _ = fderiv ℝ v (X y) (fderiv ℝ (fderiv ℝ X) y ξ η) := by
          rw [hw1, ContinuousLinearMap.comp_apply, hz]
  rw [inner_qOpBreg, inner_chartP, hd1.eq_of_nhds, hD2, hessian_inner]
  simp only [sub_apply]
  have hsplit : ∑ k, (fderiv ℝ (fun z => v (X z)) y (stdE k) - fderiv ℝ φ y (stdE k)) *
      ⟪chartG X Y k y ξ, η⟫ =
      ∑ k, fderiv ℝ (fun z => v (X z)) y (stdE k) * ⟪chartG X Y k y ξ, η⟫ -
        ∑ k, fderiv ℝ φ y (stdE k) * ⟪chartG X Y k y ξ, η⟫ := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsplit, hsum, hw2]
  ring

/-- The chart operator is `DXᵀ D²v(X) DX`. -/
theorem qOpBreg_chart_eq {U V : Set (E n)} (hUo : IsOpen U) (hVo : IsOpen V)
    {v φ : (E n) → ℝ} {X Y : (E n) → E n} (hv : ContDiffOn ℝ 2 v U) (hX : ContDiffOn ℝ 2 X V)
    (hXV : MapsTo X V U) {y : E n} (hy : y ∈ V) (hφ : ContDiffAt ℝ 2 φ y)
    (hinv : (fderiv ℝ X y).comp (fderiv ℝ Y (X y)) = ContinuousLinearMap.id ℝ (E n)) :
    qOpBreg (fun z => v (X z) - φ z) (chartG X Y) (chartP X Y φ) y =
      (ContinuousLinearMap.adjoint (fderiv ℝ X y)).comp
        ((hessian v (X y)).comp (fderiv ℝ X y)) :=
  ContinuousLinearMap.ext fun ξ => ext_inner_right ℝ fun η => by
    rw [inner_qOpBreg_chart hUo hVo hv hX hXV hy hφ hinv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]

theorem det_adjoint_comp_breg (A H : (E n) →L[ℝ] (E n)) :
    ((ContinuousLinearMap.adjoint A).comp (H.comp A)).det = A.det ^ 2 * H.det := by
  have h := det_continuousLinearMap_adjoint A
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, LinearMap.det_comp]
  rw [ContinuousLinearMap.det] at h
  rw [h]
  ring

/-- Uniform ellipticity from symmetry, an upper bound and a lower bound on the determinant. -/
theorem isEllipticOp_of_det_ge_breg [NeZero n] {Q : (E n) →L[ℝ] (E n)}
    (hsym : ∀ a b, ⟪Q a, b⟫ = ⟪a, Q b⟫) (hpsd : ∀ a, 0 ≤ ⟪Q a, a⟫) {Kq c : ℝ} (hK : 0 < Kq)
    (hc : 0 < c) (hle : ∀ a, ⟪Q a, a⟫ ≤ Kq * ‖a‖ ^ 2) (hdet : c ≤ Q.det) :
    IsEllipticOp (min (c / (2 ^ n * Kq ^ (n - 1))) Kq⁻¹) Q := by
  have hμ : 0 < min (c / (2 ^ n * Kq ^ (n - 1))) Kq⁻¹ := lt_min (by positivity) (by positivity)
  have hμK : Kq ≤ (min (c / (2 ^ n * Kq ^ (n - 1))) Kq⁻¹)⁻¹ := by
    rw [le_inv_comm₀ hK hμ]
    exact min_le_right _ _
  refine ⟨hsym, fun a => ⟨?_, ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (inner_ge_of_det_ge hsym hpsd hK hle hdet a)
  · exact (hle a).trans (mul_le_mul_of_nonneg_right hμK (sq_nonneg _))

end MongeAmpere

end
