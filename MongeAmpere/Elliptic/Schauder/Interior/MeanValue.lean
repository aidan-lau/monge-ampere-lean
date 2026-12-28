/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.Schauder.Interior.MeanValueKernel
public import MongeAmpere.Elliptic.Schauder.Interior.LineCalculus
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Algebra.Support

/-!
# A quantitative mean-value identity for constant-coefficient operators

Infrastructure for the interior Schauder estimate (F9) (`w2p:F:schauder`). Let `T` be a constant
operator with inverse `S` (`T (S z) = z`), `S` symmetric and `θ`-elliptic, and write
`L_T w (p) = ∑ᵢ D²w(p)(eᵢ, T eᵢ)`. For `w ∈ C²` near the closed ball `B̄_{2 R r₀}(x)`,
`r₀ = 2/θ`, with `|L_T w| ≤ F` there,

`|(∫ ρ) w(x) - ∫ w(x + R z) ρ(z) dz| ≤ R² F ∫ψ`-type bound,

where `ρ`, `ψ` are the kernels of `SchauderKernel`. The proof differentiates
`M(s) = ∫ w(x + s z) ρ(z) dz` in `s` and integrates by parts once:
`M'(s) = ∫ Dw(x+sz)(z) ρ(z) dz = s ∫ L_T w(x + s z) ψ(z) dz`, using `A Dψ = -ρ z` in the form
`∑ᵢ ⟪S z, eᵢ⟫ T eᵢ = T (S z) = z`.

## Main results

* `opL`: the operator `L_T`.
* `integral_fderiv_mul_kerRho`: the integration by parts identity for `M'(s)`.
* `abs_mul_sub_integral_le`: the quantitative mean-value identity.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- The standard basis vector `eᵢ`. -/
noncomputable abbrev stdE (i : Fin n) : E n := EuclideanSpace.single i (1 : ℝ)

/-- The constant-coefficient operator `L_T w (p) = ∑ᵢ D²w(p)(eᵢ, T eᵢ)`. -/
noncomputable def opL (T : (E n) →L[ℝ] (E n)) (w : (E n) → ℝ) (p : E n) : ℝ :=
  ∑ i, fderiv ℝ (fderiv ℝ w) p (stdE i) (T (stdE i))

theorem sum_inner_smul_apply (T : (E n) →L[ℝ] (E n)) (v : E n) :
    ∑ i, ⟪v, stdE i⟫_ℝ • T (stdE i) = T v := by
  have h := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' v
  simp only [EuclideanSpace.basisFun_apply] at h
  conv_rhs => rw [← h]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, real_inner_comm]

/-- Continuity of a product `f g` with `f` continuous on an open `V ⊇ tsupport g`. -/
theorem continuous_mul_of_tsupport {f g : (E n) → ℝ} {V : Set (E n)} (hV : IsOpen V)
    (hf : ContinuousOn f V) (hg : Continuous g) (hgV : tsupport g ⊆ V) :
    Continuous fun z => f z * g z := by
  refine continuous_of_tsupport fun z hz => ?_
  have hzV : z ∈ V := hgV (tsupport_mul_subset_right hz)
  exact ((hf z hzV).continuousAt (hV.mem_nhds hzV)).mul hg.continuousAt

theorem hasCompactSupport_mul_of_right {f g : (E n) → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport fun z => f z * g z :=
  hg.mul_left (f := f)

section Kernel

variable {θ : ℝ} {S T : (E n) →L[ℝ] (E n)}

theorem fderiv_kerPsi_apply (hS : ∀ u v, ⟪S u, v⟫_ℝ = ⟪u, S v⟫_ℝ) (z v : E n) :
    fderiv ℝ (kerPsi S) z v = -(kerRho S z) * ⟪S z, v⟫_ℝ := by
  rw [(hasFDerivAt_kerPsi hS z).fderiv]
  simp [innerSL_apply_apply]

theorem continuous_fderiv_kerPsi_apply (hS : ∀ u v, ⟪S u, v⟫_ℝ = ⟪u, S v⟫_ℝ) (v : E n) :
    Continuous fun z => fderiv ℝ (kerPsi S) z v := by
  simp_rw [fderiv_kerPsi_apply hS]
  exact (continuous_kerRho.neg).mul (S.continuous.inner continuous_const)

theorem tsupport_fderiv_kerPsi_apply_subset (hS : ∀ u v, ⟪S u, v⟫_ℝ = ⟪u, S v⟫_ℝ) (v : E n) :
    tsupport (fun z => fderiv ℝ (kerPsi S) z v) ⊆ tsupport (kerRho S) := by
  simp_rw [fderiv_kerPsi_apply hS]
  exact closure_mono fun z hz h0 => hz (by simp [h0])

/-- Derivative of `z ↦ Dw(x + s z)(v)`. -/
theorem hasFDerivAt_fderiv_comp {w : (E n) → ℝ} {U : Set (E n)} (hU : IsOpen U)
    (hw : ContDiffOn ℝ 2 w U) (x : E n) (s : ℝ) (v : E n) {z : E n} (hz : x + s • z ∈ U) :
    HasFDerivAt (fun z => fderiv ℝ w (x + s • z) v)
      (s • (fderiv ℝ (fderiv ℝ w) (x + s • z)).flip v) z := by
  have hd' : DifferentiableAt ℝ (fderiv ℝ w) (x + s • z) :=
    ((hw.fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn
      (by norm_num)).differentiableAt (hU.mem_nhds hz)
  have h2 : HasFDerivAt (fun y => fderiv ℝ w y v)
      ((fderiv ℝ (fderiv ℝ w) (x + s • z)).flip v) (x + s • z) := by
    have := hd'.hasFDerivAt.clm_apply (hasFDerivAt_const v (x + s • z))
    simpa using this
  have hl : HasFDerivAt (fun z : E n => x + s • z) (s • ContinuousLinearMap.id ℝ (E n)) z := by
    simpa using ((hasFDerivAt_id z).const_smul s).const_add x
  refine (h2.comp z hl).congr_fderiv ?_
  ext u
  simp

/-- **Integration by parts**: `∫ Dw(x+sz)(z) ρ(z) dz = s ∫ L_T w(x+sz) ψ(z) dz`. -/
theorem integral_fderiv_mul_kerRho (hS : IsSymmElliptic θ S) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hTS : ∀ z, T (S z) = z) {w : (E n) → ℝ} {U : Set (E n)} (hU : IsOpen U)
    (hw : ContDiffOn ℝ 2 w U) (x : E n) (s : ℝ)
    (hsub : ∀ z ∈ closedBall (0 : E n) (2 / θ), x + s • z ∈ U) :
    ∫ z, fderiv ℝ w (x + s • z) z * kerRho S z =
      s * ∫ z, opL T w (x + s • z) * kerPsi S z := by
  set V : Set (E n) := (fun z => x + s • z) ⁻¹' U with hVdef
  have hV : IsOpen V := hU.preimage (by fun_prop)
  have hBV : closedBall (0 : E n) (2 / θ) ⊆ V := hsub
  have hρV : tsupport (kerRho S) ⊆ V := (tsupport_kerRho_subset hS hθ hθ1).trans hBV
  have hψV : tsupport (kerPsi S) ⊆ V := (tsupport_kerPsi_subset hS hθ hθ1).trans hBV
  have hmaps : MapsTo (fun z : E n => x + s • z) V U := fun z hz => hz
  have hcont1 : ContinuousOn (fun z => fderiv ℝ w (x + s • z)) V :=
    (hw.continuousOn_fderiv_of_isOpen hU (by norm_num)).comp (by fun_prop) hmaps
  have hcont2 : ContinuousOn (fun z => fderiv ℝ (fderiv ℝ w) (x + s • z)) V :=
    ((hw.fderiv_of_isOpen hU (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hU
      le_rfl).comp (by fun_prop) hmaps
  set f : Fin n → (E n) → ℝ := fun i z => fderiv ℝ w (x + s • z) (T (stdE i)) with hfdef
  have hfc : ∀ i, ContinuousOn (f i) V := fun i => hcont1.clm_apply continuousOn_const
  have hfd : ∀ i, ∀ z ∈ V, fderiv ℝ (f i) z (stdE i) =
      s * fderiv ℝ (fderiv ℝ w) (x + s • z) (stdE i) (T (stdE i)) := by
    intro i z hz
    rw [(hasFDerivAt_fderiv_comp hU hw x s (T (stdE i)) hz).fderiv]
    simp
  have hpt : ∀ z, fderiv ℝ w (x + s • z) z * kerRho S z =
      -∑ i, f i z * fderiv ℝ (kerPsi S) z (stdE i) := by
    intro z
    simp only [fderiv_kerPsi_apply hS.1, hfdef]
    have h := congrArg (fderiv ℝ w (x + s • z)) (sum_inner_smul_apply T (S z))
    rw [hTS, map_sum] at h
    simp only [map_smul, smul_eq_mul] at h
    rw [← h, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hcsρ := hasCompactSupport_kerRho hS hθ hθ1
  have hcsψ := hasCompactSupport_kerPsi hS hθ hθ1
  have hint1 : ∀ i, Integrable (fun z => f i z * fderiv ℝ (kerPsi S) z (stdE i)) := fun i =>
    (continuous_mul_of_tsupport hV (hfc i) (continuous_fderiv_kerPsi_apply hS.1 _)
      ((tsupport_fderiv_kerPsi_apply_subset hS.1 _).trans hρV)).integrable_of_hasCompactSupport
      (hasCompactSupport_mul_of_right
        (IsCompact.of_isClosed_subset hcsρ (isClosed_tsupport _)
          (tsupport_fderiv_kerPsi_apply_subset hS.1 _)))
  have hnice : ∀ i, Integrable (fun z =>
      s * fderiv ℝ (fderiv ℝ w) (x + s • z) (stdE i) (T (stdE i)) * kerPsi S z) := fun i =>
    (continuous_mul_of_tsupport hV
      (continuousOn_const.mul ((hcont2.clm_apply continuousOn_const).clm_apply
        continuousOn_const)) continuous_kerPsi hψV).integrable_of_hasCompactSupport
      (hasCompactSupport_mul_of_right hcsψ)
  have heq2 : ∀ i, (fun z => fderiv ℝ (f i) z (stdE i) * kerPsi S z) = fun z =>
      s * fderiv ℝ (fderiv ℝ w) (x + s • z) (stdE i) (T (stdE i)) * kerPsi S z := by
    intro i; funext z
    by_cases hz : kerPsi S z = 0
    · simp [hz]
    · rw [hfd i z (hψV (subset_tsupport _ hz))]
  have hint2 : ∀ i, Integrable (fun z => fderiv ℝ (f i) z (stdE i) * kerPsi S z) := fun i => by
    rw [heq2 i]; exact hnice i
  have hint3 : ∀ i, Integrable (fun z => f i z * kerPsi S z) := fun i =>
    (continuous_mul_of_tsupport hV (hfc i) continuous_kerPsi hψV).integrable_of_hasCompactSupport
      (hasCompactSupport_mul_of_right hcsψ)
  have hibp : ∀ i, ∫ z, f i z * fderiv ℝ (kerPsi S) z (stdE i) =
      -∫ z, fderiv ℝ (f i) z (stdE i) * kerPsi S z := fun i =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hint2 i) (hint1 i) (hint3 i)
      (fun z hz => (hasFDerivAt_fderiv_comp hU hw x s _ (hψV hz)).differentiableAt)
      (fun z _ => (hasFDerivAt_kerPsi hS.1 z).differentiableAt)
  calc ∫ z, fderiv ℝ w (x + s • z) z * kerRho S z
      = ∫ z, -∑ i, f i z * fderiv ℝ (kerPsi S) z (stdE i) := integral_congr_ae
        (Eventually.of_forall hpt)
    _ = -∑ i, ∫ z, f i z * fderiv ℝ (kerPsi S) z (stdE i) := by
        rw [integral_neg, integral_finsetSum _ (fun i _ => hint1 i)]
    _ = ∑ i, ∫ z, s * fderiv ℝ (fderiv ℝ w) (x + s • z) (stdE i) (T (stdE i)) * kerPsi S z := by
        simp only [hibp, Finset.sum_neg_distrib, neg_neg, heq2]
    _ = ∫ z, ∑ i, s * fderiv ℝ (fderiv ℝ w) (x + s • z) (stdE i) (T (stdE i)) * kerPsi S z :=
        (integral_finsetSum _ (fun i _ => hnice i)).symm
    _ = s * ∫ z, opL T w (x + s • z) * kerPsi S z := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only [opL, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring

/-- **Quantitative mean-value identity.** -/
theorem abs_integral_kerRho_mul_sub_le (hS : IsSymmElliptic θ S) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hSn : ‖S‖ ≤ θ⁻¹) (hTS : ∀ z, T (S z) = z) {w : (E n) → ℝ} {U : Set (E n)} (hU : IsOpen U)
    (hw : ContDiffOn ℝ 2 w U) {x : E n} {R : ℝ} (hR : 0 < R)
    (hsub : ball x (2 * R * (2 / θ)) ⊆ U) {F : ℝ}
    (hF : ∀ p ∈ ball x (2 * R * (2 / θ)), |opL T w p| ≤ F) :
    |(∫ z, kerRho S z) * w x - ∫ z, w (x + R • z) * kerRho S z| ≤
      R ^ 2 * F * volume.real (closedBall (0 : E n) (2 / θ)) := by
  have _ := hSn
  set r₀ : ℝ := 2 / θ with hr₀
  have hr₀0 : 0 < r₀ := by positivity
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF x (mem_ball_self (by positivity)))
  -- points `x + s z` with `|s| < 3R/2`, `‖z‖ ≤ r₀` lie in `B̄_{3Rr₀/2}(x) ⊆ U`
  set K₀ : Set (E n) := closedBall x (3 / 2 * R * r₀) with hK₀
  have hK₀U : K₀ ⊆ ball x (2 * R * r₀) := closedBall_subset_ball (by nlinarith)
  have hmem : ∀ s : ℝ, |s| < 3 / 2 * R → ∀ z ∈ closedBall (0 : E n) r₀, x + s • z ∈ K₀ := by
    intro s hs z hz
    rw [mem_closedBall, dist_zero_right] at hz
    rw [hK₀, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    calc |s| * ‖z‖ ≤ (3 / 2 * R) * r₀ := mul_le_mul hs.le hz (norm_nonneg _) (by positivity)
      _ = 3 / 2 * R * r₀ := by ring
  have hsupp : ∀ z, kerRho S z ≠ 0 → z ∈ closedBall (0 : E n) r₀ := fun z hz =>
    ball_subset_closedBall (support_kerRho_subset hS hθ hθ1 hz)
  obtain ⟨K, hK⟩ := (isCompact_closedBall x (3 / 2 * R * r₀)).exists_bound_of_continuousOn
    ((hw.continuousOn_fderiv_of_isOpen hU (by norm_num)).mono (hK₀U.trans hsub))
  -- continuity helper
  have hcontF : ∀ s : ℝ, |s| < 3 / 2 * R → ∀ G : (E n) → (E n) → ℝ,
      ContinuousOn (fun z => G (x + s • z) z) ((fun z => x + s • z) ⁻¹' U) →
      Continuous fun z => G (x + s • z) z * kerRho S z := by
    intro s hs G hG
    exact continuous_mul_of_tsupport (hU.preimage (by fun_prop)) hG continuous_kerRho
      ((tsupport_kerRho_subset hS hθ hθ1).trans fun z hz =>
        hsub (hK₀U (hmem s hs z hz)))
  have hcs := hasCompactSupport_kerRho hS hθ hθ1
  have hwc : ∀ s : ℝ, ContinuousOn (fun z => w (x + s • z)) ((fun z => x + s • z) ⁻¹' U) :=
    fun s => hw.continuousOn.comp (by fun_prop) fun z hz => hz
  have hDwc : ∀ s : ℝ, ContinuousOn (fun z => fderiv ℝ w (x + s • z) z)
      ((fun z => x + s • z) ⁻¹' U) := fun s => by
    have h1 : ContinuousOn (fun z => fderiv ℝ w (x + s • z)) ((fun z => x + s • z) ⁻¹' U) :=
      (hw.continuousOn_fderiv_of_isOpen hU (by norm_num)).comp
        (by fun_prop : Continuous fun z : E n => x + s • z).continuousOn fun z hz => hz
    exact h1.clm_apply continuousOn_id
  set M : ℝ → ℝ := fun s => ∫ z, w (x + s • z) * kerRho S z with hM
  set M' : ℝ → ℝ := fun s => ∫ z, fderiv ℝ w (x + s • z) z * kerRho S z with hM'
  have hderiv : ∀ s₀ ∈ Icc (0 : ℝ) R, HasDerivAt M (M' s₀) s₀ := by
    intro s₀ hs₀
    have hball : ∀ s ∈ ball s₀ (R / 2), |s| < 3 / 2 * R := by
      intro s hs
      rw [mem_ball, Real.dist_eq] at hs
      rw [abs_lt] at hs ⊢
      constructor <;> nlinarith [hs₀.1, hs₀.2]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun s z => w (x + s • z) * kerRho S z)
      (F' := fun s z => fderiv ℝ w (x + s • z) z * kerRho S z)
      (bound := fun z => K * ‖z‖ * kerRho S z)
      (ball_mem_nhds s₀ (by positivity : (0 : ℝ) < R / 2)) ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [ball_mem_nhds s₀ (by positivity : 0 < R / 2)] with s hs
      exact (hcontF s (hball s hs) (fun p _ => w p) (hwc s)).aestronglyMeasurable
    · exact (hcontF s₀ (hball s₀ (mem_ball_self (by positivity))) (fun p _ => w p)
        (hwc s₀)).integrable_of_hasCompactSupport (hasCompactSupport_mul_of_right hcs)
    · exact (hcontF s₀ (hball s₀ (mem_ball_self (by positivity)))
        (fun p z => fderiv ℝ w p z) (hDwc s₀)).aestronglyMeasurable
    · refine Eventually.of_forall fun z s hs => ?_
      by_cases h0 : kerRho S z = 0
      · simp [h0]
      have hp := hmem s (hball s hs) z (hsupp z h0)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kerRho_nonneg z)]
      refine mul_le_mul_of_nonneg_right ?_ (kerRho_nonneg z)
      calc |fderiv ℝ w (x + s • z) z| = ‖fderiv ℝ w (x + s • z) z‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ w (x + s • z)‖ * ‖z‖ := (fderiv ℝ w (x + s • z)).le_opNorm z
        _ ≤ K * ‖z‖ := mul_le_mul_of_nonneg_right (hK _ hp) (norm_nonneg _)
    · exact ((continuous_const.mul continuous_norm).mul
        continuous_kerRho).integrable_of_hasCompactSupport (hasCompactSupport_mul_of_right hcs)
    · refine Eventually.of_forall fun z s hs => ?_
      by_cases h0 : kerRho S z = 0
      · simp only [h0, mul_zero]; exact hasDerivAt_const _ _
      have hp := hK₀U.trans hsub (hmem s (hball s hs) z (hsupp z h0))
      exact (hasDerivAt_line_two hU hw x z hp).1.mul_const _
  have hM'eq : ∀ s ∈ Icc (0 : ℝ) R, M' s = s * ∫ z, opL T w (x + s • z) * kerPsi S z := by
    intro s hs
    have hs' : |s| < 3 / 2 * R := by
      rw [abs_of_nonneg hs.1]; nlinarith [hs.2]
    exact integral_fderiv_mul_kerRho hS hθ hθ1 hTS hU hw x s fun z hz =>
      hsub (hK₀U (hmem s hs' z hz))
  have hM'le : ∀ s ∈ Ico (0 : ℝ) R, ‖M' s‖ ≤ R * F * volume.real (closedBall (0 : E n) r₀) := by
    intro s hs
    have hs' : |s| < 3 / 2 * R := by
      rw [abs_of_nonneg hs.1]; nlinarith [hs.2]
    rw [hM'eq s (Ico_subset_Icc_self hs), Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1,
      mul_assoc]
    refine mul_le_mul hs.2.le ?_ (abs_nonneg _) hR.le
    have := abs_integral_le_of_support (f := fun z => opL T w (x + s • z) * kerPsi S z)
      (s := closedBall (0 : E n) r₀) (C := F) measure_closedBall_lt_top
      (fun z hz => by
        have : kerPsi S z = 0 := by
          by_contra h
          exact hz (ball_subset_closedBall (support_kerPsi_subset hS hθ hθ1 h))
        simp [this])
      (fun z hz => by
        rw [abs_mul, abs_of_nonneg (kerPsi_nonneg z)]
        calc |opL T w (x + s • z)| * kerPsi S z ≤ F * 1 :=
              mul_le_mul (hF _ (hK₀U (hmem s hs' z hz))) (kerPsi_le_one hS hθ z)
                (kerPsi_nonneg z) hF0
          _ = F := mul_one F)
    exact this
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs => (hderiv s hs).hasDerivWithinAt) hM'le R ⟨hR.le, le_rfl⟩
  have hM0 : M 0 = (∫ z, kerRho S z) * w x := by
    simp only [hM, zero_smul, add_zero]
    rw [integral_const_mul, mul_comm]
  rw [hM0, Real.norm_eq_abs, abs_sub_comm] at hmv
  calc _ ≤ R * F * volume.real (closedBall (0 : E n) r₀) * (R - 0) := hmv
    _ = R ^ 2 * F * volume.real (closedBall (0 : E n) (2 / θ)) := by ring

end Kernel

end MongeAmpere

end
