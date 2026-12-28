/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Basic.JacobiFormula
public import MongeAmpere.Basic.EllipticInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The linearized coefficients `a = ∫₀¹ (I + s (H - I))⁻¹ ds`

Infrastructure for the proof of Lemma T (`w2p:lem:T`, `w2p:lem:T#apply-schauder`). For a symmetric
`H` with `θ |v|² ≤ ⟪H v, v⟫ ≤ θ⁻¹ |v|²` (`0 < θ ≤ 1`) and `det H = 1`, the matrix
`a_ij = ∫₀¹ ⟪(I + s(H - I))⁻¹ e_i, e_j⟫ ds` is symmetric, `θ`-elliptic, depends Lipschitz on `H`,
and satisfies `a_ij (H - I)_ij = ∫₀¹ (log det (I + s(H - I)))' ds = 0`.

The source writes the coefficients with cofactor matrices,
`a_ij = ∫₀¹ cof(I + s D²g)_ij ds`; since `det(I + s D²g) > 0` along the path, the logarithmic form
used here differs from it only by the positive weight `det(I + s D²g)` inside the integral and
serves the same purpose (any symmetric uniformly elliptic Hölder coefficients with
`a_ij D_ij g = 0` can be fed to (F9)).

## Main results

* `linearizedCoeff H`: the matrix `a`.
* `linearizedCoeff_isSymm`, `linearizedCoeff_elliptic`, `abs_linearizedCoeff_le`,
  `abs_linearizedCoeff_sub_le`, `linearizedCoeff_sum_mul_eq_zero`.
-/

@[expose] public section

namespace MongeAmpere

open Set Filter Topology MeasureTheory intervalIntegral ContinuousLinearMap
open scoped InnerProductSpace

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

local notation "e" => fun i : Fin _ => EuclideanSpace.single i (1 : ℝ)

/-- The path `A_s = I + s (H - I)` from `I` to `H`. -/
noncomputable def lemTPath (H : (E n) →L[ℝ] (E n)) (s : ℝ) : (E n) →L[ℝ] (E n) :=
  1 + s • (H - 1)

/-- The coefficient matrix `a_ij = ∫₀¹ ⟪(I + s(H - I))⁻¹ e_i, e_j⟫ ds`. -/
noncomputable def linearizedCoeff (H : (E n) →L[ℝ] (E n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ s in (0 : ℝ)..1, ⟪Ring.inverse (lemTPath H s) (e i), e j⟫_ℝ

/-- The standing hypothesis on `H`: symmetric and `θ`-elliptic. -/
def IsEllipticOp (θ : ℝ) (H : (E n) →L[ℝ] (E n)) : Prop :=
  (∀ u v, ⟪H u, v⟫_ℝ = ⟪u, H v⟫_ℝ) ∧
    ∀ v, θ * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ ∧ ⟪H v, v⟫_ℝ ≤ θ⁻¹ * ‖v‖ ^ 2

theorem lemTPath_apply_inner (H : (E n) →L[ℝ] (E n)) (s : ℝ) (v : E n) :
    ⟪lemTPath H s v, v⟫_ℝ = (1 - s) * ‖v‖ ^ 2 + s * ⟪H v, v⟫_ℝ := by
  simp only [lemTPath, add_apply, one_apply_eq_self,
    smul_apply, sub_apply, inner_add_left,
    inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
  ring

/-- The path stays `θ`-elliptic for `s ∈ [0, 1]` (`θ ≤ 1`). -/
theorem IsEllipticOp.lemTPath {θ : ℝ} {H : (E n) →L[ℝ] (E n)} (hH : IsEllipticOp θ H)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsEllipticOp θ (MongeAmpere.lemTPath H s) := by
  refine ⟨fun u v => ?_, fun v => ?_⟩
  · simp only [MongeAmpere.lemTPath, add_apply, one_apply_eq_self,
      smul_apply, sub_apply, inner_add_left,
      inner_add_right, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
      hH.1 u v, RCLike.conj_to_real]
  · rw [lemTPath_apply_inner]
    obtain ⟨h1, h2⟩ := hH.2 v
    have hθi : 1 ≤ θ⁻¹ := one_le_inv₀ hθ0 |>.2 hθ1
    have hv : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
    obtain ⟨hs0, hs1⟩ := hs
    constructor <;> nlinarith [mul_nonneg hs0 hv, mul_nonneg (sub_nonneg.2 hs1) hv]

/-- A `θ`-elliptic operator has a two-sided inverse. -/
theorem IsEllipticOp.exists_inv {θ : ℝ} {H : (E n) →L[ℝ] (E n)} (hH : IsEllipticOp θ H)
    (hθ0 : 0 < θ) : ∃ B : (E n) →L[ℝ] (E n), B * H = 1 ∧ H * B = 1 := by
  refine exists_mul_eq_one_of_det_ne_zero ?_
  have hker : LinearMap.ker (H : (E n) →ₗ[ℝ] (E n)) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun v hv => ?_
    have h1 := (hH.2 v).1
    have : ⟪H v, v⟫_ℝ = 0 := by
      rw [show H v = 0 from hv, inner_zero_left]
    have h2 : ‖v‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖v‖]
    exact norm_eq_zero.1 (by nlinarith [norm_nonneg v])
  have hu : IsUnit (H : (E n) →ₗ[ℝ] (E n)) := (LinearMap.isUnit_iff_ker_eq_bot _).2 hker
  exact ((LinearMap.isUnit_iff_isUnit_det _).1 hu).ne_zero

/-- `Ring.inverse` of an operator with a two-sided inverse `B` is `B`. -/
theorem ring_inverse_eq {A B : (E n) →L[ℝ] (E n)} (hBA : B * A = 1) (hAB : A * B = 1) :
    Ring.inverse A = B := by
  have : A = ((⟨A, B, hAB, hBA⟩ : ((E n) →L[ℝ] (E n))ˣ) : (E n) →L[ℝ] (E n)) := rfl
  rw [this, Ring.inverse_unit]
  rfl

/-- The properties of `B_s = A_s⁻¹` used below, for `s ∈ [0, 1]`. -/
theorem IsEllipticOp.inverse_lemTPath {θ : ℝ} {H : (E n) →L[ℝ] (E n)} (hH : IsEllipticOp θ H)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Ring.inverse (MongeAmpere.lemTPath H s) * MongeAmpere.lemTPath H s = 1 ∧
      MongeAmpere.lemTPath H s * Ring.inverse (MongeAmpere.lemTPath H s) = 1 ∧
      IsEllipticOp θ (Ring.inverse (MongeAmpere.lemTPath H s)) ∧
      ‖Ring.inverse (MongeAmpere.lemTPath H s)‖ ≤ θ⁻¹ ∧ IsUnit (MongeAmpere.lemTPath H s) := by
  have hA := hH.lemTPath hθ0 hθ1 hs
  obtain ⟨B, hBA, hAB⟩ := hA.exists_inv hθ0
  rw [ring_inverse_eq hBA hAB]
  exact ⟨hBA, hAB, ⟨inner_inv_symm hA.1 hBA hAB, inner_inv_bounds hθ0 hA.1 hA.2 hBA hAB⟩,
    norm_inv_le hθ0 hA.2 hAB, ⟨⟨_, B, hAB, hBA⟩, rfl⟩⟩

/-- `s ↦ (I + s(H - I))⁻¹` is continuous on `[0, 1]`. -/
theorem IsEllipticOp.continuousOn_inverse {θ : ℝ} {H : (E n) →L[ℝ] (E n)}
    (hH : IsEllipticOp θ H) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ContinuousOn (fun s => Ring.inverse (MongeAmpere.lemTPath H s)) (Icc 0 1) := by
  intro s hs
  obtain ⟨-, -, -, -, ⟨u, hu⟩⟩ := hH.inverse_lemTPath hθ0 hθ1 hs
  have hc : Continuous (MongeAmpere.lemTPath H) := by
    unfold MongeAmpere.lemTPath; fun_prop
  refine ContinuousAt.continuousWithinAt ?_
  have := NormedRing.inverse_continuousAt u
  rw [hu] at this
  exact this.comp hc.continuousAt

theorem IsEllipticOp.intervalIntegrable_inner {θ : ℝ} {H : (E n) →L[ℝ] (E n)}
    (hH : IsEllipticOp θ H) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (u v : E n) :
    IntervalIntegrable (fun s => ⟪Ring.inverse (MongeAmpere.lemTPath H s) u, v⟫_ℝ) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le zero_le_one]
  exact ((hH.continuousOn_inverse hθ0 hθ1).clm_apply continuousOn_const).inner continuousOn_const

/-- `a` is symmetric. -/
theorem linearizedCoeff_isSymm {θ : ℝ} {H : (E n) →L[ℝ] (E n)} (hH : IsEllipticOp θ H)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) : (linearizedCoeff H).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  simp only [linearizedCoeff, Matrix.of_apply]
  refine integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  obtain ⟨-, -, hB, -⟩ := hH.inverse_lemTPath hθ0 hθ1 hs
  rw [hB.1, real_inner_comm]

/-- `∑ a_ij ξ_i ξ_j = ∫₀¹ ⟪B_s ξ, ξ⟫ ds`. -/
theorem linearizedCoeff_sum_mul_mul {θ : ℝ} {H : (E n) →L[ℝ] (E n)} (hH : IsEllipticOp θ H)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (ξ : E n) :
    ∑ i, ∑ j, linearizedCoeff H i j * ξ i * ξ j =
      ∫ s in (0 : ℝ)..1, ⟪Ring.inverse (MongeAmpere.lemTPath H s) ξ, ξ⟫_ℝ := by
  have hint := hH.intervalIntegrable_inner hθ0 hθ1
  have h1 : ∀ s, ⟪Ring.inverse (MongeAmpere.lemTPath H s) ξ, ξ⟫_ℝ =
      ∑ i, ∑ j, ⟪Ring.inverse (MongeAmpere.lemTPath H s) (e i), e j⟫_ℝ * ξ i * ξ j := fun s =>
    (sum_inner_single_mul_mul _ ξ).symm
  simp_rw [h1]
  rw [integral_finsetSum fun i _ => ?_]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum fun j _ => ?_]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [linearizedCoeff, Matrix.of_apply]
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    · exact ((hint _ _).mul_const _).mul_const _
  · have := IntervalIntegrable.sum Finset.univ fun j _ =>
      ((hint (e i) (e j)).mul_const (ξ i)).mul_const (ξ j)
    convert this using 1
    funext s
    simp

/-- `a` is `θ`-elliptic. -/
theorem linearizedCoeff_elliptic {θ : ℝ} {H : (E n) →L[ℝ] (E n)} (hH : IsEllipticOp θ H)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (ξ : E n) :
    θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, linearizedCoeff H i j * ξ i * ξ j ∧
      ∑ i, ∑ j, linearizedCoeff H i j * ξ i * ξ j ≤ θ⁻¹ * ‖ξ‖ ^ 2 := by
  rw [linearizedCoeff_sum_mul_mul hH hθ0 hθ1]
  have hint := hH.intervalIntegrable_inner hθ0 hθ1 ξ ξ
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, θ * ‖ξ‖ ^ 2 ≤ ⟪Ring.inverse (MongeAmpere.lemTPath H s) ξ, ξ⟫_ℝ ∧
      ⟪Ring.inverse (MongeAmpere.lemTPath H s) ξ, ξ⟫_ℝ ≤ θ⁻¹ * ‖ξ‖ ^ 2 := fun s hs =>
    (hH.inverse_lemTPath hθ0 hθ1 hs).2.2.1.2 ξ
  constructor
  · have := integral_mono_on zero_le_one intervalIntegrable_const hint fun s hs => (hb s hs).1
    simpa using this
  · have := integral_mono_on zero_le_one hint intervalIntegrable_const fun s hs => (hb s hs).2
    simpa using this

/-- An entry of an operator in the standard basis is bounded by its norm. -/
theorem abs_inner_single_single_le (T : (E n) →L[ℝ] (E n)) (i j : Fin n) :
    |⟪T (e i), e j⟫_ℝ| ≤ ‖T‖ := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h1 := T.le_opNorm (EuclideanSpace.single i (1 : ℝ))
  simp only [PiLp.norm_single, norm_one, mul_one] at h1 ⊢
  exact h1

/-- `|a_ij| ≤ θ⁻¹`. -/
theorem abs_linearizedCoeff_le {θ : ℝ} {H : (E n) →L[ℝ] (E n)} (hH : IsEllipticOp θ H)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (i j : Fin n) : |linearizedCoeff H i j| ≤ θ⁻¹ := by
  simp only [linearizedCoeff, Matrix.of_apply]
  have := norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := θ⁻¹)
    (f := fun s => ⟪Ring.inverse (MongeAmpere.lemTPath H s) (e i), e j⟫_ℝ) fun s hs => by
      rw [uIoc_of_le zero_le_one] at hs
      exact (abs_inner_single_single_le _ i j).trans
        (hH.inverse_lemTPath hθ0 hθ1 (Ioc_subset_Icc_self hs)).2.2.2.1
  simpa using this

/-- `|a(H₁)_ij - a(H₂)_ij| ≤ θ⁻² ‖H₁ - H₂‖`. -/
theorem abs_linearizedCoeff_sub_le {θ : ℝ} {H₁ H₂ : (E n) →L[ℝ] (E n)} (hH₁ : IsEllipticOp θ H₁)
    (hH₂ : IsEllipticOp θ H₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (i j : Fin n) :
    |linearizedCoeff H₁ i j - linearizedCoeff H₂ i j| ≤ θ⁻¹ * θ⁻¹ * ‖H₁ - H₂‖ := by
  simp only [linearizedCoeff, Matrix.of_apply]
  rw [← integral_sub (hH₁.intervalIntegrable_inner hθ0 hθ1 _ _)
    (hH₂.intervalIntegrable_inner hθ0 hθ1 _ _)]
  have := norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := θ⁻¹ * θ⁻¹ * ‖H₁ - H₂‖)
    (f := fun s => ⟪Ring.inverse (MongeAmpere.lemTPath H₁ s) (e i), e j⟫_ℝ -
      ⟪Ring.inverse (MongeAmpere.lemTPath H₂ s) (e i), e j⟫_ℝ) fun s hs => by
      rw [uIoc_of_le zero_le_one] at hs
      have hs' := Ioc_subset_Icc_self hs
      obtain ⟨hBA₁, -, -, hn₁, -⟩ := hH₁.inverse_lemTPath hθ0 hθ1 hs'
      obtain ⟨-, hAB₂, -, hn₂, -⟩ := hH₂.inverse_lemTPath hθ0 hθ1 hs'
      have h1 := norm_inv_sub_inv_le hBA₁ hAB₂
      have hA : MongeAmpere.lemTPath H₁ s - MongeAmpere.lemTPath H₂ s = s • (H₁ - H₂) := by
        simp only [MongeAmpere.lemTPath]; module
      have hA' : ‖MongeAmpere.lemTPath H₁ s - MongeAmpere.lemTPath H₂ s‖ ≤ ‖H₁ - H₂‖ := by
        rw [hA, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs'.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hs'.2
      rw [Real.norm_eq_abs, ← inner_sub_left, ← sub_apply]
      refine (abs_inner_single_single_le _ i j).trans (h1.trans ?_)
      calc ‖Ring.inverse (MongeAmpere.lemTPath H₁ s)‖ * ‖MongeAmpere.lemTPath H₁ s - MongeAmpere.lemTPath H₂ s‖ *
            ‖Ring.inverse (MongeAmpere.lemTPath H₂ s)‖ ≤ θ⁻¹ * ‖H₁ - H₂‖ * θ⁻¹ := by gcongr
        _ = θ⁻¹ * θ⁻¹ * ‖H₁ - H₂‖ := by ring
  simpa using this

/-- **The linearized equation.** If moreover `det H = 1`, then `∑ a_ij ⟪(H - I) e_i, e_j⟫ = 0`:
the sum is `∫₀¹ tr(A_s⁻¹ (H - I)) ds = log det H - log det I`. -/
theorem linearizedCoeff_sum_mul_eq_zero {θ : ℝ} {H : (E n) →L[ℝ] (E n)} (hH : IsEllipticOp θ H)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hdet : H.det = 1) :
    ∑ i, ∑ j, linearizedCoeff H i j * ⟪(H - 1) (e i), e j⟫_ℝ = 0 := by
  have hint := hH.intervalIntegrable_inner hθ0 hθ1
  set G : (E n) →L[ℝ] (E n) := H - 1 with hG
  set f' : ℝ → ℝ := fun s => ∑ i, ⟪Ring.inverse (MongeAmpere.lemTPath H s) (e i), G
      (e i)⟫_ℝ with hf'
  have hsum : ∑ i, ∑ j, linearizedCoeff H i j * ⟪G (e i), e j⟫_ℝ = ∫ s in (0 : ℝ)..1, f' s := by
    simp only [hf']
    rw [integral_finsetSum fun i _ => ?_]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hexp : ∀ s, ⟪Ring.inverse (MongeAmpere.lemTPath H s) (e i), G (e i)⟫_ℝ =
          ∑ j, ⟪Ring.inverse (MongeAmpere.lemTPath H s) (e i), e j⟫_ℝ * ⟪G (e i), e j⟫_ℝ := by
        intro s
        simp only [inner_single_one_right]
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [mul_comm]
      simp_rw [hexp]
      rw [integral_finsetSum fun j _ => (hint _ _).mul_const _]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [linearizedCoeff, Matrix.of_apply]
      rw [intervalIntegral.integral_mul_const]
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact ((hH.continuousOn_inverse hθ0 hθ1).clm_apply continuousOn_const).inner
        continuousOn_const
  rw [hsum]
  -- the fundamental theorem of calculus for `log det A_s`
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => Real.log (MongeAmpere.lemTPath H t).det) (f' s) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    obtain ⟨hBA, hAB, hB, -, -⟩ := hH.inverse_lemTPath hθ0 hθ1 hs
    have h0 := hasDerivAt_det_add_smul hBA hAB G
    have h1 : HasDerivAt (fun t => (MongeAmpere.lemTPath H s + (t - s) • G).det)
        ((MongeAmpere.lemTPath H s).det *
          LinearMap.trace ℝ _ ((Ring.inverse (MongeAmpere.lemTPath H s) * G :
            (E n) →L[ℝ] (E n)) : (E n) →ₗ[ℝ] (E n))) s :=
      HasDerivAt.comp_sub_const s s (by rw [sub_self]; exact h0)
    have hfun : (fun t => (MongeAmpere.lemTPath H s + (t - s) • G).det) =
        fun t => (MongeAmpere.lemTPath H t).det := by
      funext t
      congr 1
      simp only [MongeAmpere.lemTPath, hG]
      module
    rw [hfun] at h1
    have hne : (MongeAmpere.lemTPath H s).det ≠ 0 := by
      intro h
      have := congrArg ContinuousLinearMap.det hAB
      rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_mul,
        map_mul] at this
      simp only [ContinuousLinearMap.det] at h
      rw [h, zero_mul, ContinuousLinearMap.toLinearMap_one, map_one] at this
      exact zero_ne_one this
    have h2 := h1.log hne
    convert h2 using 1
    rw [mul_div_cancel_left₀ _ hne, trace_mul_eq_sum_inner hB.1]
  rw [integral_eq_sub_of_hasDerivAt hderiv ?_]
  · have h1 : MongeAmpere.lemTPath H 1 = H := by simp only [MongeAmpere.lemTPath, one_smul]; abel
    have h0 : MongeAmpere.lemTPath H 0 = 1 :=
        ContinuousLinearMap.ext fun v => by simp [MongeAmpere.lemTPath]
    rw [h1, h0, hdet, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_one, map_one,
      sub_self]
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_finsetSum _ fun i _ =>
      ((hH.continuousOn_inverse hθ0 hθ1).clm_apply continuousOn_const).inner continuousOn_const

end MongeAmpere

end
