/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.InteriorC2Alpha.LinearizedCoefficients
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The linearized coefficients `a(A, B) = ∫₀¹ (A + s (B - A))⁻¹ ds`

Coefficients of the equation satisfied by difference quotients of solutions of
`log det D²v = log f` (interior regularity step of the proof of (F7)). For symmetric `θ`-elliptic
`A`, `B` (`IsEllipticOp θ`), the matrix `a_ij = ∫₀¹ ⟪(A + s(B - A))⁻¹ e_i, e_j⟫ ds` is symmetric,
`θ`-elliptic, bounded by `θ⁻¹`, Lipschitz in `(A, B)`, and
`∑ a_ij ⟪(B - A) e_i, e_j⟫ = log det B - log det A`. This is the two-point version of
`linearizedCoeff` (`InteriorC2Alpha/LinearizedCoefficients.lean`, where `A = I`).

## Main results

* `regCoeff A B`, `regCoeff_isSymm`, `regCoeff_elliptic`, `abs_regCoeff_le`,
  `abs_regCoeff_sub_le`, `regCoeff_self`, `regCoeff_sum_mul_eq`.
-/

@[expose] public section

namespace MongeAmpere

open Set Filter Topology MeasureTheory intervalIntegral ContinuousLinearMap
open scoped InnerProductSpace

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

local notation "e" => fun i : Fin _ => EuclideanSpace.single i (1 : ℝ)

/-- The segment `s ↦ A + s (B - A)`. -/
noncomputable def regPath (A B : (E n) →L[ℝ] (E n)) (s : ℝ) : (E n) →L[ℝ] (E n) :=
  A + s • (B - A)

/-- The coefficient matrix `a_ij = ∫₀¹ ⟪(A + s(B - A))⁻¹ e_i, e_j⟫ ds`. -/
noncomputable def regCoeff (A B : (E n) →L[ℝ] (E n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ s in (0 : ℝ)..1, ⟪Ring.inverse (regPath A B s) (e i), e j⟫_ℝ

/-- The segment stays `θ`-elliptic. -/
theorem IsEllipticOp.regPath {θ : ℝ} {A B : (E n) →L[ℝ] (E n)} (hA : IsEllipticOp θ A)
    (hB : IsEllipticOp θ B) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsEllipticOp θ (MongeAmpere.regPath A B s) := by
  have hin : ∀ u v, ⟪MongeAmpere.regPath A B s u, v⟫_ℝ = (1 - s) * ⟪A u, v⟫_ℝ + s * ⟪B u, v⟫_ℝ := by
    intro u v
    simp only [MongeAmpere.regPath, add_apply, smul_apply, sub_apply, inner_add_left,
      inner_smul_left, inner_sub_left, RCLike.conj_to_real]
    ring
  refine ⟨fun u v => ?_, fun v => ?_⟩
  · rw [hin, real_inner_comm (MongeAmpere.regPath A B s v) u, hin v u, hA.1 u v, hB.1 u v,
      real_inner_comm (A v) u, real_inner_comm (B v) u]
  · rw [hin]
    obtain ⟨a1, a2⟩ := hA.2 v
    obtain ⟨b1, b2⟩ := hB.2 v
    obtain ⟨hs0, hs1⟩ := hs
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left a1 (sub_nonneg.2 hs1),
      mul_le_mul_of_nonneg_left a2 (sub_nonneg.2 hs1), mul_le_mul_of_nonneg_left b1 hs0,
      mul_le_mul_of_nonneg_left b2 hs0]

theorem IsEllipticOp.inverse_regPath {θ : ℝ} {A B : (E n) →L[ℝ] (E n)} (hA : IsEllipticOp θ A)
    (hB : IsEllipticOp θ B) (hθ0 : 0 < θ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Ring.inverse (MongeAmpere.regPath A B s) * MongeAmpere.regPath A B s = 1 ∧
      MongeAmpere.regPath A B s * Ring.inverse (MongeAmpere.regPath A B s) = 1 ∧
      IsEllipticOp θ (Ring.inverse (MongeAmpere.regPath A B s)) ∧
      ‖Ring.inverse (MongeAmpere.regPath A B s)‖ ≤ θ⁻¹ ∧ IsUnit (MongeAmpere.regPath A B s) := by
  have hP := hA.regPath hB hs
  obtain ⟨C, hCP, hPC⟩ := hP.exists_inv hθ0
  rw [ring_inverse_eq hCP hPC]
  exact ⟨hCP, hPC, ⟨inner_inv_symm hP.1 hCP hPC, inner_inv_bounds hθ0 hP.1 hP.2 hCP hPC⟩,
    norm_inv_le hθ0 hP.2 hPC, ⟨⟨_, C, hPC, hCP⟩, rfl⟩⟩

theorem IsEllipticOp.continuousOn_inverse_regPath {θ : ℝ} {A B : (E n) →L[ℝ] (E n)}
    (hA : IsEllipticOp θ A) (hB : IsEllipticOp θ B) (hθ0 : 0 < θ) :
    ContinuousOn (fun s => Ring.inverse (MongeAmpere.regPath A B s)) (Icc 0 1) := by
  intro s hs
  obtain ⟨-, -, -, -, ⟨u, hu⟩⟩ := hA.inverse_regPath hB hθ0 hs
  have hc : Continuous (MongeAmpere.regPath A B) := by
    unfold MongeAmpere.regPath; fun_prop
  refine ContinuousAt.continuousWithinAt ?_
  have := NormedRing.inverse_continuousAt u
  rw [hu] at this
  exact this.comp hc.continuousAt

theorem IsEllipticOp.intervalIntegrable_regPath {θ : ℝ} {A B : (E n) →L[ℝ] (E n)}
    (hA : IsEllipticOp θ A) (hB : IsEllipticOp θ B) (hθ0 : 0 < θ) (u v : E n) :
    IntervalIntegrable (fun s => ⟪Ring.inverse (MongeAmpere.regPath A B s) u, v⟫_ℝ) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le zero_le_one]
  exact ((hA.continuousOn_inverse_regPath hB hθ0).clm_apply continuousOn_const).inner
    continuousOn_const

/-- `a` is symmetric. -/
theorem regCoeff_isSymm {θ : ℝ} {A B : (E n) →L[ℝ] (E n)} (hA : IsEllipticOp θ A)
    (hB : IsEllipticOp θ B) (hθ0 : 0 < θ) : (regCoeff A B).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  simp only [regCoeff, Matrix.of_apply]
  refine integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  obtain ⟨-, -, hC, -⟩ := hA.inverse_regPath hB hθ0 hs
  rw [hC.1, real_inner_comm]

/-- `a` is `θ`-elliptic. -/
theorem regCoeff_elliptic {θ : ℝ} {A B : (E n) →L[ℝ] (E n)} (hA : IsEllipticOp θ A)
    (hB : IsEllipticOp θ B) (hθ0 : 0 < θ) (ξ : E n) :
    θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, regCoeff A B i j * ξ i * ξ j ∧
      ∑ i, ∑ j, regCoeff A B i j * ξ i * ξ j ≤ θ⁻¹ * ‖ξ‖ ^ 2 := by
  have hint := hA.intervalIntegrable_regPath hB hθ0
  have hsum : ∑ i, ∑ j, regCoeff A B i j * ξ i * ξ j =
      ∫ s in (0 : ℝ)..1, ⟪Ring.inverse (MongeAmpere.regPath A B s) ξ, ξ⟫_ℝ := by
    have h1 : ∀ s, ⟪Ring.inverse (MongeAmpere.regPath A B s) ξ, ξ⟫_ℝ =
        ∑ i, ∑ j, ⟪Ring.inverse (MongeAmpere.regPath A B s) (e i), e j⟫_ℝ * ξ i * ξ j := fun s =>
      (sum_inner_single_mul_mul _ ξ).symm
    simp_rw [h1]
    rw [integral_finsetSum fun i _ => ?_]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum fun j _ => ?_]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [regCoeff, Matrix.of_apply]
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
      · exact ((hint _ _).mul_const _).mul_const _
    · have := IntervalIntegrable.sum Finset.univ fun j _ =>
        ((hint (e i) (e j)).mul_const (ξ i)).mul_const (ξ j)
      convert this using 1
      funext s
      simp
  rw [hsum]
  have hint' := hint ξ ξ
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, θ * ‖ξ‖ ^ 2 ≤ ⟪Ring.inverse (MongeAmpere.regPath A B s) ξ, ξ⟫_ℝ ∧
      ⟪Ring.inverse (MongeAmpere.regPath A B s) ξ, ξ⟫_ℝ ≤ θ⁻¹ * ‖ξ‖ ^ 2 := fun s hs =>
    (hA.inverse_regPath hB hθ0 hs).2.2.1.2 ξ
  constructor
  · have := integral_mono_on zero_le_one intervalIntegrable_const hint' fun s hs => (hb s hs).1
    simpa using this
  · have := integral_mono_on zero_le_one hint' intervalIntegrable_const fun s hs => (hb s hs).2
    simpa using this

/-- `|a_ij| ≤ θ⁻¹`. -/
theorem abs_regCoeff_le {θ : ℝ} {A B : (E n) →L[ℝ] (E n)} (hA : IsEllipticOp θ A)
    (hB : IsEllipticOp θ B) (hθ0 : 0 < θ) (i j : Fin n) : |regCoeff A B i j| ≤ θ⁻¹ := by
  simp only [regCoeff, Matrix.of_apply]
  have := norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := θ⁻¹)
    (f := fun s => ⟪Ring.inverse (MongeAmpere.regPath A B s) (e i), e j⟫_ℝ) fun s hs => by
      rw [uIoc_of_le zero_le_one] at hs
      exact (abs_inner_single_single_le _ i j).trans
        (hA.inverse_regPath hB hθ0 (Ioc_subset_Icc_self hs)).2.2.2.1
  simpa using this

/-- `|a(A₁, B₁)_ij - a(A₂, B₂)_ij| ≤ θ⁻² (‖A₁ - A₂‖ + ‖B₁ - B₂‖)`. -/
theorem abs_regCoeff_sub_le {θ : ℝ} {A₁ B₁ A₂ B₂ : (E n) →L[ℝ] (E n)}
    (hA₁ : IsEllipticOp θ A₁) (hB₁ : IsEllipticOp θ B₁) (hA₂ : IsEllipticOp θ A₂)
    (hB₂ : IsEllipticOp θ B₂) (hθ0 : 0 < θ) (i j : Fin n) :
    |regCoeff A₁ B₁ i j - regCoeff A₂ B₂ i j| ≤
      θ⁻¹ * θ⁻¹ * (‖A₁ - A₂‖ + ‖B₁ - B₂‖) := by
  simp only [regCoeff, Matrix.of_apply]
  rw [← integral_sub (hA₁.intervalIntegrable_regPath hB₁ hθ0 _ _)
    (hA₂.intervalIntegrable_regPath hB₂ hθ0 _ _)]
  have := norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (C := θ⁻¹ * θ⁻¹ * (‖A₁ - A₂‖ + ‖B₁ - B₂‖))
    (f := fun s => ⟪Ring.inverse (MongeAmpere.regPath A₁ B₁ s) (e i), e j⟫_ℝ -
      ⟪Ring.inverse (MongeAmpere.regPath A₂ B₂ s) (e i), e j⟫_ℝ) fun s hs => by
      rw [uIoc_of_le zero_le_one] at hs
      have hs' := Ioc_subset_Icc_self hs
      obtain ⟨hBA₁, -, -, hn₁, -⟩ := hA₁.inverse_regPath hB₁ hθ0 hs'
      obtain ⟨-, hAB₂, -, hn₂, -⟩ := hA₂.inverse_regPath hB₂ hθ0 hs'
      have h1 := norm_inv_sub_inv_le hBA₁ hAB₂
      have hP : MongeAmpere.regPath A₁ B₁ s - MongeAmpere.regPath A₂ B₂ s =
          (1 - s) • (A₁ - A₂) + s • (B₁ - B₂) := by
        simp only [MongeAmpere.regPath]; module
      have hP' : ‖MongeAmpere.regPath A₁ B₁ s - MongeAmpere.regPath A₂ B₂ s‖ ≤ ‖A₁ - A₂‖ + ‖B₁ - B₂‖ := by
        rw [hP]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.2 hs'.2), abs_of_nonneg hs'.1]
        have h3 := sub_nonneg.2 hs'.2
        nlinarith [norm_nonneg (A₁ - A₂), norm_nonneg (B₁ - B₂), mul_nonneg h3
          (norm_nonneg (B₁ - B₂)), mul_nonneg hs'.1 (norm_nonneg (A₁ - A₂))]
      rw [Real.norm_eq_abs, ← inner_sub_left, ← sub_apply]
      refine (abs_inner_single_single_le _ i j).trans (h1.trans ?_)
      calc ‖Ring.inverse (MongeAmpere.regPath A₁ B₁ s)‖ *
            ‖MongeAmpere.regPath A₁ B₁ s - MongeAmpere.regPath A₂ B₂ s‖ *
            ‖Ring.inverse (MongeAmpere.regPath A₂ B₂ s)‖ ≤
            θ⁻¹ * (‖A₁ - A₂‖ + ‖B₁ - B₂‖) * θ⁻¹ := by gcongr
        _ = θ⁻¹ * θ⁻¹ * (‖A₁ - A₂‖ + ‖B₁ - B₂‖) := by ring
  simpa using this

/-- On the diagonal, `a(A, A)` is the matrix of `A⁻¹`. -/
theorem regCoeff_self (A : (E n) →L[ℝ] (E n)) (i j : Fin n) :
    regCoeff A A i j = ⟪Ring.inverse A (e i), e j⟫_ℝ := by
  simp [regCoeff, regPath]

/-- **The linearized equation**: `∑ a_ij ⟪(B - A) e_i, e_j⟫ = log det B - log det A`. -/
theorem regCoeff_sum_mul_eq {θ : ℝ} {A B : (E n) →L[ℝ] (E n)} (hA : IsEllipticOp θ A)
    (hB : IsEllipticOp θ B) (hθ0 : 0 < θ) :
    ∑ i, ∑ j, regCoeff A B i j * ⟪(B - A) (e i), e j⟫_ℝ =
      Real.log B.det - Real.log A.det := by
  have hint := hA.intervalIntegrable_regPath hB hθ0
  set G : (E n) →L[ℝ] (E n) := B - A with hG
  set f' : ℝ → ℝ := fun s => ∑ i, ⟪Ring.inverse (MongeAmpere.regPath A B s) (e i), G (e i)⟫_ℝ
    with hf'
  have hcont : ContinuousOn f' (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_finsetSum _ fun i _ =>
      ((hA.continuousOn_inverse_regPath hB hθ0).clm_apply continuousOn_const).inner
        continuousOn_const
  have hsum : ∑ i, ∑ j, regCoeff A B i j * ⟪G (e i), e j⟫_ℝ = ∫ s in (0 : ℝ)..1, f' s := by
    simp only [hf']
    rw [integral_finsetSum fun i _ => ?_]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hexp : ∀ s, ⟪Ring.inverse (MongeAmpere.regPath A B s) (e i), G (e i)⟫_ℝ =
          ∑ j, ⟪Ring.inverse (MongeAmpere.regPath A B s) (e i), e j⟫_ℝ * ⟪G (e i), e j⟫_ℝ := by
        intro s
        simp only [inner_single_one_right]
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [mul_comm]
      simp_rw [hexp]
      rw [integral_finsetSum fun j _ => (hint _ _).mul_const _]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [regCoeff, Matrix.of_apply]
      rw [intervalIntegral.integral_mul_const]
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact ((hA.continuousOn_inverse_regPath hB hθ0).clm_apply continuousOn_const).inner
        continuousOn_const
  rw [hsum]
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => Real.log (MongeAmpere.regPath A B t).det) (f' s) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    obtain ⟨hBA, hAB, hC, -, -⟩ := hA.inverse_regPath hB hθ0 hs
    have h0 := hasDerivAt_det_add_smul hBA hAB G
    have h1 : HasDerivAt (fun t => (MongeAmpere.regPath A B s + (t - s) • G).det)
        ((MongeAmpere.regPath A B s).det *
          LinearMap.trace ℝ _ ((Ring.inverse (MongeAmpere.regPath A B s) * G :
            (E n) →L[ℝ] (E n)) : (E n) →ₗ[ℝ] (E n))) s :=
      HasDerivAt.comp_sub_const s s (by rw [sub_self]; exact h0)
    have hfun : (fun t => (MongeAmpere.regPath A B s + (t - s) • G).det) =
        fun t => (MongeAmpere.regPath A B t).det := by
      funext t
      congr 1
      simp only [MongeAmpere.regPath, hG]
      module
    rw [hfun] at h1
    have hne : (MongeAmpere.regPath A B s).det ≠ 0 := by
      intro h
      have := congrArg ContinuousLinearMap.det hAB
      rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_mul,
        map_mul] at this
      simp only [ContinuousLinearMap.det] at h
      rw [h, zero_mul, ContinuousLinearMap.toLinearMap_one, map_one] at this
      exact zero_ne_one this
    have h2 := h1.log hne
    convert h2 using 1
    rw [mul_div_cancel_left₀ _ hne, trace_mul_eq_sum_inner hC.1]
  rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  have h1 : MongeAmpere.regPath A B 1 = B := by simp only [MongeAmpere.regPath, one_smul]; abel
  have h0 : MongeAmpere.regPath A B 0 = A := by
    ext v; simp [MongeAmpere.regPath]
  rw [h1, h0]

end MongeAmpere

end
