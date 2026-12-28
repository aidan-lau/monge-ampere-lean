/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.InteriorC2Alpha.LinearizedCoefficients
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Linearized coefficients around a quadratic (perturbative interior estimate)

For symmetric operators `A, H` on `ℝ^d` that are both `θ`-elliptic
(`θ |v|² ≤ ⟪· v, v⟫ ≤ θ⁻¹ |v|²`), the matrix
`a_ij = ∫₀¹ ⟪(A + s (H - A))⁻¹ e_i, e_j⟫ ds` is `θ`-elliptic, bounded by `θ⁻¹`, Lipschitz in `H`
with constant `θ⁻²`, and linearizes `log det`:
`∑ a_ij ⟪(H - A) e_i, e_j⟫ = log det H - log det A` (`pertCoeff_sum_mul_eq_log`).

This is the library's `MongeAmpere.linearizedCoeff` (the case `A = I`) with the path
started at `A`; the proofs follow the library's and reuse its operator lemmas
(`IsEllipticOp`, `inner_inv_bounds`, `norm_inv_sub_inv_le`, `hasDerivAt_det_add_smul`).
It is used with `H = D²u(x)` to write `det D²u = f` as the linear equation
`a_ij D_ij (u - Q) = log f - log det A` ([S] Rem 7.7; Caffarelli [C2]).
-/

public section

open Set MeasureTheory intervalIntegral ContinuousLinearMap MongeAmpere
open scoped RealInnerProductSpace

namespace MongeAmpere.GlobalRegularity

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

local notation "e" => fun i : Fin _ => EuclideanSpace.single i (1 : ℝ)

/-- The path `A + s (H - A)` from `A` to `H`. -/
noncomputable def pertPath (A H : (E d) →L[ℝ] E d) (s : ℝ) : (E d) →L[ℝ] E d :=
  A + s • (H - A)

/-- The coefficient matrix `a_ij = ∫₀¹ ⟪(A + s(H - A))⁻¹ e_i, e_j⟫ ds`. -/
noncomputable def pertCoeff (A H : (E d) →L[ℝ] E d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => ∫ s in (0 : ℝ)..1, ⟪Ring.inverse (pertPath A H s) (e i), e j⟫

variable {θ : ℝ} {A H : (E d) →L[ℝ] E d}

/-- The path stays `θ`-elliptic for `s ∈ [0, 1]`. -/
theorem isEllipticOp_pertPath (hA : IsEllipticOp θ A) (hH : IsEllipticOp θ H) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : IsEllipticOp θ (pertPath A H s) := by
  refine ⟨fun u v => ?_, fun v => ?_⟩
  · simp only [pertPath, add_apply, smul_apply, sub_apply, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, hA.1 u v, hH.1 u v,
      RCLike.conj_to_real]
  · have hq : ⟪pertPath A H s v, v⟫ = (1 - s) * ⟪A v, v⟫ + s * ⟪H v, v⟫ := by
      simp only [pertPath, add_apply, smul_apply, sub_apply, inner_add_left, inner_smul_left,
        inner_sub_left, RCLike.conj_to_real]
      ring
    rw [hq]
    obtain ⟨a1, a2⟩ := hA.2 v
    obtain ⟨h1, h2⟩ := hH.2 v
    obtain ⟨hs0, hs1⟩ := hs
    have hs1' : 0 ≤ 1 - s := sub_nonneg.2 hs1
    have k1 := mul_le_mul_of_nonneg_left a1 hs1'
    have k2 := mul_le_mul_of_nonneg_left a2 hs1'
    have k3 := mul_le_mul_of_nonneg_left h1 hs0
    have k4 := mul_le_mul_of_nonneg_left h2 hs0
    constructor <;> linarith

/-- The properties of `B_s = (A + s(H - A))⁻¹` used below, for `s ∈ [0, 1]`. -/
theorem pertPath_inverse (hA : IsEllipticOp θ A) (hH : IsEllipticOp θ H) (hθ0 : 0 < θ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    Ring.inverse (pertPath A H s) * pertPath A H s = 1 ∧
      pertPath A H s * Ring.inverse (pertPath A H s) = 1 ∧
      IsEllipticOp θ (Ring.inverse (pertPath A H s)) ∧
      ‖Ring.inverse (pertPath A H s)‖ ≤ θ⁻¹ ∧ IsUnit (pertPath A H s) := by
  have hP := isEllipticOp_pertPath hA hH hs
  obtain ⟨B, hBA, hAB⟩ := hP.exists_inv hθ0
  rw [ring_inverse_eq hBA hAB]
  exact ⟨hBA, hAB, ⟨inner_inv_symm hP.1 hBA hAB, inner_inv_bounds hθ0 hP.1 hP.2 hBA hAB⟩,
    norm_inv_le hθ0 hP.2 hAB, ⟨⟨_, B, hAB, hBA⟩, rfl⟩⟩

/-- `s ↦ (A + s(H - A))⁻¹` is continuous on `[0, 1]`. -/
theorem continuousOn_pertPath_inverse (hA : IsEllipticOp θ A) (hH : IsEllipticOp θ H)
    (hθ0 : 0 < θ) : ContinuousOn (fun s => Ring.inverse (pertPath A H s)) (Icc 0 1) := by
  intro s hs
  obtain ⟨-, -, -, -, ⟨u, hu⟩⟩ := pertPath_inverse hA hH hθ0 hs
  have hc : Continuous (pertPath A H) := by
    unfold pertPath; fun_prop
  refine ContinuousAt.continuousWithinAt ?_
  have := NormedRing.inverse_continuousAt u
  rw [hu] at this
  exact this.comp hc.continuousAt

theorem intervalIntegrable_pertPath_inner (hA : IsEllipticOp θ A) (hH : IsEllipticOp θ H)
    (hθ0 : 0 < θ) (u v : E d) :
    IntervalIntegrable (fun s => ⟪Ring.inverse (pertPath A H s) u, v⟫) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le zero_le_one]
  exact ((continuousOn_pertPath_inverse hA hH hθ0).clm_apply continuousOn_const).inner
    continuousOn_const

/-- `∑ a_ij ξ_i ξ_j = ∫₀¹ ⟪B_s ξ, ξ⟫ ds`. -/
theorem pertCoeff_sum_mul_mul (hA : IsEllipticOp θ A) (hH : IsEllipticOp θ H) (hθ0 : 0 < θ)
    (ξ : E d) :
    ∑ i, ∑ j, pertCoeff A H i j * ξ i * ξ j =
      ∫ s in (0 : ℝ)..1, ⟪Ring.inverse (pertPath A H s) ξ, ξ⟫ := by
  have hint := intervalIntegrable_pertPath_inner hA hH hθ0
  have h1 : ∀ s, ⟪Ring.inverse (pertPath A H s) ξ, ξ⟫ =
      ∑ i, ∑ j, ⟪Ring.inverse (pertPath A H s) (e i), e j⟫ * ξ i * ξ j := fun s =>
    (sum_inner_single_mul_mul _ ξ).symm
  simp_rw [h1]
  rw [integral_finsetSum fun i _ => ?_]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum fun j _ => ?_]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [pertCoeff, Matrix.of_apply]
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    · exact ((hint _ _).mul_const _).mul_const _
  · have := IntervalIntegrable.sum Finset.univ fun j _ =>
      ((hint (e i) (e j)).mul_const (ξ i)).mul_const (ξ j)
    convert this using 1
    funext s
    simp

/-- `a` is `θ`-elliptic. -/
theorem pertCoeff_elliptic (hA : IsEllipticOp θ A) (hH : IsEllipticOp θ H) (hθ0 : 0 < θ)
    (ξ : E d) :
    θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, pertCoeff A H i j * ξ i * ξ j ∧
      ∑ i, ∑ j, pertCoeff A H i j * ξ i * ξ j ≤ θ⁻¹ * ‖ξ‖ ^ 2 := by
  rw [pertCoeff_sum_mul_mul hA hH hθ0]
  have hint := intervalIntegrable_pertPath_inner hA hH hθ0 ξ ξ
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, θ * ‖ξ‖ ^ 2 ≤ ⟪Ring.inverse (pertPath A H s) ξ, ξ⟫ ∧
      ⟪Ring.inverse (pertPath A H s) ξ, ξ⟫ ≤ θ⁻¹ * ‖ξ‖ ^ 2 := fun s hs =>
    (pertPath_inverse hA hH hθ0 hs).2.2.1.2 ξ
  constructor
  · have := integral_mono_on zero_le_one intervalIntegrable_const hint fun s hs => (hb s hs).1
    simpa using this
  · have := integral_mono_on zero_le_one hint intervalIntegrable_const fun s hs => (hb s hs).2
    simpa using this

/-- `|a_ij| ≤ θ⁻¹`. -/
theorem abs_pertCoeff_le (hA : IsEllipticOp θ A) (hH : IsEllipticOp θ H) (hθ0 : 0 < θ)
    (i j : Fin d) : |pertCoeff A H i j| ≤ θ⁻¹ := by
  simp only [pertCoeff, Matrix.of_apply]
  have := norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := θ⁻¹)
    (f := fun s => ⟪Ring.inverse (pertPath A H s) (e i), e j⟫) fun s hs => by
      rw [uIoc_of_le zero_le_one] at hs
      exact (abs_inner_single_single_le _ i j).trans
        (pertPath_inverse hA hH hθ0 (Ioc_subset_Icc_self hs)).2.2.2.1
  simpa using this

/-- `|a(A, H₁)_ij - a(A, H₂)_ij| ≤ θ⁻² ‖H₁ - H₂‖`. -/
theorem abs_pertCoeff_sub_le {H₁ H₂ : (E d) →L[ℝ] E d} (hA : IsEllipticOp θ A)
    (hH₁ : IsEllipticOp θ H₁) (hH₂ : IsEllipticOp θ H₂) (hθ0 : 0 < θ) (i j : Fin d) :
    |pertCoeff A H₁ i j - pertCoeff A H₂ i j| ≤ θ⁻¹ * θ⁻¹ * ‖H₁ - H₂‖ := by
  simp only [pertCoeff, Matrix.of_apply]
  rw [← integral_sub (intervalIntegrable_pertPath_inner hA hH₁ hθ0 _ _)
    (intervalIntegrable_pertPath_inner hA hH₂ hθ0 _ _)]
  have := norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := θ⁻¹ * θ⁻¹ * ‖H₁ - H₂‖)
    (f := fun s => ⟪Ring.inverse (pertPath A H₁ s) (e i), e j⟫ -
      ⟪Ring.inverse (pertPath A H₂ s) (e i), e j⟫) fun s hs => by
      rw [uIoc_of_le zero_le_one] at hs
      have hs' := Ioc_subset_Icc_self hs
      obtain ⟨hBA₁, -, -, hn₁, -⟩ := pertPath_inverse hA hH₁ hθ0 hs'
      obtain ⟨-, hAB₂, -, hn₂, -⟩ := pertPath_inverse hA hH₂ hθ0 hs'
      have h1 := norm_inv_sub_inv_le hBA₁ hAB₂
      have hP : pertPath A H₁ s - pertPath A H₂ s = s • (H₁ - H₂) := by
        simp only [pertPath]; module
      have hP' : ‖pertPath A H₁ s - pertPath A H₂ s‖ ≤ ‖H₁ - H₂‖ := by
        rw [hP, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs'.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hs'.2
      rw [Real.norm_eq_abs, ← inner_sub_left, ← sub_apply]
      refine (abs_inner_single_single_le _ i j).trans (h1.trans ?_)
      calc ‖Ring.inverse (pertPath A H₁ s)‖ * ‖pertPath A H₁ s - pertPath A H₂ s‖ *
            ‖Ring.inverse (pertPath A H₂ s)‖ ≤ θ⁻¹ * ‖H₁ - H₂‖ * θ⁻¹ := by gcongr
        _ = θ⁻¹ * θ⁻¹ * ‖H₁ - H₂‖ := by ring
  simpa using this

/-- **The linearized equation**: `∑ a_ij ⟪(H - A) e_i, e_j⟫ = log det H - log det A`, the
integral of `(log det (A + s(H - A)))' = tr(B_s (H - A))`. -/
theorem pertCoeff_sum_mul_eq_log (hA : IsEllipticOp θ A) (hH : IsEllipticOp θ H)
    (hθ0 : 0 < θ) :
    ∑ i, ∑ j, pertCoeff A H i j * ⟪(H - A) (e i), e j⟫ =
      Real.log H.det - Real.log A.det := by
  have hint := intervalIntegrable_pertPath_inner hA hH hθ0
  set G : (E d) →L[ℝ] (E d) := H - A with hG
  set f' : ℝ → ℝ := fun s => ∑ i, ⟪Ring.inverse (pertPath A H s) (e i), G (e i)⟫ with hf'
  have hsum : ∑ i, ∑ j, pertCoeff A H i j * ⟪G (e i), e j⟫ = ∫ s in (0 : ℝ)..1, f' s := by
    simp only [hf']
    rw [integral_finsetSum fun i _ => ?_]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hexp : ∀ s, ⟪Ring.inverse (pertPath A H s) (e i), G (e i)⟫ =
          ∑ j, ⟪Ring.inverse (pertPath A H s) (e i), e j⟫ * ⟪G (e i), e j⟫ := by
        intro s
        simp only [inner_single_one_right]
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [mul_comm]
      simp_rw [hexp]
      rw [integral_finsetSum fun j _ => (hint _ _).mul_const _]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [pertCoeff, Matrix.of_apply]
      rw [intervalIntegral.integral_mul_const]
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact ((continuousOn_pertPath_inverse hA hH hθ0).clm_apply continuousOn_const).inner
        continuousOn_const
  rw [hsum]
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => Real.log (pertPath A H t).det) (f' s) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    obtain ⟨hBA, hAB, hB, -, -⟩ := pertPath_inverse hA hH hθ0 hs
    have h0 := hasDerivAt_det_add_smul hBA hAB G
    have h1 : HasDerivAt (fun t => (pertPath A H s + (t - s) • G).det)
        ((pertPath A H s).det *
          LinearMap.trace ℝ _ ((Ring.inverse (pertPath A H s) * G :
            (E d) →L[ℝ] (E d)) : (E d) →ₗ[ℝ] (E d))) s :=
      HasDerivAt.comp_sub_const s s (by rw [sub_self]; exact h0)
    have hfun : (fun t => (pertPath A H s + (t - s) • G).det) =
        fun t => (pertPath A H t).det := by
      funext t
      congr 1
      simp only [pertPath, hG]
      module
    rw [hfun] at h1
    have hne : (pertPath A H s).det ≠ 0 := by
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
  · have h1 : pertPath A H 1 = H := by simp only [pertPath, one_smul]; abel
    have h0 : pertPath A H 0 = A := by simp only [pertPath, zero_smul, add_zero]
    rw [h1, h0]
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_finsetSum _ fun i _ =>
      ((continuousOn_pertPath_inverse hA hH hθ0).clm_apply continuousOn_const).inner
        continuousOn_const

end MongeAmpere.GlobalRegularity

end
