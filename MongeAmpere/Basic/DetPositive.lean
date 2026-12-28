/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Monotonicity of the determinant on positive semidefinite operators

If `0 ≤ A ≤ B` (in the Loewner order) then `det A ≤ det B`. This is the matrix fact behind
Lemma A(c) and Lemma A(e) ("compare the products of the eigenvalues"), used for Lemma M
(`w2p:lem:model`).

## Main results

* `Matrix.det_le_det_of_posSemidef`: matrix form.
* `MongeAmpere.det_le_det_of_isPositive`: operator form on `EuclideanSpace`.
-/

public section

open Matrix

namespace MongeAmpere

variable {n : ℕ}

private theorem det_le_one_of_posSemidef {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.PosSemidef)
    (hIT : (1 - T).PosSemidef) : T.det ≤ 1 := by
  rw [hT.1.det_eq_prod_eigenvalues]
  refine Finset.prod_le_one₀ (fun i _ => by simpa using hT.eigenvalues_nonneg i) fun i _ => ?_
  have h1 := hIT.re_dotProduct_nonneg (⇑(hT.1.eigenvectorBasis i))
  have h2 := hT.1.eigenvalues_eq i
  have h3 : star (⇑(hT.1.eigenvectorBasis i)) ⬝ᵥ (⇑(hT.1.eigenvectorBasis i)) = 1 := by
    have := (hT.1.eigenvectorBasis).orthonormal.1 i
    rw [EuclideanSpace.norm_eq] at this
    rw [dotProduct]
    have h4 : ∑ x, ‖(hT.1.eigenvectorBasis i) x‖ ^ 2 = 1 := by
      have := congrArg (· ^ 2) this
      simp only [one_pow] at this
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this
    simpa [sq] using h4
  simp only [sub_mulVec, one_mulVec, dotProduct_sub, h3, RCLike.re_to_real] at h1 h2
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  linarith

private theorem det_le_det_of_posDef {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hBA : (B - A).PosSemidef) (hB : B.PosDef) : A.det ≤ B.det := by
  open scoped MatrixOrder in
  set S := CFC.sqrt B with hS_def
  have hB0 : 0 ≤ B := hB.posSemidef.nonneg
  have hSS : S * S = B := CFC.sqrt_mul_sqrt_self B hB0
  have hSh : Sᴴ = S := (CFC.sqrt_nonneg B).isSelfAdjoint
  have hdetS : S.det * S.det = B.det := by rw [← det_mul, hSS]
  have hSu : IsUnit S.det := by
    refine isUnit_iff_ne_zero.2 fun h => ?_
    have := hB.det_pos
    rw [← hdetS, h, mul_zero] at this
    exact lt_irrefl _ this
  have hSiS : S⁻¹ * S = 1 := nonsing_inv_mul S hSu
  have hSSi : S * S⁻¹ = 1 := mul_nonsing_inv S hSu
  have hSih : (S⁻¹)ᴴ = S⁻¹ := by rw [conjTranspose_nonsing_inv, hSh]
  set T := S⁻¹ * A * S⁻¹ with hT_def
  have hT : T.PosSemidef := by
    have := hA.mul_mul_conjTranspose_same S⁻¹
    rwa [hSih] at this
  have hIT : (1 - T).PosSemidef := by
    have := hBA.mul_mul_conjTranspose_same S⁻¹
    rw [hSih] at this
    convert this using 1
    rw [hT_def, mul_sub, sub_mul, ← hSS, ← mul_assoc, hSiS, one_mul, hSSi]
  have hAT : A = S * T * S := by
    rw [hT_def, ← mul_assoc, ← mul_assoc, hSSi, one_mul, mul_assoc, hSiS, mul_one]
  have hdetT := det_le_one_of_posSemidef hT hIT
  have hdA : A.det = B.det * T.det := by
    rw [hAT, det_mul, det_mul, ← hdetS]
    ring
  rw [hdA]
  nlinarith [hB.det_pos, hT.det_nonneg]

/-- **Monotonicity of the determinant** (matrix form): if `A` and `B - A` are positive
semidefinite then `det A ≤ det B`. -/
theorem matrix_det_le_det_of_posSemidef_sub {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hBA : (B - A).PosSemidef) : A.det ≤ B.det := by
  have hB : B.PosSemidef := by simpa using hA.add hBA
  have hε : ∀ ε : ℝ, 0 < ε → A.det ≤ (B + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).det := by
    intro ε hε
    refine det_le_det_of_posDef hA ?_ ?_
    · have := hBA.add ((PosDef.one).smul hε).posSemidef
      convert this using 1
      abel
    · exact PosDef.posSemidef_add hB ((PosDef.one).smul hε)
  have hc : Continuous fun ε : ℝ => (B + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).det :=
    (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  have ht : Filter.Tendsto (fun ε : ℝ => (B + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).det)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds B.det) := by
    have := hc.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε (h : 0 < ε) => hε ε h)

open scoped InnerProductSpace in
/-- A self-adjoint operator with nonnegative quadratic form is positive. -/
theorem isPositive_of_inner {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA : IsSelfAdjoint A) (h : ∀ v, 0 ≤ ⟪A v, v⟫_ℝ) : A.IsPositive :=
  ContinuousLinearMap.isPositive_def'.2 ⟨hA, fun v => by
    simpa [ContinuousLinearMap.reApplyInnerSelf] using h v⟩

/-- **Monotonicity of the determinant** (operator form): if `A` and `B - A` are positive
operators on `ℝⁿ` then `det A ≤ det B`. -/
theorem det_le_det_of_isPositive {A B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA : A.IsPositive) (hBA : (B - A).IsPositive) : A.det ≤ B.det := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have h1 := (LinearMap.posSemidef_toMatrix_iff b).2 hA
  have h2 := (LinearMap.posSemidef_toMatrix_iff b).2 hBA
  rw [ContinuousLinearMap.toLinearMap_sub, map_sub] at h2
  have := matrix_det_le_det_of_posSemidef_sub h1 h2
  rwa [LinearMap.det_toMatrix, LinearMap.det_toMatrix] at this

/-- A positive operator on `ℝⁿ` has nonnegative determinant. -/
theorem det_nonneg_of_isPositive {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA : A.IsPositive) : 0 ≤ A.det := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis]
  exact ((LinearMap.posSemidef_toMatrix_iff b).2 hA).det_nonneg

open scoped InnerProductSpace in
/-- A symmetric positive semidefinite endomorphism with nonzero determinant is uniformly
positive definite. -/
theorem exists_pos_mul_le_inner_of_det_ne_zero
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hsymm : ∀ v w, ⟪A v, w⟫_ℝ = ⟪v, A w⟫_ℝ) (hpsd : ∀ v, 0 ≤ ⟪A v, v⟫_ℝ) (hdet : A.det ≠ 0) :
    ∃ c > 0, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ := by
  have hinj : ∀ v, A v = 0 → v = 0 := by
    intro v hv
    have h1 : (LinearMap.equivOfDetNeZero (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) hdet) v = 0 := hv
    exact (LinearMap.equivOfDetNeZero _ hdet).injective (h1.trans (map_zero _).symm)
  have hker : ∀ v, ⟪A v, v⟫_ℝ = 0 → A v = 0 := by
    intro v hv
    by_contra hne
    have hw : 0 < ‖A v‖ ^ 2 := by positivity
    have hq : 0 ≤ ⟪A (A v), A v⟫_ℝ := hpsd _
    have key : ∀ s : ℝ, 0 ≤ -2 * s * ‖A v‖ ^ 2 + s ^ 2 * ⟪A (A v), A v⟫_ℝ := by
      intro s
      have h1 := hpsd (v - s • A v)
      rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        hv, hsymm (A v) v, real_inner_self_eq_norm_sq] at h1
      linarith
    set q := ⟪A (A v), A v⟫_ℝ with hqdef
    obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 < s ∧ ‖A v‖ ^ 2 = s * (q + 1) :=
      ⟨‖A v‖ ^ 2 / (q + 1), by positivity, by field_simp⟩
    have h2 := key s
    rw [hs] at h2
    nlinarith [mul_pos hs0 hs0, mul_nonneg (mul_pos hs0 hs0).le hq]
  by_cases hE : ∃ v : EuclideanSpace ℝ (Fin n), v ≠ 0
  · obtain ⟨v₁, hv₁⟩ := hE
    have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty :=
      ⟨‖v₁‖⁻¹ • v₁, by simp [norm_smul, hv₁]⟩
    have hcont : Continuous fun v : EuclideanSpace ℝ (Fin n) => ⟪A v, v⟫_ℝ :=
      A.continuous.inner continuous_id
    obtain ⟨v₀, hv₀, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn
      hne hcont.continuousOn
    have hm : 0 < ⟪A v₀, v₀⟫_ℝ := by
      refine lt_of_le_of_ne (hpsd v₀) fun h0 => ?_
      have := hinj v₀ (hker v₀ h0.symm)
      rw [this] at hv₀
      simp at hv₀
    refine ⟨⟪A v₀, v₀⟫_ℝ, hm, fun v => ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv
      have hmem : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        simp [norm_smul, hv]
      have h1 := isMinOn_iff.1 hmin _ hmem
      rw [map_smul, real_inner_smul_left, real_inner_smul_right] at h1
      calc ⟪A v₀, v₀⟫_ℝ * ‖v‖ ^ 2 ≤ ‖v‖⁻¹ * (‖v‖⁻¹ * ⟪A v, v⟫_ℝ) * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = ⟪A v, v⟫_ℝ := by field_simp
  · simp only [ne_eq, not_exists, not_not] at hE
    exact ⟨1, one_pos, fun v => by simp [hE v]⟩


open scoped InnerProductSpace in
/-- If `A` is positive on `ℝⁿ` (`n ≥ 1`) with `‖A‖ ≤ Λ`, `Λ ≥ 1` and `det A = 1`, then
`A ≥ Λ^{-(n-1)} I`: the eigenvalues of `A` are at most `Λ` and their product is `1`
(`w2p:lemM:step3`, display (wjD2)). -/
theorem inv_pow_mul_le_inner_of_det_eq_one
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hA : A.IsPositive) {Λ : ℝ}
    (hΛ : 1 ≤ Λ) (hnorm : ‖A‖ ≤ Λ) (hdet : A.det = 1) (v : EuclideanSpace ℝ (Fin n)) :
    (Λ ^ (n - 1))⁻¹ * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ := by
  have hT : (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric := hA.1
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  set μ := hT.eigenvalues hfr with hμ
  set b := hT.eigenvectorBasis hfr with hb
  have hμeq : ∀ i, μ i = ⟪A (b i), b i⟫_ℝ := by
    intro i
    have h := hT.apply_eigenvectorBasis hfr i
    have h2 : A (b i) = μ i • b i := h
    rw [h2, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i]
    ring
  have hμ0 : ∀ i, 0 ≤ μ i := by
    intro i
    rw [hμeq]
    have := (ContinuousLinearMap.isPositive_def'.1 hA).2 (b i)
    simpa [ContinuousLinearMap.reApplyInnerSelf] using this
  have hμΛ : ∀ i, μ i ≤ Λ := by
    intro i
    rw [hμeq]
    calc ⟪A (b i), b i⟫_ℝ ≤ ‖A (b i)‖ * ‖b i‖ := real_inner_le_norm _ _
      _ ≤ ‖A‖ * ‖b i‖ * ‖b i‖ := by gcongr; exact A.le_opNorm _
      _ ≤ Λ := by rw [b.orthonormal.1 i]; simpa using hnorm
  have hprod : ∏ i, μ i = 1 := by
    have := hT.det_eq_prod_eigenvalues hfr
    rw [← hdet]
    exact this.symm
  have hΛpos : 0 < Λ := by linarith
  have hlow : ∀ k, (Λ ^ (n - 1))⁻¹ ≤ μ k := by
    intro k
    have h1 : ∏ i ∈ Finset.univ.erase k, μ i ≤ Λ ^ (n - 1) := by
      calc ∏ i ∈ Finset.univ.erase k, μ i ≤ ∏ _i ∈ Finset.univ.erase k, Λ :=
            Finset.prod_le_prod₀ (fun i _ => hμ0 i) fun i _ => hμΛ i
        _ = Λ ^ (n - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
            Finset.card_univ, Fintype.card_fin]
    have h2 : μ k * ∏ i ∈ Finset.univ.erase k, μ i = 1 := by
      rw [Finset.mul_prod_erase _ _ (Finset.mem_univ k), hprod]
    have h3 : 0 < Λ ^ (n - 1) := pow_pos hΛpos _
    rw [inv_le_iff_one_le_mul₀ h3]
    calc (1 : ℝ) = μ k * ∏ i ∈ Finset.univ.erase k, μ i := h2.symm
      _ ≤ μ k * Λ ^ (n - 1) := mul_le_mul_of_nonneg_left h1 (hμ0 k)
      _ = Λ ^ (n - 1) * μ k := mul_comm _ _
      _ ≤ μ k * Λ ^ (n - 1) := (mul_comm _ _).le
  -- expand in the eigenbasis
  have hinner : ⟪A v, v⟫_ℝ = ∑ i, μ i * (b.repr v i) ^ 2 := by
    rw [← b.repr.inner_map_map, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hT.eigenvectorBasis_apply_self_apply hfr v i
    change b.repr (A v) i = μ i * b.repr v i at this
    simp only [this, RCLike.inner_apply, conj_trivial]
    ring
  have hnorm2 : ‖v‖ ^ 2 = ∑ i, (b.repr v i) ^ 2 := by
    rw [← b.repr.norm_map, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg
      fun _ _ => sq_nonneg _)]
    simp
  rw [hinner, hnorm2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hlow i) (sq_nonneg _)

end MongeAmpere

end
