/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lemma 5, Step 5: the matrix inequalities

The linear-algebra part of Step 5 of the proof of Lemma 5 (`w2p:lem5:step5`), (ii)–(iii): for
symmetric `S ≥ 0`, `W ≥ 0` with `SWS ≤ S` in the form `((I - WS)h) · (Sh) ≥ 0`, the matrix
`T = W^{1/2} S W^{1/2}` has eigenvalues in `[0, 1]`, and
`0 ≤ det(I - WS) = det(I - T) ≤ (1 - (det W det S)^{1/n})^n` with `det W det S = det T ≤ 1`
(arithmetic–geometric mean inequality).

Main result: `det_one_sub_comp_le`.
-/

public section

namespace MongeAmpere

open Module LinearMap
open scoped InnerProductSpace

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- `∏ (1 - μᵢ) ≤ (1 - (∏ μᵢ)^{1/n})^n` for `μᵢ ∈ [0, 1]` (arithmetic–geometric mean
inequality, `w2p:lem5:step5` (iii)). -/
theorem prod_one_sub_le_one_sub_prod_rpow_pow [NeZero n] (μ : Fin n → ℝ) (h0 : ∀ i, 0 ≤ μ i)
    (h1 : ∀ i, μ i ≤ 1) :
    ∏ i, (1 - μ i) ≤ (1 - (∏ i, μ i) ^ ((n : ℝ)⁻¹)) ^ n := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hw : ∑ _i : Fin n, (n : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hn]
  have amgm : ∀ z : Fin n → ℝ, (∀ i, 0 ≤ z i) →
      (∏ i, z i) ^ ((n : ℝ)⁻¹) ≤ ∑ i, (n : ℝ)⁻¹ * z i := by
    intro z hz
    rw [← Real.finsetProd_rpow _ _ fun i _ => hz i]
    exact Real.geom_mean_le_arith_mean_weighted _ _ _ (fun _ _ => by positivity) hw
      fun i _ => hz i
  have ha := amgm (fun i => 1 - μ i) fun i => sub_nonneg.2 (h1 i)
  have hb := amgm μ h0
  have hsum : ∑ i, (n : ℝ)⁻¹ * (1 - μ i) + ∑ i, (n : ℝ)⁻¹ * μ i = 1 := by
    rw [← Finset.sum_add_distrib]
    simp [← mul_add]
  have hA : 0 ≤ ∏ i, (1 - μ i) := Finset.prod_nonneg fun i _ => sub_nonneg.2 (h1 i)
  have hle : (∏ i, (1 - μ i)) ^ ((n : ℝ)⁻¹) ≤ 1 - (∏ i, μ i) ^ ((n : ℝ)⁻¹) := by linarith
  calc ∏ i, (1 - μ i) = ((∏ i, (1 - μ i)) ^ ((n : ℝ)⁻¹)) ^ n :=
        (Real.rpow_inv_natCast_pow hA (NeZero.ne n)).symm
    _ ≤ (1 - (∏ i, μ i) ^ ((n : ℝ)⁻¹)) ^ n :=
        pow_le_pow_left₀ (Real.rpow_nonneg hA _) hle n

section Operators

variable {S W : (E n) →ₗ[ℝ] E n}

theorem finrank_euclidean : finrank ℝ (E n) = n := finrank_euclideanSpace_fin

/-- The eigenvalues of a positive semidefinite symmetric operator are nonnegative. -/
theorem eigenvalues_nonneg_of_isSymmetric (hS : S.IsSymmetric) (hpos : ∀ x, 0 ≤ ⟪S x, x⟫_ℝ)
    (i : Fin n) : 0 ≤ LinearMap.IsSymmetric.eigenvalues hS finrank_euclidean i := by
  have h := hpos (LinearMap.IsSymmetric.eigenvectorBasis hS finrank_euclidean i)
  rw [LinearMap.IsSymmetric.apply_eigenvectorBasis, real_inner_smul_left,
    real_inner_self_eq_norm_sq,
    (LinearMap.IsSymmetric.eigenvectorBasis hS finrank_euclidean).orthonormal.1 i] at h
  simpa using h

/-- A positive semidefinite symmetric operator has nonnegative determinant. -/
theorem det_nonneg_of_isSymmetric (hS : S.IsSymmetric) (hpos : ∀ x, 0 ≤ ⟪S x, x⟫_ℝ) :
    0 ≤ LinearMap.det S := by
  rw [LinearMap.IsSymmetric.det_eq_prod_eigenvalues hS finrank_euclidean]
  exact Finset.prod_nonneg fun i _ => eigenvalues_nonneg_of_isSymmetric hS hpos i

/-- Sylvester's identity `det(1 - fg) = det(1 - gf)` for endomorphisms. -/
theorem det_one_sub_mul_comm' (f g : (E n) →ₗ[ℝ] E n) :
    LinearMap.det (1 - f * g) = LinearMap.det (1 - g * f) := by
  set b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix b, map_sub, map_sub,
    LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, LinearMap.toMatrix_one,
    Matrix.det_one_sub_mul_comm]

/-- A symmetric square root of a positive semidefinite symmetric operator. -/
theorem exists_sqrt (hW : W.IsSymmetric) (hpos : ∀ x, 0 ≤ ⟪W x, x⟫_ℝ) :
    ∃ B : (E n) →ₗ[ℝ] E n, B.IsSymmetric ∧ B * B = W := by
  set e := LinearMap.IsSymmetric.eigenvectorBasis hW finrank_euclidean
  set lam := LinearMap.IsSymmetric.eigenvalues hW finrank_euclidean
  have hlam : ∀ i, 0 ≤ lam i := eigenvalues_nonneg_of_isSymmetric hW hpos
  let B : (E n) →ₗ[ℝ] E n :=
    { toFun := fun x => ∑ i, (Real.sqrt (lam i) * ⟪e i, x⟫_ℝ) • e i
      map_add' := fun x y => by
        simp only [inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a x => by
        simp only [inner_smul_right, RingHom.id_apply, Finset.smul_sum, smul_smul]
        congr 1; ext i; ring_nf }
  have hBe : ∀ j, B (e j) = Real.sqrt (lam j) • e j := by
    intro j
    change ∑ i, (Real.sqrt (lam i) * ⟪e i, e j⟫_ℝ) • e i = _
    rw [Finset.sum_eq_single j]
    · rw [real_inner_self_eq_norm_sq, e.orthonormal.1 j]; simp
    · intro i _ hij
      rw [e.inner_eq_zero hij, mul_zero, zero_smul]
    · simp
  refine ⟨B, fun x y => ?_, ?_⟩
  · change ⟪∑ i, (Real.sqrt (lam i) * ⟪e i, x⟫_ℝ) • e i, y⟫_ℝ =
      ⟪x, ∑ i, (Real.sqrt (lam i) * ⟪e i, y⟫_ℝ) • e i⟫_ℝ
    rw [sum_inner, inner_sum]
    congr 1; ext i
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm x (e i)]
    ring
  · refine e.toBasis.ext fun j => ?_
    rw [OrthonormalBasis.coe_toBasis, mul_apply_eq_comp, hBe, map_smul, hBe, smul_smul,
      Real.mul_self_sqrt (hlam j), LinearMap.IsSymmetric.apply_eigenvectorBasis]
    rfl

/-- **Lemma 5, Step 5 (ii)–(iii)**, linear algebra (`w2p:lem5:step5`): let `S`, `W` be symmetric
and positive semidefinite with `((I - WS)h) · (Sh) ≥ 0` for all `h`. Then
`det W det S ≤ 1` and `0 ≤ det(I - WS) ≤ (1 - (det W det S)^{1/n})^n`. -/
theorem det_one_sub_comp_le [NeZero n] (hS : S.IsSymmetric) (hSpos : ∀ x, 0 ≤ ⟪S x, x⟫_ℝ)
    (hW : W.IsSymmetric) (hWpos : ∀ x, 0 ≤ ⟪W x, x⟫_ℝ)
    (hP : ∀ h, 0 ≤ ⟪h - W (S h), S h⟫_ℝ) :
    LinearMap.det W * LinearMap.det S ≤ 1 ∧ 0 ≤ LinearMap.det (1 - W * S) ∧
      LinearMap.det (1 - W * S) ≤
        (1 - (LinearMap.det W * LinearMap.det S) ^ ((n : ℝ)⁻¹)) ^ n := by
  obtain ⟨B, hB, hBB⟩ := exists_sqrt hW hWpos
  set T := B * S * B with hT_def
  have hTs : T.IsSymmetric := fun x y => by
    simp only [T, mul_apply_eq_comp]
    rw [hB, hS, hB]
  have hTpos : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ := fun x => by
    simp only [T, mul_apply_eq_comp]
    rw [hB]; exact hSpos _
  set k := LinearMap.IsSymmetric.eigenvectorBasis hTs finrank_euclidean
  set μ := LinearMap.IsSymmetric.eigenvalues hTs finrank_euclidean
  have hμ0 : ∀ i, 0 ≤ μ i := eigenvalues_nonneg_of_isSymmetric hTs hTpos
  have hTk : ∀ i, T (k i) = μ i • k i := fun i => by
    rw [LinearMap.IsSymmetric.apply_eigenvectorBasis]; simp [μ, k]
  have hμ1 : ∀ i, μ i ≤ 1 := by
    intro i
    set h := B (k i)
    have hWS : W (S h) = μ i • h := by
      rw [← hBB]
      change B (B (S (B (k i)))) = μ i • B (k i)
      have : B (S (B (k i))) = μ i • k i := hTk i
      rw [this, map_smul]
    have hShh : ⟪S h, h⟫_ℝ = μ i := by
      simp only [h]
      rw [← hB, show B (S (B (k i))) = T (k i) from rfl, hTk i, real_inner_smul_left,
        real_inner_self_eq_norm_sq, k.orthonormal.1 i]
      simp
    have := hP h
    rw [hWS, show h - μ i • h = (1 - μ i) • h by rw [sub_smul, one_smul],
      real_inner_smul_left, real_inner_comm, hShh] at this
    by_contra hcon
    push Not at hcon
    nlinarith [hμ0 i]
  -- determinants
  have hdetT : LinearMap.det T = ∏ i, μ i := by
    simpa using LinearMap.IsSymmetric.det_eq_prod_eigenvalues hTs finrank_euclidean
  have hdetWS : LinearMap.det T = LinearMap.det W * LinearMap.det S := by
    rw [← hBB, hT_def, map_mul, map_mul, map_mul]; ring
  have hdet1T : LinearMap.det (1 - T) = ∏ i, (1 - μ i) := by
    rw [← LinearMap.det_toMatrix k.toBasis, map_sub, LinearMap.toMatrix_one,
      LinearMap.IsSymmetric.toMatrix_eigenvectorBasis hTs finrank_euclidean]
    rw [show (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun _ => 1) from
      Matrix.diagonal_one.symm, Matrix.diagonal_sub, Matrix.det_diagonal]
    rfl
  have hsyl : LinearMap.det (1 - W * S) = LinearMap.det (1 - T) := by
    rw [← hBB, mul_assoc, det_one_sub_mul_comm', hT_def, mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hdetWS, hdetT]
    exact Finset.prod_le_one₀ (fun i _ => hμ0 i) fun i _ => hμ1 i
  · rw [hsyl, hdet1T]
    exact Finset.prod_nonneg fun i _ => sub_nonneg.2 (hμ1 i)
  · rw [hsyl, hdet1T, ← hdetWS, hdetT]
    exact prod_one_sub_le_one_sub_prod_rpow_pow μ hμ0 hμ1

end Operators

end MongeAmpere

end
