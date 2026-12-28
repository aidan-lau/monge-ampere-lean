/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Basic.Determinant.ExpansionDerivatives
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Bounds for the cofactor matrix

* `abs_adjugate_transpose_sub_le`: `cof` is Lipschitz on bounded sets of matrices;
* `posDef_adjugate_transpose`: the cofactor matrix of a positive definite matrix is positive definite;
* `mul_norm_sq_le_dotProduct`: `c|x|² ≤ x · A x` if `A ≥ c I`.
-/

public section

open Set Matrix

namespace MongeAmpere

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

open scoped Matrix.Norms.Elementwise in
/-- If the entries of `B, B'` are bounded by `R` and those of `B - B'` by `K₀`, then
`|cof(B)_ij - cof(B')_ij| ≤ d² d^{2d} R^{d-2} K₀` (mean value theorem along the segment, with
`D cof(C)_ij[K] = ∑_{kl} ∂² det(C)/∂c_ij ∂c_kl K_kl` and `|∂² det(C)| ≤ d^{2d} R^{d-2}`). -/
theorem abs_adjugate_transpose_sub_le {R K₀ : ℝ} {B B' : Matrix (Fin d) (Fin d) ℝ}
    (hB : ∀ p q, |B p q| ≤ R) (hB' : ∀ p q, |B' p q| ≤ R) (hK : ∀ p q, |B p q - B' p q| ≤ K₀)
    (i j : Fin d) :
    |B.adjugateᵀ i j - B'.adjugateᵀ i j| ≤
      (d : ℝ) ^ 2 * ((d : ℝ) ^ (2 * d) * R ^ (d - 2)) * K₀ := by
  set c : ℝ := (d : ℝ) ^ (2 * d) * R ^ (d - 2) with hc_def
  have hderiv : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (B' + s • (B - B')).adjugateᵀ i j)
      (∑ k, ∑ l, (B - B') k l * detPartial 2 (B' + s • (B - B')) ![i, k] ![j, l]) s := by
    intro s
    have hf : HasFDerivAt (fun C : Matrix (Fin d) (Fin d) ℝ => C.adjugateᵀ i j)
        (fderiv ℝ (fun C : Matrix (Fin d) (Fin d) ℝ => C.adjugateᵀ i j) (B' + s • (B - B')))
        (B' + s • (B - B')) := by
      have e : (fun C : Matrix (Fin d) (Fin d) ℝ => C.adjugateᵀ i j) =
          fun C => detDeriv 1 C (fun _ => Matrix.single i j 1) :=
        funext fun C => adjugate_transpose_apply_eq_detDeriv C i j
      rw [e]
      exact (differentiable_detDeriv 1 _ _).hasFDerivAt
    have h := hf.comp_hasDerivAt s (((hasDerivAt_id s).smul_const (B - B')).const_add B')
    convert h using 1 <;> first
      | rfl
      | (simp only [one_smul]; exact (fderiv_adjugate_transpose_apply _ _ i j).symm)
  have hg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p q, |(B' + s • (B - B')) p q| ≤ R := fun s hs p q => by
    have e : (B' + s • (B - B')) p q = (1 - s) * B' p q + s * B p q := by
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    rw [e]
    calc _ ≤ |(1 - s) * B' p q| + |s * B p q| := abs_add_le _ _
      _ = (1 - s) * |B' p q| + s * |B p q| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hs.2), abs_of_nonneg hs.1]
      _ ≤ (1 - s) * R + s * R :=
          add_le_add (mul_le_mul_of_nonneg_left (hB' p q) (sub_nonneg.2 hs.2))
            (mul_le_mul_of_nonneg_left (hB p q) hs.1)
      _ = R := by ring
  have hbound : ∀ s ∈ Ico (0 : ℝ) 1,
      ‖∑ k, ∑ l, (B - B') k l * detPartial 2 (B' + s • (B - B')) ![i, k] ![j, l]‖ ≤
        (d : ℝ) ^ 2 * c * K₀ := by
    intro s hs
    have hterm : ∀ k l,
        |(B - B') k l * detPartial 2 (B' + s • (B - B')) ![i, k] ![j, l]| ≤ K₀ * c :=
      fun k l => by
        rw [abs_mul, Matrix.sub_apply]
        exact mul_le_mul (hK k l) (abs_detPartial_le 2 _ _ _ (hg s (Ico_subset_Icc_self hs)))
          (abs_nonneg _) ((abs_nonneg _).trans (hK k l))
    rw [Real.norm_eq_abs]
    calc |∑ k, ∑ l, (B - B') k l * detPartial 2 (B' + s • (B - B')) ![i, k] ![j, l]|
        ≤ ∑ k, |∑ l, (B - B') k l * detPartial 2 (B' + s • (B - B')) ![i, k] ![j, l]| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, ∑ l, |(B - B') k l * detPartial 2 (B' + s • (B - B')) ![i, k] ![j, l]| :=
          Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin d, ∑ _l : Fin d, K₀ * c :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hterm k l
      _ = (d : ℝ) ^ 2 * c * K₀ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s : ℝ => (B' + s • (B - B')).adjugateᵀ i j)
    (fun s _ => (hderiv s).hasDerivWithinAt) hbound 1 (right_mem_Icc.2 zero_le_one)
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel, sub_zero, mul_one,
    Real.norm_eq_abs] at hmvt
  exact hmvt

/-- The cofactor matrix of a positive definite matrix is positive definite. -/
theorem posDef_adjugate_transpose {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) :
    M.adjugateᵀ.PosDef := by
  have hdet : 0 < M.det := hM.det_pos
  have h : M.adjugate = M.det • M⁻¹ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ hdet.ne', one_smul]
  rw [h]
  exact (hM.inv.smul hdet).transpose

/-- `‖x‖² = x · x`. -/
theorem norm_sq_eq_dotProduct (x : E) : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

/-- `c|x|² ≤ x · A x` if `A ≥ c I`. -/
theorem mul_norm_sq_le_dotProduct {A : Mat} {c : ℝ} (h : (A - c • (1 : Mat)).PosSemidef)
    (x : E) : c * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ A *ᵥ x.ofLp := by
  have h0 := h.dotProduct_mulVec_nonneg x.ofLp
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, star_trivial,
    smul_eq_mul, ← norm_sq_eq_dotProduct] at h0
  linarith

end MongeAmpere
