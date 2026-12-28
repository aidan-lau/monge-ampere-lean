/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Matrix inequalities for the Harnack inequality

[Le] (N. Q. Le, arXiv:1603.04763) Lemma 2.8, for real `n × n` matrices (`n = d`):

* `natCast_mul_rpow_det_le_trace`: `n (det C)^{1/n} ≤ tr C` for `C ≥ 0` (AM–GM on the spectrum);
* `natCast_mul_rpow_det_mul_det_le_trace_mul` ([Le] 2.8(a)): `n (det A det B)^{1/n} ≤ tr(AB)` for
  `A, B ≥ 0`;
* `natCast_mul_rpow_le_trace_adjugate_mul`: the cofactor form used by the doubling estimate,
  `n ((det B)^{n-1} det H)^{1/n} ≤ tr(cof B · H)` for `B, H ≥ 0`;
* `posSemidef_trace_inv_mul_smul_sub` and `posSemidef_smul_sub_of_trace_inv_mul_le`
  ([Le] 2.8(b)): `A ≥ -aB`, `tr(B⁻¹A) ≤ D`, `a ≥ 0`, `B > 0` give `(an + D)B - A ≥ 0`;
* `dotProduct_le_trace_mul_dotProduct_inv` ([Le] 2.8(c), with `A = B⁻¹`):
  `|b|² ≤ tr B · bᵀB⁻¹b` for `B > 0`, and its cofactor form
  `det_mul_dotProduct_le_trace_mul_dotProduct_adjugate`: `det B |b|² ≤ tr B · bᵀ (cof B) b`;
* `det_add_inv_smul_le_det` (the combination used in the measure estimate, [Le] p. 10):
  `B > 0`, `a > 0`, `B + a⁻¹M ≥ 0`, `tr(cof B · M) ≤ 0` give `det(B + a⁻¹M) ≤ det B`;
* `adjugate_eq_det_smul_inv`, `PosDef.adjugate`: `cof B = det B · B⁻¹` is positive definite;
* `sum_adjugate_transpose_mul_eq_trace`: the form `∑ᵢⱼ (cof B)ᵀᵢⱼ Mᵢⱼ` of the linearized operator is
  `tr(cof B · M)`.

Square roots are Mathlib's `CFC.sqrt` for the `MatrixOrder` star-ordered structure.
-/

public section

open Matrix
open scoped MatrixOrder

namespace MongeAmpere.LinearizedHarnack

variable {n : ℕ}

set_option hygiene false in
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-! ### Square roots -/

/-- A real positive semidefinite matrix has a symmetric positive semidefinite square root. -/
theorem exists_sqrt_of_posSemidef {A : Mat} (hA : A.PosSemidef) :
    ∃ S : Mat, S.PosSemidef ∧ Sᵀ = S ∧ S * S = A ∧ S.det ^ 2 = A.det := by
  refine ⟨CFC.sqrt A, (CFC.sqrt_nonneg A).posSemidef, ?_, CFC.sqrt_mul_sqrt_self A hA.nonneg, ?_⟩
  · have h := (CFC.sqrt_nonneg A).posSemidef.isHermitian
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
    exact h
  · rw [sq, ← det_mul, CFC.sqrt_mul_sqrt_self A hA.nonneg]

/-- `zᵀ C z ≤ tr C · |z|²` for `C ≥ 0`. -/
theorem dotProduct_mulVec_le_trace_mul {C : Mat} (hC : C.PosSemidef) (z : Fin n → ℝ) :
    z ⬝ᵥ (C *ᵥ z) ≤ C.trace * (z ⬝ᵥ z) := by
  obtain ⟨S, -, hST, hSS, -⟩ := exists_sqrt_of_posSemidef hC
  have h1 : z ⬝ᵥ (C *ᵥ z) = (S *ᵥ z) ⬝ᵥ (S *ᵥ z) := by
    rw [← hSS, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hST]
  have h2 : C.trace = ∑ i, ∑ j, S i j ^ 2 := by
    rw [← hSS, trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : S j i = S i j := by rw [← transpose_apply S j i, hST]
    rw [this, sq]
  rw [h1, h2, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => S i j) z
  simp only [mulVec, dotProduct, ← sq] at this ⊢
  exact this

/-! ### AM–GM for determinants and traces -/

/-- **AM–GM on the spectrum**: `n (det C)^{1/n} ≤ tr C` for `C ≥ 0`. -/
theorem natCast_mul_rpow_det_le_trace {C : Mat} (hC : C.PosSemidef) :
    (n : ℝ) * C.det ^ ((1 : ℝ) / n) ≤ C.trace := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [trace]
  have hH := hC.isHermitian
  set μ := hH.eigenvalues with hμ
  have hμ0 : ∀ i, 0 ≤ μ i := hC.eigenvalues_nonneg
  have hdet : C.det = ∏ i, μ i := by simpa using hH.det_eq_prod_eigenvalues
  have htr : C.trace = ∑ i, μ i := by simpa using hH.trace_eq_sum_eigenvalues
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hw : ∑ _i : Fin n, (1 : ℝ) / n = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin n => (1 : ℝ) / n) μ
    (fun _ _ => by positivity) hw (fun i _ => hμ0 i)
  rw [Real.finsetProd_rpow _ _ (fun i _ => hμ0 i), ← Finset.mul_sum] at hgm
  rw [hdet, htr]
  calc (n : ℝ) * (∏ i, μ i) ^ ((1 : ℝ) / n) ≤ n * ((1 : ℝ) / n * ∑ i, μ i) :=
        mul_le_mul_of_nonneg_left hgm hnR.le
    _ = ∑ i, μ i := by field_simp

/-- **[Le] Lemma 2.8(a)**: `n (det A det B)^{1/n} ≤ tr(AB)` for `A, B ≥ 0`. -/
theorem natCast_mul_rpow_det_mul_det_le_trace_mul {A B : Mat} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : (n : ℝ) * (A.det * B.det) ^ ((1 : ℝ) / n) ≤ (A * B).trace := by
  obtain ⟨S, -, hST, hSS, hSdet⟩ := exists_sqrt_of_posSemidef hA
  have hP : (S * B * S).PosSemidef := by
    have := hB.mul_mul_conjTranspose_same S
    rwa [conjTranspose_eq_transpose_of_trivial, hST] at this
  have hdet : (S * B * S).det = A.det * B.det := by
    rw [det_mul, det_mul, ← hSdet]; ring
  have htr : (S * B * S).trace = (A * B).trace := by
    rw [trace_mul_cycle, ← hSS]
  rw [← hdet, ← htr]
  exact natCast_mul_rpow_det_le_trace hP

/-! ### Cofactor matrices -/

/-- `cof B = det B · B⁻¹` for invertible `B`. -/
theorem adjugate_eq_det_smul_inv {B : Mat} (hB : IsUnit B.det) : B.adjugate = B.det • B⁻¹ := by
  calc B.adjugate = B.adjugate * (B * B⁻¹) := by rw [mul_nonsing_inv _ hB, Matrix.mul_one]
    _ = B.det • B⁻¹ := by rw [← Matrix.mul_assoc, adjugate_mul, smul_mul, Matrix.one_mul]

/-- The cofactor matrix of a positive definite matrix is positive definite. -/
theorem PosDef.adjugate {B : Mat} (hB : B.PosDef) : B.adjugate.PosDef := by
  have hd := hB.det_pos
  rw [adjugate_eq_det_smul_inv (isUnit_iff_ne_zero.2 hd.ne')]
  exact hB.inv.smul hd

/-- The cofactor matrix of a positive semidefinite matrix is positive semidefinite. -/
theorem PosSemidef.adjugate {B : Mat} (hB : B.PosSemidef) : B.adjugate.PosSemidef := by
  -- `cof (B + t) → cof B` as `t ↓ 0`, and `B + t I > 0`.
  have hcl : IsClosed {A : Mat | A.PosSemidef} := isClosed_setOfPred_posSemidef
  have hcont : Continuous fun t : ℝ => (B + t • (1 : Mat)).adjugate :=
    (continuous_id.matrix_adjugate).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hmem : ∀ t : ℝ, 0 < t → (B + t • (1 : Mat)).adjugate.PosSemidef := fun t ht =>
    (PosDef.adjugate (PosDef.posSemidef_add hB (PosDef.one.smul ht))).posSemidef
  have hlim : Filter.Tendsto (fun t : ℝ => (B + t • (1 : Mat)).adjugate)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds B.adjugate) := by
    have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  exact hcl.mem_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht => hmem t ht)

/-- The cofactor form of [Le] 2.8(a) used in the doubling estimate:
`n ((det B)^{n-1} det H)^{1/n} ≤ tr(cof B · H)` for `B, H ≥ 0`. -/
theorem natCast_mul_rpow_le_trace_adjugate_mul {B H : Mat} (hB : B.PosSemidef)
    (hH : H.PosSemidef) :
    (n : ℝ) * (B.det ^ (n - 1) * H.det) ^ ((1 : ℝ) / n) ≤ (B.adjugate * H).trace := by
  have h := natCast_mul_rpow_det_mul_det_le_trace_mul (PosSemidef.adjugate hB) hH
  rwa [det_adjugate, Fintype.card_fin] at h

/-- The form `∑ᵢⱼ (cof B)ᵀᵢⱼ Mᵢⱼ` of the linearized operator is `tr(cof B · M)`. -/
theorem sum_adjugate_transpose_mul_eq_trace (B M : Mat) :
    ∑ i, ∑ j, B.adjugateᵀ i j * M i j = (B.adjugate * M).trace := by
  rw [trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [transpose_apply]

/-! ### Congruence by the square root of a positive definite matrix -/

/-- A positive definite matrix `B` is `T T` for a symmetric invertible `T`, with
`B⁻¹ = T⁻¹ T⁻¹` and `(T⁻¹)ᵀ = T⁻¹`. -/
theorem exists_sqrt_of_posDef {B : Mat} (hB : B.PosDef) :
    ∃ T : Mat, Tᵀ = T ∧ T * T = B ∧ IsUnit T.det ∧ (T⁻¹)ᵀ = T⁻¹ ∧ T⁻¹ * T⁻¹ = B⁻¹ := by
  obtain ⟨T, -, hTT, hTB, hTdet⟩ := exists_sqrt_of_posSemidef hB.posSemidef
  have hu : IsUnit T.det := by
    refine isUnit_iff_ne_zero.2 fun h => ?_
    have := hB.det_pos
    rw [← hTdet, h] at this
    simp at this
  refine ⟨T, hTT, hTB, hu, by rw [transpose_nonsing_inv, hTT], ?_⟩
  rw [← hTB, Matrix.mul_inv_rev]

/-- `C ≤ tr(B⁻¹C) B` (Loewner order) for `C ≥ 0` and `B > 0`. -/
theorem posSemidef_trace_inv_mul_smul_sub {B C : Mat} (hB : B.PosDef) (hC : C.PosSemidef) :
    ((B⁻¹ * C).trace • B - C).PosSemidef := by
  obtain ⟨T, hTT, hTB, hu, hTiT, hTi⟩ := exists_sqrt_of_posDef hB
  set K := T⁻¹ * C * T⁻¹ with hK
  have hKpsd : K.PosSemidef := by
    have := hC.mul_mul_conjTranspose_same T⁻¹
    rwa [conjTranspose_eq_transpose_of_trivial, hTiT] at this
  have hKtr : K.trace = (B⁻¹ * C).trace := by
    rw [hK, trace_mul_cycle, ← hTi, Matrix.mul_assoc]
  -- `tr K · 1 - K ≥ 0`
  have hI : (K.trace • (1 : Mat) - K).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z => ?_
    · refine IsHermitian.sub ?_ hKpsd.isHermitian
      simp [IsHermitian]
    · have h := dotProduct_mulVec_le_trace_mul hKpsd z
      simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      linarith
  -- conjugate back by `T`
  have h := hI.mul_mul_conjTranspose_same T
  rw [conjTranspose_eq_transpose_of_trivial, hTT] at h
  have hTK : T * K * T = C := by
    rw [hK, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul,
      Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
  rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hTB,
    hTK, hKtr] at h

/-- **[Le] Lemma 2.8(b)**: if `B > 0`, `a ≥ 0`, `A + aB ≥ 0` and `tr(B⁻¹A) ≤ D`, then
`A ≤ (an + D) B` in the Loewner order. -/
theorem posSemidef_smul_sub_of_trace_inv_mul_le {A B : Mat} {a D : ℝ} (hB : B.PosDef)
    (ha : 0 ≤ a) (hAB : (A + a • B).PosSemidef) (htr : (B⁻¹ * A).trace ≤ D) :
    ((a * n + D) • B - A).PosSemidef := by
  have h := posSemidef_trace_inv_mul_smul_sub hB hAB
  have hu : IsUnit B.det := isUnit_iff_ne_zero.2 hB.det_pos.ne'
  have htr' : (B⁻¹ * (A + a • B)).trace = (B⁻¹ * A).trace + a * n := by
    rw [Matrix.mul_add, Matrix.mul_smul, nonsing_inv_mul _ hu, trace_add, trace_smul, trace_one,
      Fintype.card_fin, smul_eq_mul]
  rw [htr'] at h
  have hrest : ((a * n + D - ((B⁻¹ * A).trace + a * n) + a) • B).PosSemidef :=
    hB.posSemidef.smul (by linarith)
  have := h.add hrest
  convert this using 1
  rw [← sub_eq_zero]
  simp only [sub_smul, add_smul]
  abel

/-- **[Le] Lemma 2.8(c)** (with `A = B⁻¹`): `|b|² ≤ tr B · bᵀ B⁻¹ b` for `B > 0`. -/
theorem dotProduct_le_trace_mul_dotProduct_inv {B : Mat} (hB : B.PosDef) (b : Fin n → ℝ) :
    b ⬝ᵥ b ≤ B.trace * (b ⬝ᵥ (B⁻¹ *ᵥ b)) := by
  obtain ⟨T, hTT, hTB, hu, hTiT, hTi⟩ := exists_sqrt_of_posDef hB
  set w := T⁻¹ *ᵥ b with hw
  have hb : b = T *ᵥ w := by rw [hw, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have h1 : b ⬝ᵥ (B⁻¹ *ᵥ b) = w ⬝ᵥ w := by
    rw [← hTi, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hTiT]
  have h2 : b ⬝ᵥ b = w ⬝ᵥ (B *ᵥ w) := by
    rw [hb, ← hTB, ← mulVec_mulVec, dotProduct_mulVec (T *ᵥ w), ← mulVec_transpose, hTT,
      dotProduct_comm]
  rw [h1, h2]
  exact dotProduct_mulVec_le_trace_mul hB.posSemidef w

/-- Cofactor form of [Le] 2.8(c): `det B |b|² ≤ tr B · bᵀ (cof B) b` for `B > 0`. -/
theorem det_mul_dotProduct_le_trace_mul_dotProduct_adjugate {B : Mat} (hB : B.PosDef)
    (b : Fin n → ℝ) : B.det * (b ⬝ᵥ b) ≤ B.trace * (b ⬝ᵥ (B.adjugate *ᵥ b)) := by
  have hd := hB.det_pos
  rw [adjugate_eq_det_smul_inv (isUnit_iff_ne_zero.2 hd.ne'), smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  have := dotProduct_le_trace_mul_dotProduct_inv hB b
  nlinarith

/-- **Determinant comparison** at a contact point ([Le] p. 10, from 2.8(a)): if `B > 0`, `a > 0`,
`B + a⁻¹M ≥ 0` and `tr(cof B · M) ≤ 0` (the supersolution inequality `L_u v ≤ 0` for
`B = D²u`, `M = D²v`), then `det(B + a⁻¹M) ≤ det B`. -/
theorem det_add_inv_smul_le_det {B M : Mat} {a : ℝ} (hB : B.PosDef) (ha : 0 < a)
    (hN : (B + a⁻¹ • M).PosSemidef) (hL : (B.adjugate * M).trace ≤ 0) :
    (B + a⁻¹ • M).det ≤ B.det := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hd := hB.det_pos
  have hu : IsUnit B.det := isUnit_iff_ne_zero.2 hd.ne'
  set N := B + a⁻¹ • M with hNdef
  have hamgm := natCast_mul_rpow_det_mul_det_le_trace_mul hB.inv.posSemidef hN
  -- `tr(B⁻¹ N) = n + a⁻¹ tr(B⁻¹ M) ≤ n`
  have hinvM : (B⁻¹ * M).trace = B.det⁻¹ * (B.adjugate * M).trace := by
    rw [adjugate_eq_det_smul_inv hu, Matrix.smul_mul, trace_smul, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hd.ne', one_mul]
  have htr : (B⁻¹ * N).trace ≤ n := by
    rw [hNdef, Matrix.mul_add, Matrix.mul_smul, nonsing_inv_mul _ hu, trace_add, trace_smul,
      trace_one, Fintype.card_fin, smul_eq_mul, hinvM]
    have : a⁻¹ * (B.det⁻¹ * (B.adjugate * M).trace) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ha.le)
        (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hd.le) hL)
    linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hx0 : 0 ≤ B⁻¹.det * N.det := mul_nonneg hB.inv.posSemidef.det_nonneg hN.det_nonneg
  have hroot : (B⁻¹.det * N.det) ^ ((1 : ℝ) / n) ≤ 1 := by
    have := hamgm.trans htr
    nlinarith
  have hle : B⁻¹.det * N.det ≤ 1 := by
    by_contra hlt
    replace hlt := not_le.1 hlt
    have := Real.one_lt_rpow hlt (by positivity : (0 : ℝ) < 1 / n)
    linarith
  rw [det_nonsing_inv, Ring.inverse_eq_inv'] at hle
  rwa [inv_mul_le_iff₀ hd, mul_one] at hle

end MongeAmpere.LinearizedHarnack

end
