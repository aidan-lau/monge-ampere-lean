/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Basic.Determinant.MixedDiscriminant
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.Analysis.Matrix.Normed

/-!
# Binomial expansion of the determinant and the second-order residual

The binomial expansion of `det(M + X)` and the second-order residual of the determinant.

* `det_add_eq_sum_choose_mixedDiscriminant`:
  `det(M + X) = ∑_{k=0}^d binom(d,k) D(X^{[k]}, M^{[d-k]})`, with `X^{[k]}, M^{[d-k]}` encoded,
  as in `MixedDiscriminant.lean`, by `fun a : Fin d => if (a : ℕ) < k then X else M`.
* `natCast_mul_mixedDiscriminant_eq_cof`: `d D(X, M^{[d-1]}) = cof M : X`, where
  `cof M = (adj M)ᵀ` and `A : B = ∑ i j, A i j * B i j`.
* `abs_mixedDiscriminant_le`: `|D(X_1,…,X_d)| ≤ d^{2d} ∏ c_a` when every entry of `X_a` is
  bounded by `c_a`.
* `abs_residual_le`, `abs_residual_le_norm`: the second-order residual bound,
  `|det(W+B+E) - det W - cof W : (B+E)| ≤ C(d) (|W|+|B|+|E|)^{d-2} (|B|+|E|)²` with the explicit
  constant `C(d) = 2^d d^{2d}`. The first form takes entrywise bounds `w, b, e` (so it applies to
  any matrix norm, which dominates the entries up to a constant depending only on `d`); the second
  uses the entrywise sup norm `‖A‖ = max_{i,j} |A i j|` of the scoped instance
  `Matrix.Norms.Elementwise`. Symmetry of `W, B, E` and `d ≥ 2` are not needed (for `d < 2` the
  residual vanishes and the bound reads `0 ≤ (b+e)²`).
* `residual_fin_two`: for `d = 2` the residual is `det(B+E)`.

Proof of the expansion: `det(M+X) = D((X+M)^{[d]})`; multilinearity expands it over subsets
`S ⊆ Fin d` (`MultilinearMap.map_add_univ`), symmetry moves `S` to `{a < #S}`, and there are
`binom(d,k)` subsets of size `k`. The identity `d D(X, M^{[d-1]}) = cof M : X` compares the
derivative of `s ↦ D((M+sX)^{[d]}) = det(M+sX)` at `0` with Jacobi's formula. The residual is the
part `k ≥ 2` of the expansion with `Y = B + E`, and each term is bounded by
`d^{2d} |Y|^k |W|^{d-k} ≤ d^{2d} (|W|+|Y|)^{d-2} |Y|²`. (The graph records a route through
Taylor's formula with integral remainder; the expansion route used here is equivalent and avoids
second derivatives.)
-/

public section

open Matrix Finset Equiv

namespace MongeAmpere

variable {d : ℕ}

/-- Symmetry of `D` moves the slots of a piecewise argument to an initial segment. -/
theorem mixedDiscriminant_piecewise (X Y : Matrix (Fin d) (Fin d) ℝ) (S : Finset (Fin d)) :
    mixedDiscriminant (S.piecewise (fun _ => X) (fun _ => Y))
      = mixedDiscriminant (fun a : Fin d => if (a : ℕ) < S.card then X else Y) := by
  obtain ⟨π, hπ⟩ := exists_perm_mem_iff_lt S
  rw [← mixedDiscriminant_comp_perm _ π]
  congr 1
  funext m
  by_cases hm : (m : ℕ) < S.card
  · simp [Finset.piecewise, (hπ m).mpr hm, hm]
  · simp [Finset.piecewise, mt (hπ m).mp hm, hm]

/-- **Binomial expansion of the determinant** (first identity):
`det(M + X) = ∑_{k=0}^d binom(d,k) D(X^{[k]}, M^{[d-k]})`. -/
theorem det_add_eq_sum_choose_mixedDiscriminant (M X : Matrix (Fin d) (Fin d) ℝ) :
    (M + X).det = ∑ k ∈ range (d + 1), (d.choose k : ℝ) *
      mixedDiscriminant (fun a : Fin d => if (a : ℕ) < k then X else M) := by
  rw [← mixedDiscriminant_const]
  have hsum : (fun _ : Fin d => M + X) = (fun _ => X) + (fun _ => M) := by
    funext a
    simp [add_comm]
  let F : MultilinearMap (RingHom.id ℝ) (fun _ : Fin d => Matrix (Fin d) (Fin d) ℝ) ℝ :=
    { toFun := mixedDiscriminant
      map_update_add' := by
        intro inst Z a Y₁ Y₂
        obtain rfl : inst = instDecidableEqFin d := Subsingleton.elim _ _
        simpa using mixedDiscriminant_update_smul_add Z a 1 Y₁ Y₂
      map_update_smul' := by
        intro inst Z a c Y₁
        obtain rfl : inst = instDecidableEqFin d := Subsingleton.elim _ _
        have h0 := mixedDiscriminant_update_smul_add Z a 1 0 0
        simp only [smul_zero, add_zero, one_mul, left_eq_add] at h0
        simpa [h0] using mixedDiscriminant_update_smul_add Z a c Y₁ 0 }
  change F _ = _
  rw [hsum, MultilinearMap.map_add_univ]
  change ∑ S : Finset (Fin d), mixedDiscriminant (S.piecewise (fun _ => X) (fun _ => M)) = _
  simp only [mixedDiscriminant_piecewise]
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card
    (fun k => mixedDiscriminant (fun a : Fin d => if (a : ℕ) < k then X else M)), card_univ,
    Fintype.card_fin]
  refine sum_congr rfl fun k _ => ?_
  rw [nsmul_eq_mul]

/-- **First variation of the determinant** (second identity):
`d D(X, M^{[d-1]}) = cof M : X = ∑ i j, (adj M)ᵀ i j * X i j`. -/
theorem natCast_mul_mixedDiscriminant_eq_cof (M X : Matrix (Fin d) (Fin d) ℝ) :
    (d : ℝ) * mixedDiscriminant (fun a : Fin d => if (a : ℕ) < 1 then X else M)
      = ∑ i, ∑ j, M.adjugateᵀ i j * X i j := by
  cases d with
  | zero => simp
  | succ n =>
    have hcons : (fun a : Fin (n + 1) => if (a : ℕ) < 1 then X else M)
        = (Fin.cons X (fun _ => M) : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
      funext a
      refine Fin.cases ?_ (fun b => ?_) a
      · simp
      · simp
    have h1 := hasDerivAt_mixedDiscriminant_const_add M X
    simp only [mixedDiscriminant_update_const, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mixedDiscriminant_const] at h1
    have h2 := hasDerivAt_det (A := fun s : ℝ => M + s • X) (A' := X) (x := 0) fun i j => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (X i j)).const_add (M i j)
    have h := h1.unique h2
    simp only [zero_smul, add_zero] at h
    rw [hcons, ← h]

/-- Entrywise bound for the mixed discriminant: if `|(X_a)_{ij}| ≤ c_a` for all `a, i, j`, then
`|D(X_1,…,X_d)| ≤ d^{2d} ∏_a c_a`. -/
theorem abs_mixedDiscriminant_le (X : Fin d → Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ)
    (hc : ∀ a i j, |X a i j| ≤ c a) :
    |mixedDiscriminant X| ≤ (d : ℝ) ^ (2 * d) * ∏ a, c a := by
  have hc0 : 0 ≤ ∏ a, c a := prod_nonneg fun a _ => (abs_nonneg _).trans (hc a a a)
  have hg : ∀ i j : Fin d → Fin d, |genDelta i j| ≤ d.factorial := by
    intro i j
    have := Matrix.det_le (abv := AbsoluteValue.abs)
      (A := Matrix.of fun a b => if i a = j b then (1 : ℝ) else 0) (x := 1)
      (fun a b => by by_cases h : i a = j b <;> simp [h])
    simpa [genDelta] using this
  have hfac : (0 : ℝ) < d.factorial := by positivity
  rw [mixedDiscriminant, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / d.factorial)]
  calc 1 / (d.factorial : ℝ) * |∑ i : Fin d → Fin d, ∑ j : Fin d → Fin d,
        genDelta i j * ∏ a, X a (i a) (j a)|
      ≤ 1 / (d.factorial : ℝ) * ∑ _i : Fin d → Fin d, ∑ _j : Fin d → Fin d,
          ((d.factorial : ℝ) * ∏ a, c a) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
        rw [abs_mul, abs_prod]
        exact mul_le_mul (hg i j)
          (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun a _ => hc a _ _) (by positivity)
          (by positivity)
    _ = (d : ℝ) ^ (2 * d) * ∏ a, c a := by
        simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
        ring

/-- `∏_a (if a < k then y else w) = y^k w^{d-k}` for `k ≤ d`. -/
theorem prod_ite_lt_eq (y w : ℝ) {k : ℕ} (hk : k ≤ d) :
    ∏ a : Fin d, (if (a : ℕ) < k then y else w) = y ^ k * w ^ (d - k) := by
  rw [prod_ite, prod_const, prod_const]
  have h1 : (univ.filter fun a : Fin d => (a : ℕ) < k).card = k := by
    rw [Fin.card_filter_val_lt]
    omega
  have h2 : (univ.filter fun a : Fin d => ¬ (a : ℕ) < k).card = d - k := by
    rw [filter_not, card_sdiff_of_subset (filter_subset _ _), h1, card_univ, Fintype.card_fin]
  rw [h1, h2]

/-- The terms `k ≥ 2` of the expansion: with `f k = binom(d,k) D(Y^{[k]}, W^{[d-k]})`,
`det(W+Y) - det W - cof W : Y = ∑_{k<d} f (k+2)`. -/
theorem det_add_sub_det_sub_cof_eq_sum (W Y : Matrix (Fin d) (Fin d) ℝ) :
    (W + Y).det - W.det - ∑ i, ∑ j, W.adjugateᵀ i j * Y i j
      = ∑ k ∈ range d, (d.choose (k + 2) : ℝ) *
          mixedDiscriminant (fun a : Fin d => if (a : ℕ) < k + 2 then Y else W) := by
  rw [det_add_eq_sum_choose_mixedDiscriminant, ← natCast_mul_mixedDiscriminant_eq_cof,
    ← add_zero (∑ k ∈ range (d + 1), _),
    show (0 : ℝ) = (d.choose (d + 1) : ℝ) *
      mixedDiscriminant (fun a : Fin d => if (a : ℕ) < d + 1 then Y else W) by
        rw [Nat.choose_succ_self]; simp,
    ← sum_range_succ, sum_range_succ', sum_range_succ']
  have h0 : mixedDiscriminant (fun a : Fin d => if (a : ℕ) < 0 then Y else W) = W.det := by
    simp [mixedDiscriminant_const]
  simp only [h0, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul, zero_add]
  ring

/-- **The second-order residual of the determinant**, entrywise form: if every
entry of `W`, `B`, `E` is bounded in absolute value by `w`, `b`, `e` respectively, then
`|det(W+B+E) - det W - cof W : (B+E)| ≤ 2^d d^{2d} (w+b+e)^{d-2} (b+e)²`. -/
theorem abs_residual_le (W B E : Matrix (Fin d) (Fin d) ℝ) {w b e : ℝ}
    (hW : ∀ i j, |W i j| ≤ w) (hB : ∀ i j, |B i j| ≤ b) (hE : ∀ i j, |E i j| ≤ e) :
    |(W + B + E).det - W.det - ∑ i, ∑ j, W.adjugateᵀ i j * (B + E) i j|
      ≤ 2 ^ d * (d : ℝ) ^ (2 * d) * (w + b + e) ^ (d - 2) * (b + e) ^ 2 := by
  set Y := B + E
  set y := b + e
  have hY : ∀ i j, |Y i j| ≤ y := fun i j =>
    (abs_add_le _ _).trans (add_le_add (hB i j) (hE i j))
  rw [add_assoc, det_add_sub_det_sub_cof_eq_sum, add_assoc]
  have hterm : ∀ k ∈ range d, |(d.choose (k + 2) : ℝ) *
      mixedDiscriminant (fun a : Fin d => if (a : ℕ) < k + 2 then Y else W)|
        ≤ (d.choose (k + 2) : ℝ) * ((d : ℝ) ^ (2 * d) * (w + y) ^ (d - 2) * y ^ 2) := by
    intro k _
    rw [abs_mul, Nat.abs_cast]
    by_cases hk : k + 2 ≤ d
    · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hd : 0 < d := by omega
      have hw0 : 0 ≤ w := (abs_nonneg _).trans (hW ⟨0, hd⟩ ⟨0, hd⟩)
      have hy0 : 0 ≤ y := (abs_nonneg _).trans (hY ⟨0, hd⟩ ⟨0, hd⟩)
      refine (abs_mixedDiscriminant_le _ (fun a : Fin d => if (a : ℕ) < k + 2 then y else w)
        fun a i j => ?_).trans ?_
      · by_cases ha : (a : ℕ) < k + 2 <;> simp [ha, hW, hY]
      rw [prod_ite_lt_eq y w hk, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsplit : d - 2 = k + (d - (k + 2)) := by omega
      rw [hsplit, pow_add, pow_add]
      have h1 : y ^ k ≤ (w + y) ^ k := pow_le_pow_left₀ hy0 (by linarith) k
      have h2 : w ^ (d - (k + 2)) ≤ (w + y) ^ (d - (k + 2)) :=
        pow_le_pow_left₀ hw0 (by linarith) _
      calc y ^ k * y ^ 2 * w ^ (d - (k + 2))
          = y ^ 2 * (y ^ k * w ^ (d - (k + 2))) := by ring
        _ ≤ y ^ 2 * ((w + y) ^ k * (w + y) ^ (d - (k + 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity))
              (by positivity)
        _ = (w + y) ^ k * (w + y) ^ (d - (k + 2)) * y ^ 2 := by ring
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  have hchoose : ∑ k ∈ range d, (d.choose (k + 2) : ℝ) ≤ 2 ^ d := by
    have h := Nat.sum_range_choose d
    rw [← add_zero (∑ k ∈ range (d + 1), d.choose k),
      ← Nat.choose_succ_self d, ← sum_range_succ, sum_range_succ', sum_range_succ'] at h
    simp only [show ∀ k, k + 1 + 1 = k + 2 from fun k => rfl] at h
    have : ∑ k ∈ range d, d.choose (k + 2) ≤ 2 ^ d := by omega
    exact_mod_cast this
  calc |∑ k ∈ range d, (d.choose (k + 2) : ℝ) *
        mixedDiscriminant (fun a : Fin d => if (a : ℕ) < k + 2 then Y else W)|
      ≤ ∑ k ∈ range d, (d.choose (k + 2) : ℝ) *
          ((d : ℝ) ^ (2 * d) * (w + y) ^ (d - 2) * y ^ 2) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)
    _ = (∑ k ∈ range d, (d.choose (k + 2) : ℝ)) *
          ((d : ℝ) ^ (2 * d) * (w + y) ^ (d - 2) * y ^ 2) := by rw [sum_mul]
    _ ≤ 2 ^ d * ((d : ℝ) ^ (2 * d) * (w + y) ^ (d - 2) * y ^ 2) := by
        refine mul_le_mul_of_nonneg_right hchoose ?_
        rcases Nat.eq_zero_or_pos d with hd | hd
        · subst hd
          simp only [pow_zero, Nat.zero_sub]
          positivity
        · have hw0 : 0 ≤ w := (abs_nonneg _).trans (hW ⟨0, hd⟩ ⟨0, hd⟩)
          have hy0 : 0 ≤ y := (abs_nonneg _).trans (hY ⟨0, hd⟩ ⟨0, hd⟩)
          positivity
    _ = 2 ^ d * (d : ℝ) ^ (2 * d) * (w + y) ^ (d - 2) * y ^ 2 := by ring

open scoped Matrix.Norms.Elementwise in
/-- **The second-order residual of the determinant** for the entrywise sup norm
`‖A‖ = max_{i,j} |A i j|` (scoped instance `Matrix.Norms.Elementwise`):
`|det(W+B+E) - det W - cof W : (B+E)| ≤ 2^d d^{2d} (‖W‖+‖B‖+‖E‖)^{d-2} (‖B‖+‖E‖)²`. -/
theorem abs_residual_le_norm (W B E : Matrix (Fin d) (Fin d) ℝ) :
    |(W + B + E).det - W.det - ∑ i, ∑ j, W.adjugateᵀ i j * (B + E) i j|
      ≤ 2 ^ d * (d : ℝ) ^ (2 * d) * (‖W‖ + ‖B‖ + ‖E‖) ^ (d - 2) * (‖B‖ + ‖E‖) ^ 2 :=
  abs_residual_le W B E (fun i j => by simpa using norm_apply_le_norm W (i := i) (j := j))
    (fun i j => by simpa using norm_apply_le_norm B (i := i) (j := j))
    (fun i j => by simpa using norm_apply_le_norm E (i := i) (j := j))

/-- The residual for `d = 2`: `det(W+B+E) - det W - cof W : (B+E) = det(B+E)`. -/
theorem residual_fin_two (W B E : Matrix (Fin 2) (Fin 2) ℝ) :
    (W + B + E).det - W.det - ∑ i, ∑ j, W.adjugateᵀ i j * (B + E) i j = (B + E).det := by
  simp [det_fin_two, adjugate_fin_two, Fin.sum_univ_two]
  ring

end MongeAmpere
