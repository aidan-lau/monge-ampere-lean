/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Basic.Determinant.Expansion
public import Mathlib.Data.Matrix.Basis

/-!
# Derivatives of the determinant (Levi-Civita formula)

The `m`-th derivative of `det` at `B` in the directions `H_1, …, H_m` is
`D^m det(B)[H_1,…,H_m] = d!/(d-m)! D(H_1,…,H_m,B^{[d-m]})` for `m ≤ d` and `0` for `m > d`
(`detDeriv`, `detDeriv_of_le`, `detDeriv_eq_zero_of_lt`), with `D` the mixed discriminant; the
partial derivative `∂^m det / ∂b_{i_1j_1}⋯∂b_{i_mj_m}` is its value at the unit
matrices `E_{i_aj_a}` (`detPartial`). Derivatives are characterized one order at a time, along
lines (no norm on matrices needed) and as Fréchet derivatives:

* `hasDerivAt_detDeriv`: for every `m`, `d/ds D^m det(B + sK)[H] = D^{m+1} det(B + sK)[H, K]`;
* `hasFDerivAt_detDeriv`, `fderiv_detDeriv_apply`, `detDeriv_snoc_eq_sum`: the same as Fréchet
  derivatives (entrywise sup norm, scoped instance `Matrix.Norms.Elementwise`), with the
  coordinate form; `hasFDerivAt_adjugate_transpose_apply`, `fderiv_adjugate_transpose_apply`:
  `D cof(B)_ij [K] = ∑_{k,l} ∂² det(B)/∂b_ij ∂b_kl K_kl` (chain rule for `x ↦ cof(B(x))`);
* `detDeriv_zero`, `detDeriv_one`: `D^0 det(B) = det B`, `D^1 det(B)[K] = cof B : K` (Jacobi);
* `hasDerivAt_detDeriv_self`: `D^d det(B)[H]` does not depend on `B`;
* `hasDerivAt_adjugate_transpose`: `∂_{b_kl} cof(B)_ij = ∂² det/∂b_ij ∂b_kl`;
* `detPartial_eq_sum` (`m ≤ d`): the Levi-Civita formula
  `∂^m det/∂b_{i_1j_1}⋯∂b_{i_mj_m}
    = (1/(d-m)!) ε_{i_1⋯i_d} ε_{j_1⋯j_d} b_{i_{m+1}j_{m+1}}⋯b_{i_dj_d}`,
  with `ε_{i} ε_{j} = δ^{i}_{j} = genDelta i j` (`genDelta_eq_leviCivita_mul`), summed over the
  completions `i', j' : Fin d → Fin d` of `i, j`;
* `detPartial_comp_swap_left`, `detPartial_comp_swap_right`: antisymmetry in the row indices and
  in the column indices;
* `abs_detPartial_le`: `|∂^m det(B)| ≤ d^{2d} |B|^{d-m}`, with `|B|` any bound for the entries.

The Levi-Civita formula is the route to the antisymmetry and the bound.
-/

public section

open Matrix Finset Equiv

namespace MongeAmpere

variable {d : ℕ}

/-- The `m`-th derivative of the determinant at `B` in the directions `H_1,…,H_m`:
`D^m det(B)[H_1,…,H_m] = d!/(d-m)! D(H_1,…,H_m,B^{[d-m]})` for `m ≤ d`, and `0` for `m > d`
(derivatives of order `> d` of the degree-`d` polynomial `det` vanish). -/
@[expose] noncomputable def detDeriv (m : ℕ) (B : Matrix (Fin d) (Fin d) ℝ)
    (H : Fin m → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  if m ≤ d then
    ((d.factorial : ℝ) / (d - m).factorial) *
      mixedDiscriminant (fun a : Fin d => if h : (a : ℕ) < m then H ⟨a, h⟩ else B)
  else 0

/-- `detDeriv` for `m ≤ d`. -/
theorem detDeriv_of_le {m : ℕ} (hm : m ≤ d) (B : Matrix (Fin d) (Fin d) ℝ)
    (H : Fin m → Matrix (Fin d) (Fin d) ℝ) :
    detDeriv m B H = ((d.factorial : ℝ) / (d - m).factorial) *
      mixedDiscriminant (fun a : Fin d => if h : (a : ℕ) < m then H ⟨a, h⟩ else B) :=
  ite_eq_left hm

/-- Derivatives of `det` of order `m > d` vanish. -/
theorem detDeriv_eq_zero_of_lt {m : ℕ} (hm : d < m) (B : Matrix (Fin d) (Fin d) ℝ)
    (H : Fin m → Matrix (Fin d) (Fin d) ℝ) : detDeriv m B H = 0 :=
  ite_eq_right (by omega)

/-- The partial derivative `∂^m det(B) / ∂b_{i_1j_1}⋯∂b_{i_mj_m}`: the `m`-th derivative in the
directions of the unit matrices `E_{i_aj_a}`. -/
@[expose] noncomputable def detPartial (m : ℕ) (B : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin m → Fin d) : ℝ :=
  detDeriv m B (fun a => Matrix.single (i a) (j a) 1)

/-- Derivative of `D` along a line `s ↦ (A_a + s K_a)_a`. -/
theorem hasDerivAt_mixedDiscriminant_add_smul (A K : Fin d → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => mixedDiscriminant (fun a => A a + s • K a))
      (∑ a, mixedDiscriminant (Function.update (fun b => A b + t • K b) a (K a))) t := by
  unfold mixedDiscriminant
  have hp : ∀ i j : Fin d → Fin d,
      HasDerivAt (fun s : ℝ => genDelta i j * ∏ a, (A a + s • K a) (i a) (j a))
        (genDelta i j * ∑ a, (∏ b ∈ univ.erase a, (A b + t • K b) (i b) (j b)) *
          K a (i a) (j a)) t := by
    intro i j
    have h := HasDerivAt.fun_finsetProd (u := univ) (x := t)
      (f := fun a s => (A a + s • K a) (i a) (j a)) (f' := fun a => K a (i a) (j a))
      (fun a _ => by
        simpa using ((hasDerivAt_id t).mul_const (K a (i a) (j a))).const_add (A a (i a) (j a)))
    simpa using h.const_mul (genDelta i j)
  have hs := (HasDerivAt.fun_sum (u := univ) fun i _ =>
    HasDerivAt.fun_sum (u := univ) fun j _ => hp i j).const_mul (1 / (d.factorial : ℝ))
  convert hs using 1
  simp only [prod_update_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
  ring

/-- `D` vanishes when one argument is `0`. -/
theorem mixedDiscriminant_update_zero (X : Fin d → Matrix (Fin d) (Fin d) ℝ) (a : Fin d) :
    mixedDiscriminant (Function.update X a 0) = 0 := by
  have h := mixedDiscriminant_update_smul_add X a 1 0 0
  simp only [smul_zero, add_zero, one_mul] at h
  linarith

/-- `Fin.snoc H K` evaluated at `⟨b, hb⟩`, as a `dite`. -/
theorem fin_snoc_mk {m : ℕ} (H : Fin m → Matrix (Fin d) (Fin d) ℝ) (K : Matrix (Fin d) (Fin d) ℝ)
    (b : ℕ) (hb : b < m + 1) :
    (Fin.snoc H K : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ) ⟨b, hb⟩
      = if h : b < m then H ⟨b, h⟩ else K := by
  by_cases h : b < m
  · simp [Fin.snoc, h]
  · simp [Fin.snoc, h]

/-- Symmetry of `D`: the new direction can be moved from slot `a ≥ m` to slot `m`. -/
theorem mixedDiscriminant_update_eq_snoc {m : ℕ} (hm : m < d) (B K : Matrix (Fin d) (Fin d) ℝ)
    (H : Fin m → Matrix (Fin d) (Fin d) ℝ) (a : Fin d) (ha : m ≤ (a : ℕ)) :
    mixedDiscriminant (Function.update
        (fun b : Fin d => if h : (b : ℕ) < m then H ⟨b, h⟩ else B) a K)
      = mixedDiscriminant (fun b : Fin d => if h : (b : ℕ) < m + 1 then
          (Fin.snoc H K : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ) ⟨b, h⟩ else B) := by
  set m' : Fin d := ⟨m, hm⟩
  rw [← mixedDiscriminant_comp_perm _ (Equiv.swap a m')]
  congr 1
  funext b
  by_cases hbm : b = m'
  · subst hbm
    simp [m', Function.update, fin_snoc_mk]
  by_cases hba : b = a
  · subst hba
    have hne : m' ≠ b := Ne.symm hbm
    have hlt : ¬ (b : ℕ) < m + 1 := by
      intro h
      exact hbm (Fin.ext (by simp [m']; omega))
    simp [Function.update, hne, hlt, m']
  · rw [Equiv.swap_apply_of_ne_of_ne hba hbm]
    simp only [Function.update, hba, dite_false]
    by_cases hb : (b : ℕ) < m
    · simp [hb, show (b : ℕ) < m + 1 by omega, fin_snoc_mk]
    · have hb' : ¬ (b : ℕ) < m + 1 := by
        intro h
        exact hbm (Fin.ext (by simp [m']; omega))
      simp [hb, hb']

/-- `hasDerivAt_detDeriv` in the main case `m < d`. -/
theorem hasDerivAt_detDeriv_of_lt {m : ℕ} (hm : m < d) (B K : Matrix (Fin d) (Fin d) ℝ)
    (H : Fin m → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => detDeriv m (B + s • K) H)
      (detDeriv (m + 1) (B + t • K) (Fin.snoc H K)) t := by
  let A : Fin d → Matrix (Fin d) (Fin d) ℝ := fun a => if h : (a : ℕ) < m then H ⟨a, h⟩ else B
  let K' : Fin d → Matrix (Fin d) (Fin d) ℝ := fun a => if (a : ℕ) < m then 0 else K
  have hfun : (fun s : ℝ => detDeriv m (B + s • K) H)
      = fun s => ((d.factorial : ℝ) / (d - m).factorial) *
          mixedDiscriminant (fun a => A a + s • K' a) := by
    funext s
    rw [detDeriv_of_le hm.le]
    congr 2
    funext a
    by_cases h : (a : ℕ) < m <;> simp [A, K', h]
  have hXt : (fun b => A b + t • K' b)
      = fun b : Fin d => if h : (b : ℕ) < m then H ⟨b, h⟩ else B + t • K := by
    funext b
    by_cases h : (b : ℕ) < m <;> simp [A, K', h]
  rw [hfun]
  refine ((hasDerivAt_mixedDiscriminant_add_smul A K' t).const_mul _).congr_deriv ?_
  rw [hXt]
  have hterm : ∀ a : Fin d, mixedDiscriminant (Function.update
      (fun b : Fin d => if h : (b : ℕ) < m then H ⟨b, h⟩ else B + t • K) a (K' a))
        = if (a : ℕ) < m then 0 else mixedDiscriminant (fun b : Fin d => if h : (b : ℕ) < m + 1
          then (Fin.snoc H K : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ) ⟨b, h⟩
          else B + t • K) := by
    intro a
    by_cases ha : (a : ℕ) < m
    · simp only [K', ha, ite_true]
      exact mixedDiscriminant_update_zero _ a
    · simp only [K', ha, ite_false]
      exact mixedDiscriminant_update_eq_snoc hm (B + t • K) K H a (by omega)
  simp only [hterm]
  rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
  have hcard : (univ.filter fun a : Fin d => ¬ (a : ℕ) < m).card = d - m := by
    rw [filter_not, card_sdiff_of_subset (filter_subset _ _), Fin.card_filter_val_lt, card_univ,
      Fintype.card_fin]
    omega
  rw [hcard, detDeriv_of_le (by omega : m + 1 ≤ d), ← mul_assoc]
  congr 1
  have hdm : d - m = (d - (m + 1)) + 1 := by omega
  rw [hdm, Nat.factorial_succ]
  push_cast
  have : ((d - (m + 1)).factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- `D^0 det(B) = det B`. -/
theorem detDeriv_zero (B : Matrix (Fin d) (Fin d) ℝ) (H : Fin 0 → Matrix (Fin d) (Fin d) ℝ) :
    detDeriv 0 B H = B.det := by
  have : (d.factorial : ℝ) ≠ 0 := by positivity
  simp [detDeriv_of_le (Nat.zero_le d), mixedDiscriminant_const, this]

/-- `D^1 det(B)[K] = cof B : K` (Jacobi's formula). -/
theorem detDeriv_one (B K : Matrix (Fin d) (Fin d) ℝ) :
    detDeriv 1 B (fun _ => K) = ∑ i, ∑ j, B.adjugateᵀ i j * K i j := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    rw [detDeriv_eq_zero_of_lt zero_lt_one]
    simp
  rw [← natCast_mul_mixedDiscriminant_eq_cof, detDeriv_of_le hd]
  have hfac : (d.factorial : ℝ) / (d - 1).factorial = d := by
    rw [← Nat.mul_factorial_pred (Nat.pos_iff_ne_zero.mp hd)]
    push_cast
    have : ((d - 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hfac]
  congr 2

/-- `D^d det(B)[H]` does not depend on `B`. -/
theorem hasDerivAt_detDeriv_self (B K : Matrix (Fin d) (Fin d) ℝ)
    (H : Fin d → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => detDeriv d (B + s • K) H) 0 t := by
  have h : (fun s : ℝ => detDeriv d (B + s • K) H) = fun _ => detDeriv d B H := by
    funext s
    rw [detDeriv_of_le le_rfl, detDeriv_of_le le_rfl]
    congr 2
    funext a
    simp [a.isLt]
  rw [h]
  exact hasDerivAt_const t _

/-- **Derivative of `D^m det` along a line**, for every `m`:
`d/ds D^m det(B + sK)[H_1,…,H_m] = D^{m+1} det(B + sK)[H_1,…,H_m,K]` (both sides vanish for
`m > d`, and the right side vanishes for `m = d`). -/
theorem hasDerivAt_detDeriv {m : ℕ} (B K : Matrix (Fin d) (Fin d) ℝ)
    (H : Fin m → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => detDeriv m (B + s • K) H)
      (detDeriv (m + 1) (B + t • K) (Fin.snoc H K)) t := by
  rcases lt_trichotomy m d with hm | hm | hm
  · exact hasDerivAt_detDeriv_of_lt hm B K H t
  · subst hm
    rw [detDeriv_eq_zero_of_lt (Nat.lt_succ_self _)]
    exact hasDerivAt_detDeriv_self B K H t
  · rw [detDeriv_eq_zero_of_lt (by omega)]
    have h : (fun s : ℝ => detDeriv m (B + s • K) H) = fun _ => 0 := by
      funext s
      exact detDeriv_eq_zero_of_lt hm _ _
    rw [h]
    exact hasDerivAt_const t _

/-- `cof(C)_ij = D^1 det(C)[E_ij]`. -/
theorem adjugate_transpose_apply_eq_detDeriv (C : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    C.adjugateᵀ i j = detDeriv 1 C (fun _ => Matrix.single i j 1) := by
  rw [detDeriv_one]
  simp [Matrix.single, Matrix.of_apply, ite_and]

/-- `∂_{b_kl} cof(B)_ij = ∂² det / ∂b_ij ∂b_kl` (`cof B = (adj B)ᵀ`). -/
theorem hasDerivAt_adjugate_transpose (B : Matrix (Fin d) (Fin d) ℝ)
    (i j k l : Fin d) :
    HasDerivAt (fun s : ℝ => (B + s • Matrix.single k l (1 : ℝ)).adjugateᵀ i j)
      (detPartial 2 B ![i, k] ![j, l]) 0 := by
  simp_rw [adjugate_transpose_apply_eq_detDeriv]
  have h := hasDerivAt_detDeriv (m := 1) B (Matrix.single k l 1)
    (fun _ => Matrix.single i j 1) 0
  simp only [zero_smul, add_zero] at h
  convert h using 1
  change detDeriv 2 B _ = detDeriv 2 B _
  congr 1
  funext a
  fin_cases a <;> rfl

/-- The Levi-Civita symbol `ε_{i_1⋯i_d} = det [δ_{i_a b}]_{a,b}`. -/
@[expose] noncomputable def leviCivita (i : Fin d → Fin d) : ℝ :=
  Matrix.det (Matrix.of fun a b => if i a = b then (1 : ℝ) else 0)

/-- `ε_i = δ^{i}_{1⋯d}`. -/
theorem leviCivita_eq_genDelta (i : Fin d → Fin d) : leviCivita i = genDelta i id := rfl

/-- Permuting the upper indices of `δ^{i}_{j}` multiplies it by the sign. -/
theorem genDelta_comp_perm_left (i j : Fin d → Fin d) (σ : Perm (Fin d)) :
    genDelta (i ∘ σ) j = (Perm.sign σ : ℝ) * genDelta i j := by
  unfold genDelta
  rw [← det_permute]
  rfl

/-- `δ^{i}_{j} = ε_i ε_j` and `|δ^{i}_{j}| ≤ 1`. -/
theorem genDelta_perm_cases (i j : Fin d → Fin d) :
    genDelta i j = leviCivita i * leviCivita j ∧ |genDelta i j| ≤ 1 := by
  by_cases hi : Function.Injective i
  · by_cases hj : Function.Injective j
    · set σ := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
      set τ := Equiv.ofBijective j (Finite.injective_iff_bijective.mp hj)
      have hσ : i = ⇑σ := rfl
      have hτ : j = ⇑τ := rfl
      have hl : ∀ π : Perm (Fin d), leviCivita π = Perm.sign π := by
        intro π
        have := genDelta_perm π 1
        simp only [Perm.sign_one, Units.val_one, Int.cast_one, mul_one] at this
        exact this
      rw [hσ, hτ, genDelta_perm, hl, hl]
      refine ⟨rfl, ?_⟩
      rcases Int.units_eq_one_or (Perm.sign σ) with h1 | h1 <;>
        rcases Int.units_eq_one_or (Perm.sign τ) with h2 | h2 <;> simp [h1, h2]
    · rw [genDelta_eq_zero_of_not_injective_right i hj, leviCivita_eq_genDelta j,
        genDelta_eq_zero_of_not_injective_left hj]
      simp
  · rw [genDelta_eq_zero_of_not_injective_left hi, leviCivita_eq_genDelta i,
      genDelta_eq_zero_of_not_injective_left hi]
    simp

/-- `δ^{i_1⋯i_d}_{j_1⋯j_d} = ε_{i_1⋯i_d} ε_{j_1⋯j_d}`. -/
theorem genDelta_eq_leviCivita_mul (i j : Fin d → Fin d) :
    genDelta i j = leviCivita i * leviCivita j :=
  (genDelta_perm_cases i j).1

/-- `|δ^{i}_{j}| ≤ 1`. -/
theorem abs_genDelta_le_one (i j : Fin d → Fin d) : |genDelta i j| ≤ 1 :=
  (genDelta_perm_cases i j).2

/-- **Levi-Civita formula**:
`∂^m det(B)/∂b_{i_1j_1}⋯∂b_{i_mj_m}
  = (1/(d-m)!) ∑ ε_{i_1⋯i_mi_{m+1}⋯i_d} ε_{j_1⋯j_mj_{m+1}⋯j_d} b_{i_{m+1}j_{m+1}}⋯b_{i_dj_d}`,
the sum running over the completions `i', j' : Fin d → Fin d` of `i, j`, and
`ε_{i'} ε_{j'} = genDelta i' j'` (`genDelta_eq_leviCivita_mul`). -/
theorem detPartial_eq_sum {m : ℕ} (hm : m ≤ d) (B : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin m → Fin d) :
    detPartial m B i j = (1 / ((d - m).factorial : ℝ)) *
      ∑ i' : Fin d → Fin d, ∑ j' : Fin d → Fin d,
        if (∀ a : Fin d, ∀ h : (a : ℕ) < m, i' a = i ⟨a, h⟩ ∧ j' a = j ⟨a, h⟩) then
          genDelta i' j' * ∏ a ∈ univ.filter (fun a : Fin d => m ≤ (a : ℕ)), B (i' a) (j' a)
        else 0 := by
  unfold detPartial
  rw [detDeriv_of_le hm]
  unfold mixedDiscriminant
  rw [← mul_assoc]
  have hf : (d.factorial : ℝ) ≠ 0 := by positivity
  have hf' : ((d - m).factorial : ℝ) ≠ 0 := by positivity
  congr 1
  · field_simp
  refine sum_congr rfl fun i' _ => sum_congr rfl fun j' _ => ?_
  split_ifs with hc
  · congr 1
    rw [prod_filter]
    refine prod_congr rfl fun a _ => ?_
    by_cases ha : (a : ℕ) < m
    · obtain ⟨h1, h2⟩ := hc a ha
      simp [ha, Matrix.single, h1, h2, show ¬ m ≤ (a : ℕ) by omega]
    · simp [ha, show m ≤ (a : ℕ) by omega]
  · simp only [not_forall, not_and] at hc
    obtain ⟨a, ha, hne⟩ := hc
    rw [prod_eq_zero (mem_univ a), mul_zero]
    simp only [ha, ↓reduceDIte]
    change Matrix.single (i ⟨a, ha⟩) (j ⟨a, ha⟩) (1 : ℝ) (i' a) (j' a) = 0
    rw [Matrix.single_apply_of_ne]
    rintro ⟨h1, h2⟩
    exact hne h1.symm h2.symm

/-- **Antisymmetry in the row indices**: for `a ≠ b`, exchanging `i_a` and `i_b` changes the
sign of `∂^m det(B)/∂b_{i_1j_1}⋯∂b_{i_mj_m}`. -/
theorem detPartial_comp_swap_left {m : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin m → Fin d) {a b : Fin m} (hab : a ≠ b) :
    detPartial m B (i ∘ Equiv.swap a b) j = -detPartial m B i j := by
  rcases lt_or_ge d m with hm | hm
  · simp only [detPartial, detDeriv_eq_zero_of_lt hm, neg_zero]
  rw [detPartial_eq_sum hm, detPartial_eq_sum hm, ← mul_neg, ← sum_neg_distrib]
  congr 1
  have hinj : Function.Injective (Fin.castLE hm) := Fin.castLE_injective hm
  set σ : Perm (Fin d) := Equiv.swap (Fin.castLE hm a) (Fin.castLE hm b) with hσdef
  have hσ : ∀ x : Fin m, σ (Fin.castLE hm x) = Fin.castLE hm (Equiv.swap a b x) := fun x =>
    hinj.swap_apply a b x
  have hσfix : ∀ c : Fin d, m ≤ (c : ℕ) → σ c = c := by
    intro c hc
    refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;> intro h <;>
      · have := congrArg Fin.val h
        simp only [Fin.val_castLE] at this
        omega
  have hsign : Perm.sign σ = -1 := Perm.sign_swap (hinj.ne hab)
  have hσσ : ∀ c, σ (σ c) = c := fun c => Equiv.swap_apply_self _ _ _
  let e : (Fin d → Fin d) ≃ (Fin d → Fin d) :=
    { toFun := fun i' => i' ∘ σ
      invFun := fun i' => i' ∘ σ
      left_inv := fun i' => by funext c; simp [hσσ]
      right_inv := fun i' => by funext c; simp [hσσ] }
  rw [← e.sum_comp]
  refine sum_congr rfl fun i' _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j' _ => ?_
  have hmk : ∀ (c : Fin d) (h : (c : ℕ) < m), Fin.castLE hm ⟨c, h⟩ = c := fun c h => rfl
  have hcond : (∀ c : Fin d, ∀ h : (c : ℕ) < m,
      (e i') c = (i ∘ Equiv.swap a b) ⟨c, h⟩ ∧ j' c = j ⟨c, h⟩)
      ↔ (∀ c : Fin d, ∀ h : (c : ℕ) < m, i' c = i ⟨c, h⟩ ∧ j' c = j ⟨c, h⟩) := by
    simp only [e, Equiv.coe_fn_mk, Function.comp_apply]
    constructor
    · intro H c h
      refine ⟨?_, (H c h).2⟩
      set x := Equiv.swap a b ⟨c, h⟩
      have h1 := (H (Fin.castLE hm x) x.isLt).1
      rw [hσ] at h1
      have hx : (⟨(Fin.castLE hm x : ℕ), x.isLt⟩ : Fin m) = x := rfl
      rw [hx, show Equiv.swap a b x = ⟨c, h⟩ from Equiv.swap_apply_self _ _ _, hmk] at h1
      exact h1
    · intro H c h
      refine ⟨?_, (H c h).2⟩
      have h2 := hσ ⟨c, h⟩
      rw [hmk] at h2
      rw [h2]
      exact (H _ (Equiv.swap a b ⟨c, h⟩).isLt).1
  by_cases hc : ∀ c : Fin d, ∀ h : (c : ℕ) < m, i' c = i ⟨c, h⟩ ∧ j' c = j ⟨c, h⟩
  · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]
    have he : e i' = i' ∘ σ := rfl
    rw [he, genDelta_comp_perm_left, hsign]
    have hprod : ∏ c ∈ univ.filter (fun c : Fin d => m ≤ (c : ℕ)), B ((i' ∘ σ) c) (j' c)
        = ∏ c ∈ univ.filter (fun c : Fin d => m ≤ (c : ℕ)), B (i' c) (j' c) :=
      prod_congr rfl fun c hc => by
        rw [Function.comp_apply, hσfix c (mem_filter.mp hc).2]
    rw [hprod]
    push_cast
    ring
  · rw [ite_eq_right (mt hcond.mp hc), ite_eq_right hc, neg_zero]

/-- `∂^m det(Bᵀ)/∂b_{j_1i_1}⋯ = ∂^m det(B)/∂b_{i_1j_1}⋯`. -/
theorem detPartial_transpose (m : ℕ) (B : Matrix (Fin d) (Fin d) ℝ) (i j : Fin m → Fin d) :
    detPartial m Bᵀ j i = detPartial m B i j := by
  rcases lt_or_ge d m with hm | hm
  · simp only [detPartial, detDeriv_eq_zero_of_lt hm]
  rw [detPartial_eq_sum hm, detPartial_eq_sum hm, sum_comm]
  congr 1
  refine sum_congr rfl fun i' _ => sum_congr rfl fun j' _ => ?_
  have hiff : (∀ c : Fin d, ∀ h : (c : ℕ) < m, j' c = j ⟨c, h⟩ ∧ i' c = i ⟨c, h⟩)
      ↔ (∀ c : Fin d, ∀ h : (c : ℕ) < m, i' c = i ⟨c, h⟩ ∧ j' c = j ⟨c, h⟩) :=
    ⟨fun H c h => (H c h).symm, fun H c h => (H c h).symm⟩
  by_cases hc : ∀ c : Fin d, ∀ h : (c : ℕ) < m, i' c = i ⟨c, h⟩ ∧ j' c = j ⟨c, h⟩
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc, genDelta_comm]
    simp only [transpose_apply]
  · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]

/-- **Antisymmetry in the column indices**: for `a ≠ b`, exchanging `j_a` and `j_b` changes the
sign of `∂^m det(B)/∂b_{i_1j_1}⋯∂b_{i_mj_m}`. -/
theorem detPartial_comp_swap_right {m : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin m → Fin d) {a b : Fin m} (hab : a ≠ b) :
    detPartial m B i (j ∘ Equiv.swap a b) = -detPartial m B i j := by
  rw [← detPartial_transpose, detPartial_comp_swap_left Bᵀ j i hab, detPartial_transpose]

/-- **Bound** `|∂^m det(B)/∂b_{i_1j_1}⋯∂b_{i_mj_m}| ≤ d^{2d} |B|^{d-m}`, where `|B|` is any bound
for the entries of `B` (so `C(d) = d^{2d}` for the entrywise sup norm). -/
theorem abs_detPartial_le (m : ℕ) (B : Matrix (Fin d) (Fin d) ℝ) (i j : Fin m → Fin d) {M : ℝ}
    (hB : ∀ p q, |B p q| ≤ M) :
    |detPartial m B i j| ≤ (d : ℝ) ^ (2 * d) * M ^ (d - m) := by
  rcases lt_or_ge d m with hm | hm
  · simp only [detPartial, detDeriv_eq_zero_of_lt hm, abs_zero, Nat.sub_eq_zero_of_le hm.le,
      pow_zero, mul_one]
    positivity
  have hcard : (univ.filter fun a : Fin d => m ≤ (a : ℕ)).card = d - m := by
    have : (univ.filter fun a : Fin d => m ≤ (a : ℕ))
        = univ.filter fun a : Fin d => ¬ (a : ℕ) < m := by
      ext a
      simp
    rw [this, filter_not, card_sdiff_of_subset (filter_subset _ _), Fin.card_filter_val_lt,
      card_univ, Fintype.card_fin]
    omega
  have hM0 : 0 ≤ M ^ (d - m) := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      simp
    · exact pow_nonneg ((abs_nonneg _).trans (hB ⟨0, hd⟩ ⟨0, hd⟩)) _
  have hterm : ∀ i' j' : Fin d → Fin d,
      |(if (∀ a : Fin d, ∀ h : (a : ℕ) < m, i' a = i ⟨a, h⟩ ∧ j' a = j ⟨a, h⟩) then
          genDelta i' j' * ∏ a ∈ univ.filter (fun a : Fin d => m ≤ (a : ℕ)), B (i' a) (j' a)
        else 0)| ≤ M ^ (d - m) := by
    intro i' j'
    split_ifs
    · rw [abs_mul, abs_prod, ← hcard, ← prod_const]
      calc |genDelta i' j'| * ∏ a ∈ univ.filter (fun a : Fin d => m ≤ (a : ℕ)), |B (i' a) (j' a)|
          ≤ 1 * ∏ _a ∈ univ.filter (fun a : Fin d => m ≤ (a : ℕ)), M :=
            mul_le_mul (abs_genDelta_le_one i' j')
              (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun a _ => hB _ _)
              (prod_nonneg fun _ _ => abs_nonneg _) zero_le_one
        _ = ∏ _a ∈ univ.filter (fun a : Fin d => m ≤ (a : ℕ)), M := one_mul _
    · simpa using hM0
  rw [detPartial_eq_sum hm, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (d - m).factorial)]
  have hfac : 1 / ((d - m).factorial : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  calc 1 / ((d - m).factorial : ℝ) * |_|
      ≤ 1 * ∑ _i' : Fin d → Fin d, ∑ _j' : Fin d → Fin d, M ^ (d - m) := by
        refine mul_le_mul hfac ?_ (abs_nonneg _) zero_le_one
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i' _ => ?_)
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j' _ => hterm i' j')
    _ = (d : ℝ) ^ (2 * d) * M ^ (d - m) := by
        simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-! ### Fréchet derivatives

For the chain rule, matrices carry the entrywise sup norm `‖B‖ = max_{i,j} |B i j|` of the scoped
instance `Matrix.Norms.Elementwise` (all norms on `ℝ^{d×d}` are equivalent and give the same
derivatives, but the statements are made for this instance). -/

section Frechet

open scoped Matrix.Norms.Elementwise

/-- `B ↦ D^m det(B)[H]` is differentiable (it is a polynomial in the entries of `B`). -/
theorem differentiable_detDeriv (m : ℕ) (H : Fin m → Matrix (Fin d) (Fin d) ℝ) :
    Differentiable ℝ (fun B : Matrix (Fin d) (Fin d) ℝ => detDeriv m B H) := by
  by_cases hm : m ≤ d
  · simp only [detDeriv_of_le hm, mixedDiscriminant]
    have hs : ∀ (a p q : Fin d), Differentiable ℝ (fun B : Matrix (Fin d) (Fin d) ℝ =>
        (if h : (a : ℕ) < m then H ⟨a, h⟩ else B) p q) := by
      intro a p q
      by_cases h : (a : ℕ) < m
      · simp only [h, ↓reduceDIte]
        fun_prop
      · simp only [h, ↓reduceDIte]
        fun_prop
    fun_prop
  · simp only [detDeriv_eq_zero_of_lt (not_le.mp hm)]
    exact differentiable_const 0

/-- `D(D^m det)(B)[K] = D^{m+1} det(B)[H, K]`. -/
theorem fderiv_detDeriv_apply (m : ℕ) (B K : Matrix (Fin d) (Fin d) ℝ)
    (H : Fin m → Matrix (Fin d) (Fin d) ℝ) :
    fderiv ℝ (fun B => detDeriv m B H) B K = detDeriv (m + 1) B (Fin.snoc H K) := by
  have hl := ((hasDerivAt_id (0 : ℝ)).smul_const K).const_add B
  have hB : HasFDerivAt (fun B => detDeriv m B H) (fderiv ℝ (fun B => detDeriv m B H) B)
      (B + id (0 : ℝ) • K) := by
    rw [id, zero_smul, add_zero]
    exact (differentiable_detDeriv m H B).hasFDerivAt
  have h1 := hB.comp_hasDerivAt (0 : ℝ) hl
  have h2 := hasDerivAt_detDeriv B K H 0
  have h := h1.unique h2
  rw [one_smul, zero_smul, add_zero] at h
  exact h

/-- **Fréchet derivative of `D^m det`**: any continuous linear map `L` with
`L K = D^{m+1} det(B)[H, K]` is the derivative of `B ↦ D^m det(B)[H]` at `B`. -/
theorem hasFDerivAt_detDeriv (m : ℕ) (B : Matrix (Fin d) (Fin d) ℝ)
    (H : Fin m → Matrix (Fin d) (Fin d) ℝ) (L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ)
    (hL : ∀ K, L K = detDeriv (m + 1) B (Fin.snoc H K)) :
    HasFDerivAt (fun B => detDeriv m B H) L B := by
  have hLeq : L = fderiv ℝ (fun B => detDeriv m B H) B :=
    ContinuousLinearMap.ext fun K => by rw [hL, fderiv_detDeriv_apply]
  rw [hLeq]
  exact (differentiable_detDeriv m H B).hasFDerivAt

/-- Coordinates of the last direction:
`D^{m+1} det(B)[H, K] = ∑_{k,l} K_kl D^{m+1} det(B)[H, E_kl]`. -/
theorem detDeriv_snoc_eq_sum (m : ℕ) (B K : Matrix (Fin d) (Fin d) ℝ)
    (H : Fin m → Matrix (Fin d) (Fin d) ℝ) :
    detDeriv (m + 1) B (Fin.snoc H K)
      = ∑ k, ∑ l, K k l * detDeriv (m + 1) B (Fin.snoc H (Matrix.single k l 1)) := by
  simp_rw [← fderiv_detDeriv_apply]
  conv_lhs => rw [Matrix.matrix_eq_sum_single K]
  simp only [map_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [show Matrix.single k l (K k l) = K k l • Matrix.single k l (1 : ℝ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul]

/-- **Chain rule for the cofactor**: `L K = D^2 det(B)[E_ij, K]` defines the Fréchet derivative of
`B ↦ cof(B)_ij`. -/
theorem hasFDerivAt_adjugate_transpose_apply (B : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d)
    (L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ)
    (hL : ∀ K, L K = detDeriv 2 B (Fin.snoc (fun _ : Fin 1 => Matrix.single i j 1) K)) :
    HasFDerivAt (fun C : Matrix (Fin d) (Fin d) ℝ => C.adjugateᵀ i j) L B := by
  simp_rw [adjugate_transpose_apply_eq_detDeriv]
  exact hasFDerivAt_detDeriv 1 B _ L hL

/-- `D cof(B)_ij [K] = ∑_{k,l} ∂² det(B)/∂b_ij ∂b_kl K_kl`. -/
theorem fderiv_adjugate_transpose_apply (B K : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    fderiv ℝ (fun C : Matrix (Fin d) (Fin d) ℝ => C.adjugateᵀ i j) B K
      = ∑ k, ∑ l, K k l * detPartial 2 B ![i, k] ![j, l] := by
  simp_rw [adjugate_transpose_apply_eq_detDeriv]
  rw [fderiv_detDeriv_apply, detDeriv_snoc_eq_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  congr 1
  change detDeriv 2 B _ = detDeriv 2 B _
  congr 1
  funext a
  fin_cases a <;> rfl

end Frechet

end MongeAmpere
