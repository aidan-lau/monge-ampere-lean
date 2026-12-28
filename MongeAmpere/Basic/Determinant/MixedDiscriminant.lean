/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.GroupTheory.Perm.Fin
public import MongeAmpere.Basic.Determinant.Derivative
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Mixed discriminants

Mixed discriminants and mixed cofactor matrices of real `d × d` matrices.

* `genDelta i j = det [δ_{i_a j_b}]` is the generalized Kronecker delta; it equals
  `sgn σ sgn τ` on permutations (`genDelta_perm`) and vanishes on non-injective index maps.
* `mixedDiscriminant X = (1/d!) ∑_{i,j} δ^i_j ∏_a (X_a)_{i_a j_a}` is symmetric
  (`mixedDiscriminant_comp_perm`), multilinear (`mixedDiscriminant_update_smul_add`,
  `mixedDiscriminantMultilinear`), restricts to the determinant on the diagonal
  (`mixedDiscriminant_const`), and equals `det[v_1|⋯|v_d]² / d!` on rank-one arguments
  (`mixedDiscriminant_vecMulVec`).
* `mixedCofactor Y` is the mixed cofactor matrix `𝒞(X_2,…,X_d)`; `D(X_1,…) = (1/d) 𝒞 : X_1`
  (`mixedDiscriminant_cons`), `𝒞` is symmetric for symmetric arguments
  (`mixedCofactor_isSymm`) and positive semidefinite for positive semidefinite arguments
  (`mixedCofactor_posSemidef`).
* `mixedCofactor_const`: `𝒞(X^{[d-1]}) = cof X = (adj X)ᵀ` (via Jacobi's formula);
  `mixedCofactor_comp_perm`, `mixedCofactor_update_smul_add`: `𝒞` is symmetric and multilinear.
* `integral_cof_lineMap`, `trace_integral_cof_lineMap`: the interpolated cofactor, with
  `X^{[k]}, Y^{[d-1-k]}` encoded as `fun m : Fin n => if (m : ℕ) < k then X else Y`.
* `abs_mixedDiscriminant_cons_le`: `|D(S,X_2,…,X_d)| ≤ c D(I,X_2,…,X_d)` whenever `c I ± S` are
  positive semidefinite (for example with `c = ‖S‖_op`).

Positive semidefinite matrices are written as sums of rank-one matrices with
`Matrix.posSemidef_iff_eq_sum_vecMulVec` (the spectral theorem), and multilinearity is used through
`MultilinearMap.map_sum`.
-/

public section

open Matrix Finset Equiv

namespace MongeAmpere

variable {d : ℕ}

/-- The generalized Kronecker delta `δ^{i_1⋯i_d}_{j_1⋯j_d} = det [δ_{i_a j_b}]_{a,b}`. -/
@[expose] noncomputable def genDelta (i j : Fin d → Fin d) : ℝ :=
  Matrix.det (Matrix.of fun a b => if i a = j b then (1 : ℝ) else 0)

theorem genDelta_perm (σ τ : Perm (Fin d)) :
    genDelta σ τ = (Perm.sign σ : ℝ) * (Perm.sign τ : ℝ) := by
  have h : (Matrix.of fun a b => if σ a = τ b then (1 : ℝ) else 0)
      = Equiv.Perm.permMatrix ℝ (σ.trans τ.symm : Perm (Fin d)) := by
    ext a b
    by_cases hab : σ a = τ b
    · simp [hab]
    · simp [Equiv.symm_apply_eq]
  rw [genDelta, h, det_permutation,
    show (σ.trans τ.symm : Perm (Fin d)) = τ⁻¹ * σ from rfl, Perm.sign_mul, Perm.sign_inv]
  push_cast
  ring

theorem genDelta_eq_zero_of_not_injective_left {i : Fin d → Fin d}
    (hi : ¬ Function.Injective i) (j : Fin d → Fin d) : genDelta i j = 0 := by
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, i a = i b ∧ a ≠ b := by
    simp only [Function.Injective, not_forall] at hi
    obtain ⟨a, b, h, hne⟩ := hi
    exact ⟨a, b, h, hne⟩
  exact det_zero_of_row_eq hne (by ext c; simp [hab])

theorem genDelta_eq_zero_of_not_injective_right (i : Fin d → Fin d) {j : Fin d → Fin d}
    (hj : ¬ Function.Injective j) : genDelta i j = 0 := by
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, j a = j b ∧ a ≠ b := by
    simp only [Function.Injective, not_forall] at hj
    obtain ⟨a, b, h, hne⟩ := hj
    exact ⟨a, b, h, hne⟩
  exact det_zero_of_column_eq hne (fun c => by simp [hab])

theorem genDelta_comm (i j : Fin d → Fin d) : genDelta i j = genDelta j i := by
  rw [genDelta, ← det_transpose]
  congr 1
  ext a b
  simp [eq_comm]

theorem genDelta_comp_perm (i j : Fin d → Fin d) (π : Perm (Fin d)) :
    genDelta (i ∘ π) (j ∘ π) = genDelta i j := by
  rw [genDelta, genDelta,
    ← det_submatrix_equiv_self π (of fun a b => if i a = j b then (1 : ℝ) else 0)]
  rfl

/-- A sum over all maps `Fin d → Fin d` of a function vanishing on non-injective maps is a sum
over permutations. -/
theorem sum_fun_eq_sum_perm {M : Type*} [AddCommMonoid M] (f : (Fin d → Fin d) → M)
    (hf : ∀ i, ¬ Function.Injective i → f i = 0) :
    ∑ i, f i = ∑ σ : Perm (Fin d), f σ := by
  have := Finset.sum_map (univ : Finset (Perm (Fin d)))
    ⟨fun σ : Perm (Fin d) => (σ : Fin d → Fin d), DFunLike.coe_injective⟩ f
  simp only [Function.Embedding.coeFn_mk] at this
  rw [← this]
  symm
  refine Finset.sum_subset (subset_univ _) fun i _ hi => hf i fun hinj => hi ?_
  simp only [mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk]
  exact ⟨Equiv.ofBijective i (Finite.injective_iff_bijective.mp hinj), rfl⟩

/-- The mixed discriminant
`D(X_1,…,X_d) = (1/d!) δ^{i_1⋯i_d}_{j_1⋯j_d} (X_1)_{i_1j_1} ⋯ (X_d)_{i_dj_d}`. -/
@[expose] noncomputable def mixedDiscriminant (X : Fin d → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (1 / (d.factorial : ℝ)) *
    ∑ i : Fin d → Fin d, ∑ j : Fin d → Fin d, genDelta i j * ∏ a, X a (i a) (j a)

theorem mixedDiscriminant_comp_perm (X : Fin d → Matrix (Fin d) (Fin d) ℝ) (π : Perm (Fin d)) :
    mixedDiscriminant (fun a => X (π a)) = mixedDiscriminant X := by
  unfold mixedDiscriminant
  congr 1
  let e : (Fin d → Fin d) ≃ (Fin d → Fin d) := Equiv.arrowCongr π (Equiv.refl _)
  refine Fintype.sum_equiv e _ _ fun i => ?_
  refine Fintype.sum_equiv e _ _ fun j => ?_
  have hi : e i = i ∘ π.symm := rfl
  have hj : e j = j ∘ π.symm := rfl
  rw [hi, hj, genDelta_comp_perm]
  congr 1
  exact Fintype.prod_equiv π _ _ fun a => by simp

theorem prod_update_apply (X : Fin d → Matrix (Fin d) (Fin d) ℝ) (a : Fin d)
    (W : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d → Fin d) :
    ∏ b, Function.update X a W b (i b) (j b)
      = W (i a) (j a) * ∏ b ∈ univ.erase a, X b (i b) (j b) := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ a)]
  simp only [Function.update_self]
  congr 1
  refine prod_congr rfl fun b hb => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hb)]

theorem mixedDiscriminant_update_smul_add (X : Fin d → Matrix (Fin d) (Fin d) ℝ) (a : Fin d)
    (c : ℝ) (Y Z : Matrix (Fin d) (Fin d) ℝ) :
    mixedDiscriminant (Function.update X a (c • Y + Z))
      = c * mixedDiscriminant (Function.update X a Y)
        + mixedDiscriminant (Function.update X a Z) := by
  simp only [mixedDiscriminant, prod_update_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  rw [mul_left_comm c, ← mul_add]
  congr 1
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  ring

/-- The mixed discriminant as a multilinear map. -/
noncomputable def mixedDiscriminantMultilinear :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin d => Matrix (Fin d) (Fin d) ℝ) ℝ where
  toFun := mixedDiscriminant
  map_update_add' := by
    intro inst X a Y Z
    obtain rfl : inst = instDecidableEqFin d := Subsingleton.elim _ _
    simpa using mixedDiscriminant_update_smul_add X a 1 Y Z
  map_update_smul' := by
    intro inst X a c Y
    obtain rfl : inst = instDecidableEqFin d := Subsingleton.elim _ _
    have h0 := mixedDiscriminant_update_smul_add X a 1 0 0
    simp only [smul_zero, add_zero, one_mul, left_eq_add] at h0
    simpa [h0] using mixedDiscriminant_update_smul_add X a c Y 0

theorem mixedDiscriminant_const (X : Matrix (Fin d) (Fin d) ℝ) :
    mixedDiscriminant (fun _ => X) = X.det := by
  unfold mixedDiscriminant
  have key : ∀ σ : Perm (Fin d),
      ∑ j : Fin d → Fin d, genDelta σ j * ∏ a, X (σ a) (j a) = X.det := by
    intro σ
    rw [sum_fun_eq_sum_perm _
      (fun j hj => by rw [genDelta_eq_zero_of_not_injective_right _ hj, zero_mul])]
    rw [← det_transpose, det_apply']
    refine Fintype.sum_equiv (Equiv.mulRight σ⁻¹) _ _ fun τ => ?_
    rw [genDelta_perm]
    simp only [Equiv.coe_mulRight, transpose_apply, Perm.coe_mul, Function.comp_apply,
      Perm.sign_mul, Perm.sign_inv, Units.val_mul, Int.cast_mul]
    rw [← Equiv.prod_comp σ (fun b => X b (τ (σ⁻¹ b)))]
    simp only [Perm.inv_def, Equiv.symm_apply_apply]
    ring
  rw [sum_fun_eq_sum_perm _ (fun i hi => sum_eq_zero fun j _ => by
    rw [genDelta_eq_zero_of_not_injective_left hi, zero_mul])]
  simp only [key, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem mixedDiscriminant_vecMulVec (v : Fin d → Fin d → ℝ) :
    mixedDiscriminant (fun a => vecMulVec (v a) (v a))
      = (Matrix.of fun i a => v a i).det ^ 2 / d.factorial := by
  unfold mixedDiscriminant
  have hdet : (Matrix.of fun i a => v a i).det
      = ∑ σ : Perm (Fin d), (Perm.sign σ : ℝ) * ∏ a, v a (σ a) := by
    rw [det_apply']
    simp
  have hS : ∑ i : Fin d → Fin d, ∑ j : Fin d → Fin d,
      genDelta i j * ∏ a, vecMulVec (v a) (v a) (i a) (j a)
        = (Matrix.of fun i a => v a i).det ^ 2 := by
    rw [sum_fun_eq_sum_perm _ (fun i hi => sum_eq_zero fun j _ => by
      rw [genDelta_eq_zero_of_not_injective_left hi, zero_mul])]
    rw [hdet, sq, sum_mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [sum_fun_eq_sum_perm _
      (fun j hj => by rw [genDelta_eq_zero_of_not_injective_right _ hj, zero_mul])]
    refine sum_congr rfl fun τ _ => ?_
    rw [genDelta_perm]
    simp only [vecMulVec_apply, prod_mul_distrib]
    ring
  rw [hS]
  ring

theorem mixedDiscriminant_vecMulVec_nonneg (v : Fin d → Fin d → ℝ) :
    0 ≤ mixedDiscriminant (fun a => vecMulVec (v a) (v a)) := by
  rw [mixedDiscriminant_vecMulVec]
  positivity

/-- The mixed cofactor matrix `𝒞(X_2,…,X_d)` for `d = n + 1`:
`𝒞_{ij} = (1/(d-1)!) δ^{i i_2⋯i_d}_{j j_2⋯j_d} ∏_{m=2}^d (X_m)_{i_m j_m}`. -/
@[expose] noncomputable def mixedCofactor {n : ℕ}
    (Y : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => (1 / (n.factorial : ℝ)) *
    ∑ is : Fin n → Fin (n + 1), ∑ js : Fin n → Fin (n + 1),
      genDelta (Fin.cons i is : Fin (n + 1) → Fin (n + 1)) (Fin.cons j js) *
        ∏ m, Y m (is m) (js m)

theorem sum_fun_fin_succ {n : ℕ} (g : (Fin (n + 1) → Fin (n + 1)) → ℝ) :
    ∑ i, g i = ∑ i₀, ∑ is : Fin n → Fin (n + 1), g (Fin.cons i₀ is) := by
  rw [← (Fin.consEquiv fun _ => Fin (n + 1)).sum_comp, Fintype.sum_prod_type]
  rfl

/-- `D(X_1,X_2,…,X_d) = (1/d) 𝒞(X_2,…,X_d) : X_1`. -/
theorem mixedDiscriminant_cons {n : ℕ} (X₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (Y : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    mixedDiscriminant (Fin.cons X₁ Y : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      = (1 / (n + 1 : ℝ)) * ∑ i, ∑ j, mixedCofactor Y i j * X₁ i j := by
  unfold mixedDiscriminant mixedCofactor
  simp only [sum_fun_fin_succ (n := n), Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    of_apply, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun is _ => sum_congr rfl fun js _ => ?_
  simp only [Nat.factorial_succ, Nat.cast_mul, one_div, mul_inv]
  push_cast
  ring

theorem mixedCofactor_isSymm {n : ℕ} {Y : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hY : ∀ m, (Y m).IsSymm) : (mixedCofactor Y).IsSymm := by
  refine IsSymm.ext fun i j => ?_
  simp only [mixedCofactor, of_apply]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun is _ => sum_congr rfl fun js _ => ?_
  rw [genDelta_comm]
  congr 1
  exact prod_congr rfl fun m _ => (hY m).apply _ _

theorem mixedDiscriminant_cons_add {n : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (Y : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    mixedDiscriminant (Fin.cons (A + B) Y : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      = mixedDiscriminant (Fin.cons A Y : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
        + mixedDiscriminant
          (Fin.cons B Y : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
  simp only [mixedDiscriminant_cons, Matrix.add_apply, mul_add, sum_add_distrib]

theorem mixedDiscriminant_cons_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (Y : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    mixedDiscriminant (Fin.cons (c • A) Y : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      = c * mixedDiscriminant
        (Fin.cons A Y : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
  simp only [mixedDiscriminant_cons, Matrix.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

/-- Part (ii), first step: the mixed discriminant of positive semidefinite matrices is
nonnegative (spectral decomposition into rank-one matrices and multilinearity). -/
theorem mixedDiscriminant_nonneg {X : Fin d → Matrix (Fin d) (Fin d) ℝ}
    (hX : ∀ a, (X a).PosSemidef) : 0 ≤ mixedDiscriminant X := by
  choose m v hv using fun a => posSemidef_iff_eq_sum_vecMulVec.mp (hX a)
  have hXv : X = fun a => ∑ k, vecMulVec (v a k) (v a k) := by
    funext a
    rw [hv a]
    simp [star_trivial]
  rw [hXv]
  change 0 ≤ mixedDiscriminantMultilinear (fun a => ∑ k, vecMulVec (v a k) (v a k))
  rw [MultilinearMap.map_sum (g := fun a k => vecMulVec (v a k) (v a k))]
  exact sum_nonneg fun r _ => mixedDiscriminant_vecMulVec_nonneg fun a => v a (r a)

theorem dotProduct_mulVec_eq_sum {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    star x ⬝ᵥ (C *ᵥ x) = ∑ i, ∑ j, C i j * vecMulVec x x i j := by
  simp only [star_trivial, dotProduct, mulVec, vecMulVec_apply, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem posSemidef_cons {n : ℕ} {X₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {Y : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (h₁ : X₁.PosSemidef)
    (hY : ∀ m, (Y m).PosSemidef) :
    ∀ a, (Fin.cons X₁ Y : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) a |>.PosSemidef := by
  intro a
  refine Fin.cases ?_ (fun m => ?_) a
  · simpa using h₁
  · simpa using hY m

/-- Part (ii): if `X_2,…,X_d` are positive semidefinite, so is `𝒞(X_2,…,X_d)`. -/
theorem mixedCofactor_posSemidef {n : ℕ} {Y : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hY : ∀ m, (Y m).PosSemidef) : (mixedCofactor Y).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · exact isHermitian_iff_isSymm.mpr (mixedCofactor_isSymm fun m => (hY m).1.isSymm)
  · have hx : (vecMulVec x x).PosSemidef := by
      simpa [star_trivial] using posSemidef_vecMulVec_self_star x
    have h := mixedDiscriminant_nonneg (posSemidef_cons hx hY)
    rw [mixedDiscriminant_cons] at h
    rw [dotProduct_mulVec_eq_sum]
    exact (mul_nonneg_iff_of_pos_left (by positivity)).mp h

/-- Part (ii): `D(I,X_2,…,X_d) ≥ 0` for positive semidefinite `X_2,…,X_d`. -/
theorem mixedDiscriminant_cons_one_nonneg {n : ℕ}
    {Y : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hY : ∀ m, (Y m).PosSemidef) :
    0 ≤ mixedDiscriminant (Fin.cons 1 Y : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
  mixedDiscriminant_nonneg (posSemidef_cons PosSemidef.one hY)

/-- If `c I ± S` are positive semidefinite (e.g. `c = ‖S‖_op`) and
`X_2,…,X_d` are positive semidefinite, then `|D(S,X_2,…,X_d)| ≤ c D(I,X_2,…,X_d)`. -/
theorem abs_mixedDiscriminant_cons_le {n : ℕ}
    {Y : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hY : ∀ m, (Y m).PosSemidef)
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (c : ℝ) (hm : (c • 1 - S).PosSemidef)
    (hp : (c • 1 + S).PosSemidef) :
    |mixedDiscriminant (Fin.cons S Y : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)|
      ≤ c * mixedDiscriminant
        (Fin.cons 1 Y : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
  have h₁ := mixedDiscriminant_nonneg (posSemidef_cons hm hY)
  have h₂ := mixedDiscriminant_nonneg (posSemidef_cons hp hY)
  rw [sub_eq_add_neg, ← neg_one_smul ℝ S, mixedDiscriminant_cons_add,
    mixedDiscriminant_cons_smul, mixedDiscriminant_cons_smul] at h₁
  rw [mixedDiscriminant_cons_add, mixedDiscriminant_cons_smul] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### The mixed cofactor is determined by the mixed discriminant -/

/-- A matrix `A` with `D(X₁, Y) = (1/d) A : X₁` for every `X₁` is the mixed cofactor `𝒞(Y)`. -/
theorem mixedCofactor_eq_of_forall {n : ℕ} {Y : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (h : ∀ X₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      mixedDiscriminant (Fin.cons X₁ Y : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
        = (1 / (n + 1 : ℝ)) * ∑ i, ∑ j, A i j * X₁ i j) :
    mixedCofactor Y = A := by
  ext i j
  have h1 := h (Matrix.single i j 1)
  rw [mixedDiscriminant_cons] at h1
  have hs : ∀ B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      ∑ i', ∑ j', B i' j' * Matrix.single i j (1 : ℝ) i' j' = B i j := by
    intro B
    simp [Matrix.single_apply, ite_and]
  rw [hs, hs] at h1
  exact mul_left_cancel₀ (by positivity) h1

/-- `𝒞` is linear in each argument. -/
theorem mixedCofactor_update_smul_add {n : ℕ}
    (Y : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (m : Fin n) (c : ℝ)
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    mixedCofactor (Function.update Y m (c • A + B))
      = c • mixedCofactor (Function.update Y m A) + mixedCofactor (Function.update Y m B) := by
  refine mixedCofactor_eq_of_forall fun X₁ => ?_
  rw [Fin.cons_update, mixedDiscriminant_update_smul_add, ← Fin.cons_update, ← Fin.cons_update,
    mixedDiscriminant_cons, mixedDiscriminant_cons]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_add,
    mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

/-- `𝒞` is invariant under permuting its arguments. -/
theorem mixedCofactor_comp_perm {n : ℕ} (Y : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (π : Perm (Fin n)) : mixedCofactor (fun m => Y (π m)) = mixedCofactor Y := by
  refine mixedCofactor_eq_of_forall fun X₁ => ?_
  have h : (Fin.cons X₁ (fun m => Y (π m)) : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      = fun a => (Fin.cons X₁ Y : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
        (Perm.decomposeFin.symm (0, π) a) := by
    funext a
    refine Fin.cases ?_ (fun m => ?_) a
    · simp [Perm.decomposeFin_symm_apply_zero]
    · simp [Perm.decomposeFin_symm_apply_succ]
  rw [h, mixedDiscriminant_comp_perm, mixedDiscriminant_cons]

/-- The mixed cofactor as a (matrix-valued) multilinear map. -/
noncomputable def mixedCofactorMultilinear {n : ℕ} :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) where
  toFun := mixedCofactor
  map_update_add' := by
    intro inst Y m A B
    obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    simpa using mixedCofactor_update_smul_add Y m 1 A B
  map_update_smul' := by
    intro inst Y m c A
    obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    have h0 := mixedCofactor_update_smul_add Y m 1 0 0
    simp only [smul_zero, add_zero, one_smul, left_eq_add] at h0
    simpa [h0] using mixedCofactor_update_smul_add Y m c A 0

/-! ### `𝒞(X^{[d-1]}) = cof X` -/

theorem hasDerivAt_mixedDiscriminant_const_add (X Z : Matrix (Fin d) (Fin d) ℝ) :
    HasDerivAt (fun s : ℝ => mixedDiscriminant (fun _ => X + s • Z))
      (∑ a, mixedDiscriminant (Function.update (fun _ => X) a Z)) 0 := by
  unfold mixedDiscriminant
  have hp : ∀ i j : Fin d → Fin d,
      HasDerivAt (fun s : ℝ => genDelta i j * ∏ a, (X + s • Z) (i a) (j a))
        (genDelta i j * ∑ a, (∏ b ∈ univ.erase a, X (i b) (j b)) * Z (i a) (j a)) 0 := by
    intro i j
    have h := HasDerivAt.fun_finsetProd (u := univ) (x := (0 : ℝ))
      (f := fun a s => (X + s • Z) (i a) (j a)) (f' := fun a => Z (i a) (j a))
      (fun a _ => by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Z (i a) (j a))).const_add (X (i a) (j a)))
    simpa using h.const_mul (genDelta i j)
  have hs := (HasDerivAt.fun_sum (u := univ) fun i _ =>
    HasDerivAt.fun_sum (u := univ) fun j _ => hp i j).const_mul
    (1 / (d.factorial : ℝ))
  convert hs using 1
  simp only [prod_update_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
  ring

theorem mixedDiscriminant_update_const {n : ℕ} (X Z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (a : Fin (n + 1)) :
    mixedDiscriminant (Function.update (fun _ => X) a Z)
      = mixedDiscriminant
        (Fin.cons Z (fun _ => X) : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
  rw [← mixedDiscriminant_comp_perm _ (Equiv.swap 0 a)]
  congr 1
  funext b
  refine Fin.cases ?_ (fun m => ?_) b
  · simp
  · rw [Function.update_of_ne]
    · simp
    · intro h
      have := (Equiv.swap 0 a).injective (h.trans (Equiv.swap_apply_left 0 a).symm)
      exact Fin.succ_ne_zero m this

/-- `𝒞(X^{[d-1]}) = cof X = (adj X)ᵀ`. -/
theorem mixedCofactor_const {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    mixedCofactor (fun _ : Fin n => X) = X.adjugateᵀ := by
  refine mixedCofactor_eq_of_forall fun Z => ?_
  have h1 := hasDerivAt_mixedDiscriminant_const_add X Z
  simp only [mixedDiscriminant_update_const, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mixedDiscriminant_const] at h1
  have h2 := hasDerivAt_det (A := fun s : ℝ => X + s • Z) (A' := Z) (x := 0) fun i j => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Z i j)).const_add (X i j)
  have h := h1.unique h2
  simp only [zero_smul, add_zero] at h
  rw [← h]
  push_cast
  field_simp

theorem mixedCofactor_const_of_isSymm {n : ℕ} {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hX : X.IsSymm) : mixedCofactor (fun _ : Fin n => X) = X.adjugate := by
  rw [mixedCofactor_const]
  rw [adjugate_transpose, hX.eq]

/-! ### The interpolated cofactor -/

/-- `∫_0^1 t^k (1-t)^m dt = k! m! / (k+m+1)!`. -/
theorem integral_pow_mul_one_sub_pow (k m : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ k * (1 - t) ^ m
      = (k.factorial * m.factorial : ℝ) / (k + m + 1).factorial := by
  induction m generalizing k with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, one_pow, add_zero, Nat.factorial_zero,
      Nat.cast_one, Nat.factorial_succ, Nat.cast_mul]
    norm_num
    field_simp
  | succ m ih =>
    have hsplit : (fun t : ℝ => t ^ k * (1 - t) ^ (m + 1))
        = fun t => t ^ k * (1 - t) ^ m - t ^ (k + 1) * (1 - t) ^ m := by
      funext t
      ring
    rw [hsplit, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun t : ℝ => t ^ k * (1 - t) ^ m).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun t : ℝ => t ^ (k + 1) * (1 - t) ^ m).intervalIntegrable 0 1),
      ih, ih, show k + 1 + m + 1 = k + m + 1 + 1 by ring,
      show k + (m + 1) + 1 = k + m + 1 + 1 by ring]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

/-- `binom(n,k) ∫_0^1 t^k (1-t)^{n-k} dt = 1/(n+1)`. -/
theorem choose_mul_integral_pow_mul_one_sub_pow {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℝ) * ∫ t in (0 : ℝ)..1, t ^ k * (1 - t) ^ (n - k) = 1 / (n + 1 : ℝ) := by
  rw [integral_pow_mul_one_sub_pow, show k + (n - k) + 1 = n + 1 by omega, Nat.factorial_succ,
    ← Nat.choose_mul_factorial_mul_factorial hk]
  push_cast
  have h1 : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  have h2 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((n - k).factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- A permutation of `Fin n` carrying `{m | m < #S}` onto `S`. -/
theorem exists_perm_mem_iff_lt {n : ℕ} (S : Finset (Fin n)) :
    ∃ π : Perm (Fin n), ∀ m, π m ∈ S ↔ (m : ℕ) < S.card := by
  have hk : S.card ≤ n := by simpa using S.card_le_univ
  have hp : Fintype.card {m : Fin n // (m : ℕ) < S.card} = S.card := by
    rw [Fintype.card_subtype, Fin.card_filter_val_lt]
    omega
  have hq : Fintype.card {m : Fin n // m ∈ S} = S.card := by simp
  let e : {m : Fin n // (m : ℕ) < S.card} ≃ {m : Fin n // m ∈ S} :=
    Fintype.equivOfCardEq (hp.trans hq.symm)
  let f : {m : Fin n // ¬ (m : ℕ) < S.card} ≃ {m : Fin n // m ∉ S} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hp, hq])
  refine ⟨Equiv.subtypeCongr e f, fun m => ?_⟩
  by_cases hm : (m : ℕ) < S.card
  · simp only [Equiv.subtypeCongr, Equiv.trans_apply, hm, iff_true]
    rw [Equiv.sumCompl_symm_apply_of_pos (p := fun x : Fin n => (x : ℕ) < S.card) hm]
    exact (e ⟨m, hm⟩).property
  · simp only [Equiv.subtypeCongr, Equiv.trans_apply, hm, iff_false]
    rw [Equiv.sumCompl_symm_apply_of_neg (p := fun x : Fin n => (x : ℕ) < S.card) hm]
    exact (f ⟨m, hm⟩).property

theorem mixedCofactor_piecewise {n : ℕ} (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (S : Finset (Fin n)) :
    mixedCofactor (S.piecewise (fun _ => X) (fun _ => Y))
      = mixedCofactor (fun m : Fin n => if (m : ℕ) < S.card then X else Y) := by
  obtain ⟨π, hπ⟩ := exists_perm_mem_iff_lt S
  rw [← mixedCofactor_comp_perm _ π]
  congr 1
  funext m
  by_cases hm : (m : ℕ) < S.card
  · simp [Finset.piecewise, (hπ m).mpr hm, hm]
  · simp [Finset.piecewise, mt (hπ m).mp hm, hm]

/-- Bernstein expansion (stated for `𝒞(((1-t)Y + tX)^{[d-1]})`, which is `cof((1-t)Y + tX)`):
`∑_k binom(d-1,k) t^k (1-t)^{d-1-k} 𝒞(X^{[k]},Y^{[d-1-k]})`. -/
theorem mixedCofactor_const_smul_add_smul {n : ℕ} (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (t : ℝ) :
    mixedCofactor (fun _ : Fin n => (1 - t) • Y + t • X)
      = ∑ k ∈ range (n + 1), ((n.choose k : ℝ) * (t ^ k * (1 - t) ^ (n - k))) •
          mixedCofactor (fun m : Fin n => if (m : ℕ) < k then X else Y) := by
  have hsum : (fun _ : Fin n => (1 - t) • Y + t • X)
      = (fun _ => t • X) + (fun _ => (1 - t) • Y) := by
    funext m
    simp [add_comm]
  have hS : ∀ S : Finset (Fin n),
      mixedCofactorMultilinear (S.piecewise (fun _ => t • X) (fun _ => (1 - t) • Y))
        = (t ^ S.card * (1 - t) ^ (n - S.card)) •
          mixedCofactor (fun m : Fin n => if (m : ℕ) < S.card then X else Y) := by
    intro S
    have h : S.piecewise (fun _ => t • X) (fun _ => (1 - t) • Y)
        = fun m => (S.piecewise (fun _ => t) (fun _ => 1 - t) m) •
          (S.piecewise (fun _ => X) (fun _ => Y) m) := by
      funext m
      by_cases hm : m ∈ S <;> simp [hm]
    rw [h, MultilinearMap.map_smul_univ]
    simp only [RingHom.id_apply]
    rw [prod_piecewise, univ_inter, ← compl_eq_univ_sdiff,
      prod_const, prod_const, card_compl, Fintype.card_fin]
    rw [← mixedCofactor_piecewise]
    rfl
  change mixedCofactorMultilinear _ = _
  rw [hsum, MultilinearMap.map_add_univ]
  simp only [hS]
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card (fun k => (t ^ k * (1 - t) ^ (n - k)) •
    mixedCofactor (fun m : Fin n => if (m : ℕ) < k then X else Y)), card_univ, Fintype.card_fin]
  refine sum_congr rfl fun k _ => ?_
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

/-- The interpolated cofactor, first identity (entrywise, `d = n + 1`):
`∫_0^1 cof((1-t)Y + tX) dt = (1/d) ∑_{k=0}^{d-1} 𝒞(X^{[k]}, Y^{[d-1-k]})`. -/
theorem integral_cof_lineMap {n : ℕ} (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i j : Fin (n + 1)) :
    ∫ t in (0 : ℝ)..1, (((1 - t) • Y + t • X).adjugateᵀ) i j
      = (1 / (n + 1 : ℝ)) *
        ∑ k ∈ range (n + 1), mixedCofactor (fun m : Fin n => if (m : ℕ) < k then X else Y) i j := by
  simp_rw [← mixedCofactor_const, mixedCofactor_const_smul_add_smul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [intervalIntegral.integral_finsetSum fun k _ =>
    (by fun_prop : Continuous fun t : ℝ => (n.choose k : ℝ) * (t ^ k * (1 - t) ^ (n - k)) *
      mixedCofactor (fun m : Fin n => if (m : ℕ) < k then X else Y) i j).intervalIntegrable 0 1]
  rw [mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    choose_mul_integral_pow_mul_one_sub_pow (by simpa [Nat.lt_succ_iff] using hk)]

/-- The interpolated cofactor, second identity:
`tr ∫_0^1 cof((1-t)Y + tX) dt = ∑_{k=0}^{d-1} D(I, X^{[k]}, Y^{[d-1-k]})`. -/
theorem trace_integral_cof_lineMap {n : ℕ} (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    ∑ i, ∫ t in (0 : ℝ)..1, (((1 - t) • Y + t • X).adjugateᵀ) i i
      = ∑ k ∈ range (n + 1), mixedDiscriminant
          (Fin.cons 1 (fun m : Fin n => if (m : ℕ) < k then X else Y) :
            Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
  simp only [integral_cof_lineMap, mixedDiscriminant_cons, ← mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  simp [Matrix.one_apply]

end MongeAmpere
