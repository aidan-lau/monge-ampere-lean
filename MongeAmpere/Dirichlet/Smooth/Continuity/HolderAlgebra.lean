/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.LinearDirichlet.HolderBound
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Hölder algebra bounds and the quadratic remainder of `det`

Part of the openness step of the continuity method for (F7). `HolAlg S f α K` is the bound
`sup |f| + [f]_α ≤ K` on `S`; unlike the max-form `CAlphaBound`, it is submultiplicative
(`HolAlg.mul`). With it, the remainder of the first-order expansion of a product of `C^α` functions,
and then of a determinant of a `C^α` matrix field, is estimated by pure Finset induction (no Banach
space of Hölder functions).

## Main results

* `HolAlg` with `of_cAlphaBound`, `cAlphaBound`, `mono`, `add`, `sub`, `mul`, `const_mul`,
  `congr`, `congr_set`, `sum`, `prod`.
* `HolAlg.prod_sub`, `HolAlg.prod_rem`: first- and second-order product expansions.
* `sum_perm_lin_eq_adjugate`: the linear part of `det (A + B)` is `∑ adj(A)ₗₖ Bₖₗ`.
* `HolAlg.det_rem`: `det(A + B) - det(A + B') - ∑ adj(A)ₗₖ (B - B')ₖₗ` is bounded in `C^α` by
  `C r δ` (`r` the bound of `B, B'`, `δ` the bound of `B - B'`).
-/

public section

namespace MongeAmpere

open Finset

variable {X : Type*} [PseudoMetricSpace X]

/-- `sup_S |f| + [f]_{α,S} ≤ K` (algebra form of the `C^α` norm). -/
@[expose] def HolAlg (S : Set X) (f : X → ℝ) (α K : ℝ) : Prop :=
  ∃ s h : ℝ, 0 ≤ s ∧ 0 ≤ h ∧ s + h ≤ K ∧ (∀ x ∈ S, |f x| ≤ s) ∧
    ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ h * dist x y ^ α

namespace HolAlg

variable {S : Set X} {f g : X → ℝ} {α K K₁ K₂ : ℝ}

theorem nonneg (hf : HolAlg S f α K) : 0 ≤ K := by
  obtain ⟨s, h, hs, hh, hK, -, -⟩ := hf
  linarith

theorem mono (hf : HolAlg S f α K) (hK : K ≤ K₁) : HolAlg S f α K₁ := by
  obtain ⟨s, h, hs, hh, hK', h1, h2⟩ := hf
  exact ⟨s, h, hs, hh, hK'.trans hK, h1, h2⟩

theorem of_cAlphaBound (hf : CAlphaBound S f α K) (hK : 0 ≤ K) : HolAlg S f α (2 * K) :=
  ⟨K, K, hK, hK, by linarith, fun x hx => hf.abs_le hx, fun x hx y hy => hf.abs_sub_le hx hy⟩

theorem cAlphaBound (hf : HolAlg S f α K) : CAlphaBound S f α K := by
  obtain ⟨s, h, hs, hh, hK, h1, h2⟩ := hf
  refine fun x hx y hy => ⟨(h1 x hx).trans (by linarith), (h2 x hx y hy).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _)

theorem const {c : ℝ} (hc : |c| ≤ K) : HolAlg S (fun _ => c) α K :=
  ⟨|c|, 0, abs_nonneg _, le_rfl, by linarith, fun _ _ => le_rfl, fun _ _ _ _ => by simp⟩

theorem zero (hK : 0 ≤ K) : HolAlg S (fun _ => (0 : ℝ)) α K := const (by simpa using hK)

theorem add (hf : HolAlg S f α K₁) (hg : HolAlg S g α K₂) :
    HolAlg S (fun x => f x + g x) α (K₁ + K₂) := by
  obtain ⟨s₁, h₁, hs₁, hh₁, hK₁, a₁, b₁⟩ := hf
  obtain ⟨s₂, h₂, hs₂, hh₂, hK₂, a₂, b₂⟩ := hg
  refine ⟨s₁ + s₂, h₁ + h₂, by linarith, by linarith, by linarith, fun x hx => ?_,
    fun x hx y hy => ?_⟩
  · exact (abs_add_le _ _).trans (add_le_add (a₁ x hx) (a₂ x hx))
  · calc |f x + g x - (f y + g y)| = |(f x - f y) + (g x - g y)| := by ring_nf
      _ ≤ |f x - f y| + |g x - g y| := abs_add_le _ _
      _ ≤ h₁ * dist x y ^ α + h₂ * dist x y ^ α := add_le_add (b₁ x hx y hy) (b₂ x hx y hy)
      _ = (h₁ + h₂) * dist x y ^ α := by ring

theorem neg (hf : HolAlg S f α K) : HolAlg S (fun x => -f x) α K := by
  obtain ⟨s, h, hs, hh, hK, a, b⟩ := hf
  refine ⟨s, h, hs, hh, hK, fun x hx => by rw [abs_neg]; exact a x hx, fun x hx y hy => ?_⟩
  rw [show -f x - -f y = -(f x - f y) by ring, abs_neg]; exact b x hx y hy

theorem sub (hf : HolAlg S f α K₁) (hg : HolAlg S g α K₂) :
    HolAlg S (fun x => f x - g x) α (K₁ + K₂) := by
  have := hf.add hg.neg
  simpa [sub_eq_add_neg] using this

theorem mul (hf : HolAlg S f α K₁) (hg : HolAlg S g α K₂) :
    HolAlg S (fun x => f x * g x) α (K₁ * K₂) := by
  obtain ⟨s₁, h₁, hs₁, hh₁, hK₁, a₁, b₁⟩ := hf
  obtain ⟨s₂, h₂, hs₂, hh₂, hK₂, a₂, b₂⟩ := hg
  refine ⟨s₁ * s₂, s₁ * h₂ + s₂ * h₁, by positivity, by positivity, ?_, fun x hx => ?_,
    fun x hx y hy => ?_⟩
  · have : (s₁ + h₁) * (s₂ + h₂) ≤ K₁ * K₂ :=
      mul_le_mul hK₁ hK₂ (by linarith) (by linarith)
    nlinarith
  · rw [abs_mul]; exact mul_le_mul (a₁ x hx) (a₂ x hx) (abs_nonneg _) hs₁
  · have hd := Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) α
    calc |f x * g x - f y * g y| = |f x * (g x - g y) + g y * (f x - f y)| := by ring_nf
      _ ≤ |f x| * |g x - g y| + |g y| * |f x - f y| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ s₁ * (h₂ * dist x y ^ α) + s₂ * (h₁ * dist x y ^ α) :=
          add_le_add (mul_le_mul (a₁ x hx) (b₂ x hx y hy) (abs_nonneg _) hs₁)
            (mul_le_mul (a₂ y hy) (b₁ x hx y hy) (abs_nonneg _) hs₂)
      _ = (s₁ * h₂ + s₂ * h₁) * dist x y ^ α := by ring

theorem const_mul (hf : HolAlg S f α K) (c : ℝ) : HolAlg S (fun x => c * f x) α (|c| * K) :=
  (const (S := S) (α := α) (le_refl |c|)).mul hf

theorem congr (hf : HolAlg S f α K) (hfg : ∀ x, f x = g x) : HolAlg S g α K := by
  have : f = g := funext hfg
  rwa [← this]

theorem congr_set (hf : HolAlg S f α K) (hfg : ∀ x ∈ S, f x = g x) : HolAlg S g α K := by
  obtain ⟨s, h, hs, hh, hK, a, b⟩ := hf
  refine ⟨s, h, hs, hh, hK, fun x hx => hfg x hx ▸ a x hx, fun x hx y hy => ?_⟩
  rw [← hfg x hx, ← hfg y hy]; exact b x hx y hy

theorem sum {ι : Type*} (t : Finset ι) {F : ι → X → ℝ} {Kf : ι → ℝ}
    (hF : ∀ i ∈ t, HolAlg S (F i) α (Kf i)) (hK : ∀ i ∈ t, 0 ≤ Kf i) :
    HolAlg S (fun x => ∑ i ∈ t, F i x) α (∑ i ∈ t, Kf i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero (S := S) (α := α) le_rfl
  | insert k t hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hF k (mem_insert_self k t)).add
      (ih (fun i hi => hF i (mem_insert_of_mem hi)) fun i hi => hK i (mem_insert_of_mem hi))

theorem prod {ι : Type*} (t : Finset ι) {F : ι → X → ℝ} {Kf : ι → ℝ}
    (hF : ∀ i ∈ t, HolAlg S (F i) α (Kf i)) :
    HolAlg S (fun x => ∏ i ∈ t, F i x) α (∏ i ∈ t, Kf i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using const (S := S) (α := α) (c := (1 : ℝ)) (by simp)
  | insert k t hk ih =>
    simp only [Finset.prod_insert hk]
    exact (hF k (mem_insert_self k t)).mul (ih fun i hi => hF i (mem_insert_of_mem hi))

/-- Scalar step of `prod_sub`. -/
theorem prod_sub_step {m N δ : ℝ} (hN : 1 ≤ N) (hδ : 0 ≤ δ) (P : ℝ)
    (hP : 0 ≤ P) : N * (m * P * δ) + δ * P ≤ (m + 1) * (N * P) * δ := by
  have : 0 ≤ (N - 1) * P * δ := by positivity
  nlinarith

/-- First-order product estimate: `‖∏ fᵢ - ∏ gᵢ‖ ≤ #t Nᵗ δ` for `‖fᵢ‖, ‖gᵢ‖ ≤ N`,
`‖fᵢ - gᵢ‖ ≤ δ`, `N ≥ 1`. -/
theorem prod_sub {ι : Type*} (t : Finset ι) {F G : ι → X → ℝ} {N δ : ℝ} (hN : 1 ≤ N)
    (hδ : 0 ≤ δ) (hF : ∀ i ∈ t, HolAlg S (F i) α N) (hG : ∀ i ∈ t, HolAlg S (G i) α N)
    (hFG : ∀ i ∈ t, HolAlg S (fun x => F i x - G i x) α δ) :
    HolAlg S (fun x => ∏ i ∈ t, F i x - ∏ i ∈ t, G i x) α (t.card * N ^ t.card * δ) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero (S := S) (α := α) le_rfl
  | insert k t hk ih =>
    have ih' := ih (fun i hi => hF i (mem_insert_of_mem hi))
      (fun i hi => hG i (mem_insert_of_mem hi)) fun i hi => hFG i (mem_insert_of_mem hi)
    have hGp : HolAlg S (fun x => ∏ i ∈ t, G i x) α (N ^ t.card) := by
      have := prod t fun i hi => hG i (mem_insert_of_mem hi)
      simpa using this
    have h1 := ((hF k (mem_insert_self k t)).mul ih').add
      ((hFG k (mem_insert_self k t)).mul hGp)
    refine (h1.congr fun x => ?_).mono ?_
    · simp only [Finset.prod_insert hk]; ring
    · rw [Finset.card_insert_of_notMem hk, pow_succ]
      push_cast
      have := prod_sub_step (m := (t.card : ℝ)) hN hδ (N ^ t.card)
        (by positivity)
      nlinarith

/-- The linear part of the expansion of `∏_{i ∈ t} (cᵢ + bᵢ)` (difference form). -/
theorem prod_lin_insert {ι : Type*} [DecidableEq ι] {t : Finset ι} {k : ι} (hk : k ∉ t)
    (c d : ι → ℝ) :
    ∑ i ∈ insert k t, d i * ∏ j ∈ (insert k t).erase i, c j =
      d k * ∏ j ∈ t, c j + c k * ∑ i ∈ t, d i * ∏ j ∈ t.erase i, c j := by
  rw [Finset.sum_insert hk, Finset.erase_insert hk, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≠ k := fun h => hk (h ▸ hi)
  rw [Finset.erase_insert_of_ne hik.symm,
    Finset.prod_insert fun h => hk (Finset.mem_of_mem_erase h)]
  ring

/-- Scalar step of `prod_rem`. -/
theorem prod_rem_step {m M N r δ P : ℝ} (hm : 0 ≤ m) (hM : 0 ≤ M) (hMN : M + 1 ≤ N)
    (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hP : 0 ≤ P) :
    M * (m ^ 2 * P * r * δ) + δ * (m * P * r) + r * (m * P * δ) ≤
      (m + 1) ^ 2 * (N * P) * r * δ := by
  have h0 : 0 ≤ P * r * δ := by positivity
  have h1 : M * m ^ 2 + 2 * m ≤ (m + 1) ^ 2 * N := by nlinarith
  have := mul_le_mul_of_nonneg_right h1 h0
  nlinarith

/-- **Second-order product estimate.** For `‖cᵢ‖ ≤ M`, `‖bᵢ‖, ‖b'ᵢ‖ ≤ r`, `‖bᵢ - b'ᵢ‖ ≤ δ`
and `N ≥ M + r + 1`:
`‖∏(c + b) - ∏(c + b') - ∑ᵢ (bᵢ - b'ᵢ) ∏_{j ≠ i} cⱼ‖ ≤ #t² Nᵗ r δ`. -/
theorem prod_rem {ι : Type*} [DecidableEq ι] (t : Finset ι) {c b b' : ι → X → ℝ}
    {M N r δ : ℝ} (hM : 0 ≤ M) (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hN : M + r + 1 ≤ N)
    (hc : ∀ i ∈ t, HolAlg S (c i) α M) (hb : ∀ i ∈ t, HolAlg S (b i) α r)
    (hb' : ∀ i ∈ t, HolAlg S (b' i) α r)
    (hbb : ∀ i ∈ t, HolAlg S (fun x => b i x - b' i x) α δ) :
    HolAlg S (fun x => ∏ i ∈ t, (c i x + b i x) - ∏ i ∈ t, (c i x + b' i x) -
      ∑ i ∈ t, (b i x - b' i x) * ∏ j ∈ t.erase i, c j x) α
      ((t.card : ℝ) ^ 2 * N ^ t.card * r * δ) := by
  induction t using Finset.induction_on with
  | empty => simpa using zero (S := S) (α := α) le_rfl
  | insert k t hk ih =>
    have hN1 : 1 ≤ N := by linarith
    have hcN : ∀ i ∈ t, HolAlg S (c i) α N := fun i hi =>
      (hc i (mem_insert_of_mem hi)).mono (by linarith)
    have hcb : ∀ i ∈ t, HolAlg S (fun x => c i x + b i x) α N := fun i hi =>
      ((hc i (mem_insert_of_mem hi)).add (hb i (mem_insert_of_mem hi))).mono (by linarith)
    have hcb' : ∀ i ∈ t, HolAlg S (fun x => c i x + b' i x) α N := fun i hi =>
      ((hc i (mem_insert_of_mem hi)).add (hb' i (mem_insert_of_mem hi))).mono (by linarith)
    have ih' := ih (fun i hi => hc i (mem_insert_of_mem hi))
      (fun i hi => hb i (mem_insert_of_mem hi)) (fun i hi => hb' i (mem_insert_of_mem hi))
      fun i hi => hbb i (mem_insert_of_mem hi)
    -- `P - Q` with `Q = ∏ c`
    have hPQ := prod_sub t (F := fun i x => c i x + b i x) (G := c) hN1 hr hcb hcN
      fun i hi => (hb i (mem_insert_of_mem hi)).congr fun x => by ring
    have hPP' := prod_sub t (F := fun i x => c i x + b i x) (G := fun i x => c i x + b' i x)
      hN1 hδ hcb hcb' fun i hi => (hbb i (mem_insert_of_mem hi)).congr fun x => by ring
    have h1 := (((hc k (mem_insert_self k t)).mul ih').add
      ((hbb k (mem_insert_self k t)).mul hPQ)).add ((hb' k (mem_insert_self k t)).mul hPP')
    refine (h1.congr fun x => ?_).mono ?_
    · simp only [Finset.prod_insert hk]
      rw [prod_lin_insert hk (fun j => c j x) (fun i => b i x - b' i x)]
      ring
    · rw [Finset.card_insert_of_notMem hk]
      push_cast
      have := prod_rem_step (m := (t.card : ℝ)) (P := N ^ t.card) (by positivity) hM
        (by linarith) hr hδ (by positivity)
      exact this.trans (le_of_eq (by ring))

end HolAlg

/-- **The linear part of `det (A + B)`**: summing the first-order terms of the Leibniz
expansion gives `∑ₖₗ adj(A)ₗₖ Bₖₗ`. -/
theorem sum_perm_lin_eq_adjugate {n : ℕ} (A D : Matrix (Fin n) (Fin n) ℝ) :
    ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ i, D (σ i) i * ∏ j ∈ Finset.univ.erase i, A (σ j) j =
      ∑ k, ∑ l, A.adjugate l k * D k l := by
  have key : ∀ (σ : Equiv.Perm (Fin n)) (k l : Fin n),
      ∏ j, (A.updateRow k (Pi.single l 1)) (σ j) j =
        if σ l = k then ∏ j ∈ Finset.univ.erase l, A (σ j) j else 0 := by
    intro σ k l
    split_ifs with h
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
      rw [h, Matrix.updateRow_self, Pi.single_eq_same, one_mul]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjl : j ≠ l := Finset.ne_of_mem_erase hj
      have : σ j ≠ k := fun h' => hjl (σ.injective (h'.trans h.symm))
      rw [Matrix.updateRow_ne this]
    · refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm k)) ?_
      have hne : σ.symm k ≠ l := fun h' => h (by rw [← h', Equiv.apply_symm_apply])
      rw [Equiv.apply_symm_apply, Matrix.updateRow_self, Pi.single_eq_of_ne hne]
  have hadj : ∀ k l, A.adjugate l k = ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * if σ l = k then ∏ j ∈ Finset.univ.erase l, A (σ j) j
        else 0 := fun k l => by
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [key, Units.smul_def, zsmul_eq_mul]
  simp_rw [hadj, Finset.sum_mul]
  calc ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ i, D (σ i) i * ∏ j ∈ Finset.univ.erase i, A (σ j) j
      = ∑ σ : Equiv.Perm (Fin n), ∑ l, ∑ k, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (if σ l = k then ∏ j ∈ Finset.univ.erase l, A (σ j) j else 0) * D k l := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_eq_single (σ l)]
        · simp only [ite_true]; ring
        · intro k _ hk
          rw [ite_eq_right_iff.2 fun h => absurd h.symm hk]; ring
        · intro h; exact absurd (Finset.mem_univ _) h
    _ = ∑ l, ∑ σ : Equiv.Perm (Fin n), ∑ k, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (if σ l = k then ∏ j ∈ Finset.univ.erase l, A (σ j) j else 0) * D k l :=
        Finset.sum_comm
    _ = ∑ l, ∑ k, ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (if σ l = k then ∏ j ∈ Finset.univ.erase l, A (σ j) j else 0) * D k l :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- **Quadratic remainder of `det` in `C^α`.** For matrix fields with `‖Aₖₗ‖ ≤ M`,
`‖Bₖₗ‖, ‖B'ₖₗ‖ ≤ r`, `‖Bₖₗ - B'ₖₗ‖ ≤ δ` (`HolAlg` bounds on `S`) and `N ≥ M + r + 1`,
`det(A + B) - det(A + B') - ∑ adj(A)ₗₖ (B - B')ₖₗ` is bounded by `n! n² Nⁿ r δ`. -/
theorem HolAlg.det_rem {n : ℕ} {S : Set X} {α : ℝ} {A B B' : X → Matrix (Fin n) (Fin n) ℝ}
    {M N r δ : ℝ} (hM : 0 ≤ M) (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hN : M + r + 1 ≤ N)
    (hA : ∀ k l, HolAlg S (fun x => A x k l) α M) (hB : ∀ k l, HolAlg S (fun x => B x k l) α r)
    (hB' : ∀ k l, HolAlg S (fun x => B' x k l) α r)
    (hBB : ∀ k l, HolAlg S (fun x => B x k l - B' x k l) α δ) :
    HolAlg S (fun x => (A x + B x).det - (A x + B' x).det -
      ∑ k, ∑ l, (A x).adjugate l k * (B x k l - B' x k l)) α
      (Fintype.card (Equiv.Perm (Fin n)) * ((n : ℝ) ^ 2 * N ^ n * r * δ)) := by
  have hσ : ∀ σ : Equiv.Perm (Fin n), HolAlg S (fun x => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      (∏ i, (A x (σ i) i + B x (σ i) i) - ∏ i, (A x (σ i) i + B' x (σ i) i) -
        ∑ i, (B x (σ i) i - B' x (σ i) i) * ∏ j ∈ Finset.univ.erase i, A x (σ j) j)) α
      ((n : ℝ) ^ 2 * N ^ n * r * δ) := fun σ => by
    have h := HolAlg.prod_rem Finset.univ (c := fun i x => A x (σ i) i)
      (b := fun i x => B x (σ i) i) (b' := fun i x => B' x (σ i) i) hM hr hδ hN
      (fun i _ => hA _ _) (fun i _ => hB _ _) (fun i _ => hB' _ _) fun i _ => hBB _ _
    simp only [Finset.card_univ, Fintype.card_fin] at h
    refine (h.const_mul _).mono (le_of_eq ?_)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
  have hN0 : 0 ≤ N := by linarith
  have hs := HolAlg.sum Finset.univ (fun σ _ => hσ σ) fun σ _ => by positivity
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  refine hs.congr fun x => ?_
  have hlin := sum_perm_lin_eq_adjugate (A x) (B x - B' x)
  simp only [Matrix.sub_apply] at hlin
  rw [Matrix.det_apply, Matrix.det_apply, ← hlin, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul, Matrix.add_apply]
  ring

end MongeAmpere

end
