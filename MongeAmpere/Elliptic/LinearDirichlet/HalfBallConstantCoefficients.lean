/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.LinearDirichlet.HalfBallLaplace
public import MongeAmpere.Elliptic.LinearDirichlet.C2AlphaComposition

/-!
# Constant-coefficient normalisation at the flat boundary

Step L6a of the linear Schauder theory used in the continuity method for (F7).
The half-ball estimate L5d needs constant coefficients `a` with `a e = c e`. A general symmetric
`θ`-elliptic constant `A` is brought to that form by the shear `y ↦ y + ⟪y, e⟫ m`,
`m = A e / ⟪A e, e⟫ - e` (`m ⊥ e`), which fixes the flat part `T` pointwise and preserves
`{⟪x, e⟫ > 0}`; no Cholesky factorisation or matrix square root is needed. Pull-backs of
`C^{2,α}` bounds under linear maps go through `hasC2AlphaBound_comp`.

## Main results

* `shear`, `shear_shear_neg`, `shear_neg_shear`, `norm_shear_le`, `inner_shear`.
* `sum_conj_apply`: `∑ a'ᵢⱼ B (P eᵢ) (P eⱼ) = ∑ Aₖₗ B eₖ eₗ` for `a' = Q A Qᵀ`, `P Q = id`.
* `fderiv_fderiv_comp_clm`, `hasC2AlphaBound_comp_clm`: composition with a linear map.
* `exists_hasC2AlphaBound_halfBall_general`: the half-ball estimate for a general constant `A`.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

section Coord

theorem sum_smul_stdE_apply (x : Fin n → ℝ) (k : Fin n) :
    (∑ i, x i • stdE i : E n) k = x k := by
  simp [stdE, Pi.single_apply]

theorem inner_eq_sum_mul (x y : E n) : inner ℝ x y = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

theorem abs_apply_le_norm_shear (x : E n) (i : Fin n) : |x i| ≤ ‖x‖ := by
  have := abs_real_inner_le_norm (stdE i) x
  rwa [inner_stdE, norm_stdE, one_mul] at this

theorem sum_four_comm (F : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, F i j k l = ∑ k, ∑ l, ∑ i, ∑ j, F i j k l := by
  calc ∑ i, ∑ j, ∑ k, ∑ l, F i j k l = ∑ i, ∑ k, ∑ j, ∑ l, F i j k l :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, ∑ l, F i j k l := Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ l, ∑ j, F i j k l :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ i, ∑ j, F i j k l := Finset.sum_congr rfl fun k _ => Finset.sum_comm

/-- `B (∑ xᵢ uᵢ) (∑ yⱼ vⱼ) = ∑ xᵢ yⱼ B uᵢ vⱼ`. -/
theorem bilin_sum_sum (B : (E n) →L[ℝ] (E n) →L[ℝ] ℝ) (x y : Fin n → ℝ) (u v : Fin n → E n) :
    B (∑ i, x i • u i) (∑ j, y j • v j) = ∑ i, ∑ j, x i * y j * B (u i) (v j) := by
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Change of variables in `∑ aᵢⱼ B eᵢ eⱼ`: with `a'ᵢⱼ = ∑ₖₗ Aₖₗ (Q eₖ)ᵢ (Q eₗ)ⱼ` and
`P ∘ Q = id`, `∑ a'ᵢⱼ B (P eᵢ) (P eⱼ) = ∑ Aₖₗ B eₖ eₗ`. -/
theorem sum_conj_apply (A : Fin n → Fin n → ℝ) (P Q : (E n) →L[ℝ] (E n))
    (hPQ : ∀ x, P (Q x) = x) (B : (E n) →L[ℝ] (E n) →L[ℝ] ℝ) :
    ∑ i, ∑ j, (∑ k, ∑ l, A k l * Q (stdE k) i * Q (stdE l) j) * B (P (stdE i)) (P (stdE j)) =
      ∑ k, ∑ l, A k l * B (stdE k) (stdE l) := by
  have hx : ∀ k, (∑ i, Q (stdE k) i • P (stdE i)) = stdE k := fun k => by
    simp only [← map_smul, ← map_sum, sum_smul_stdE, hPQ]
  have key : ∀ k l, B (stdE k) (stdE l) =
      ∑ i, ∑ j, Q (stdE k) i * Q (stdE l) j * B (P (stdE i)) (P (stdE j)) := fun k l => by
    rw [← bilin_sum_sum, hx, hx]
  simp only [key, Finset.mul_sum, Finset.sum_mul]
  rw [sum_four_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Coord

section Shear

variable {e m : E n}

/-- The shear `y ↦ y + ⟪y, e⟫ m`. -/
noncomputable def shear (e m : E n) : (E n) →L[ℝ] (E n) :=
  ContinuousLinearMap.id ℝ (E n) + (innerSL ℝ e).smulRight m

theorem shear_apply (e m y : E n) : shear e m y = y + inner ℝ y e • m := by
  simp [shear, real_inner_comm]

theorem inner_shear (hm : inner ℝ m e = 0) (y : E n) :
    inner ℝ (shear e m y) e = inner ℝ y e := by
  rw [shear_apply, inner_add_left, real_inner_smul_left, hm, mul_zero, add_zero]

theorem shear_shear_neg (hm : inner ℝ m e = 0) (y : E n) :
    shear e (-m) (shear e m y) = y := by
  have hm' : inner ℝ (-m) e = 0 := by rw [inner_neg_left, hm, neg_zero]
  rw [shear_apply (m := -m), inner_shear hm, shear_apply]
  simp

theorem shear_neg_shear (hm : inner ℝ m e = 0) (y : E n) :
    shear e m (shear e (-m) y) = y := by
  have hm' : inner ℝ (-m) e = 0 := by rw [inner_neg_left, hm, neg_zero]
  rw [shear_apply (m := m), inner_shear hm', shear_apply]
  simp

theorem norm_shear_le (he : ‖e‖ = 1) : ‖shear e m‖ ≤ 1 + ‖m‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  rw [shear_apply]
  calc ‖y + inner ℝ y e • m‖ ≤ ‖y‖ + ‖inner ℝ y e • m‖ := norm_add_le _ _
    _ = ‖y‖ + |inner ℝ y e| * ‖m‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖y‖ + ‖y‖ * ‖m‖ := by
        gcongr
        have := abs_real_inner_le_norm y e
        rwa [he, mul_one] at this
    _ = (1 + ‖m‖) * ‖y‖ := by ring

end Shear

section Comp

theorem fderiv_fderiv_comp_clm {U : Set (E n)} (hU : IsOpen U) {u : (E n) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (P : (E n) →L[ℝ] (E n)) {y : E n} (hy : P y ∈ U) (h k : E n) :
    fderiv ℝ (fderiv ℝ (fun z => u (P z))) y h k = fderiv ℝ (fderiv ℝ u) (P y) (P h) (P k) := by
  have hV : IsOpen (P ⁻¹' U) := hU.preimage P.continuous
  rw [fderiv_fderiv_comp_apply hU hV hu P.contDiff.contDiffOn (fun z hz => hz) hy]
  have h1 : fderiv ℝ P = fun _ => P := funext fun z => P.fderiv
  have h2 : ∀ z, fderiv ℝ (fun _ : E n => P) z = 0 := fun z => fderiv_const_apply P
  rw [h1, h2]
  simp

theorem hasC2AlphaBound_comp_clm {U V : Set (E n)} {u : (E n) → ℝ} {α C L D : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hVo : IsOpen V) (hVc : Convex ℝ V)
    (hVD : ∀ y ∈ V, ∀ z ∈ V, dist y z ≤ D) (hu : MongeAmpere.HasC2AlphaBound U u α C)
    (P : (E n) →L[ℝ] (E n)) (hPV : MapsTo P V U) (hL : 0 ≤ L) (hP : ‖P‖ ≤ L) :
    MongeAmpere.HasC2AlphaBound V (fun y => u (P y)) α
      ((2 * max 1 L ^ 3 + 3 * max 1 L ^ 2 * D ^ (1 - α)) * C) := by
  have h1 : fderiv ℝ P = fun _ => P := funext fun z => P.fderiv
  have h2 : ∀ z, fderiv ℝ (fun _ : E n => P) z = 0 := fun z => fderiv_const_apply P
  refine hasC2AlphaBound_comp hα₀ hα₁ hVo hVc hVD hu P.contDiff.contDiffOn hPV
    (fun y _ => by rw [h1]; exact hP)
    (fun y _ => by rw [h1, h2, ContinuousLinearMap.opNorm_zero]; exact hL)
    (fun y _ z _ => by
      rw [h1, h2, h2]
      refine (norm_sub_le (0 : (E n) →L[ℝ] (E n) →L[ℝ] E n) 0).trans ?_
      rw [ContinuousLinearMap.opNorm_zero, add_zero]
      positivity)

end Comp

/-- **Half-ball Schauder estimate for a general constant-coefficient operator (L6a)**: for a
symmetric `θ`-elliptic constant matrix `A` (no eigenvector condition), `u ∈ C^{2,α}` on
`B₁⁺ = B₁ ∩ {⟪x, e⟫ > 0}` (qualitatively), continuous up to the flat part `T` and vanishing
there, with `∑ Aᵢⱼ Dᵢⱼu = f` on `B₁⁺`: `‖u‖_{C^{2,α}(B_ρ⁺)} ≤ C (|u|_{0,B₁⁺} + ‖f‖_{C^α(B₁⁺)})`,
`C, ρ` depending on `n, e, α, θ` only. Proof: with `c = ⟪A e, e⟫` and `m = A e / c - e ⊥ e`,
the scaled shear `P = s (y ↦ y + ⟪y, e⟫ m)` preserves `{t > 0}` and `T`, and conjugates `A`
to `a' = Q A Qᵀ` (`Q = P⁻¹`) with `a' e = s⁻² c e`; apply
`exists_hasC2AlphaBound_halfBall_const` to `u ∘ P` and pull back by `Q`. -/
theorem exists_hasC2AlphaBound_halfBall_general [NeZero n] {e : E n} (he : ‖e‖ = 1)
    {α θ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : 0 < θ) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ∀ (A : Matrix (Fin n) (Fin n) ℝ) (u f : (E n) → ℝ) (M K : ℝ),
      A.IsSymm →
      (∀ ξ : E n, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j ∧
        ∑ i, ∑ j, A i j * ξ i * ξ j ≤ θ⁻¹ * ‖ξ‖ ^ 2) →
      (∀ i j, |A i j| ≤ θ⁻¹) →
      (∃ C' : ℝ, MongeAmpere.HasC2AlphaBound (unitHalfBall e) u α C') →
      ContinuousOn u (ball (0 : E n) 1 ∩ {x | 0 ≤ inner ℝ x e}) →
      (∀ x ∈ ball (0 : E n) 1, inner ℝ x e = 0 → u x = 0) →
      (∀ x ∈ unitHalfBall e, ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ u) x (stdE i) (stdE j) = f x) →
      CAlphaBound (unitHalfBall e) f α K →
      (∀ x ∈ unitHalfBall e, |u x| ≤ M) →
      MongeAmpere.HasC2AlphaBound (ball (0 : E n) ρ ∩ upperH e) u α (C * (M + K)) := by
  set κ := θ⁻¹ with hκ
  have hκ0 : 0 < κ := inv_pos.2 hθ
  set Mm := κ * (n * n * κ) + 1 with hMm
  have hMm1 : 1 ≤ Mm := by rw [hMm]; have : 0 ≤ κ * (n * n * κ) := by positivity
                           linarith
  set Λ := (1 + Mm) ^ 2 with hΛ
  have hΛ1 : 1 ≤ Λ := by rw [hΛ]; nlinarith
  have hΛ0 : 0 < Λ := by linarith
  set θ' := θ / ((n * n + 1) * Λ ^ 2) with hθ'
  have hθ'0 : 0 < θ' := by positivity
  have hθ'inv : θ'⁻¹ = (n * n + 1) * Λ ^ 2 * κ := by
    rw [hθ', hκ]; field_simp
  obtain ⟨C6, hC60, hL5⟩ := exists_hasC2AlphaBound_halfBall_const (n := n) he hα₀ hα₁ hθ'0
  set ρ := 1 / (2 * Λ) with hρ
  refine ⟨(2 * max 1 Λ ^ 3 + 3 * max 1 Λ ^ 2 * 2 ^ (1 - α)) * C6, ρ, by positivity,
    by positivity, ?_⟩
  rintro A u f M K hsym hell hbd ⟨C', hu⟩ huc hu0 heq hf hM
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hA : ∀ i j, A i j = A j i := fun i j => hsym.apply j i
  have hei : ∀ i, |e i| ≤ 1 := fun i => by simpa [he] using abs_apply_le_norm_shear e i
  -- `A e`, `c = ⟪A e, e⟫`, `m`
  set Ae : E n := ∑ i, (∑ j, A i j * e j) • stdE i with hAe
  have hAe_apply : ∀ k, Ae k = ∑ j, A k j * e j := fun k => sum_smul_stdE_apply _ k
  set c := ∑ i, ∑ j, A i j * e i * e j with hc
  have hAee : inner ℝ Ae e = c := by
    rw [inner_eq_sum_mul, hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hAe_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hcθ : θ ≤ c := by have := (hell e).1; rwa [he, one_pow, mul_one] at this
  have hc0 : 0 < c := hθ.trans_le hcθ
  have hcinv : c⁻¹ ≤ κ := inv_anti₀ hθ hcθ
  set m : E n := c⁻¹ • Ae - e with hm
  have hme : inner ℝ m e = 0 := by
    rw [hm, inner_sub_left, real_inner_smul_left, hAee, hee, inv_mul_cancel₀ hc0.ne', sub_self]
  have hAenorm : ‖Ae‖ ≤ n * n * κ := by
    calc ‖Ae‖ ≤ ∑ i, ‖(∑ j, A i j * e j) • (stdE i : E n)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, κ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_smul, norm_stdE, mul_one, Real.norm_eq_abs]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]
          calc |A i j| * |e j| ≤ κ * 1 := mul_le_mul (hbd i j) (hei j) (abs_nonneg _) hκ0.le
            _ = κ := mul_one _
      _ = n * n * κ := by simp; ring
  have hmnorm : ‖m‖ ≤ Mm := by
    calc ‖m‖ ≤ ‖c⁻¹ • Ae‖ + ‖e‖ := norm_sub_le _ _
      _ = c⁻¹ * ‖Ae‖ + 1 := by rw [norm_smul, he, Real.norm_of_nonneg (inv_nonneg.2 hc0.le)]
      _ ≤ κ * (n * n * κ) + 1 := by gcongr
  -- the scaled shear and its inverse
  set s := (1 + ‖m‖)⁻¹ with hs
  have hs0 : 0 < s := by positivity
  set P : (E n) →L[ℝ] (E n) := s • shear e m with hP
  set Q : (E n) →L[ℝ] (E n) := s⁻¹ • shear e (-m) with hQ
  have hPQ : ∀ x, P (Q x) = x := fun x => by
    simp only [hP, hQ, smul_apply, map_smul, smul_smul, shear_neg_shear hme]
    rw [inv_mul_cancel₀ hs0.ne', one_smul]
  have hQP : ∀ x, Q (P x) = x := fun x => by
    simp only [hP, hQ, smul_apply, map_smul, smul_smul, shear_shear_neg hme]
    rw [mul_inv_cancel₀ hs0.ne', one_smul]
  have hPn : ‖P‖ ≤ 1 := by
    rw [hP, norm_smul, Real.norm_of_nonneg hs0.le]
    calc s * ‖shear e m‖ ≤ s * (1 + ‖m‖) := by gcongr; exact norm_shear_le he
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hQn : ‖Q‖ ≤ Λ := by
    rw [hQ, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs0.le), hs, inv_inv]
    calc (1 + ‖m‖) * ‖shear e (-m)‖ ≤ (1 + ‖m‖) * (1 + ‖-m‖) := by
          gcongr; exact norm_shear_le he
      _ ≤ (1 + Mm) * (1 + Mm) := by rw [norm_neg]; gcongr
      _ = Λ := by rw [hΛ]; ring
  have hPe : ∀ y, inner ℝ (P y) e = s * inner ℝ y e := fun y => by
    rw [hP, smul_apply, real_inner_smul_left, inner_shear hme]
  have hme' : inner ℝ (-m) e = 0 := by rw [inner_neg_left, hme, neg_zero]
  have hQe : ∀ y, inner ℝ (Q y) e = s⁻¹ * inner ℝ y e := fun y => by
    rw [hQ, smul_apply, real_inner_smul_left, inner_shear hme']
  have hPnorm : ∀ y, ‖P y‖ ≤ ‖y‖ := fun y =>
    (P.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg y) hPn)
  have hQnorm : ∀ y, ‖Q y‖ ≤ Λ * ‖y‖ := fun y =>
    (Q.le_opNorm y).trans (mul_le_mul_of_nonneg_right hQn (norm_nonneg y))
  have hPball : ∀ {y : E n}, y ∈ ball (0 : E n) 1 → P y ∈ ball (0 : E n) 1 := fun hy => by
    rw [mem_ball, dist_zero_right] at hy ⊢; exact (hPnorm _).trans_lt hy
  have hPhalf : MapsTo P (unitHalfBall e) (unitHalfBall e) := fun y hy =>
    ⟨hPball hy.1, by change 0 < inner ℝ (P y) e; rw [hPe]; exact mul_pos hs0 hy.2⟩
  -- the transformed problem
  set w : (E n) → ℝ := fun y => u (P y) with hw
  set a' : Fin n → Fin n → ℝ := fun i j => ∑ k, ∑ l, A k l * Q (stdE k) i * Q (stdE l) j
    with ha'
  have hwreg := hasC2AlphaBound_comp_clm (D := 2) hα₀ hα₁.le (isOpen_unitHalfBall e)
    (convex_unitHalfBall e) (fun y hy z hz => by
      have h1 := hy.1; have h2 := hz.1
      rw [mem_ball, dist_zero_right] at h1 h2
      calc dist y z ≤ ‖y‖ + ‖z‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
        _ ≤ 2 := by linarith) hu P hPhalf zero_le_one hPn
  have hweq : ∀ y ∈ unitHalfBall e,
      ∑ i, ∑ j, a' i j * fderiv ℝ (fderiv ℝ w) y (stdE i) (stdE j) = f (P y) := by
    intro y hy
    have hD : ∀ i j, fderiv ℝ (fderiv ℝ w) y (stdE i) (stdE j) =
        fderiv ℝ (fderiv ℝ u) (P y) (P (stdE i)) (P (stdE j)) := fun i j =>
      fderiv_fderiv_comp_clm (isOpen_unitHalfBall e) hu.2.1 P (hPhalf hy) _ _
    simp only [hD]
    rw [sum_conj_apply A P Q hPQ, heq _ (hPhalf hy)]
  have hηdef : ∀ ξ : E n, ∑ i, ∑ j, a' i j * ξ i * ξ j =
      ∑ k, ∑ l, A k l * inner ℝ (Q (stdE k)) ξ * inner ℝ (Q (stdE l)) ξ := by
    intro ξ
    simp only [ha', inner_eq_sum_mul, Finset.sum_mul, Finset.mul_sum]
    rw [sum_four_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hθ'le : θ' ≤ θ := by
    rw [hθ']
    have hn : (1 : ℝ) ≤ n * n + 1 := by have := mul_self_nonneg (n : ℝ); linarith
    exact div_le_self hθ.le (one_le_mul_of_one_le_of_one_le hn (one_le_pow₀ hΛ1))
  have hη : ∀ ξ : E n, θ' * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a' i j * ξ i * ξ j ∧
      ∑ i, ∑ j, a' i j * ξ i * ξ j ≤ θ'⁻¹ * ‖ξ‖ ^ 2 := by
    intro ξ
    set η : E n := ∑ k, inner ℝ (Q (stdE k)) ξ • stdE k with hηv
    have hηk : ∀ k, η k = inner ℝ (Q (stdE k)) ξ := fun k => sum_smul_stdE_apply _ k
    have hηz : ∀ z, inner ℝ η z = inner ℝ (Q z) ξ := by
      intro z
      conv_rhs => rw [← sum_smul_stdE z]
      rw [hηv, map_sum, sum_inner, sum_inner]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, real_inner_smul_left, real_inner_smul_left, inner_stdE]
      ring
    have h1 : ‖η‖ ≤ Λ * ‖ξ‖ := by
      have h : ‖η‖ * ‖η‖ ≤ (Λ * ‖ξ‖) * ‖η‖ := by
        calc ‖η‖ * ‖η‖ = inner ℝ η η := (real_inner_self_eq_norm_mul_norm η).symm
          _ = inner ℝ (Q η) ξ := hηz η
          _ ≤ ‖Q η‖ * ‖ξ‖ := real_inner_le_norm _ _
          _ ≤ (Λ * ‖η‖) * ‖ξ‖ := by gcongr; exact hQnorm η
          _ = (Λ * ‖ξ‖) * ‖η‖ := by ring
      rcases (norm_nonneg η).eq_or_lt with h0 | hpos
      · rw [← h0]; positivity
      · exact le_of_mul_le_mul_right h hpos
    have h2 : ‖ξ‖ ≤ ‖η‖ := by
      have h : ‖ξ‖ * ‖ξ‖ ≤ ‖η‖ * ‖ξ‖ := by
        calc ‖ξ‖ * ‖ξ‖ = inner ℝ ξ ξ := (real_inner_self_eq_norm_mul_norm ξ).symm
          _ = inner ℝ (Q (P ξ)) ξ := by rw [hQP]
          _ = inner ℝ η (P ξ) := (hηz _).symm
          _ ≤ ‖η‖ * ‖P ξ‖ := real_inner_le_norm _ _
          _ ≤ ‖η‖ * ‖ξ‖ := by gcongr; exact hPnorm ξ
      rcases (norm_nonneg ξ).eq_or_lt with h0 | hpos
      · rw [← h0]; exact norm_nonneg _
      · exact le_of_mul_le_mul_right h hpos
    rw [hηdef]
    simp only [← hηk]
    obtain ⟨l1, l2⟩ := hell η
    constructor
    · calc θ' * ‖ξ‖ ^ 2 ≤ θ * ‖η‖ ^ 2 := by gcongr
        _ ≤ _ := l1
    · refine l2.trans ?_
      rw [hθ'inv]
      have h3 : ‖η‖ ^ 2 ≤ Λ ^ 2 * ‖ξ‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hn : (1 : ℝ) ≤ n * n + 1 := by have := mul_self_nonneg (n : ℝ); linarith
      calc θ⁻¹ * ‖η‖ ^ 2 ≤ κ * (Λ ^ 2 * ‖ξ‖ ^ 2) := mul_le_mul_of_nonneg_left h3 hκ0.le
        _ = 1 * (Λ ^ 2 * κ * ‖ξ‖ ^ 2) := by ring
        _ ≤ (n * n + 1) * (Λ ^ 2 * κ * ‖ξ‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hn (by positivity)
        _ = (n * n + 1) * Λ ^ 2 * κ * ‖ξ‖ ^ 2 := by ring
  have hbd' : ∀ i j, |a' i j| ≤ θ'⁻¹ := by
    intro i j
    have hX : ∀ k l, |Q (stdE k) i * Q (stdE l) j| ≤ Λ * Λ := fun k l => by
      have hk : |Q (stdE k) i| ≤ Λ := (abs_apply_le_norm_shear _ i).trans
        ((hQnorm _).trans (by rw [norm_stdE, mul_one]))
      have hl : |Q (stdE l) j| ≤ Λ := (abs_apply_le_norm_shear _ j).trans
        ((hQnorm _).trans (by rw [norm_stdE, mul_one]))
      rw [abs_mul]; exact mul_le_mul hk hl (abs_nonneg _) hΛ0.le
    have := abs_sum_sum_mul_le (a := fun k l => A k l)
      (X := fun k l => Q (stdE k) i * Q (stdE l) j) hbd hX
    have he' : a' i j = ∑ k, ∑ l, A k l * (Q (stdE k) i * Q (stdE l) j) :=
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [he']
    refine this.trans ?_
    rw [hθ'inv]
    have hn : (n : ℝ) * n ≤ n * n + 1 := by linarith
    calc (n : ℝ) * n * (κ * (Λ * Λ)) = (n * n) * (Λ ^ 2 * κ) := by ring
      _ ≤ (n * n + 1) * (Λ ^ 2 * κ) := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = (n * n + 1) * Λ ^ 2 * κ := by ring
  have hsym' : (Matrix.of a').IsSymm := Matrix.IsSymm.ext fun i j => by
    simp only [Matrix.of_apply, ha']
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hA]; ring
  have hQcomp : ∀ x i, (Q x) i = ∑ k, x k * Q (stdE k) i := fun x i => by
    conv_lhs => rw [← sum_smul_stdE x]
    simp [map_sum, map_smul]
  have hQAe : Q Ae = (c * s⁻¹) • e := by
    have h1 : Ae = c • shear e m e := by
      rw [shear_apply, hee, one_smul, hm, smul_add, smul_sub, smul_smul,
        mul_inv_cancel₀ hc0.ne', one_smul]
      abel
    have h2 : shear e m e = s⁻¹ • P e := by
      rw [hP, smul_apply, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
    rw [h1, h2, map_smul, map_smul, hQP, smul_smul]
  have hae' : ∀ i, ∑ j, a' i j * e j = (s⁻¹ * s⁻¹ * c) * e i := by
    intro i
    have hQl : ∀ l, ∑ j, Q (stdE l) j * e j = s⁻¹ * e l := fun l => by
      rw [← inner_eq_sum_mul, hQe, inner_stdE]
    calc ∑ j, a' i j * e j = ∑ k, ∑ l, A k l * Q (stdE k) i * (∑ j, Q (stdE l) j * e j) := by
          simp only [ha', Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
      _ = s⁻¹ * ∑ k, Ae k * Q (stdE k) i := by
          simp only [hQl, hAe_apply, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      _ = (s⁻¹ * s⁻¹ * c) * e i := by
          rw [← hQcomp, hQAe]
          simp only [PiLp.smul_apply, smul_eq_mul]
          ring
  have hwc : ContinuousOn w (ball (0 : E n) 1 ∩ {x | 0 ≤ inner ℝ x e}) :=
    huc.comp P.continuous.continuousOn fun y hy =>
      ⟨hPball hy.1, by
        change 0 ≤ inner ℝ (P y) e
        rw [hPe]; exact mul_nonneg hs0.le hy.2⟩
  have hw0 : ∀ x ∈ ball (0 : E n) 1, inner ℝ x e = 0 → w x = 0 := fun x hx hx0 =>
    hu0 (P x) (hPball hx) (by rw [hPe, hx0, mul_zero])
  have hf' : CAlphaBound (unitHalfBall e) (fun y => f (P y)) α K := by
    have := hf.comp_lipschitz (L := 1) hα₀.le zero_le_one hPhalf fun y _ z _ => by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, one_mul]; exact hPnorm _
    rwa [Real.one_rpow, max_self, mul_one] at this
  have hW := hL5 (Matrix.of a') (s⁻¹ * s⁻¹ * c) w (fun y => f (P y)) M K hsym' hη hbd' hae'
    ⟨_, hwreg⟩ hwc hw0 hweq hf' (fun y hy => hM _ (hPhalf hy))
  -- back to `u`
  have hlin : IsLinearMap ℝ (fun z : E n => inner ℝ z e) :=
    ⟨fun a b => inner_add_left a b e, fun c a => real_inner_smul_left a e c⟩
  have hQV : MapsTo Q (ball (0 : E n) ρ ∩ upperH e) (ball (0 : E n) (1 / 2) ∩ upperH e) :=
    fun x hx => by
      refine ⟨?_, ?_⟩
      · have h1 := hx.1
        rw [mem_ball, dist_zero_right] at h1 ⊢
        calc ‖Q x‖ ≤ Λ * ‖x‖ := hQnorm x
          _ < Λ * ρ := mul_lt_mul_of_pos_left h1 hΛ0
          _ = 1 / 2 := by rw [hρ]; field_simp
      · change 0 < inner ℝ (Q x) e
        rw [hQe]; exact mul_pos (inv_pos.2 hs0) hx.2
  have hρ1 : ρ ≤ 1 / 2 := by
    rw [hρ]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hres := hasC2AlphaBound_comp_clm (D := 2) hα₀ hα₁.le (isOpen_ball.inter (isOpen_upperH e))
    ((convex_ball 0 ρ).inter (convex_halfSpace_gt hlin 0)) (fun y hy z hz => by
      have h1 := hy.1; have h2 := hz.1
      rw [mem_ball, dist_zero_right] at h1 h2
      calc dist y z ≤ ‖y‖ + ‖z‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
        _ ≤ 2 := by linarith) hW Q hQV hΛ0.le hQn
  have hres' := hasC2AlphaBound_congr hres (w := u) fun x _ => by simp only [w, hPQ]
  refine hasC2AlphaBound_mono_const hres' (le_of_eq ?_)
  ring


end MongeAmpere

end
