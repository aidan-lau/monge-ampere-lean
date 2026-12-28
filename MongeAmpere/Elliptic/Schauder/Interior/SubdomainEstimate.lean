/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Defs.HolderNormLE
public import MongeAmpere.Defs.IsLocallyHolderOn
public import MongeAmpere.Defs.HessianMatrix
public import MongeAmpere.Basic.HessianAlgebra
public import MongeAmpere.Compat.Holder
public import MongeAmpere.InteriorC2Alpha.Applications.SchauderBootstrap
public import MongeAmpere.Elliptic.LinearDirichlet.InteriorSchauderScaled
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Interior Schauder estimate (Gilbarg–Trudinger, Theorem 6.2) from the `MongeAmpere` library

Adapter for `exists_holderNormLE_two_interior_of_elliptic`. The library's
`exists_hasC2AlphaBound_of_nondivergence_rhs_ball` (rescaled interior Schauder estimate with
right-hand side on `B_{3r/4}(x₀)`) needs symmetric coefficients in the `θ`-form; we use the
symmetric part `(a + aᵀ)/2`, which has the same quadratic form and the same `a : D²u` for `C²`
functions, and `θ = min λ (dΛ + 2Λ + 1)⁻¹`. The estimate is applied with `r = min ϱ 1` on the balls
`B_{r/2}(x₀)`, `x₀ ∈ Ω'`, and the Hölder bound on `Ω'` is glued by the two-case argument (pairs at
distance `≥ r/2` are handled by the sup bound).

* `InteriorSchauder.interior_schauder`: the statement of
  `exists_holderNormLE_two_interior_of_elliptic` (`d = 0` is trivial).
-/

public section

open Set Metric Matrix
open scoped NNReal ContDiff

namespace MongeAmpere.InteriorSchauder

variable {d : ℕ}

/-- The symmetric part of a matrix has the same quadratic form. -/
theorem sum_symmPart_mul (A : Matrix (Fin d) (Fin d) ℝ) (ξ : Fin d → ℝ) :
    ∑ i, ∑ j, (A i j + A j i) / 2 * ξ i * ξ j = ξ ⬝ᵥ (A *ᵥ ξ) := by
  have h1 : ∑ i, ∑ j, A j i * ξ i * ξ j = ∑ i, ∑ j, A i j * ξ i * ξ j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have h2 : ξ ⬝ᵥ (A *ᵥ ξ) = ∑ i, ∑ j, A i j * ξ i * ξ j := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have h3 : ∑ i, ∑ j, (A i j + A j i) / 2 * ξ i * ξ j =
      (∑ i, ∑ j, A i j * ξ i * ξ j + ∑ i, ∑ j, A j i * ξ i * ξ j) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h3, h1, h2]
  ring

/-- Contraction of the symmetric part of `A` with a symmetric matrix `H`. -/
theorem sum_symmPart_mul_symm (A H : Matrix (Fin d) (Fin d) ℝ) (hH : ∀ i j, H i j = H j i) :
    ∑ i, ∑ j, (A i j + A j i) / 2 * H i j = ∑ i, ∑ j, A i j * H i j := by
  have h1 : ∑ i, ∑ j, A j i * H i j = ∑ i, ∑ j, A i j * H i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hH]
  have h3 : ∑ i, ∑ j, (A i j + A j i) / 2 * H i j =
      (∑ i, ∑ j, A i j * H i j + ∑ i, ∑ j, A j i * H i j) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h3, h1]
  ring

/-- Upper bound of a quadratic form with entries bounded by `Λ`. -/
theorem dotProduct_mulVec_le (A : Matrix (Fin d) (Fin d) ℝ) {Λ : ℝ} (hA : ∀ i j, |A i j| ≤ Λ)
    (ξ : Fin d → ℝ) : ξ ⬝ᵥ (A *ᵥ ξ) ≤ d * Λ * ∑ i, ξ i ^ 2 := by
  have hΛ : ∀ i j, A i j * ξ i * ξ j ≤ Λ * (|ξ i| * |ξ j|) := fun i j => by
    calc A i j * ξ i * ξ j ≤ |A i j * ξ i * ξ j| := le_abs_self _
      _ = |A i j| * (|ξ i| * |ξ j|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ Λ * (|ξ i| * |ξ j|) := by gcongr; exact hA i j
  have hcs : (∑ i, |ξ i|) ^ 2 ≤ d * ∑ i, |ξ i| ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |ξ i|)
    simpa using this
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [dotProduct, mulVec]
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans (hA ⟨0, hd⟩ ⟨0, hd⟩)
  calc ξ ⬝ᵥ (A *ᵥ ξ) = ∑ i, ∑ j, A i j * ξ i * ξ j := by
        simp only [dotProduct, mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    _ ≤ ∑ i, ∑ j, Λ * (|ξ i| * |ξ j|) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hΛ i j
    _ = Λ * (∑ i, |ξ i|) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
    _ ≤ Λ * (d * ∑ i, |ξ i| ^ 2) := by gcongr
    _ = d * Λ * ∑ i, ξ i ^ 2 := by simp only [sq_abs]; ring

/-- Rescaling the weighted estimates of the library: `w t ≤ C₀ X D` with `r³ ≤ w`, `X ≤ Q`
gives `t ≤ (max C₀ 0 / r³) Q D`. -/
theorem le_of_weighted {C₀ w t X Q D r : ℝ} (hr : 0 < r) (hrw : r ^ 3 ≤ w) (hX0 : 0 ≤ X)
    (hXQ : X ≤ Q) (hD : 0 ≤ D) (h : w * t ≤ C₀ * X * D) : t ≤ max C₀ 0 / r ^ 3 * Q * D := by
  have hr3 : 0 < r ^ 3 := pow_pos hr 3
  have hw : 0 < w := hr3.trans_le hrw
  have hC : C₀ * X * D ≤ max C₀ 0 * Q * D := by
    refine mul_le_mul_of_nonneg_right ?_ hD
    exact (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) hX0).trans
      (mul_le_mul_of_nonneg_left hXQ (le_max_right _ _))
  have hN : 0 ≤ max C₀ 0 * Q * D :=
    mul_nonneg (mul_nonneg (le_max_right _ _) (hX0.trans hXQ)) hD
  calc t = w * t / w := by field_simp
    _ ≤ max C₀ 0 * Q * D / w := div_le_div_of_nonneg_right (h.trans hC) hw.le
    _ ≤ max C₀ 0 * Q * D / r ^ 3 := div_le_div_of_nonneg_left hN hr3 hrw
    _ = max C₀ 0 / r ^ 3 * Q * D := by ring

/-- Gilbarg–Trudinger, Theorem 6.2 (interior Schauder estimate): the statement of
`exists_holderNormLE_two_interior_of_elliptic`. -/
theorem interior_schauder (d : ℕ) (α : ℝ≥0) (hα : α ∈ Ioo (0 : ℝ≥0) 1) (lam : ℝ) (Λ : ℝ≥0)
    (ϱ : ℝ) (hlam : 0 < lam) (hϱ : 0 < ϱ) :
    ∃ C : ℝ≥0, ∀ (Ω Ω' : Set (EuclideanSpace ℝ (Fin d)))
      (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
      (u f : EuclideanSpace ℝ (Fin d) → ℝ) (Mu Kf : ℝ≥0),
      IsOpen Ω → (∀ x ∈ Ω', ball x ϱ ⊆ Ω) →
      (∀ x ∈ Ω, ∀ ξ : Fin d → ℝ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (a x *ᵥ ξ)) →
      (∀ i j, ∀ x ∈ Ω, |a x i j| ≤ Λ) → (∀ i j, HolderOnWith Λ α (fun x => a x i j) Ω) →
      ContDiffOn ℝ 2 u Ω → IsLocallyHolderOn α Ω (iteratedFDeriv ℝ 2 u) →
      (∀ x ∈ Ω, |u x| ≤ Mu) → (∀ x ∈ Ω, |f x| ≤ Kf) → HolderOnWith Kf α f Ω →
      (∀ x ∈ Ω, ∑ i, ∑ j, a x i j * hessianMatrix u x i j = f x) →
      HolderNormLE 2 α Ω' u (C * (Mu + Kf)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- `d = 0`: the space is a point
    refine ⟨1, fun Ω Ω' a u f Mu Kf hΩ hball _ _ _ _ _ hMu _ _ _ => ?_⟩
    have hu' : u = fun _ => u 0 := funext fun y => congrArg u (Subsingleton.elim _ _)
    have hit : ∀ j, j ≠ 0 → iteratedFDeriv ℝ j u = 0 := fun j hj => by
      rw [hu']; exact iteratedFDeriv_const_of_ne hj _
    refine ⟨by rw [hu']; exact contDiffOn_const, fun j hj x hx => ?_, fun x _ y _ => ?_⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
        have := hMu x (hball x hx (mem_ball_self hϱ))
        push_cast
        linarith [Kf.coe_nonneg]
      · rw [hit j hj0.ne', Pi.zero_apply, norm_zero]
        positivity
    · rw [hit 2 two_ne_zero]
      simp
  have : NeZero d := ⟨hd.ne'⟩
  have hα0 : (0 : ℝ) < α := by exact_mod_cast hα.1
  have hα1 : (α : ℝ) < 1 := by exact_mod_cast hα.2
  have hden : 0 < (d : ℝ) * Λ + 2 * Λ + 1 := by positivity
  set θ : ℝ := min lam ((d : ℝ) * Λ + 2 * Λ + 1)⁻¹ with hθdef
  have hθ : 0 < θ := lt_min hlam (inv_pos.2 hden)
  have hθinv : (d : ℝ) * Λ + 2 * Λ + 1 ≤ θ⁻¹ := by
    simpa using inv_anti₀ hθ (min_le_right lam ((d : ℝ) * Λ + 2 * Λ + 1)⁻¹)
  have hdΛ : 0 ≤ (d : ℝ) * Λ := by positivity
  obtain ⟨C₀, hC₀⟩ :=
    MongeAmpere.exists_hasC2AlphaBound_of_nondivergence_rhs_ball (n := d) hα0 hα1 hθ
  set r : ℝ := min ϱ 1 with hrdef
  have hr0 : 0 < r := lt_min hϱ one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  have hrϱ : r ≤ ϱ := min_le_left _ _
  set c : ℝ := max C₀ 0 / r ^ 3 with hcdef
  have hc0 : 0 ≤ c := div_nonneg (le_max_right _ _) (by positivity)
  set δα : ℝ := (r / 2) ^ (α : ℝ) with hδαdef
  have hδα : 0 < δα := Real.rpow_pos_of_pos (by positivity) _
  set C' : ℝ := c * (1 + 2 / δα) with hC'def
  have h2δ : 0 < 2 / δα := div_pos two_pos hδα
  have hC'0 : 0 ≤ C' := mul_nonneg hc0 (by linarith)
  have hcC' : c ≤ C' := le_mul_of_one_le_right hc0 (by linarith)
  have hc2C' : c * (2 / δα) ≤ C' := mul_le_mul_of_nonneg_left (by linarith) hc0
  refine ⟨C'.toNNReal, ?_⟩
  intro Ω Ω' a u f Mu Kf hΩ hball hell hbd hhol hu huα hMu hKf hfhol heq
  set Q : ℝ := (Mu : ℝ) + Kf with hQdef
  have hQ0 : 0 ≤ Q := by positivity
  have hK : ((C'.toNNReal * (Mu + Kf) : ℝ≥0) : ℝ) = C' * Q := by
    push_cast [Real.coe_toNNReal _ hC'0]
    rfl
  -- the rescaled library estimate on `B_{r/2}(x₀)`, `x₀ ∈ Ω'`
  have key : ∀ x₀ ∈ Ω', ∀ x ∈ ball x₀ (r / 2), ∀ y ∈ ball x₀ (r / 2),
      |u x| ≤ c * Q ∧ ‖fderiv ℝ u x‖ ≤ c * Q ∧ ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ c * Q ∧
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ c * Q * dist x y ^ (α : ℝ) := by
    intro x₀ hx₀ x hx y hy
    have hB : ball x₀ (3 / 4 * r) ⊆ Ω :=
      (ball_subset_ball (by linarith)).trans (hball x₀ hx₀)
    have hell' : ∀ x ∈ ball x₀ (3 / 4 * r), ∀ ξ : EuclideanSpace ℝ (Fin d),
        θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, (a x i j + a x j i) / 2 * ξ i * ξ j ∧
          ∑ i, ∑ j, (a x i j + a x j i) / 2 * ξ i * ξ j ≤ θ⁻¹ * ‖ξ‖ ^ 2 := by
      intro x hx ξ
      have hxΩ := hB hx
      have hsym := sum_symmPart_mul (a x) (fun i => ξ i)
      have hdot : (fun i => ξ i) ⬝ᵥ (fun i => ξ i) = ∑ i, ξ i ^ 2 := by
        simp [dotProduct, sq]
      have h1 := hell x hxΩ (fun i => ξ i)
      rw [hdot] at h1
      have h2 := dotProduct_mulVec_le (a x) (fun i j => hbd i j x hxΩ) (fun i => ξ i)
      beta_reduce at hsym h2
      rw [hsym, EuclideanSpace.real_norm_sq_eq]
      have hS : 0 ≤ ∑ i, ξ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      constructor
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hS).trans h1
      · refine h2.trans (mul_le_mul_of_nonneg_right ?_ hS)
        linarith [Λ.coe_nonneg]
    have h3 : ∀ i j, ∀ x ∈ ball x₀ (3 / 4 * r), ∀ y ∈ ball x₀ (3 / 4 * r),
        ∀ z ∈ ball x₀ (3 / 4 * r),
          |(a x i j + a x j i) / 2| +
            |(a y i j + a y j i) / 2 - (a z i j + a z j i) / 2| / dist y z ^ (α : ℝ) ≤ θ⁻¹ := by
      intro i j x hx y hy z hz
      have hx' := hB hx
      have hy' := hB hy
      have hz' := hB hz
      have hbx : |(a x i j + a x j i) / 2| ≤ Λ := by
        rw [abs_div, abs_two]
        have := abs_add_le (a x i j) (a x j i)
        linarith [hbd i j x hx', hbd j i x hx']
      have hdiff : |(a y i j + a y j i) / 2 - (a z i j + a z j i) / 2| ≤
          Λ * dist y z ^ (α : ℝ) := by
        have h1 := (hhol i j).dist_le hy' hz'
        have h2 := (hhol j i).dist_le hy' hz'
        rw [Real.dist_eq] at h1 h2
        have e : (a y i j + a y j i) / 2 - (a z i j + a z j i) / 2 =
            ((a y i j - a z i j) + (a y j i - a z j i)) / 2 := by ring
        rw [e, abs_div, abs_two]
        have := abs_add_le (a y i j - a z i j) (a y j i - a z j i)
        linarith
      have hquot : |(a y i j + a y j i) / 2 - (a z i j + a z j i) / 2| /
          dist y z ^ (α : ℝ) ≤ Λ := by
        rcases (Real.rpow_nonneg (dist_nonneg (x := y) (y := z)) (α : ℝ)).eq_or_lt with h0 | hpos
        · rw [← h0, div_zero]
          exact Λ.coe_nonneg
        · rw [div_le_iff₀ hpos]
          exact hdiff
      linarith
    have heq' : ∀ x ∈ ball x₀ (3 / 4 * r),
        ∑ i, ∑ j, (a x i j + a x j i) / 2 *
          fderiv ℝ (fderiv ℝ u) x (MongeAmpere.stdE i)
            (MongeAmpere.stdE j) = f x := by
      intro x hx
      have hxΩ := hB hx
      have hca : ContDiffAt ℝ 2 u x := hu.contDiffAt (hΩ.mem_nhds hxΩ)
      exact (sum_symmPart_mul_symm (a x) (hessianMatrix u x)
        (hessianMatrix_apply_comm hca)).trans (heq x hxΩ)
    have hf' : ∀ p ∈ ball x₀ (3 / 4 * r), ∀ q ∈ ball x₀ (3 / 4 * r),
        |f p - f q| ≤ Kf * ‖p - q‖ ^ (α : ℝ) := fun p hp q hq => by
      have := hfhol.dist_le (hB hp) (hB hq)
      rwa [Real.dist_eq, dist_eq_norm] at this
    have hest := hC₀ (fun x i j => (a x i j + a x j i) / 2) u f Mu Kf x₀ r hr0 hr1
      (fun x _ => IsSymm.ext fun i j => by ring) hell' h3
      (fun s hs => Compat.exists_hasC2AlphaBound_ball_of_ball_subset hΩ hu huα
        (hball x₀ hx₀) (by linarith)) heq' hf' Kf.coe_nonneg (fun x hx => hMu x (hB hx))
    obtain ⟨k0, k1, k2, -⟩ := hest x hx x hx
    obtain ⟨-, -, -, k3⟩ := hest x hx y hy
    have hrα1 : r ^ (α : ℝ) ≤ 1 := Real.rpow_le_one hr0.le hr1 hα0.le
    have hw : r ^ 2 * r ^ (α : ℝ) ≤ 1 :=
      (mul_le_mul (pow_le_one₀ hr0.le hr1) hrα1 (Real.rpow_nonneg hr0.le _)
        zero_le_one).trans_eq (one_mul 1)
    have hX0 : 0 ≤ (Mu : ℝ) + r ^ 2 * r ^ (α : ℝ) * Kf := by positivity
    have hXQ : (Mu : ℝ) + r ^ 2 * r ^ (α : ℝ) * Kf ≤ Q := by
      have := mul_le_of_le_one_left Kf.coe_nonneg hw
      linarith
    have hr3 : r ^ 3 ≤ 1 := pow_le_one₀ hr0.le hr1
    have hr3r : r ^ 3 ≤ r := pow_le_of_le_one hr0.le hr1 (by norm_num)
    have hr32 : r ^ 3 ≤ r ^ 2 := pow_le_pow_of_le_one hr0.le hr1 (by norm_num)
    have hr3α : r ^ 3 ≤ r ^ 2 * r ^ (α : ℝ) := by
      have h1 : r ^ (1 : ℝ) ≤ r ^ (α : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hα1.le
      rw [Real.rpow_one] at h1
      calc r ^ 3 = r ^ 2 * r := by ring
        _ ≤ r ^ 2 * r ^ (α : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using le_of_weighted (t := |u x|) (D := 1) hr0 hr3 hX0 hXQ zero_le_one
        (by simpa using k0)
    · simpa using le_of_weighted (D := 1) hr0 hr3r hX0 hXQ zero_le_one (by simpa using k1)
    · simpa using le_of_weighted (D := 1) hr0 hr32 hX0 hXQ zero_le_one (by simpa using k2)
    · exact le_of_weighted hr0 hr3α hX0 hXQ (Real.rpow_nonneg dist_nonneg _) k3
  have hΩ'Ω : Ω' ⊆ Ω := fun x hx => hball x hx (mem_ball_self hϱ)
  have hr2 : 0 < r / 2 := by positivity
  refine ⟨hu.mono hΩ'Ω, fun j hj x hx => ?_, ?_⟩
  · rw [hK]
    obtain ⟨k0, k1, k2, -⟩ := key x hx x (mem_ball_self hr2) x (mem_ball_self hr2)
    have hcq : c * Q ≤ C' * Q := mul_le_mul_of_nonneg_right hcC' hQ0
    interval_cases j
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; linarith
    · rw [norm_iteratedFDeriv_one]; linarith
    · rw [Compat.norm_iteratedFDeriv_two]; linarith
  · rw [Compat.holderOnWith_iteratedFDeriv_two_iff]
    refine Compat.holderOnWith_of_dist_le fun x hx y hy => ?_
    rw [hK, dist_eq_norm]
    have hd0 : 0 ≤ dist x y ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
    rcases lt_or_ge (dist x y) (r / 2) with hlt | hge
    · have hy' : y ∈ ball x (r / 2) := by rwa [mem_ball, dist_comm]
      have := (key x hx x (mem_ball_self hr2) y hy').2.2.2
      exact this.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcC' hQ0) hd0)
    · obtain ⟨-, -, kx, -⟩ := key x hx x (mem_ball_self hr2) x (mem_ball_self hr2)
      obtain ⟨-, -, ky, -⟩ := key y hy y (mem_ball_self hr2) y (mem_ball_self hr2)
      have hmono : δα ≤ dist x y ^ (α : ℝ) := Real.rpow_le_rpow hr2.le hge α.coe_nonneg
      calc ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖
          ≤ ‖fderiv ℝ (fderiv ℝ u) x‖ + ‖fderiv ℝ (fderiv ℝ u) y‖ := norm_sub_le _ _
        _ ≤ 2 * (c * Q) := by linarith
        _ = c * (2 / δα) * Q * δα := by field_simp
        _ ≤ C' * Q * dist x y ^ (α : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hc2C' hQ0) hmono hδα.le
            (mul_nonneg hC'0 hQ0)

end MongeAmpere.InteriorSchauder

end
