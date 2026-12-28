/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.Schauder.Boundary.ScaledEstimates

/-!
# The local estimate near a flat boundary, with exact weights

For `linOp a b u + c u = f` on `W = B_{2s}(x) ∩ {⟪y, e⟫ > 0}`, `0 < s ≤ 1`, `u = 0` on the flat
part: `s |Du(x)|`, `s² |D²u(x)|` and `s^{2+α}` times the `α`-Hölder quotient of `D²u` between `x`
and points of `W` at distance `< ρ s` are `≤ C (M + s² K + s^{2+α} (N1 + N2))`, where `M, N1, N2`
bound `|u|, ‖Du‖, ‖D²u‖` on `W` and `K` is the `C^α` constant of `f`.
Two cases (GT §6.2): `⟪x, e⟫ < ρ_b s / 2`, the half-ball estimate `exists_bdry_scaled` at the
projection of `x` on the flat boundary, with `c u` moved to the right-hand side; otherwise the
interior estimate `exists_interior_scaled` on `B_{ρ_b s / 2}(x)`.
-/

public section

open Set Metric
open MongeAmpere

namespace MongeAmpere.BoundarySchauder

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

theorem convex_ball_inter_upperH (x : E d) (r : ℝ) (e : E d) :
    Convex ℝ (ball x r ∩ upperH e) := by
  have hlin : IsLinearMap ℝ (fun z : E d => inner ℝ z e) :=
    ⟨fun a b => inner_add_left a b e, fun c a => real_inner_smul_left a e c⟩
  exact (convex_ball x r).inter (convex_halfSpace_gt hlin 0)

/-- Arithmetic of the boundary case. -/
theorem bdry_arith {M K N1 N2 κ s2 P : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (hN1 : 0 ≤ N1)
    (hN2 : 0 ≤ N2) (hκ : 0 ≤ κ) (hP : 0 ≤ P) (hs21 : s2 ≤ 1) (hPs : P ≤ s2) :
    M + s2 * (K + κ * M) + P * (K + (κ * M + κ * (2 * N1))) ≤
      (2 + 2 * κ) * (M + s2 * K + P * (N1 + N2)) := by
  have hs2 : 0 ≤ s2 := hP.trans hPs
  have h1 : P * K ≤ s2 * K := mul_le_mul_of_nonneg_right hPs hK
  have h2 := mul_nonneg (mul_nonneg hκ hM) (sub_nonneg.2 hs21)
  have h3 := mul_nonneg (mul_nonneg hκ hM) (sub_nonneg.2 (hPs.trans hs21))
  have h4 := mul_nonneg (mul_nonneg hκ hP) hN1
  have h5 := mul_nonneg (mul_nonneg hκ hP) hN2
  have h6 := mul_nonneg hs2 hK
  have h7 := mul_nonneg (mul_nonneg hκ hs2) hK
  have h8 := mul_nonneg hP hN1
  have h9 := mul_nonneg hP hN2
  have h10 := mul_nonneg hκ hM
  nlinarith

/-- The local estimate (see the module docstring). -/
theorem exists_local [NeZero d] {e : E d} (he : ‖e‖ = 1) {α θ : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hθ : 0 < θ) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ ≤ 1 ∧ ∀ (x : E d) (s : ℝ), 0 < inner ℝ x e → 0 < s → s ≤ 1 →
      ∀ (a : (E d) → Matrix (Fin d) (Fin d) ℝ) (b : (E d) → E d) (c u f : (E d) → ℝ)
        (M N1 N2 K : ℝ),
      (∀ y ∈ ball x (2 * s) ∩ upperH e, (a y).IsSymm) →
      (∀ y ∈ ball x (2 * s) ∩ upperH e, ∀ ξ : E d,
        θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a y i j * ξ i * ξ j) →
      (∀ i j, CAlphaBound (ball x (2 * s) ∩ upperH e) (fun y => a y i j) α θ⁻¹) →
      (∀ i, CAlphaBound (ball x (2 * s) ∩ upperH e) (fun y => b y i) α θ⁻¹) →
      CAlphaBound (ball x (2 * s) ∩ upperH e) c α θ⁻¹ →
      (∃ A, MongeAmpere.HasC2AlphaBound (ball x (2 * s) ∩ upperH e) u α A) →
      ContinuousOn u (ball x (2 * s) ∩ {y | 0 ≤ inner ℝ y e}) →
      (∀ y ∈ ball x (2 * s), inner ℝ y e = (0 : ℝ) → u y = 0) →
      (∀ y ∈ ball x (2 * s) ∩ upperH e, linOp a b u y + c y * u y = f y) →
      CAlphaBound (ball x (2 * s) ∩ upperH e) f α K →
      (∀ y ∈ ball x (2 * s) ∩ upperH e, |u y| ≤ M) →
      (∀ y ∈ ball x (2 * s) ∩ upperH e, ‖fderiv ℝ u y‖ ≤ N1) →
      (∀ y ∈ ball x (2 * s) ∩ upperH e, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ N2) →
      ∀ y ∈ ball x (2 * s) ∩ upperH e, dist y x < ρ * s →
        s * ‖fderiv ℝ u x‖ ≤ C * (M + s ^ 2 * K + s ^ 2 * s ^ α * (N1 + N2)) ∧
        s ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C * (M + s ^ 2 * K + s ^ 2 * s ^ α * (N1 + N2)) ∧
        s ^ 2 * s ^ α * ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
          C * (M + s ^ 2 * K + s ^ 2 * s ^ α * (N1 + N2)) * dist x y ^ α := by
  obtain ⟨CB, ρb, hCB, hρb, hρb1, hBd⟩ := exists_bdry_scaled he hα₀ hα₁ hθ
  obtain ⟨CI, hCI, hInt⟩ := exists_interior_scaled (d := d) hα₀ hα₁ hθ
  set κ := θ⁻¹ with hκ
  have hκ0 : 0 < κ := inv_pos.2 hθ
  set L := 2 / ρb with hL
  have hL1 : 1 ≤ L := by rw [hL, le_div_iff₀ hρb]; linarith
  have hL0 : 0 ≤ L := by linarith
  refine ⟨CB * (2 + 2 * κ) + L ^ 3 * CI, ρb / 4, by positivity, by positivity, by linarith, ?_⟩
  intro x s hx hs hs1 a b c u f M N1 N2 K hsym hell ha hb hc ⟨A, hA⟩ huc hu0 heq hf hM hN1 hN2
    y hyW hyx
  set W := ball x (2 * s) ∩ upperH e with hW
  have hWo : IsOpen W := isOpen_ball.inter (isOpen_upperH e)
  have hxW : x ∈ W := ⟨mem_ball_self (by positivity), hx⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x hxW)
  have hN10 : 0 ≤ N1 := (norm_nonneg _).trans (hN1 x hxW)
  have hN20 : 0 ≤ N2 := (norm_nonneg _).trans (hN2 x hxW)
  have hK0 : 0 ≤ K := hf.nonneg hxW
  have hsα : 0 < s ^ α := Real.rpow_pos_of_pos hs α
  set Q := M + s ^ 2 * K + s ^ 2 * s ^ α * (N1 + N2) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hd0 : 0 ≤ dist x y ^ α := Real.rpow_nonneg dist_nonneg α
  have hCQ1 : CB * (2 + 2 * κ) * Q ≤ (CB * (2 + 2 * κ) + L ^ 3 * CI) * Q :=
    mul_le_mul_of_nonneg_right (by have : 0 ≤ L ^ 3 * CI := by positivity
                                   linarith) hQ0
  have hCQ2 : L ^ 3 * CI * Q ≤ (CB * (2 + 2 * κ) + L ^ 3 * CI) * Q :=
    mul_le_mul_of_nonneg_right (by have : 0 ≤ CB * (2 + 2 * κ) := by positivity
                                   linarith) hQ0
  rcases lt_or_ge (inner ℝ x e) (ρb * s / 2) with hnear | hfar
  · -- boundary case: the half-ball estimate at the projection `x₀` of `x`
    set t := inner ℝ x e with ht
    set x₀ := x - t • e with hx₀
    have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
    have hx₀e : inner ℝ x₀ e = (0 : ℝ) := by
      rw [hx₀, inner_sub_left, real_inner_smul_left, hee, mul_one, sub_self]
    have hxx₀ : dist x x₀ = t := by
      rw [dist_eq_norm, hx₀, sub_sub_cancel, norm_smul, he, mul_one, Real.norm_of_nonneg hx.le]
    have hBW : ball x₀ s ⊆ ball x (2 * s) := fun z hz => by
      rw [mem_ball] at hz ⊢
      have := dist_triangle z x₀ x
      rw [dist_comm x₀ x, hxx₀] at this
      have : t < s := by nlinarith
      linarith
    set B := ball x₀ s ∩ upperH e with hB
    have hBW' : B ⊆ W := inter_subset_inter_left _ hBW
    have hBc : Convex ℝ B := convex_ball_inter_upperH x₀ s e
    have huC : ContDiffOn ℝ 2 u B := hA.2.1.mono hBW'
    have hud : ∀ p ∈ B, DifferentiableAt ℝ u p := fun p hp =>
      (huC.differentiableOn (by norm_num)).differentiableAt
        ((isOpen_ball.inter (isOpen_upperH e)).mem_nhds hp)
    have hdist : ∀ p ∈ B, ∀ q ∈ B, dist p q ≤ 2 := fun p hp q hq => by
      have h1 := mem_ball.1 hp.1; have h2 := mem_ball.1 hq.1
      calc dist p q ≤ dist p x₀ + dist q x₀ := dist_triangle_right _ _ _
        _ ≤ 2 := by linarith
    have hU : Holder2 B u α M (2 * N1) := by
      intro p hp q hq
      refine ⟨hM p (hBW' hp), ?_⟩
      have h1 := hBc.norm_image_sub_le_of_norm_fderiv_le hud (fun z hz => hN1 z (hBW' hz)) hq hp
      rw [Real.norm_eq_abs, ← dist_eq_norm] at h1
      have := rpow_two_mul_le dist_nonneg (hdist p hp q hq) hα₀ hα₁.le
      nlinarith
    have hF := ((Holder2.of_cAlphaBound hf).mono_set hBW').sub
      (((Holder2.of_cAlphaBound hc).mono_set hBW').mul hU)
    have hxB : x ∈ ball x₀ (ρb * s) ∩ upperH e := ⟨by
      rw [mem_ball, hxx₀]; linarith [mul_pos hρb hs], hx⟩
    have hyB : y ∈ ball x₀ (ρb * s) ∩ upperH e := ⟨by
      rw [mem_ball]
      calc dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle _ _ _
        _ < ρb / 4 * s + ρb * s / 2 := by rw [hxx₀]; exact add_lt_add hyx hnear
        _ ≤ ρb * s := by nlinarith [mul_pos hρb hs], hyW.2⟩
    obtain ⟨k1, k2, k3⟩ := hBd x₀ hx₀e s hs hs1 a b u (fun p => f p - c p * u p) M
      (K + κ * M) (K + (κ * M + κ * (2 * N1)))
      (fun p hp => hsym p (hBW' hp)) (fun p hp => hell p (hBW' hp))
      (fun i j => (ha i j).mono_set hBW') (fun i => (hb i).mono_set hBW')
      ⟨A, hasC2AlphaBound_mono_set hA (isOpen_ball.inter (isOpen_upperH e)) hBW'⟩
      (huc.mono (inter_subset_inter_left _ hBW)) (fun p hp hpe => hu0 p (hBW hp) hpe)
      (fun p hp => by have := heq p (hBW' hp); linarith) hF (by positivity)
      (fun p hp => hM p (hBW' hp)) x hxB y hyB
    have hs21 : s ^ 2 ≤ 1 := pow_le_one₀ hs.le hs1
    have hPs : s ^ 2 * s ^ α ≤ s ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg s) (Real.rpow_le_one hs.le hs1 hα₀.le)
    have hX := bdry_arith hM0 hK0 hN10 hN20 hκ0.le (by positivity) hs21 hPs
    have hX' : CB * (M + s ^ 2 * (K + κ * M) + s ^ 2 * s ^ α * (K + (κ * M + κ * (2 * N1)))) ≤
        (CB * (2 + 2 * κ) + L ^ 3 * CI) * Q := by
      refine le_trans ?_ hCQ1
      have := mul_le_mul_of_nonneg_left hX hCB
      rw [hQ]
      linear_combination this
    exact ⟨k1.trans hX', k2.trans hX', k3.trans (mul_le_mul_of_nonneg_right hX' hd0)⟩
  · -- interior case on `B_R(x)`, `R = ρb s / 2`
    set R := ρb * s / 2 with hR
    have hR0 : 0 < R := by positivity
    have hRs : R ≤ s := by rw [hR]; nlinarith [mul_le_mul_of_nonneg_right hρb1 hs.le]
    have hR1 : R ≤ 1 := hRs.trans hs1
    have hsLR : s = L * R := by rw [hL, hR]; field_simp
    have hBW : ball x R ⊆ W := fun z hz => by
      refine ⟨ball_subset_ball (by linarith) hz, ?_⟩
      change 0 < inner ℝ z e
      have h1 : inner ℝ z e = inner ℝ x e + inner ℝ (z - x) e := by
        rw [inner_sub_left]; ring
      have h2 := real_inner_le_norm (x - z) e
      rw [he, mul_one, ← dist_eq_norm, dist_comm] at h2
      have h3 : inner ℝ (z - x) e = - inner ℝ (x - z) e := by
        rw [← inner_neg_left, neg_sub]
      have := mem_ball.1 hz
      linarith
    have hyR : y ∈ ball x (R / 2) := by
      rw [mem_ball]
      calc dist y x < ρb / 4 * s := hyx
        _ = R / 2 := by rw [hR]; ring
    obtain ⟨k1, k2, k3⟩ := hInt x R hR0 hR1 a b c u f M N1 N2 K
      (fun p hp => hsym p (hBW hp)) (fun p hp => hell p (hBW hp))
      (fun i j => (ha i j).mono_set hBW) (fun i => (hb i).mono_set hBW) (hc.mono_set hBW)
      ⟨A, hasC2AlphaBound_mono_set hA isOpen_ball hBW⟩ (fun p hp => heq p (hBW hp))
      (hf.mono_set hBW) (fun p hp => hM p (hBW hp)) (fun p hp => hN1 p (hBW hp))
      (fun p hp => hN2 p (hBW hp)) y hyR
    have hRα : R ^ α ≤ s ^ α := Real.rpow_le_rpow hR0.le hRs hα₀.le
    have hR2 : R ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hR0.le hRs 2
    have hQI : M + R ^ 2 * K + R ^ 2 * R ^ α * (N1 + N2) ≤ Q := by
      have h1 := mul_le_mul_of_nonneg_right hR2 hK0
      have h2 : R ^ 2 * R ^ α ≤ s ^ 2 * s ^ α :=
        mul_le_mul hR2 hRα (by positivity) (sq_nonneg s)
      have h3 := mul_le_mul_of_nonneg_right h2 (add_nonneg hN10 hN20)
      linarith
    have hCI' : CI * (M + R ^ 2 * K + R ^ 2 * R ^ α * (N1 + N2)) ≤ CI * Q :=
      mul_le_mul_of_nonneg_left hQI hCI
    have hCIQ : 0 ≤ CI * Q := mul_nonneg hCI hQ0
    have hL2 : L ≤ L ^ 3 := by
      calc L = L * 1 := (mul_one L).symm
        _ ≤ L * L ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hL1) hL0
        _ = L ^ 3 := by ring
    have hL23 : L ^ 2 ≤ L ^ 3 := by
      calc L ^ 2 = L ^ 2 * 1 := (mul_one _).symm
        _ ≤ L ^ 2 * L := mul_le_mul_of_nonneg_left hL1 (by positivity)
        _ = L ^ 3 := by ring
    have hLα : L ^ α ≤ L := by
      have := Real.rpow_le_rpow_of_exponent_le hL1 hα₁.le
      rwa [Real.rpow_one] at this
    have hsα' : s ^ α = L ^ α * R ^ α := by rw [hsLR, Real.mul_rpow hL0 hR0.le]
    refine ⟨?_, ?_, ?_⟩
    · calc s * ‖fderiv ℝ u x‖ = L * (R * ‖fderiv ℝ u x‖) := by rw [hsLR]; ring
        _ ≤ L * (CI * Q) := mul_le_mul_of_nonneg_left (k1.trans hCI') hL0
        _ ≤ L ^ 3 * (CI * Q) := mul_le_mul_of_nonneg_right hL2 hCIQ
        _ ≤ _ := by rw [← mul_assoc]; exact hCQ2
    · calc s ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ =
            L ^ 2 * (R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖) := by rw [hsLR]; ring
        _ ≤ L ^ 2 * (CI * Q) := mul_le_mul_of_nonneg_left (k2.trans hCI') (by positivity)
        _ ≤ L ^ 3 * (CI * Q) := mul_le_mul_of_nonneg_right hL23 hCIQ
        _ ≤ _ := by rw [← mul_assoc]; exact hCQ2
    · have hL3 : L ^ 2 * L ^ α ≤ L ^ 3 := by
        calc L ^ 2 * L ^ α ≤ L ^ 2 * L := mul_le_mul_of_nonneg_left hLα (by positivity)
          _ = L ^ 3 := by ring
      calc s ^ 2 * s ^ α * ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ =
            L ^ 2 * L ^ α *
              (R ^ 2 * R ^ α * ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖) := by
            rw [hsα', hsLR]; ring
        _ ≤ L ^ 2 * L ^ α * (CI * Q * dist x y ^ α) :=
            mul_le_mul_of_nonneg_left (k3.trans (mul_le_mul_of_nonneg_right hCI' hd0))
              (by positivity)
        _ ≤ L ^ 3 * (CI * Q * dist x y ^ α) :=
            mul_le_mul_of_nonneg_right hL3 (by positivity)
        _ ≤ _ := by
            rw [← mul_assoc, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right hCQ2 hd0

end MongeAmpere.BoundarySchauder

end
