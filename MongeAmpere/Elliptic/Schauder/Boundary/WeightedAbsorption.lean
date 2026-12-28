/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.Schauder.Boundary.LocalWeightedEstimate

/-!
# Boundary Schauder estimate on half balls by weighted absorption

On `V = B_{r₁} ∩ {⟪y, e⟫ > 0}`, with `δ(x) = r₁ - |x|`, the weighted quantities
`δ |Du|` and `δ² |D²u|` are finite (a-priori `C^{2,α}` bound on `V`). The local estimate
`exists_local` at scale `s = κ δ(x)` bounds them by `Φ / 2 + D₁ (M + K)` whenever they are bounded
by `Φ` (the lower-order terms `b · Du`, `c u` carry a factor `κ^α`, absorbed for small `κ`);
iterating gives `Φ = 2 D₁ (M + K)`. On `B_{2r₁/3}⁺` (where `δ ≥ r₁/3`) this yields the
`C^{2,α}` bound, the Hölder part by the local estimate for near pairs and the sup bound of `D²u`
for far pairs (GT §6.2, the weighted form of the argument of GT Lemma 6.4 / Thm 6.6).

* `exists_weighted`: `‖u‖_{C^{2,α}(B_{2r₁/3}⁺)} ≤ D (M + K)`.
-/

public section

open Set Metric
open MongeAmpere

namespace MongeAmpere.BoundarySchauder

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- Arithmetic of the absorption step. -/
theorem weight_arith {C κ δ r₁ α η Φ M K : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ) (hδ : 0 < δ)
    (hδr : δ ≤ r₁) (hα : 0 ≤ α) (hΦ : 0 ≤ Φ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hκα : κ ^ α ≤ η)
    (hηG : η * (C * r₁ ^ α * (2 * r₁ + 4)) ≤ 1 / 2) :
    C * (M + (κ * δ) ^ 2 * K + (κ * δ) ^ 2 * (κ * δ) ^ α * (2 * Φ / δ + 4 * Φ / δ ^ 2)) ≤
      κ ^ 2 * ((C / κ ^ 2 + C * r₁ ^ 2) * (M + K) + Φ / 2) := by
  have hδα : δ ^ α ≤ r₁ ^ α := Real.rpow_le_rpow hδ.le hδr hα
  have hδ2 : δ ^ 2 ≤ r₁ ^ 2 := pow_le_pow_left₀ hδ.le hδr 2
  have hr₁ : 0 < r₁ := hδ.trans_le hδr
  have hκα0 : 0 ≤ κ ^ α := Real.rpow_nonneg hκ.le α
  have hδα0 : 0 ≤ δ ^ α := Real.rpow_nonneg hδ.le α
  have e1 : (κ * δ) ^ α = κ ^ α * δ ^ α := Real.mul_rpow hκ.le hδ.le
  have e2 : C * (M + (κ * δ) ^ 2 * K + (κ * δ) ^ 2 * (κ * δ) ^ α * (2 * Φ / δ + 4 * Φ / δ ^ 2)) =
      C * M + κ ^ 2 * (C * δ ^ 2 * K) + κ ^ 2 * (C * κ ^ α * δ ^ α * (2 * δ + 4) * Φ) := by
    rw [e1]; field_simp
  have e3 : κ ^ 2 * ((C / κ ^ 2 + C * r₁ ^ 2) * (M + K) + Φ / 2) =
      C * M + C * K + κ ^ 2 * (C * r₁ ^ 2 * (M + K) + Φ / 2) := by
    field_simp; ring
  rw [e2, e3]
  have h1 : C * δ ^ 2 * K ≤ C * r₁ ^ 2 * K :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ2 hC) hK
  have h2 : C * κ ^ α * δ ^ α * (2 * δ + 4) ≤ η * (C * r₁ ^ α * (2 * r₁ + 4)) := by
    have := mul_le_mul hκα (mul_le_mul hδα (by linarith : 2 * δ + 4 ≤ 2 * r₁ + 4)
      (by linarith) (Real.rpow_nonneg hr₁.le α)) (by positivity)
      ((hκα0.trans hκα))
    calc C * κ ^ α * δ ^ α * (2 * δ + 4) = C * (κ ^ α * (δ ^ α * (2 * δ + 4))) := by ring
      _ ≤ C * (η * (r₁ ^ α * (2 * r₁ + 4))) := mul_le_mul_of_nonneg_left this hC
      _ = η * (C * r₁ ^ α * (2 * r₁ + 4)) := by ring
  have h3 : C * κ ^ α * δ ^ α * (2 * δ + 4) * Φ ≤ Φ / 2 := by
    have := mul_le_mul_of_nonneg_right (h2.trans hηG) hΦ
    linarith
  have h4 : C * r₁ ^ 2 * K ≤ C * r₁ ^ 2 * (M + K) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hκ2 : 0 ≤ κ ^ 2 := sq_nonneg κ
  have h5 := mul_le_mul_of_nonneg_left (add_le_add (h1.trans h4) h3) hκ2
  have hCK : 0 ≤ C * K := mul_nonneg hC hK
  nlinarith

/-- Geometry of the weighted step: for `x ∈ B_{r₁}⁺` and `0 < κ ≤ min (1/4) (1/(r₁+1))`, the
scale `s = κ δ(x)`, `δ(x) = r₁ - |x|`, satisfies `0 < s ≤ 1`, `B_{2s}(x) ⊆ B_{r₁}` and
`δ ≥ δ(x)/2` on `B_{2s}(x)`. -/
theorem weighted_geom {e x : E d} {r₁ κ : ℝ} (hκ : 0 < κ) (hκ4 : κ ≤ 1 / 4)
    (hκr : κ ≤ 1 / (r₁ + 1)) (hx : x ∈ ball (0 : E d) r₁ ∩ upperH e) :
    0 < r₁ - ‖x‖ ∧ r₁ - ‖x‖ ≤ r₁ ∧ 0 < κ * (r₁ - ‖x‖) ∧ κ * (r₁ - ‖x‖) ≤ 1 ∧
      ball x (2 * (κ * (r₁ - ‖x‖))) ⊆ ball (0 : E d) r₁ ∧
      ∀ y ∈ ball x (2 * (κ * (r₁ - ‖x‖))), (r₁ - ‖x‖) / 2 ≤ r₁ - ‖y‖ := by
  have hxn : ‖x‖ < r₁ := mem_ball_zero_iff.1 hx.1
  set δ := r₁ - ‖x‖ with hδ
  have hδ0 : 0 < δ := by linarith
  have hδr : δ ≤ r₁ := by linarith [norm_nonneg x]
  have hr₁ : 0 < r₁ := hδ0.trans_le hδr
  have hs1 : κ * δ ≤ 1 := by
    calc κ * δ ≤ 1 / (r₁ + 1) * r₁ := mul_le_mul hκr hδr hδ0.le (by positivity)
      _ ≤ 1 := by rw [one_div_mul_eq_div, div_le_one (by linarith)]; linarith
  have hy : ∀ y ∈ ball x (2 * (κ * δ)), δ / 2 ≤ r₁ - ‖y‖ := fun y hy => by
    have h1 := norm_le_insert' y x
    rw [mem_ball, dist_eq_norm] at hy
    nlinarith [mul_le_mul_of_nonneg_right hκ4 hδ0.le]
  refine ⟨hδ0, hδr, mul_pos hκ hδ0, hs1, fun y hy' => ?_, hy⟩
  rw [mem_ball_zero_iff]
  have := hy y hy'
  linarith

/-- Two-case Hölder bound: a near-pair bound and a sup bound give a global bound. -/
theorem norm_sub_le_near_far {Y : Type*} [SeminormedAddCommGroup Y] {S : Set (E d)}
    {F : (E d) → Y} {B H δ₀ α : ℝ} (hδ₀ : 0 < δ₀) (hα : 0 ≤ α) (hB : ∀ x ∈ S, ‖F x‖ ≤ B)
    (hH : 0 ≤ H)
    (hnear : ∀ x ∈ S, ∀ y ∈ S, dist x y < δ₀ → ‖F x - F y‖ ≤ H * dist x y ^ α) :
    ∀ x ∈ S, ∀ y ∈ S, ‖F x - F y‖ ≤ (H + 2 * B / δ₀ ^ α) * dist x y ^ α := by
  intro x hx y hy
  have hd0 : 0 ≤ dist x y ^ α := Real.rpow_nonneg dist_nonneg α
  have hδα : 0 < δ₀ ^ α := Real.rpow_pos_of_pos hδ₀ α
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x hx)
  have hT : 0 ≤ 2 * B / δ₀ ^ α * dist x y ^ α := by positivity
  rcases lt_or_ge (dist x y) δ₀ with hlt | hge
  · have := hnear x hx y hy hlt
    rw [add_mul]; linarith
  · have hmono : δ₀ ^ α ≤ dist x y ^ α := Real.rpow_le_rpow hδ₀.le hge hα
    have h1 : ‖F x - F y‖ ≤ 2 * B := by
      have := norm_sub_le (F x) (F y)
      linarith [hB x hx, hB y hy]
    have h2 : 2 * B ≤ 2 * B / δ₀ ^ α * dist x y ^ α := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδα]
      exact mul_le_mul_of_nonneg_left hmono (by positivity)
    have : 0 ≤ H * dist x y ^ α := mul_nonneg hH hd0
    rw [add_mul]; linarith

/-- Assembly of the weighted absorption: from `δ |Du|, δ² |D²u| ≤ 2 D₁ (M + K)` on `B_{r₁}⁺`
and the near-pair Hölder bound at scale `κ δ`, the `C^{2,α}` bound on `B_{2r₁/3}⁺`. -/
theorem weighted_assemble {e : E d} {u : (E d) → ℝ} {α r₁ ρ κ D₁ M K : ℝ} (hα₀ : 0 < α)
    (hr₁ : 0 < r₁) (hρ : 0 < ρ) (hκ : 0 < κ) (hD₁ : 0 ≤ D₁) (hM0 : 0 ≤ M) (hK0 : 0 ≤ K)
    (hC2 : ContDiffOn ℝ 2 u (ball (0 : E d) r₁ ∩ upperH e))
    (hM : ∀ y ∈ ball (0 : E d) r₁ ∩ upperH e, |u y| ≤ M)
    (hfin : ∀ x ∈ ball (0 : E d) r₁ ∩ upperH e,
      (r₁ - ‖x‖) * ‖fderiv ℝ u x‖ ≤ 2 * (D₁ * (M + K)) ∧
      (r₁ - ‖x‖) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 2 * (D₁ * (M + K)))
    (hnear : ∀ x ∈ ball (0 : E d) r₁ ∩ upperH e, ∀ y ∈ ball (0 : E d) r₁ ∩ upperH e,
      dist y x < ρ * (κ * (r₁ - ‖x‖)) →
      (κ * (r₁ - ‖x‖)) ^ 2 * (κ * (r₁ - ‖x‖)) ^ α *
          ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
        κ ^ 2 * (2 * D₁) * (M + K) * dist x y ^ α) :
    MongeAmpere.HasC2AlphaBound (ball (0 : E d) (2 * r₁ / 3) ∩ upperH e) u α
      ((1 + 6 * D₁ / r₁ + 18 * D₁ / r₁ ^ 2 +
        2 * κ ^ 2 * D₁ / ((κ * r₁ / 3) ^ 2 * (κ * r₁ / 3) ^ α) +
        36 * D₁ / (r₁ ^ 2 * (ρ * (κ * r₁ / 3)) ^ α)) * (M + K)) := by
  set s₀ := κ * r₁ / 3 with hs₀
  have hs₀0 : 0 < s₀ := by positivity
  have hs₀α : 0 < s₀ ^ α := Real.rpow_pos_of_pos hs₀0 α
  have hρs₀α : 0 < (ρ * s₀) ^ α := Real.rpow_pos_of_pos (by positivity) α
  have hDt1 : 0 ≤ 6 * D₁ / r₁ := by positivity
  have hDt2 : 0 ≤ 18 * D₁ / r₁ ^ 2 := by positivity
  have hDt3 : 0 ≤ 2 * κ ^ 2 * D₁ / (s₀ ^ 2 * s₀ ^ α) := by positivity
  have hDt4 : 0 ≤ 36 * D₁ / (r₁ ^ 2 * (ρ * s₀) ^ α) := by positivity
  have hMK : 0 ≤ M + K := by positivity
  set V := ball (0 : E d) r₁ ∩ upperH e with hV
  set V' := ball (0 : E d) (2 * r₁ / 3) ∩ upperH e with hV'
  have hV'V : V' ⊆ V := inter_subset_inter_left _ (ball_subset_ball (by linarith))
  have hδ' : ∀ x ∈ V', r₁ / 3 ≤ r₁ - ‖x‖ := fun x hx => by
    have := mem_ball_zero_iff.1 hx.1; linarith
  have hDu : ∀ x ∈ V', ‖fderiv ℝ u x‖ ≤ 6 * D₁ / r₁ * (M + K) := by
    intro x hx
    have h1 := (hfin x (hV'V hx)).1
    have h2 := mul_le_mul_of_nonneg_right (hδ' x hx) (norm_nonneg (fderiv ℝ u x))
    calc ‖fderiv ℝ u x‖ = r₁ / 3 * ‖fderiv ℝ u x‖ * (3 / r₁) := by field_simp
      _ ≤ 2 * (D₁ * (M + K)) * (3 / r₁) :=
          mul_le_mul_of_nonneg_right (h2.trans h1) (by positivity)
      _ = 6 * D₁ / r₁ * (M + K) := by field_simp; ring
  have hD2u : ∀ x ∈ V', ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 18 * D₁ / r₁ ^ 2 * (M + K) := by
    intro x hx
    have h1 := (hfin x (hV'V hx)).2
    have h3 : (r₁ / 3) ^ 2 ≤ (r₁ - ‖x‖) ^ 2 := pow_le_pow_left₀ (by positivity) (hδ' x hx) 2
    have h2 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (fderiv ℝ (fderiv ℝ u) x))
    calc ‖fderiv ℝ (fderiv ℝ u) x‖ =
          (r₁ / 3) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ * (9 / r₁ ^ 2) := by field_simp; norm_num
      _ ≤ 2 * (D₁ * (M + K)) * (9 / r₁ ^ 2) :=
          mul_le_mul_of_nonneg_right (h2.trans h1) (by positivity)
      _ = 18 * D₁ / r₁ ^ 2 * (M + K) := by field_simp; ring
  -- near pairs, at distance `< ρ s₀`
  have hnear' : ∀ x ∈ V', ∀ y ∈ V', dist x y < ρ * s₀ →
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
        2 * κ ^ 2 * D₁ / (s₀ ^ 2 * s₀ ^ α) * (M + K) * dist x y ^ α := by
    intro x hx y hy hxy
    have hss : s₀ ≤ κ * (r₁ - ‖x‖) := by
      rw [hs₀]; have := mul_le_mul_of_nonneg_left (hδ' x hx) hκ.le; linarith
    have hyx : dist y x < ρ * (κ * (r₁ - ‖x‖)) := by
      rw [dist_comm]
      exact hxy.trans_le (mul_le_mul_of_nonneg_left hss hρ.le)
    have k3 := hnear x (hV'V hx) y (hV'V hy) hyx
    have hs2 : s₀ ^ 2 * s₀ ^ α ≤ (κ * (r₁ - ‖x‖)) ^ 2 * (κ * (r₁ - ‖x‖)) ^ α :=
      mul_le_mul (pow_le_pow_left₀ hs₀0.le hss 2) (Real.rpow_le_rpow hs₀0.le hss hα₀.le)
        hs₀α.le (sq_nonneg _)
    have hP : 0 < s₀ ^ 2 * s₀ ^ α := by positivity
    have k4 : ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ * (s₀ ^ 2 * s₀ ^ α) ≤
        κ ^ 2 * (2 * D₁) * (M + K) * dist x y ^ α := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hs2 (norm_nonneg _)).trans k3
    have k5 := (le_div_iff₀ hP).2 k4
    refine k5.trans (le_of_eq ?_)
    ring
  have hHol := norm_sub_le_near_far (F := fun x => fderiv ℝ (fderiv ℝ u) x) (by positivity)
    hα₀.le hD2u (by positivity) hnear'
  refine ⟨isOpen_ball.inter (isOpen_upperH e), hC2.mono hV'V, fun x hx y hy => ⟨?_, ?_, ?_, ?_⟩⟩
  · have := hM x (hV'V hx)
    have h1 : (1 : ℝ) * (M + K) ≤ (1 + 6 * D₁ / r₁ + 18 * D₁ / r₁ ^ 2 +
        2 * κ ^ 2 * D₁ / (s₀ ^ 2 * s₀ ^ α) + 36 * D₁ / (r₁ ^ 2 * (ρ * s₀) ^ α)) * (M + K) :=
      mul_le_mul_of_nonneg_right (by linarith) hMK
    linarith
  · exact (hDu x hx).trans (mul_le_mul_of_nonneg_right (by linarith) hMK)
  · exact (hD2u x hx).trans (mul_le_mul_of_nonneg_right (by linarith) hMK)
  · refine (hHol x hx y hy).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
    have e1 : 2 * κ ^ 2 * D₁ / (s₀ ^ 2 * s₀ ^ α) * (M + K) +
        2 * (18 * D₁ / r₁ ^ 2 * (M + K)) / (ρ * s₀) ^ α =
        (2 * κ ^ 2 * D₁ / (s₀ ^ 2 * s₀ ^ α) + 36 * D₁ / (r₁ ^ 2 * (ρ * s₀) ^ α)) * (M + K) := by
      field_simp; ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right (by linarith) hMK

/-- **Boundary Schauder estimate on half balls** (clone form): for `linOp a b u + c u = f` on
`B_{r₁}⁺`, `u = 0` on the flat part, `u ∈ C^{2,α}(B_{r₁}⁺)` qualitatively,
`‖u‖_{C^{2,α}(B_{2r₁/3}⁺)} ≤ D (|u|₀ + ‖f‖_{C^α})`. -/
theorem exists_weighted [NeZero d] {e : E d} (he : ‖e‖ = 1) {α θ : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hθ : 0 < θ) {r₁ : ℝ} (hr₁ : 0 < r₁) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (a : (E d) → Matrix (Fin d) (Fin d) ℝ) (b : (E d) → E d)
      (c u f : (E d) → ℝ) (M K : ℝ),
      (∀ y ∈ ball (0 : E d) r₁ ∩ upperH e, (a y).IsSymm) →
      (∀ y ∈ ball (0 : E d) r₁ ∩ upperH e, ∀ ξ : E d,
        θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a y i j * ξ i * ξ j) →
      (∀ i j, CAlphaBound (ball (0 : E d) r₁ ∩ upperH e) (fun y => a y i j) α θ⁻¹) →
      (∀ i, CAlphaBound (ball (0 : E d) r₁ ∩ upperH e) (fun y => b y i) α θ⁻¹) →
      CAlphaBound (ball (0 : E d) r₁ ∩ upperH e) c α θ⁻¹ →
      (∃ A, MongeAmpere.HasC2AlphaBound (ball (0 : E d) r₁ ∩ upperH e) u α A) →
      ContinuousOn u (ball (0 : E d) r₁ ∩ {y | 0 ≤ inner ℝ y e}) →
      (∀ y ∈ ball (0 : E d) r₁, inner ℝ y e = (0 : ℝ) → u y = 0) →
      (∀ y ∈ ball (0 : E d) r₁ ∩ upperH e, linOp a b u y + c y * u y = f y) →
      CAlphaBound (ball (0 : E d) r₁ ∩ upperH e) f α K →
      (∀ y ∈ ball (0 : E d) r₁ ∩ upperH e, |u y| ≤ M) →
      MongeAmpere.HasC2AlphaBound (ball (0 : E d) (2 * r₁ / 3) ∩ upperH e) u α
        (D * (M + K)) := by
  obtain ⟨C, ρ, hC, hρ, hρ1, hloc⟩ := exists_local he hα₀ hα₁ hθ
  set G := C * r₁ ^ α * (2 * r₁ + 4) with hG
  have hG0 : 0 ≤ G := by positivity
  set η := 1 / (2 * G + 2) with hη
  have hη0 : 0 < η := by positivity
  have hηG : η * G ≤ 1 / 2 := by
    rw [hη, one_div_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
  set κ := min (min (1 / 4) (1 / (r₁ + 1))) (η ^ α⁻¹) with hκdef
  have hκ0 : 0 < κ :=
    lt_min (lt_min (by norm_num) (by positivity)) (Real.rpow_pos_of_pos hη0 _)
  have hκ4 : κ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hκr : κ ≤ 1 / (r₁ + 1) := (min_le_left _ _).trans (min_le_right _ _)
  have hκ1 : κ ≤ 1 := hκ4.trans (by norm_num)
  have hκα : κ ^ α ≤ η := by
    have h1 : κ ^ α ≤ (η ^ α⁻¹) ^ α := Real.rpow_le_rpow hκ0.le (min_le_right _ _) hα₀.le
    rwa [← Real.rpow_mul hη0.le, inv_mul_cancel₀ hα₀.ne', Real.rpow_one] at h1
  set D₁ := C / κ ^ 2 + C * r₁ ^ 2 with hD₁
  have hD₁0 : 0 ≤ D₁ := by positivity
  set s₀ := κ * r₁ / 3 with hs₀
  have hs₀0 : 0 < s₀ := by positivity
  have hs₀α : 0 < s₀ ^ α := Real.rpow_pos_of_pos hs₀0 α
  have hρs₀α : 0 < (ρ * s₀) ^ α := Real.rpow_pos_of_pos (by positivity) α
  set D := 1 + 6 * D₁ / r₁ + 18 * D₁ / r₁ ^ 2 + 2 * κ ^ 2 * D₁ / (s₀ ^ 2 * s₀ ^ α) +
    36 * D₁ / (r₁ ^ 2 * (ρ * s₀) ^ α) with hD
  have hDt1 : 0 ≤ 6 * D₁ / r₁ := by positivity
  have hDt2 : 0 ≤ 18 * D₁ / r₁ ^ 2 := by positivity
  have hDt3 : 0 ≤ 2 * κ ^ 2 * D₁ / (s₀ ^ 2 * s₀ ^ α) := by positivity
  have hDt4 : 0 ≤ 36 * D₁ / (r₁ ^ 2 * (ρ * s₀) ^ α) := by positivity
  refine ⟨D, by linarith, ?_⟩
  intro a b c u f M K hsym hell ha hb hc ⟨A, hA⟩ huc hu0 heq hf hM
  set V := ball (0 : E d) r₁ ∩ upperH e with hV
  have hp : (r₁ / 2) • e ∈ V := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
      linarith
    · change 0 < inner ℝ ((r₁ / 2) • e) e
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he]; positivity
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM _ hp)
  have hK0 : 0 ≤ K := hf.nonneg hp
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA.2.2 _ hp _ hp).1
  have hMK : 0 ≤ M + K := by positivity
  -- the local estimate at `x ∈ V`, scale `κ δ(x)`, under the weighted bound `Φ`
  have key : ∀ Φ : ℝ, (∀ x ∈ V, (r₁ - ‖x‖) * ‖fderiv ℝ u x‖ ≤ Φ ∧
        (r₁ - ‖x‖) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ Φ) →
      ∀ x ∈ V, ∀ y ∈ V, dist y x < ρ * (κ * (r₁ - ‖x‖)) →
        κ * (r₁ - ‖x‖) * ‖fderiv ℝ u x‖ ≤ κ ^ 2 * (D₁ * (M + K) + Φ / 2) ∧
        (κ * (r₁ - ‖x‖)) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ κ ^ 2 * (D₁ * (M + K) + Φ / 2) ∧
        (κ * (r₁ - ‖x‖)) ^ 2 * (κ * (r₁ - ‖x‖)) ^ α *
            ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
          κ ^ 2 * (D₁ * (M + K) + Φ / 2) * dist x y ^ α := by
    intro Φ hΦ x hx y hy hyx
    obtain ⟨hδ0, hδr, hs0, hs1, hball, hWδ⟩ := weighted_geom hκ0 hκ4 hκr hx
    have hWV : ball x (2 * (κ * (r₁ - ‖x‖))) ∩ upperH e ⊆ V := inter_subset_inter_left _ hball
    have hΦ0 : 0 ≤ Φ := (mul_nonneg hδ0.le (norm_nonneg _)).trans (hΦ x hx).1
    have hN1 : ∀ z ∈ ball x (2 * (κ * (r₁ - ‖x‖))) ∩ upperH e,
        ‖fderiv ℝ u z‖ ≤ 2 * Φ / (r₁ - ‖x‖) := fun z hz => by
      have h1 := (hΦ z (hWV hz)).1
      have h2 := mul_le_mul_of_nonneg_right (hWδ z hz.1) (norm_nonneg (fderiv ℝ u z))
      rw [le_div_iff₀ hδ0]
      linarith
    have hN2 : ∀ z ∈ ball x (2 * (κ * (r₁ - ‖x‖))) ∩ upperH e,
        ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ 4 * Φ / (r₁ - ‖x‖) ^ 2 := fun z hz => by
      have h1 := (hΦ z (hWV hz)).2
      have h3 : ((r₁ - ‖x‖) / 2) ^ 2 ≤ (r₁ - ‖z‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hWδ z hz.1) 2
      have h2 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (fderiv ℝ (fderiv ℝ u) z))
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hyW : y ∈ ball x (2 * (κ * (r₁ - ‖x‖))) ∩ upperH e := ⟨by
      rw [mem_ball]
      calc dist y x < ρ * (κ * (r₁ - ‖x‖)) := hyx
        _ ≤ 1 * (κ * (r₁ - ‖x‖)) := mul_le_mul_of_nonneg_right hρ1 hs0.le
        _ < 2 * (κ * (r₁ - ‖x‖)) := by linarith, hy.2⟩
    obtain ⟨k1, k2, k3⟩ := hloc x (κ * (r₁ - ‖x‖)) hx.2 hs0 hs1 a b c u f M
      (2 * Φ / (r₁ - ‖x‖)) (4 * Φ / (r₁ - ‖x‖) ^ 2) K
      (fun z hz => hsym z (hWV hz)) (fun z hz => hell z (hWV hz))
      (fun i j => (ha i j).mono_set hWV) (fun i => (hb i).mono_set hWV) (hc.mono_set hWV)
      ⟨A, hasC2AlphaBound_mono_set hA (isOpen_ball.inter (isOpen_upperH e)) hWV⟩
      (huc.mono (inter_subset_inter_left _ hball)) (fun z hz hze => hu0 z (hball hz) hze)
      (fun z hz => heq z (hWV hz)) (hf.mono_set hWV) (fun z hz => hM z (hWV hz)) hN1 hN2
      y hyW hyx
    have hw := weight_arith hC hκ0 hδ0 hδr hα₀.le hΦ0 hM0 hK0 hκα (by rw [← hG]; exact hηG)
    exact ⟨k1.trans hw, k2.trans hw,
      k3.trans (mul_le_mul_of_nonneg_right hw (Real.rpow_nonneg dist_nonneg _))⟩
  -- the absorption step
  have step : ∀ Φ : ℝ, (∀ x ∈ V, (r₁ - ‖x‖) * ‖fderiv ℝ u x‖ ≤ Φ ∧
        (r₁ - ‖x‖) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ Φ) →
      ∀ x ∈ V, (r₁ - ‖x‖) * ‖fderiv ℝ u x‖ ≤ Φ / 2 + D₁ * (M + K) ∧
        (r₁ - ‖x‖) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ Φ / 2 + D₁ * (M + K) := by
    intro Φ hΦ x hx
    obtain ⟨hδ0, -, -, -, -, -⟩ := weighted_geom hκ0 hκ4 hκr hx
    have hΦ0 : 0 ≤ Φ := (mul_nonneg hδ0.le (norm_nonneg _)).trans (hΦ x hx).1
    obtain ⟨k1, k2, -⟩ := key Φ hΦ x hx x hx (by rw [dist_self]; positivity)
    have hZ0 : 0 ≤ D₁ * (M + K) + Φ / 2 := by positivity
    constructor
    · have h1 : κ * ((r₁ - ‖x‖) * ‖fderiv ℝ u x‖) ≤ κ * (κ * (D₁ * (M + K) + Φ / 2)) := by
        calc κ * ((r₁ - ‖x‖) * ‖fderiv ℝ u x‖) = κ * (r₁ - ‖x‖) * ‖fderiv ℝ u x‖ := by ring
          _ ≤ κ ^ 2 * (D₁ * (M + K) + Φ / 2) := k1
          _ = κ * (κ * (D₁ * (M + K) + Φ / 2)) := by ring
      have h2 := le_of_mul_le_mul_left h1 hκ0
      have h3 : κ * (D₁ * (M + K) + Φ / 2) ≤ D₁ * (M + K) + Φ / 2 :=
        mul_le_of_le_one_left hZ0 hκ1
      linarith
    · have h1 : κ ^ 2 * ((r₁ - ‖x‖) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖) ≤
          κ ^ 2 * (D₁ * (M + K) + Φ / 2) := by
        calc κ ^ 2 * ((r₁ - ‖x‖) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖) =
            (κ * (r₁ - ‖x‖)) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ := by ring
          _ ≤ _ := k2
      have h2 := le_of_mul_le_mul_left h1 (by positivity)
      linarith
  -- the a-priori weighted bound and the iteration
  set Φ₀ := (r₁ + r₁ ^ 2) * A with hΦ₀
  have hmono : ∀ Φ Φ' : ℝ, (∀ x ∈ V, (r₁ - ‖x‖) * ‖fderiv ℝ u x‖ ≤ Φ ∧
        (r₁ - ‖x‖) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ Φ) → Φ ≤ Φ' →
      ∀ x ∈ V, (r₁ - ‖x‖) * ‖fderiv ℝ u x‖ ≤ Φ' ∧
        (r₁ - ‖x‖) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ Φ' := fun Φ Φ' h hΦ x hx =>
    ⟨(h x hx).1.trans hΦ, (h x hx).2.trans hΦ⟩
  have hinit : ∀ x ∈ V, (r₁ - ‖x‖) * ‖fderiv ℝ u x‖ ≤ Φ₀ ∧
      (r₁ - ‖x‖) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ Φ₀ := by
    intro x hx
    obtain ⟨hδ0, hδr, -, -, -, -⟩ := weighted_geom hκ0 hκ4 hκr hx
    obtain ⟨-, k1, k2, -⟩ := hA.2.2 x hx x hx
    have hr2 : (r₁ - ‖x‖) ^ 2 ≤ r₁ ^ 2 := pow_le_pow_left₀ hδ0.le hδr 2
    have h1 := mul_le_mul hδr k1 (norm_nonneg _) hr₁.le
    have h2 := mul_le_mul hr2 k2 (norm_nonneg _) (sq_nonneg r₁)
    have h3 : 0 ≤ r₁ ^ 2 * A := by positivity
    have h4 : 0 ≤ r₁ * A := by positivity
    constructor <;> nlinarith
  have iter : ∀ k : ℕ, ∀ x ∈ V,
      (r₁ - ‖x‖) * ‖fderiv ℝ u x‖ ≤ 2 * (D₁ * (M + K)) + Φ₀ * (1 / 2) ^ k ∧
      (r₁ - ‖x‖) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 2 * (D₁ * (M + K)) + Φ₀ * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero =>
      refine hmono _ _ hinit ?_
      have : 0 ≤ D₁ * (M + K) := by positivity
      simp only [pow_zero, mul_one]; linarith
    | succ k ih =>
      refine hmono _ _ (step _ ih) (le_of_eq ?_)
      rw [pow_succ]; ring
  have hfin : ∀ x ∈ V, (r₁ - ‖x‖) * ‖fderiv ℝ u x‖ ≤ 2 * (D₁ * (M + K)) ∧
      (r₁ - ‖x‖) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 2 * (D₁ * (M + K)) := fun x hx =>
    ⟨le_of_forall_geom fun k => (iter k x hx).1, le_of_forall_geom fun k => (iter k x hx).2⟩
  -- assembly on `B_{2r₁/3}⁺`
  refine weighted_assemble hα₀ hr₁ hρ hκ0 hD₁0 hM0 hK0 hA.2.1 hM hfin fun x hx y hy hyx => ?_
  obtain ⟨-, -, k3⟩ := key _ hfin x hx y hy hyx
  refine k3.trans (le_of_eq ?_)
  ring

end MongeAmpere.BoundarySchauder

end
