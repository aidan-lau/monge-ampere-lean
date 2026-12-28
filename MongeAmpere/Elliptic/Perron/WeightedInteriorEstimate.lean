/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.Schauder.Boundary.WeightedAbsorption

/-!
# Interior Schauder estimate for the full operator on balls

Part of the proof of `existsUnique_dirichlet_of_elliptic`. The interior estimate [GT, Thm 6.2] for
`linOp a b u + c u = f` with the lower-order terms absorbed: on `V = B_{r₁}(x₀)` with
`δ(x) = r₁ - |x - x₀|`, the weighted quantities `δ |Du|` and `δ² |D²u|` are finite (a-priori
`C^{2,α}` bound on `V`). The scaled interior estimate `BoundarySchauder.exists_interior_scaled` at
scale `s = κ δ(x)` bounds them by `Φ / 2 + D₁ (M + K)` whenever they are bounded by `Φ` (the terms
`b · Du`, `c u` carry a factor `κ^α`); iterating gives `Φ = 2 D₁ (M + K)`. On `B_{2r₁/3}(x₀)` (where
`δ ≥ r₁/3`) this yields the `C^{2,α}` bound. This is the full-ball version of
`BoundarySchauder.exists_weighted` (half balls); the arithmetic (`weight_arith`,
`norm_sub_le_near_far`) is reused.

* `exists_weighted_ball`: `‖u‖_{C^{2,α}(B_{2r₁/3}(x₀))} ≤ D (|u|_{0;B_{r₁}} + ‖f‖_{C^α(B_{r₁})})`,
  `D = D(d, α, θ, r₁)`, uniform in `x₀`.
-/

public section

open Set Metric
open MongeAmpere

namespace MongeAmpere.LinearDirichlet

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- Geometry of the weighted step on a ball: for `x ∈ B_{r₁}(x₀)` and
`0 < κ ≤ min (1/4) (1/(r₁+1))`, the scale `s = κ δ(x)`, `δ(x) = r₁ - |x - x₀|`, satisfies
`0 < s ≤ 1`, `B_s(x) ⊆ B_{r₁}(x₀)` and `δ ≥ δ(x)/2` on `B_s(x)`. -/
theorem ball_geom {x₀ x : E d} {r₁ κ : ℝ} (hκ : 0 < κ) (hκ4 : κ ≤ 1 / 4)
    (hκr : κ ≤ 1 / (r₁ + 1)) (hx : x ∈ ball x₀ r₁) :
    0 < r₁ - dist x x₀ ∧ r₁ - dist x x₀ ≤ r₁ ∧ 0 < κ * (r₁ - dist x x₀) ∧
      κ * (r₁ - dist x x₀) ≤ 1 ∧ ball x (κ * (r₁ - dist x x₀)) ⊆ ball x₀ r₁ ∧
      ∀ y ∈ ball x (κ * (r₁ - dist x x₀)), (r₁ - dist x x₀) / 2 ≤ r₁ - dist y x₀ := by
  have hxn : dist x x₀ < r₁ := mem_ball.1 hx
  set δ := r₁ - dist x x₀ with hδ
  have hδ0 : 0 < δ := by linarith
  have hδr : δ ≤ r₁ := by linarith [dist_nonneg (x := x) (y := x₀)]
  have hr₁ : 0 < r₁ := hδ0.trans_le hδr
  have hs1 : κ * δ ≤ 1 := by
    calc κ * δ ≤ 1 / (r₁ + 1) * r₁ := mul_le_mul hκr hδr hδ0.le (by positivity)
      _ ≤ 1 := by rw [one_div_mul_eq_div, div_le_one (by linarith)]; linarith
  have hκδ : κ * δ ≤ 1 / 4 * δ := mul_le_mul_of_nonneg_right hκ4 hδ0.le
  have hy : ∀ y ∈ ball x (κ * δ), δ / 2 ≤ r₁ - dist y x₀ := fun y hy => by
    have h1 := dist_triangle y x x₀
    rw [mem_ball] at hy
    linarith
  refine ⟨hδ0, hδr, mul_pos hκ hδ0, hs1, fun y hy' => ?_, hy⟩
  rw [mem_ball]
  have := hy y hy'
  linarith

/-- Assembly of the weighted absorption on a ball: from `δ |Du|, δ² |D²u| ≤ 2 D₁ (M + K)` on
`B_{r₁}(x₀)` and the near-pair Hölder bound at scale `κ δ`, the `C^{2,α}` bound on
`B_{2r₁/3}(x₀)`. -/
theorem ball_assemble {x₀ : E d} {u : (E d) → ℝ} {α r₁ ρ κ D₁ M K : ℝ} (hα₀ : 0 < α)
    (hr₁ : 0 < r₁) (hρ : 0 < ρ) (hκ : 0 < κ) (hD₁ : 0 ≤ D₁) (hM0 : 0 ≤ M) (hK0 : 0 ≤ K)
    (hC2 : ContDiffOn ℝ 2 u (ball x₀ r₁))
    (hM : ∀ y ∈ ball x₀ r₁, |u y| ≤ M)
    (hfin : ∀ x ∈ ball x₀ r₁,
      (r₁ - dist x x₀) * ‖fderiv ℝ u x‖ ≤ 2 * (D₁ * (M + K)) ∧
      (r₁ - dist x x₀) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 2 * (D₁ * (M + K)))
    (hnear : ∀ x ∈ ball x₀ r₁, ∀ y ∈ ball x₀ r₁,
      dist y x < ρ * (κ * (r₁ - dist x x₀)) →
      (κ * (r₁ - dist x x₀)) ^ 2 * (κ * (r₁ - dist x x₀)) ^ α *
          ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
        κ ^ 2 * (2 * D₁) * (M + K) * dist x y ^ α) :
    MongeAmpere.HasC2AlphaBound (ball x₀ (2 * r₁ / 3)) u α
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
  set V := ball x₀ r₁ with hV
  set V' := ball x₀ (2 * r₁ / 3) with hV'
  have hV'V : V' ⊆ V := ball_subset_ball (by linarith)
  have hδ' : ∀ x ∈ V', r₁ / 3 ≤ r₁ - dist x x₀ := fun x hx => by
    have := mem_ball.1 hx; linarith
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
    have h3 : (r₁ / 3) ^ 2 ≤ (r₁ - dist x x₀) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hδ' x hx) 2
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
    have hss : s₀ ≤ κ * (r₁ - dist x x₀) := by
      rw [hs₀]; have := mul_le_mul_of_nonneg_left (hδ' x hx) hκ.le; linarith
    have hyx : dist y x < ρ * (κ * (r₁ - dist x x₀)) := by
      rw [dist_comm]
      exact hxy.trans_le (mul_le_mul_of_nonneg_left hss hρ.le)
    have k3 := hnear x (hV'V hx) y (hV'V hy) hyx
    have hs2 : s₀ ^ 2 * s₀ ^ α ≤ (κ * (r₁ - dist x x₀)) ^ 2 * (κ * (r₁ - dist x x₀)) ^ α :=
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
  have hHol := BoundarySchauder.norm_sub_le_near_far (F := fun x => fderiv ℝ (fderiv ℝ u) x)
    (by positivity) hα₀.le hD2u (by positivity) hnear'
  refine ⟨isOpen_ball, hC2.mono hV'V, fun x hx y hy => ⟨?_, ?_, ?_, ?_⟩⟩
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

/-- **Interior Schauder estimate on a ball for the full operator** [GT, Thm 6.2]: for
`linOp a b u + c u = f` on `B_{r₁}(x₀)` with `a` symmetric, `θ`-elliptic, `a, b, c` in
`C^α(B_{r₁}(x₀))` with constant `θ⁻¹`, and `u ∈ C^{2,α}(B_{r₁}(x₀))` qualitatively,
`‖u‖_{C^{2,α}(B_{2r₁/3}(x₀))} ≤ D (|u|₀ + ‖f‖_{C^α})`, with `D = D(d, α, θ, r₁)`. -/
theorem exists_weighted_ball [NeZero d] {α θ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : 0 < θ)
    {r₁ : ℝ} (hr₁ : 0 < r₁) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (x₀ : E d) (a : (E d) → Matrix (Fin d) (Fin d) ℝ) (b : (E d) → E d)
      (c u f : (E d) → ℝ) (M K : ℝ),
      (∀ y ∈ ball x₀ r₁, (a y).IsSymm) →
      (∀ y ∈ ball x₀ r₁, ∀ ξ : E d, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a y i j * ξ i * ξ j) →
      (∀ i j, CAlphaBound (ball x₀ r₁) (fun y => a y i j) α θ⁻¹) →
      (∀ i, CAlphaBound (ball x₀ r₁) (fun y => b y i) α θ⁻¹) →
      CAlphaBound (ball x₀ r₁) c α θ⁻¹ →
      (∃ A, MongeAmpere.HasC2AlphaBound (ball x₀ r₁) u α A) →
      (∀ y ∈ ball x₀ r₁, linOp a b u y + c y * u y = f y) →
      CAlphaBound (ball x₀ r₁) f α K →
      (∀ y ∈ ball x₀ r₁, |u y| ≤ M) →
      MongeAmpere.HasC2AlphaBound (ball x₀ (2 * r₁ / 3)) u α (D * (M + K)) := by
  obtain ⟨C, hC, hloc⟩ := BoundarySchauder.exists_interior_scaled (d := d) hα₀ hα₁ hθ
  set ρ : ℝ := 1 / 2 with hρdef
  have hρ : 0 < ρ := by norm_num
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
  intro x₀ a b c u f M K hsym hell ha hb hc ⟨A, hA⟩ heq hf hM
  set V := ball x₀ r₁ with hV
  have hp : x₀ ∈ V := mem_ball_self hr₁
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM _ hp)
  have hK0 : 0 ≤ K := hf.nonneg hp
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA.2.2 _ hp _ hp).1
  have hMK : 0 ≤ M + K := by positivity
  -- the local estimate at `x ∈ V`, scale `κ δ(x)`, under the weighted bound `Φ`
  have key : ∀ Φ : ℝ, (∀ x ∈ V, (r₁ - dist x x₀) * ‖fderiv ℝ u x‖ ≤ Φ ∧
        (r₁ - dist x x₀) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ Φ) →
      ∀ x ∈ V, ∀ y ∈ V, dist y x < ρ * (κ * (r₁ - dist x x₀)) →
        κ * (r₁ - dist x x₀) * ‖fderiv ℝ u x‖ ≤ κ ^ 2 * (D₁ * (M + K) + Φ / 2) ∧
        (κ * (r₁ - dist x x₀)) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤
          κ ^ 2 * (D₁ * (M + K) + Φ / 2) ∧
        (κ * (r₁ - dist x x₀)) ^ 2 * (κ * (r₁ - dist x x₀)) ^ α *
            ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
          κ ^ 2 * (D₁ * (M + K) + Φ / 2) * dist x y ^ α := by
    intro Φ hΦ x hx y _ hyx
    obtain ⟨hδ0, hδr, hs0, hs1, hball, hWδ⟩ := ball_geom hκ0 hκ4 hκr hx
    have hΦ0 : 0 ≤ Φ := (mul_nonneg hδ0.le (norm_nonneg _)).trans (hΦ x hx).1
    have hN1 : ∀ z ∈ ball x (κ * (r₁ - dist x x₀)),
        ‖fderiv ℝ u z‖ ≤ 2 * Φ / (r₁ - dist x x₀) := fun z hz => by
      have h1 := (hΦ z (hball hz)).1
      have h2 := mul_le_mul_of_nonneg_right (hWδ z hz) (norm_nonneg (fderiv ℝ u z))
      rw [le_div_iff₀ hδ0]
      linarith
    have hN2 : ∀ z ∈ ball x (κ * (r₁ - dist x x₀)),
        ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ 4 * Φ / (r₁ - dist x x₀) ^ 2 := fun z hz => by
      have h1 := (hΦ z (hball hz)).2
      have h3 : ((r₁ - dist x x₀) / 2) ^ 2 ≤ (r₁ - dist z x₀) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hWδ z hz) 2
      have h2 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (fderiv ℝ (fderiv ℝ u) z))
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hyW : y ∈ ball x (κ * (r₁ - dist x x₀) / 2) := by
      rw [mem_ball]
      calc dist y x < ρ * (κ * (r₁ - dist x x₀)) := hyx
        _ = κ * (r₁ - dist x x₀) / 2 := by rw [hρdef]; ring
    obtain ⟨k1, k2, k3⟩ := hloc x (κ * (r₁ - dist x x₀)) hs0 hs1 a b c u f M
      (2 * Φ / (r₁ - dist x x₀)) (4 * Φ / (r₁ - dist x x₀) ^ 2) K
      (fun z hz => hsym z (hball hz)) (fun z hz => hell z (hball hz))
      (fun i j => (ha i j).mono_set hball) (fun i => (hb i).mono_set hball) (hc.mono_set hball)
      ⟨A, hasC2AlphaBound_mono_set hA isOpen_ball hball⟩
      (fun z hz => heq z (hball hz)) (hf.mono_set hball) (fun z hz => hM z (hball hz)) hN1 hN2
      y hyW
    have hw := BoundarySchauder.weight_arith hC hκ0 hδ0 hδr hα₀.le hΦ0 hM0 hK0 hκα
      (by rw [← hG]; exact hηG)
    exact ⟨k1.trans hw, k2.trans hw,
      k3.trans (mul_le_mul_of_nonneg_right hw (Real.rpow_nonneg dist_nonneg _))⟩
  -- the absorption step
  have step : ∀ Φ : ℝ, (∀ x ∈ V, (r₁ - dist x x₀) * ‖fderiv ℝ u x‖ ≤ Φ ∧
        (r₁ - dist x x₀) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ Φ) →
      ∀ x ∈ V, (r₁ - dist x x₀) * ‖fderiv ℝ u x‖ ≤ Φ / 2 + D₁ * (M + K) ∧
        (r₁ - dist x x₀) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ Φ / 2 + D₁ * (M + K) := by
    intro Φ hΦ x hx
    obtain ⟨hδ0, -, -, -, -, -⟩ := ball_geom hκ0 hκ4 hκr hx
    have hΦ0 : 0 ≤ Φ := (mul_nonneg hδ0.le (norm_nonneg _)).trans (hΦ x hx).1
    obtain ⟨k1, k2, -⟩ := key Φ hΦ x hx x hx (by rw [dist_self]; positivity)
    have hZ0 : 0 ≤ D₁ * (M + K) + Φ / 2 := by positivity
    constructor
    · have h1 : κ * ((r₁ - dist x x₀) * ‖fderiv ℝ u x‖) ≤
          κ * (κ * (D₁ * (M + K) + Φ / 2)) := by
        calc κ * ((r₁ - dist x x₀) * ‖fderiv ℝ u x‖) =
              κ * (r₁ - dist x x₀) * ‖fderiv ℝ u x‖ := by ring
          _ ≤ κ ^ 2 * (D₁ * (M + K) + Φ / 2) := k1
          _ = κ * (κ * (D₁ * (M + K) + Φ / 2)) := by ring
      have h2 := le_of_mul_le_mul_left h1 hκ0
      have h3 : κ * (D₁ * (M + K) + Φ / 2) ≤ D₁ * (M + K) + Φ / 2 :=
        mul_le_of_le_one_left hZ0 hκ1
      linarith
    · have h1 : κ ^ 2 * ((r₁ - dist x x₀) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖) ≤
          κ ^ 2 * (D₁ * (M + K) + Φ / 2) := by
        calc κ ^ 2 * ((r₁ - dist x x₀) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖) =
            (κ * (r₁ - dist x x₀)) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ := by ring
          _ ≤ _ := k2
      have h2 := le_of_mul_le_mul_left h1 (by positivity)
      linarith
  -- the a-priori weighted bound and the iteration
  set Φ₀ := (r₁ + r₁ ^ 2) * A with hΦ₀
  have hmono : ∀ Φ Φ' : ℝ, (∀ x ∈ V, (r₁ - dist x x₀) * ‖fderiv ℝ u x‖ ≤ Φ ∧
        (r₁ - dist x x₀) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ Φ) → Φ ≤ Φ' →
      ∀ x ∈ V, (r₁ - dist x x₀) * ‖fderiv ℝ u x‖ ≤ Φ' ∧
        (r₁ - dist x x₀) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ Φ' := fun Φ Φ' h hΦ x hx =>
    ⟨(h x hx).1.trans hΦ, (h x hx).2.trans hΦ⟩
  have hinit : ∀ x ∈ V, (r₁ - dist x x₀) * ‖fderiv ℝ u x‖ ≤ Φ₀ ∧
      (r₁ - dist x x₀) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ Φ₀ := by
    intro x hx
    obtain ⟨hδ0, hδr, -, -, -, -⟩ := ball_geom hκ0 hκ4 hκr hx
    obtain ⟨-, k1, k2, -⟩ := hA.2.2 x hx x hx
    have hr2 : (r₁ - dist x x₀) ^ 2 ≤ r₁ ^ 2 := pow_le_pow_left₀ hδ0.le hδr 2
    have h1 := mul_le_mul hδr k1 (norm_nonneg _) hr₁.le
    have h2 := mul_le_mul hr2 k2 (norm_nonneg _) (sq_nonneg r₁)
    have h3 : 0 ≤ r₁ ^ 2 * A := by positivity
    have h4 : 0 ≤ r₁ * A := by positivity
    constructor <;> nlinarith
  have iter : ∀ k : ℕ, ∀ x ∈ V,
      (r₁ - dist x x₀) * ‖fderiv ℝ u x‖ ≤ 2 * (D₁ * (M + K)) + Φ₀ * (1 / 2) ^ k ∧
      (r₁ - dist x x₀) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤
        2 * (D₁ * (M + K)) + Φ₀ * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero =>
      refine hmono _ _ hinit ?_
      have : 0 ≤ D₁ * (M + K) := by positivity
      simp only [pow_zero, mul_one]; linarith
    | succ k ih =>
      refine hmono _ _ (step _ ih) (le_of_eq ?_)
      rw [pow_succ]; ring
  have hfin : ∀ x ∈ V, (r₁ - dist x x₀) * ‖fderiv ℝ u x‖ ≤ 2 * (D₁ * (M + K)) ∧
      (r₁ - dist x x₀) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 2 * (D₁ * (M + K)) := fun x hx =>
    ⟨le_of_forall_geom fun k => (iter k x hx).1, le_of_forall_geom fun k => (iter k x hx).2⟩
  -- assembly on `B_{2r₁/3}(x₀)`
  refine ball_assemble hα₀ hr₁ hρ hκ0 hD₁0 hM0 hK0 hA.2.1 hM hfin fun x hx y hy hyx => ?_
  obtain ⟨-, -, k3⟩ := key _ hfin x hx y hy hyx
  refine k3.trans (le_of_eq ?_)
  ring

end MongeAmpere.LinearDirichlet

end
