/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.Schauder.Interior.WeightedHolder
public import MongeAmpere.Elliptic.Schauder.Interior.TwoPointEstimate
public import MongeAmpere.Elliptic.Schauder.Interior.FrozenCoefficients
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Near pairs in the weighted Schauder iteration

Infrastructure for the interior Schauder estimate (F9) (`w2p:F:schauder`). For `x ∈ B_{5/8}`
and `y` with `|x - y| ≤ κ μ θ d_x / 8`, freeze the coefficients at `x` on `B_{μ d_x}(x)` and apply
the two-point estimate. In terms of the weighted Hölder constant `Φ` and the weighted Hessian bound
`K₂ ≥ d_p² ‖D²g(p)‖`:

`d_x^{2+β} ‖D²g(x) - D²g(y)‖ ≤ (16 K₁ κ^{β-4} n² θ⁻¹ μ^β Φ + 8 K₁ κ^{β-4} n² θ⁻¹ K₂
  + 16 (K₂' κ^{1-β} + 4 κ^β) Φ) |x - y|^β`.

## Main results

* `schK1`, `schK2`: the constants of the two-point estimate.
* `near_pair_hess`, `near_pair_le`.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric MeasureTheory

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- The constant of the `F`-term of the two-point estimate. -/
noncomputable def schK1 (n : ℕ) (θ : ℝ) : ℝ :=
  4 * volume.real (closedBall (0 : E n) (2 / θ)) / volume.real (ball (0 : E n) θ)

/-- The constant of the `H`-term of the two-point estimate. -/
noncomputable def schK2 (n : ℕ) (θ : ℝ) : ℝ :=
  2 * volume.real (closedBall (0 : E n) (2 / θ + 1)) * θ⁻¹ * (2 * (2 / θ) + 3) *
    (2 / θ + 1) / volume.real (ball (0 : E n) θ)

theorem schK1_nonneg (θ : ℝ) : 0 ≤ schK1 n θ := by
  unfold schK1
  exact div_nonneg (mul_nonneg (by norm_num) measureReal_nonneg) measureReal_nonneg

theorem schK2_nonneg {θ : ℝ} (hθ : 0 < θ) : 0 ≤ schK2 n θ := by
  unfold schK2
  have := measureReal_nonneg (μ := volume) (s := closedBall (0 : E n) (2 / θ + 1))
  exact div_nonneg (by positivity) measureReal_nonneg

/-- **Near pairs**, Hessian form. -/
theorem near_pair_hess {θ β : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {a : (E n) → Matrix (Fin n) (Fin n) ℝ} {g : (E n) → ℝ}
    (hsym : ∀ x ∈ ball (0 : E n) (3 / 4), (a x).IsSymm)
    (hell : ∀ x ∈ ball (0 : E n) (3 / 4), ∀ ξ : E n,
      θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j ∧ ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ θ⁻¹ * ‖ξ‖ ^ 2)
    (h3 : ∀ i j, ∀ x ∈ ball (0 : E n) (3 / 4), ∀ y ∈ ball (0 : E n) (3 / 4),
      ∀ z ∈ ball (0 : E n) (3 / 4), |a x i j| + |a y i j - a z i j| / dist y z ^ β ≤ θ⁻¹)
    (hg : ContDiffOn ℝ 2 g (ball (0 : E n) (5 / 8)))
    (heq : ∀ x ∈ ball (0 : E n) (3 / 4),
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ g) x (stdE i) (stdE j) = 0)
    {Φ K₂ κ μ : ℝ} (hΦ : 0 ≤ Φ) (hP : WeightedHolder g β Φ) (hK₂0 : 0 ≤ K₂)
    (hK₂ : ∀ p ∈ ball (0 : E n) (5 / 8), schDist p ^ 2 * ‖fderiv ℝ (fderiv ℝ g) p‖ ≤ K₂)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 8)
    {x y : E n} (hx : x ∈ ball (0 : E n) (5 / 8)) (hxy : x ≠ y)
    (hnear : ‖x - y‖ ≤ κ * μ * θ * schDist x / 8) :
    ‖fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g) y‖ ≤
      2 * ((schK1 n θ * (κ ^ β / κ ^ 4) *
          (n * n * (θ⁻¹ * (μ * schDist x) ^ β * (8 * Φ / (schDist x ^ 2 * schDist x ^ β)) +
            θ⁻¹ * (4 * K₂ / schDist x ^ 2))) +
        (schK2 n θ * (κ / κ ^ β) + 4 * κ ^ β) * (8 * Φ / (schDist x ^ 2 * schDist x ^ β))) *
        ‖x - y‖ ^ β) := by
  set d := schDist x with hd
  have hd0 : 0 < d := schDist_pos hx
  have hd1 : d ≤ 5 / 8 := schDist_le
  set ρ₁ := μ * d with hρ₁
  have hρd : ρ₁ ≤ d / 8 := by rw [hρ₁]; nlinarith
  have hρ0 : 0 < ρ₁ := by positivity
  have hBΩ : ball x ρ₁ ⊆ ball (0 : E n) (5 / 8) :=
    ball_subset_closedBall.trans (closedBall_subset_of_lt (by linarith))
  have h58 : ball (0 : E n) (5 / 8) ⊆ ball (0 : E n) (3 / 4) := ball_subset_ball (by norm_num)
  have hx3 := h58 hx
  -- distances of points of `B`
  have hdp : ∀ p ∈ ball x ρ₁, d / 2 ≤ schDist p ∧ 7 * d / 8 ≤ schDist p := by
    intro p hp
    rw [mem_ball, dist_eq_norm] at hp
    have := schDist_ge (x := x) (y := p)
    constructor <;> linarith
  have hdb : 0 < d ^ 2 * d ^ β := by positivity
  have hdβ1 : d ^ β ≤ 1 := Real.rpow_le_one hd0.le (by linarith) hβ0.le
  -- Hölder bound of `D²g` on `B`
  set H := 8 * Φ / (d ^ 2 * d ^ β) with hHdef
  have hH0 : 0 ≤ H := by positivity
  have hH : ∀ p ∈ ball x ρ₁, ∀ q ∈ ball x ρ₁,
      ‖fderiv ℝ (fderiv ℝ g) p - fderiv ℝ (fderiv ℝ g) q‖ ≤ H * ‖p - q‖ ^ β := by
    intro p hp q hq
    obtain ⟨hp1, hp2⟩ := hdp p hp
    have hpq : ‖q - p‖ < schDist p / 2 := by
      have := dist_triangle q x p
      rw [mem_ball] at hp hq
      rw [dist_comm] at hp
      rw [← dist_eq_norm]
      linarith
    have key := hP p (hBΩ hp) q hpq
    rw [norm_sub_rev q p, norm_sub_rev (fderiv ℝ (fderiv ℝ g) q)] at key
    have hdp0 : 0 < schDist p := by linarith
    have hlow : d ^ 2 * d ^ β / 8 ≤ schDist p ^ 2 * schDist p ^ β := by
      have e1 : (d / 2) ^ 2 ≤ schDist p ^ 2 := pow_le_pow_left₀ (by positivity) hp1 2
      have e2 : (d / 2) ^ β ≤ schDist p ^ β := Real.rpow_le_rpow (by positivity) hp1 hβ0.le
      have e3 : d ^ β / 2 ≤ (d / 2) ^ β := by
        rw [Real.div_rpow hd0.le (by norm_num)]
        have : (2 : ℝ) ^ β ≤ 2 := by
          have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hβ1
          rwa [Real.rpow_one] at this
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) this
      have : (d / 2) ^ 2 * (d ^ β / 2) ≤ schDist p ^ 2 * schDist p ^ β :=
        mul_le_mul e1 (e3.trans e2) (by positivity) (by positivity)
      nlinarith
    rw [hHdef, div_mul_eq_mul_div, le_div_iff₀ hdb]
    have hn := norm_nonneg (fderiv ℝ (fderiv ℝ g) p - fderiv ℝ (fderiv ℝ g) q)
    nlinarith
  -- sup bound of `D²g` on `B`
  set S₂ := 4 * K₂ / d ^ 2 with hS₂def
  have hS₂0 : 0 ≤ S₂ := by positivity
  have hS₂ : ∀ p ∈ ball x ρ₁, ‖fderiv ℝ (fderiv ℝ g) p‖ ≤ S₂ := by
    intro p hp
    obtain ⟨hp1, -⟩ := hdp p hp
    have key := hK₂ p (hBΩ hp)
    have e1 : d ^ 2 / 4 ≤ schDist p ^ 2 := by nlinarith
    rw [hS₂def, le_div_iff₀ (by positivity)]
    have hn := norm_nonneg (fderiv ℝ (fderiv ℝ g) p)
    nlinarith
  -- the frozen operator and the two-point estimate
  obtain ⟨S, hS, hSn, hTS⟩ := exists_inv_matOp hθ (hsym x hx3) (hell x hx3)
  have hF := abs_opL_matOp_sub_le hβ0 h3 hθ hx3 (hBΩ.trans h58) (hsym x hx3)
    (fun p hp => heq p (h58 (hBΩ hp))) hH hS₂
  have hρ : 4 * (‖x - y‖ / κ) * (2 / θ) ≤ ρ₁ := by
    have h1 : ‖x - y‖ / κ ≤ μ * θ * d / 8 := by
      rw [div_le_iff₀ hκ0]; nlinarith
    have h2 : 4 * (‖x - y‖ / κ) * (2 / θ) ≤ 4 * (μ * θ * d / 8) * (2 / θ) := by gcongr
    calc _ ≤ _ := h2
      _ = ρ₁ := by rw [hρ₁]; field_simp; ring
  set F := (n * n * (θ⁻¹ * ρ₁ ^ β * H + θ⁻¹ * S₂)) with hFdef
  have hF0 : 0 ≤ F := by positivity
  set c := schK2 n θ * (κ / κ ^ β) + 4 * κ ^ β with hcdef
  have hc0 : 0 ≤ c := add_nonneg (mul_nonneg (schK2_nonneg hθ) (by positivity)) (by positivity)
  have hK1 := schK1_nonneg (n := n) θ
  set Bd := (schK1 n θ * (κ ^ β / κ ^ 4) * F + c * H) * ‖x - y‖ ^ β with hBd
  have hBd0 : 0 ≤ Bd := by positivity
  have htp : ∀ e : E n, ‖e‖ = 1 →
      |(fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g) y) e e| ≤ Bd := fun e he => by
    rw [sub_apply, sub_apply]
    exact abs_hess_sub_le_twoPoint hS hθ hθ1 hSn hTS hβ0 hβ1 isOpen_ball hg hBΩ hH0 hH hF
      hκ0 hκ1 hxy hρ he
  have hy5 : y ∈ ball (0 : E n) (5 / 8) := by
    apply hBΩ
    rw [mem_ball, dist_eq_norm, norm_sub_rev]
    have h1 : κ * θ ≤ 1 := by nlinarith
    have h2 : κ * μ * θ * d / 8 = (κ * θ) * (μ * d) / 8 := by ring
    have h3 : (κ * θ) * (μ * d) ≤ μ * d := mul_le_of_le_one_left (by positivity) h1
    rw [← hρ₁] at h3
    linarith
  have hpol := norm_le_two_mul_of_isSymm (S := fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g) y)
    (fun v w => by
      simp only [sub_apply]
      rw [isSymm_hess isOpen_ball hg hx v w, isSymm_hess isOpen_ball hg hy5 v w]) hBd0 htp
  exact hpol

/-- **Near pairs.** -/
theorem near_pair_le {θ β : ℝ} (hθ : 0 < θ) (hβ0 : 0 < β) {Φ K₂ κ μ : ℝ} (hΦ : 0 ≤ Φ)
    (hK₂0 : 0 ≤ K₂) (hκ0 : 0 < κ) (hμ0 : 0 < μ) {d D δ : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hδ : 0 ≤ δ)
    (hD : D ≤ 2 * ((schK1 n θ * (κ ^ β / κ ^ 4) *
          (n * n * (θ⁻¹ * (μ * d) ^ β * (8 * Φ / (d ^ 2 * d ^ β)) + θ⁻¹ * (4 * K₂ / d ^ 2))) +
        (schK2 n θ * (κ / κ ^ β) + 4 * κ ^ β) * (8 * Φ / (d ^ 2 * d ^ β))) * δ)) :
    d ^ 2 * d ^ β * D ≤
      (16 * schK1 n θ * (κ ^ β / κ ^ 4) * (n * n * θ⁻¹) * μ ^ β * Φ +
        8 * schK1 n θ * (κ ^ β / κ ^ 4) * (n * n * θ⁻¹) * K₂ +
        16 * (schK2 n θ * (κ / κ ^ β) + 4 * κ ^ β) * Φ) * δ := by
  have hdb : 0 < d ^ 2 * d ^ β := by positivity
  have hdβ1 : d ^ β ≤ 1 := Real.rpow_le_one hd0.le hd1 hβ0.le
  set c := schK2 n θ * (κ / κ ^ β) + 4 * κ ^ β with hcdef
  have hc0 : 0 ≤ c := add_nonneg (mul_nonneg (schK2_nonneg hθ) (by positivity)) (by positivity)
  have hK1 := schK1_nonneg (n := n) θ
  have hρb : (μ * d) ^ β = μ ^ β * d ^ β := Real.mul_rpow hμ0.le hd0.le
  set F := n * n * (θ⁻¹ * (μ * d) ^ β * (8 * Φ / (d ^ 2 * d ^ β)) + θ⁻¹ * (4 * K₂ / d ^ 2))
    with hFdef
  have hHd : d ^ 2 * d ^ β * (8 * Φ / (d ^ 2 * d ^ β)) = 8 * Φ := by field_simp
  have hFd : d ^ 2 * d ^ β * F ≤ n * n * θ⁻¹ * (8 * μ ^ β * Φ + 4 * K₂) := by
    have e1 : d ^ 2 * d ^ β * F = n * n * θ⁻¹ * (8 * μ ^ β * Φ + 4 * K₂) * d ^ β := by
      rw [hFdef, hρb]; field_simp
    rw [e1]
    have : 0 ≤ n * n * θ⁻¹ * (8 * μ ^ β * Φ + 4 * K₂) := by positivity
    exact mul_le_of_le_one_right this hdβ1
  have ha4 : 0 ≤ κ ^ β / κ ^ 4 := by positivity
  calc d ^ 2 * d ^ β * D
      ≤ d ^ 2 * d ^ β * (2 * ((schK1 n θ * (κ ^ β / κ ^ 4) * F + c * (8 * Φ / (d ^ 2 * d ^ β)))
          * δ)) := mul_le_mul_of_nonneg_left hD hdb.le
    _ = 2 * (schK1 n θ * (κ ^ β / κ ^ 4) * (d ^ 2 * d ^ β * F) +
          c * (d ^ 2 * d ^ β * (8 * Φ / (d ^ 2 * d ^ β)))) * δ := by ring
    _ ≤ 2 * (schK1 n θ * (κ ^ β / κ ^ 4) * (n * n * θ⁻¹ * (8 * μ ^ β * Φ + 4 * K₂)) +
          c * (8 * Φ)) * δ := by
        rw [hHd]
        gcongr
    _ = _ := by rw [hcdef]; ring

end MongeAmpere

end
