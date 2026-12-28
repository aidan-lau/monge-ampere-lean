/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.Schauder.Interior.WeightedIteration
public import MongeAmpere.Elliptic.Schauder.Interior.AbsorptionStep
public import MongeAmpere.Statements.InteriorW2p.HasC2AlphaBound
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The interior Schauder estimate with a right-hand side

Step L5a of the linear Schauder theory used in the continuity method for (F7).
The (F9) weighted absorption (`SchauderFreeze`, `SchauderNear`, `SchauderStep`,
`SchauderAssembly`) is rerun for `a_ij D_ij g = f` with `f` `β`-Hölder on `B_{3/4}` (constant
`F_f`): freezing at `x` gives `L_{a(x)} g = f + (a(x) - a) : D²g`, whose Hölder constant gains
the term `F_f`; this term passes through the near-pair estimate unabsorbed. The outcome is
`‖g‖_{C^{2,β}(B_{1/2})} ≤ C (|g|_{0,B_{3/4}} + F_f)` (variable coefficients; constant
coefficients are a special case).

## Main results

* `abs_opL_matOp_sub_le_rhs`, `near_pair_hess_rhs`, `near_pair_le_rhs`,
  `weightedHolder_half_add_rhs`.
* `exists_hasC2AlphaBound_of_nondivergence_rhs`: the interior estimate.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric MeasureTheory Filter Topology

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- Hölder bound for the frozen remainder `L_{a(x)} g = (a(x) - a) : D²g`. -/
theorem abs_opL_matOp_sub_le_rhs {Ω : Set (E n)} {a : (E n) → Matrix (Fin n) (Fin n) ℝ} {θ β : ℝ}
    (hβ : 0 < β)
    (h3 : ∀ i j, ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ z ∈ Ω, |a x i j| + |a y i j - a z i j| / dist y z ^ β ≤ θ⁻¹)
    (hθ : 0 < θ) {g : (E n) → ℝ} {x : E n} {ρ₁ H S₂ : ℝ} (hxΩ : x ∈ Ω) (hBΩ : ball x ρ₁ ⊆ Ω)
    (hA : (a x).IsSymm)
    {f : (E n) → ℝ} {Ff : ℝ}
    (heq : ∀ p ∈ ball x ρ₁,
      ∑ i, ∑ j, a p i j * fderiv ℝ (fderiv ℝ g) p (stdE i) (stdE j) = f p)
    (hf : ∀ p ∈ ball x ρ₁, ∀ q ∈ ball x ρ₁, |f p - f q| ≤ Ff * ‖p - q‖ ^ β)
    (hH : ∀ p ∈ ball x ρ₁, ∀ q ∈ ball x ρ₁,
      ‖fderiv ℝ (fderiv ℝ g) p - fderiv ℝ (fderiv ℝ g) q‖ ≤ H * ‖p - q‖ ^ β)
    (hS₂ : ∀ p ∈ ball x ρ₁, ‖fderiv ℝ (fderiv ℝ g) p‖ ≤ S₂) :
    ∀ p ∈ ball x ρ₁, ∀ q ∈ ball x ρ₁, |opL (matOp (a x)) g p - opL (matOp (a x)) g q| ≤
      (Ff + n * n * (θ⁻¹ * ρ₁ ^ β * H + θ⁻¹ * S₂)) * ‖p - q‖ ^ β := by
  intro p hp q hq
  set D : (E n) → Fin n → Fin n → ℝ := fun p i j => fderiv ℝ (fderiv ℝ g) p (stdE i) (stdE j)
    with hD
  have hθ0 : 0 ≤ θ⁻¹ := inv_nonneg.2 hθ.le
  have hopL : ∀ r ∈ ball x ρ₁, opL (matOp (a x)) g r =
      f r + ∑ i, ∑ j, (a x i j - a r i j) * D r i j := by
    intro r hr
    rw [opL, apply_matOp_sum _ hA]
    have := heq r hr
    simp only [hD, sub_mul, Finset.sum_sub_distrib, this]
    ring
  have hterm : ∀ i j, |(a x i j - a p i j) * D p i j - (a x i j - a q i j) * D q i j| ≤
      (θ⁻¹ * ρ₁ ^ β * H + θ⁻¹ * S₂) * ‖p - q‖ ^ β := by
    intro i j
    have e1 : (a x i j - a p i j) * D p i j - (a x i j - a q i j) * D q i j =
        (a x i j - a p i j) * (D p i j - D q i j) + (a q i j - a p i j) * D q i j := by ring
    have hpΩ := hBΩ hp
    have hqΩ := hBΩ hq
    have b1 : |a x i j - a p i j| ≤ θ⁻¹ * ρ₁ ^ β := by
      refine (abs_coeff_sub_le hβ h3 hxΩ hpΩ).trans (mul_le_mul_of_nonneg_left ?_ hθ0)
      rw [mem_ball, dist_eq_norm] at hp
      rw [norm_sub_rev]
      exact Real.rpow_le_rpow (norm_nonneg _) hp.le hβ.le
    have b2 : |D p i j - D q i j| ≤ H * ‖p - q‖ ^ β := by
      have := abs_apply_unit_le (fderiv ℝ (fderiv ℝ g) p - fderiv ℝ (fderiv ℝ g) q) i j
      simp only [sub_apply] at this
      exact this.trans (hH p hp q hq)
    have b3 : |a q i j - a p i j| ≤ θ⁻¹ * ‖p - q‖ ^ β := by
      rw [norm_sub_rev]; exact abs_coeff_sub_le hβ h3 hqΩ hpΩ
    have b4 : |D q i j| ≤ S₂ := (abs_apply_unit_le _ i j).trans (hS₂ q hq)
    rw [e1]
    have hpq : 0 ≤ ‖p - q‖ ^ β := Real.rpow_nonneg (norm_nonneg _) _
    calc _ ≤ |a x i j - a p i j| * |D p i j - D q i j| + |a q i j - a p i j| * |D q i j| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (θ⁻¹ * ρ₁ ^ β) * (H * ‖p - q‖ ^ β) + (θ⁻¹ * ‖p - q‖ ^ β) * S₂ := by
          gcongr
          · exact (abs_nonneg _).trans b1
      _ = _ := by ring
  rw [hopL p hp, hopL q hq]
  have hsplit : f p + ∑ i, ∑ j, (a x i j - a p i j) * D p i j -
      (f q + ∑ i, ∑ j, (a x i j - a q i j) * D q i j) = (f p - f q) +
      (∑ i, ∑ j, (a x i j - a p i j) * D p i j - ∑ i, ∑ j, (a x i j - a q i j) * D q i j) := by
    ring
  rw [hsplit, add_mul]
  refine (abs_add_le _ _).trans (add_le_add (hf p hp q hq) ?_)
  rw [← Finset.sum_sub_distrib]
  calc |∑ i, (∑ j, (a x i j - a p i j) * D p i j - ∑ j, (a x i j - a q i j) * D q i j)|
      ≤ ∑ i, |∑ j, ((a x i j - a p i j) * D p i j - (a x i j - a q i j) * D q i j)| := by
        refine (Finset.abs_sum_le_sum_abs (fun i => ∑ j, (a x i j - a p i j) * D p i j -
          ∑ j, (a x i j - a q i j) * D q i j) Finset.univ).trans_eq ?_
        simp only [Finset.sum_sub_distrib]
    _ ≤ ∑ i, ∑ j, |(a x i j - a p i j) * D p i j - (a x i j - a q i j) * D q i j| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs
          (fun j => (a x i j - a p i j) * D p i j - (a x i j - a q i j) * D q i j) Finset.univ
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, (θ⁻¹ * ρ₁ ^ β * H + θ⁻¹ * S₂) * ‖p - q‖ ^ β :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = _ := by simp; ring

/-- **Near pairs**, Hessian form. -/
theorem near_pair_hess_rhs {θ β : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {a : (E n) → Matrix (Fin n) (Fin n) ℝ} {g : (E n) → ℝ}
    (hsym : ∀ x ∈ ball (0 : E n) (3 / 4), (a x).IsSymm)
    (hell : ∀ x ∈ ball (0 : E n) (3 / 4), ∀ ξ : E n,
      θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j ∧ ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ θ⁻¹ * ‖ξ‖ ^ 2)
    (h3 : ∀ i j, ∀ x ∈ ball (0 : E n) (3 / 4), ∀ y ∈ ball (0 : E n) (3 / 4),
      ∀ z ∈ ball (0 : E n) (3 / 4), |a x i j| + |a y i j - a z i j| / dist y z ^ β ≤ θ⁻¹)
    (hg : ContDiffOn ℝ 2 g (ball (0 : E n) (5 / 8)))
    {f : (E n) → ℝ} {Ff : ℝ} (hFf : 0 ≤ Ff)
    (heq : ∀ x ∈ ball (0 : E n) (3 / 4),
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ g) x (stdE i) (stdE j) = f x)
    (hf : ∀ p ∈ ball (0 : E n) (3 / 4), ∀ q ∈ ball (0 : E n) (3 / 4),
      |f p - f q| ≤ Ff * ‖p - q‖ ^ β)
    {Φ K₂ κ μ : ℝ} (hΦ : 0 ≤ Φ) (hP : WeightedHolder g β Φ) (hK₂0 : 0 ≤ K₂)
    (hK₂ : ∀ p ∈ ball (0 : E n) (5 / 8), schDist p ^ 2 * ‖fderiv ℝ (fderiv ℝ g) p‖ ≤ K₂)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 8)
    {x y : E n} (hx : x ∈ ball (0 : E n) (5 / 8)) (hxy : x ≠ y)
    (hnear : ‖x - y‖ ≤ κ * μ * θ * schDist x / 8) :
    ‖fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g) y‖ ≤
      2 * ((schK1 n θ * (κ ^ β / κ ^ 4) *
          (Ff + n * n * (θ⁻¹ * (μ * schDist x) ^ β * (8 * Φ / (schDist x ^ 2 * schDist x ^ β)) +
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
  have hF := abs_opL_matOp_sub_le_rhs hβ0 h3 hθ hx3 (hBΩ.trans h58) (hsym x hx3)
    (fun p hp => heq p (h58 (hBΩ hp)))
    (fun p hp q hq => hf p (h58 (hBΩ hp)) q (h58 (hBΩ hq))) hH hS₂
  have hρ : 4 * (‖x - y‖ / κ) * (2 / θ) ≤ ρ₁ := by
    have h1 : ‖x - y‖ / κ ≤ μ * θ * d / 8 := by
      rw [div_le_iff₀ hκ0]; nlinarith
    have h2 : 4 * (‖x - y‖ / κ) * (2 / θ) ≤ 4 * (μ * θ * d / 8) * (2 / θ) := by gcongr
    calc _ ≤ _ := h2
      _ = ρ₁ := by rw [hρ₁]; field_simp; ring
  set F := Ff + (n * n * (θ⁻¹ * ρ₁ ^ β * H + θ⁻¹ * S₂)) with hFdef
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

/-- **Near pairs** with a right-hand side. -/
theorem near_pair_le_rhs {θ β : ℝ} (hθ : 0 < θ) (hβ0 : 0 < β) {Φ K₂ κ μ : ℝ} (hΦ : 0 ≤ Φ)
    (hK₂0 : 0 ≤ K₂) (hκ0 : 0 < κ) (hμ0 : 0 < μ) {d D δ : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hδ : 0 ≤ δ) {Ff : ℝ} (hFf : 0 ≤ Ff)
    (hD : D ≤ 2 * ((schK1 n θ * (κ ^ β / κ ^ 4) *
          (Ff + n * n * (θ⁻¹ * (μ * d) ^ β * (8 * Φ / (d ^ 2 * d ^ β)) +
            θ⁻¹ * (4 * K₂ / d ^ 2))) +
        (schK2 n θ * (κ / κ ^ β) + 4 * κ ^ β) * (8 * Φ / (d ^ 2 * d ^ β))) * δ)) :
    d ^ 2 * d ^ β * D ≤
      (16 * schK1 n θ * (κ ^ β / κ ^ 4) * (n * n * θ⁻¹) * μ ^ β * Φ +
        8 * schK1 n θ * (κ ^ β / κ ^ 4) * (n * n * θ⁻¹) * K₂ +
        16 * (schK2 n θ * (κ / κ ^ β) + 4 * κ ^ β) * Φ +
        2 * schK1 n θ * (κ ^ β / κ ^ 4) * Ff) * δ := by
  set ex := 2 * (schK1 n θ * (κ ^ β / κ ^ 4) * Ff * δ) with hex
  have hK1 := schK1_nonneg (n := n) θ
  have hex0 : 0 ≤ ex := by positivity
  have h := near_pair_le (n := n) hθ hβ0 hΦ hK₂0 hκ0 hμ0 hd0 hd1 hδ (D := D - ex) (by
    have e : 2 * ((schK1 n θ * (κ ^ β / κ ^ 4) *
          (Ff + n * n * (θ⁻¹ * (μ * d) ^ β * (8 * Φ / (d ^ 2 * d ^ β)) +
            θ⁻¹ * (4 * K₂ / d ^ 2))) +
        (schK2 n θ * (κ / κ ^ β) + 4 * κ ^ β) * (8 * Φ / (d ^ 2 * d ^ β))) * δ) =
        2 * ((schK1 n θ * (κ ^ β / κ ^ 4) *
          (n * n * (θ⁻¹ * (μ * d) ^ β * (8 * Φ / (d ^ 2 * d ^ β)) +
            θ⁻¹ * (4 * K₂ / d ^ 2))) +
        (schK2 n θ * (κ / κ ^ β) + 4 * κ ^ β) * (8 * Φ / (d ^ 2 * d ^ β))) * δ) + ex := by
      rw [hex]; ring
    linarith)
  have hw : d ^ 2 * d ^ β ≤ 1 :=
    (mul_le_mul (pow_le_one₀ hd0.le hd1) (Real.rpow_le_one hd0.le hd1 hβ0.le) (by positivity)
      zero_le_one).trans_eq (one_mul 1)
  have h2 : d ^ 2 * d ^ β * ex ≤ ex := mul_le_of_le_one_left hex0 hw
  have e2 : d ^ 2 * d ^ β * D = d ^ 2 * d ^ β * (D - ex) + d ^ 2 * d ^ β * ex := by ring
  have e3 : 2 * schK1 n θ * (κ ^ β / κ ^ 4) * Ff * δ = ex := by rw [hex]; ring
  rw [e2, add_mul, e3]
  linarith

/-- **The iteration step**: `P(Φ) ⇒ P(Φ/2 + C₅ M)`. -/
theorem weightedHolder_half_add_rhs {θ β : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) :
    ∃ C₅ : ℝ, 0 ≤ C₅ ∧ ∀ (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (g f : (E n) → ℝ) (M Ff Φ : ℝ),
      (∀ x ∈ ball (0 : E n) (3 / 4), (a x).IsSymm) →
      (∀ x ∈ ball (0 : E n) (3 / 4), ∀ ξ : E n,
        θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j ∧
          ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ θ⁻¹ * ‖ξ‖ ^ 2) →
      (∀ i j, ∀ x ∈ ball (0 : E n) (3 / 4), ∀ y ∈ ball (0 : E n) (3 / 4),
        ∀ z ∈ ball (0 : E n) (3 / 4), |a x i j| + |a y i j - a z i j| / dist y z ^ β ≤ θ⁻¹) →
      ContDiffOn ℝ 2 g (ball (0 : E n) (5 / 8)) →
      (∀ x ∈ ball (0 : E n) (3 / 4),
        ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ g) x (stdE i) (stdE j) = f x) →
      (∀ p ∈ ball (0 : E n) (3 / 4), ∀ q ∈ ball (0 : E n) (3 / 4),
        |f p - f q| ≤ Ff * ‖p - q‖ ^ β) → 0 ≤ Ff →
      (∀ x ∈ ball (0 : E n) (5 / 8), |g x| ≤ M) → 0 ≤ Φ →
      WeightedHolder g β Φ → WeightedHolder g β (Φ / 2 + C₅ * (M + Ff)) := by
  obtain ⟨κ, μ, τ, hκ0, hκ1, hμ0, hμ1, hτ0, hτ1, hc, hA, hB⟩ :=
    exists_step_params (n := n) (θ := θ) hβ0 hβ1
  set l := κ * μ * θ / 8 with hl
  have hl0 : 0 < l := by positivity
  have hK1 := schK1_nonneg (n := n) θ
  have ha4 : 0 ≤ κ ^ β / κ ^ 4 := by positivity
  set B := 8 * schK1 n θ * (κ ^ β / κ ^ 4) * (n * n * θ⁻¹) + 5 / l ^ β with hBdef
  have hB0 : 0 ≤ B := by positivity
  set G := 2 * schK1 n θ * (κ ^ β / κ ^ 4) with hGdef
  have hG0 : 0 ≤ G := by positivity
  refine ⟨B * 32 / τ ^ 2 + G, by positivity, ?_⟩
  intro a g f M Ff Φ hsym hell h3 hg heq hf hFf hM hΦ hP
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (mem_ball_self (by norm_num)))
  set K₂ := 32 * M / τ ^ 2 + 4 * τ ^ β * Φ with hK₂def
  have hK₂0 : 0 ≤ K₂ := by positivity
  have hK₂ : ∀ p ∈ ball (0 : E n) (5 / 8), schDist p ^ 2 * ‖fderiv ℝ (fderiv ℝ g) p‖ ≤ K₂ :=
    fun p hp => hess_weighted_le hβ0 hg hM hΦ hP hτ0 hτ1 hp
  intro x hx y hy
  set d := schDist x with hd
  have hd0 : 0 < d := schDist_pos hx
  have hd1 : d ≤ 1 := schDist_le.trans (by norm_num)
  have hδ0 : 0 ≤ ‖y - x‖ ^ β := Real.rpow_nonneg (norm_nonneg _) _
  have key : d ^ 2 * d ^ β * ‖fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ g) x‖ ≤
      (Φ / 4 + B * K₂ + G * Ff) * ‖y - x‖ ^ β := by
    by_cases hxy : y = x
    · have h0 : fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ g) x = 0 := by rw [hxy, sub_self]
      have h00 : ‖fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ g) x‖ = 0 := by
        rw [h0]; exact ContinuousLinearMap.opNorm_zero
      rw [h00, mul_zero]
      exact mul_nonneg (by positivity) hδ0
    by_cases hn : ‖x - y‖ ≤ κ * μ * θ * d / 8
    · have h1 := near_pair_hess_rhs hθ hθ1 hβ0 hβ1.le hsym hell h3 hg hFf heq hf hΦ hP hK₂0 hK₂
        hκ0 hκ1 hμ0 hμ1 hx (Ne.symm hxy) hn
      have h2 := near_pair_le_rhs hθ hβ0 hΦ hK₂0 hκ0 hμ0 hd0 hd1
        (Real.rpow_nonneg (norm_nonneg (x - y)) β) hFf h1
      rw [norm_sub_rev (fderiv ℝ (fderiv ℝ g) x), norm_sub_rev x y] at h2
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ hδ0)
      have e1 := mul_le_mul_of_nonneg_right hA hΦ
      have e2 := mul_le_mul_of_nonneg_right hc hΦ
      have e3 : 8 * schK1 n θ * (κ ^ β / κ ^ 4) * (n * n * θ⁻¹) * K₂ ≤ B * K₂ := by
        apply mul_le_mul_of_nonneg_right _ hK₂0
        rw [hBdef]
        have : 0 ≤ 5 / l ^ β := by positivity
        linarith
      linarith
    · have hfar : l * d < ‖y - x‖ := by
        rw [norm_sub_rev] at hn
        have : l * d = κ * μ * θ * d / 8 := by rw [hl]; ring
        rw [this]; exact lt_of_not_ge hn
      refine (far_pair_le hβ0 hK₂0 hl0 hK₂ hx hy hfar).trans
        (mul_le_mul_of_nonneg_right ?_ hδ0)
      have : 5 * K₂ / l ^ β ≤ B * K₂ := by
        have e1 : 5 * K₂ / l ^ β = 5 / l ^ β * K₂ := by ring
        rw [e1]
        apply mul_le_mul_of_nonneg_right _ hK₂0
        rw [hBdef]
        have : 0 ≤ 8 * schK1 n θ * (κ ^ β / κ ^ 4) * (n * n * θ⁻¹) := by positivity
        linarith
      have : 0 ≤ G * Ff := mul_nonneg hG0 hFf
      linarith
  refine key.trans (mul_le_mul_of_nonneg_right ?_ hδ0)
  have : B * K₂ ≤ B * 32 / τ ^ 2 * M + Φ / 4 := by
    rw [hK₂def]
    have e1 : B * (32 * M / τ ^ 2 + 4 * τ ^ β * Φ) =
        B * 32 / τ ^ 2 * M + B * (4 * τ ^ β) * Φ := by ring
    rw [e1]
    have : B * (4 * τ ^ β) * Φ ≤ 1 / 4 * Φ := mul_le_mul_of_nonneg_right hB hΦ
    linarith
  have : (B * 32 / τ ^ 2 + G) * (M + Ff) =
      B * 32 / τ ^ 2 * M + G * Ff + (B * 32 / τ ^ 2 * Ff + G * M) := by ring
  have : 0 ≤ B * 32 / τ ^ 2 * Ff + G * M := by positivity
  linarith

/-- **Interior Schauder estimate with a right-hand side**: `a_ij D_ij g = f` on `B_{3/4}` gives
`‖g‖_{C^{2,β}(B_{1/2})} ≤ C (|g|_{0, B_{3/4}} + [f]_{β, B_{3/4}})`. -/
theorem exists_hasC2AlphaBound_of_nondivergence_rhs [NeZero n] {β θ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hθ : 0 < θ) :
    ∃ C : ℝ, ∀ (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (g f : (E n) → ℝ) (M Ff : ℝ),
      (∀ x ∈ ball (0 : E n) (3 / 4), (a x).IsSymm) →
      (∀ x ∈ ball (0 : E n) (3 / 4), ∀ ξ : E n,
          θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j ∧
            ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ θ⁻¹ * ‖ξ‖ ^ 2) →
      (∀ i j, ∀ x ∈ ball (0 : E n) (3 / 4), ∀ y ∈ ball (0 : E n) (3 / 4),
          ∀ z ∈ ball (0 : E n) (3 / 4), |a x i j| + |a y i j - a z i j| / dist y z ^ β ≤ θ⁻¹) →
      (∀ r : ℝ, r < 3 / 4 → ∃ C' : ℝ, MongeAmpere.HasC2AlphaBound (ball 0 r) g β C') →
      (∀ x ∈ ball (0 : E n) (3 / 4),
        ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ g) x (stdE i) (stdE j) = f x) →
      (∀ p ∈ ball (0 : E n) (3 / 4), ∀ q ∈ ball (0 : E n) (3 / 4),
        |f p - f q| ≤ Ff * ‖p - q‖ ^ β) → 0 ≤ Ff →
      (∀ x ∈ ball (0 : E n) (3 / 4), |g x| ≤ M) →
      MongeAmpere.HasC2AlphaBound (ball 0 (1 / 2)) g β (C * (M + Ff)) := by
  by_cases hθ1 : θ ≤ 1
  · obtain ⟨C₅, hC₅, hstep⟩ := weightedHolder_half_add_rhs (n := n) hθ hθ1 hβ₀ hβ₁
    refine ⟨1 + (16 + 256 * (128 + 4 * (2 * C₅)) / 16) + 256 * (128 + 4 * (2 * C₅)) +
      512 * (2 * C₅) + 32 * (256 * (128 + 4 * (2 * C₅))), ?_⟩
    intro a g f M Ff hsym hell h3 hreg heq hf hFf hM
    obtain ⟨C', hC'⟩ := hreg (5 / 8) (by norm_num)
    have hg := hC'.2.1
    have hsub : ball (0 : E n) (5 / 8) ⊆ ball 0 (3 / 4) := ball_subset_ball (by norm_num)
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (mem_ball_self (by norm_num)))
    have hM5 : ∀ x ∈ ball (0 : E n) (5 / 8), |g x| ≤ M + Ff :=
      fun x hx => (hM x (hsub hx)).trans (by linarith)
    have hP := weightedHolder_of_step hC₅ (by linarith : 0 ≤ M + Ff) (le_max_right C' 0)
      (weightedHolder_init hβ₀ hC')
      (fun Φ hΦ hP => hstep a g f M Ff Φ hsym hell h3 hg heq hf hFf
        (fun x hx => hM x (hsub hx)) hΦ hP)
    have key := hasC2AlphaBound_of_weighted hβ₀ hβ₁.le hg hM5 (by positivity) hP
    convert key using 1
    ring
  · refine ⟨0, fun a g f M Ff hsym hell _ _ _ _ _ _ => ?_⟩
    exfalso
    set e : E n := EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ 1
    have he : ‖e‖ = 1 := by simp [e]
    obtain ⟨h1, h2⟩ := hell 0 (mem_ball_self (by norm_num)) e
    rw [he] at h1 h2
    have : θ ≤ θ⁻¹ := by linarith
    have h3 : θ * θ ≤ 1 := by
      calc θ * θ ≤ θ * θ⁻¹ := mul_le_mul_of_nonneg_left this hθ.le
        _ = 1 := mul_inv_cancel₀ hθ.ne'
    nlinarith

end MongeAmpere

end
