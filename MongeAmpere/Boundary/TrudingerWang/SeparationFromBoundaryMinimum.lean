/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.TrudingerWang.TangentialCoercivity
public import MongeAmpere.Boundary.TrudingerWang.FarSeparation

/-!
# Quadratic separation of a convex sub-solution from its boundary minimum

Let `Ω` have uniform boundary geometry (`UniformBoundaryGeometry 1 Ω μ M ν Q`), `z ∈ ∂Ω`, and let
`w ≥ 0` be convex on `Ω̄`, continuous, with `det D²w ≥ λ` in `Ω` (viscosity sense), vanishing to
second order at `z` along `∂Ω` in the sense of the expansion
`|w(y) - H x x / 2 - G x x x / 6| ≤ ε |x|³` (`x = y - z`, `y ∈ ∂Ω`, `|x| ≤ δ`) with
`|H| ≤ K₂`, `|G| ≤ K₃`, and `w(y) ≤ C₆ |y - z|²` on `∂Ω`. Then `w(y) ≥ ϱ |y - z|²` on `∂Ω`, with
`ϱ > 0` depending only on `d, μ, M, K₂, K₃, λ, C₆` and `δ`, once `ε` is small in terms of
`d, μ, K₂, λ` (`exists_separation_core`).

Steps: `le_apply_min_tangent` (tangential coercivity `H ≥ a₀` on tangent vectors),
`ge_of_coercive` (`w ≥ a₀/8 |x|²` for `|x| ≤ r₁`), `lt_of_far` (`w > C₆ κ²` for `|x| ≥ r₁`).
-/

public section

open Set Metric
open scoped NNReal RealInnerProductSpace

namespace MongeAmpere.BoundarySeparation

open MongeAmpere.BoundaryGeometry

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

variable {Ω : Set (E d)} {μ M : ℝ} {ν : (E d) → E d}
  {Q : (E d) → (E d) →L[ℝ] (E d) →L[ℝ] ℝ}

/-- Separation with explicit parameters: if `τ, ϑ` satisfy the conditions of
`le_apply_min_tangent`, `r₁` those of the local step and `κ` those of `lt_of_far`, then
`min (K₂ ϑ² τ² / 8) (C₆ κ² μ²) |y - z|² ≤ w y` on `∂Ω`. -/
theorem le_of_params (hd : 2 ≤ d) (h : UniformBoundaryGeometry 1 Ω μ M ν Q)
    (hΩb : Bornology.IsBounded Ω) {z : E d} (hz : z ∈ frontier Ω) {w : (E d) → ℝ}
    (hwcv : ConvexOn ℝ (closure Ω) w) (hwc : ContinuousOn w Ω) {lam : ℝ} (hlam : 0 < lam)
    (hGE : MongeAmpere.DetHessianGE Ω w lam) (hw0 : ∀ y ∈ closure Ω, 0 ≤ w y)
    {H : (E d) →L[ℝ] (E d) →L[ℝ] ℝ} {K₂ : ℝ} (hK₂ : 0 ≤ K₂)
    (hH : ∀ a b : E d, |H a b| ≤ K₂ * ‖a‖ * ‖b‖)
    {G : (E d) →L[ℝ] (E d) →L[ℝ] (E d) →L[ℝ] ℝ} {K₃ : ℝ} (hK₃ : 0 ≤ K₃)
    (hG : ∀ a b c : E d, |G a b c| ≤ K₃ * ‖a‖ * ‖b‖ * ‖c‖) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hexp : ∀ y ∈ frontier Ω, ‖y - z‖ ≤ δ →
      |w y - H (y - z) (y - z) / 2 - G (y - z) (y - z) (y - z) / 6| ≤ ε * ‖y - z‖ ^ 3)
    {C₆ : ℝ} (hC₆ : 0 ≤ C₆) (hup : ∀ y ∈ frontier Ω, w y ≤ C₆ * ‖y - z‖ ^ 2)
    {τ ϑ : ℝ} (hτ : 0 < τ) (hϑ : 0 < ϑ) (c1 : τ ^ 2 < μ) (c2 : 2 * τ ^ 2 ≤ δ) (c3 : τ ≤ 1)
    (c4 : ϑ * τ ≤ μ / 4) (c5 : 16 * (K₂ + K₃) * sepConst μ M * τ ^ 2 ≤ K₂ * ϑ ^ 2)
    (c6 : 9 * ε ≤ K₂ * ϑ ^ 2) (c7 : 256 * 8 ^ d * K₂ ^ d * ϑ ^ 4 < lam * μ ^ 4)
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hr₁δ : r₁ ≤ δ) (hr₁1 : r₁ ≤ 1)
    (hr₁C : (μ⁻¹ / 2 + M) ^ 2 * r₁ ^ 2 ≤ 1 / 2)
    (hr₁a : (K₂ * ((μ⁻¹ / 2 + M) + (μ⁻¹ / 2 + M) ^ 2) + K₃ + ε) * r₁ ≤ K₂ * ϑ ^ 2 * τ ^ 2 / 8)
    {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (hκr : 2 * κ ^ 2 ≤ r₁ ^ 2)
    (hcond : (2 * C₆) ^ d * κ ^ 2 < lam * (μ / 4) ^ (2 * (d - 1)) * μ ^ 2 * r₁ ^ 4 / 64)
    {y : E d} (hy : y ∈ frontier Ω) :
    min (K₂ * ϑ ^ 2 * τ ^ 2 / 8) (C₆ * κ ^ 2 * μ ^ 2) * ‖y - z‖ ^ 2 ≤ w y := by
  have hμ := h.μ_pos
  have hν := h.norm_normal z hz
  obtain ⟨e, he1, heν, hemin, heH⟩ := exists_min_tangent hd hν H
  have ha := le_apply_min_tangent hd h hΩb hz hwcv hwc hlam hGE hw0 hK₂ hH hK₃ hG hε hexp he1
    heν heH hτ hϑ c1 c2 c3 c4 c5 c6 c7
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ = K₂ * ϑ ^ 2 * τ ^ 2 := ⟨_, rfl⟩
  rw [← ha₀] at ha hr₁a ⊢
  have ha₀0 : 0 ≤ a₀ := by rw [ha₀]; positivity
  have hcoer : ∀ v, ⟪v, ν z⟫ = 0 → a₀ * ‖v‖ ^ 2 ≤ H v v := fun v hv =>
    (mul_le_mul_of_nonneg_right ha (sq_nonneg _)).trans (hemin v hv)
  rcases le_or_gt ‖y - z‖ r₁ with hyr | hyr
  · -- local step
    have hloc := ge_of_coercive h hz hK₂ hH hG hexp ha₀0 hcoer hy (hyr.trans hr₁δ)
      (hyr.trans hr₁1) ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hyr 2)
        (sq_nonneg _)).trans hr₁C)
    obtain ⟨Cl, hCl⟩ : ∃ Cl, Cl = K₂ * ((μ⁻¹ / 2 + M) + (μ⁻¹ / 2 + M) ^ 2) + K₃ + ε :=
      ⟨_, rfl⟩
    rw [← hCl] at hloc hr₁a
    have hCl0 : 0 ≤ Cl := by
      rw [hCl]
      have : 0 ≤ μ⁻¹ / 2 + M := by have := h.M_nonneg; positivity
      positivity
    have h3 : Cl * ‖y - z‖ ^ 3 ≤ a₀ / 8 * ‖y - z‖ ^ 2 := by
      have : Cl * ‖y - z‖ ≤ a₀ / 8 :=
        (mul_le_mul_of_nonneg_left hyr hCl0).trans hr₁a
      calc Cl * ‖y - z‖ ^ 3 = (Cl * ‖y - z‖) * ‖y - z‖ ^ 2 := by ring
        _ ≤ a₀ / 8 * ‖y - z‖ ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
    have h4 : min (a₀ / 8) (C₆ * κ ^ 2 * μ ^ 2) * ‖y - z‖ ^ 2 ≤ a₀ / 8 * ‖y - z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    linarith
  · -- far step
    have hfar := lt_of_far hd h hΩb hz hwcv hwc hlam hGE hw0 hC₆ hup hκ hκ1 hr₁ hκr hcond hy
      hyr.le
    have hn := h.norm_sub_le hz (frontier_subset_closure hy)
    have h1 : μ ^ 2 * ‖y - z‖ ^ 2 ≤ 1 := by
      have : μ * ‖y - z‖ ≤ 1 := by
        calc μ * ‖y - z‖ ≤ μ * μ⁻¹ := mul_le_mul_of_nonneg_left hn hμ.le
          _ = 1 := mul_inv_cancel₀ hμ.ne'
      have h0 : 0 ≤ μ * ‖y - z‖ := by positivity
      nlinarith
    have h2 : C₆ * κ ^ 2 * μ ^ 2 * ‖y - z‖ ^ 2 ≤ C₆ * κ ^ 2 := by
      have : 0 ≤ C₆ * κ ^ 2 := by positivity
      calc C₆ * κ ^ 2 * μ ^ 2 * ‖y - z‖ ^ 2 = C₆ * κ ^ 2 * (μ ^ 2 * ‖y - z‖ ^ 2) := by ring
        _ ≤ C₆ * κ ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 this
        _ = C₆ * κ ^ 2 := mul_one _
    have h4 : min (a₀ / 8) (C₆ * κ ^ 2 * μ ^ 2) * ‖y - z‖ ^ 2 ≤
        C₆ * κ ^ 2 * μ ^ 2 * ‖y - z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    linarith

/-- `0 < t ≤ 1` and `t ≤ s` give `t ^ 2 ≤ s`. -/
private theorem sq_le_of_le_one {t s : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hts : t ≤ s) :
    t ^ 2 ≤ s := by nlinarith

/-- Choice of `ϑ`. -/
theorem exists_vartheta (d : ℕ) {μ K₂ lam : ℝ} (hμ : 0 < μ) (hK₂ : 0 < K₂) (hlam : 0 < lam) :
    ∃ ϑ, 0 < ϑ ∧ ϑ ≤ μ / 4 ∧ 256 * 8 ^ d * K₂ ^ d * ϑ ^ 4 < lam * μ ^ 4 := by
  obtain ⟨X, hX⟩ : ∃ X, X = lam * μ ^ 4 / (512 * 8 ^ d * K₂ ^ d) := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; positivity
  refine ⟨min 1 (min (μ / 4) X), by positivity, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  have hϑ1 : min 1 (min (μ / 4) X) ≤ 1 := min_le_left _ _
  have hϑX : min 1 (min (μ / 4) X) ≤ X := (min_le_right _ _).trans (min_le_right _ _)
  have h4 : (min 1 (min (μ / 4) X)) ^ 4 ≤ X :=
    (pow_le_of_le_one (by positivity) hϑ1 (by norm_num)).trans hϑX
  have hP : 0 < 256 * 8 ^ d * K₂ ^ d := by positivity
  have e1 : 256 * 8 ^ d * K₂ ^ d * X = lam * μ ^ 4 / 2 := by
    rw [hX]; field_simp; ring
  have := mul_le_mul_of_nonneg_left h4 hP.le
  have : 0 < lam * μ ^ 4 := by positivity
  linarith

/-- Choice of `τ`. -/
theorem exists_tau {μ δ γ S : ℝ} (hμ : 0 < μ) (hδ : 0 < δ) (hγ : 0 < γ) (hS : 0 ≤ S) :
    ∃ τ, 0 < τ ∧ τ ≤ 1 / 2 ∧ τ ^ 2 < μ ∧ 2 * τ ^ 2 ≤ δ ∧ S * τ ^ 2 ≤ γ := by
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = min (1 / 2) (min (μ / 2) (min (δ / 2) (γ / (S + 1)))) :=
    ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hτ1 : τ ≤ 1 / 2 := by rw [hτ]; exact min_le_left _ _
  have hτμ : τ ≤ μ / 2 := by rw [hτ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hτδ : τ ≤ δ / 2 := by
    rw [hτ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτS : τ ≤ γ / (S + 1) := by
    rw [hτ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hτ2 : τ ^ 2 ≤ τ := sq_le_of_le_one hτ0.le (by linarith) le_rfl
  refine ⟨τ, hτ0, hτ1, by linarith, by linarith, ?_⟩
  have h1 : S * τ ^ 2 ≤ S * τ := mul_le_mul_of_nonneg_left hτ2 hS
  have h3 : (S + 1) * τ ≤ γ := by
    rw [le_div_iff₀ (by positivity)] at hτS; linarith
  nlinarith

/-- Choice of `r₁`. -/
theorem exists_r₁ {δ Cσ Cl a₀ : ℝ} (hδ : 0 < δ) (hCσ : 0 ≤ Cσ) (hCl : 0 ≤ Cl) (ha₀ : 0 < a₀) :
    ∃ r₁, 0 < r₁ ∧ r₁ ≤ δ ∧ r₁ ≤ 1 ∧ Cσ ^ 2 * r₁ ^ 2 ≤ 1 / 2 ∧ Cl * r₁ ≤ a₀ / 8 := by
  obtain ⟨r₁, hr₁⟩ : ∃ r₁, r₁ =
      min (min δ 1) (min (1 / (2 * (Cσ + 1))) (a₀ / (8 * (Cl + 1)))) := ⟨_, rfl⟩
  have hr₁0 : 0 < r₁ := by rw [hr₁]; positivity
  have hr₁C' : r₁ ≤ 1 / (2 * (Cσ + 1)) := by
    rw [hr₁]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hr₁a' : r₁ ≤ a₀ / (8 * (Cl + 1)) := by
    rw [hr₁]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r₁, hr₁0, by rw [hr₁]; exact (min_le_left _ _).trans (min_le_left _ _),
    by rw [hr₁]; exact (min_le_left _ _).trans (min_le_right _ _), ?_, ?_⟩
  · have h1 : (Cσ + 1) * r₁ ≤ 1 / 2 := by
      rw [le_div_iff₀ (by positivity)] at hr₁C'; linarith
    have h2 : Cσ * r₁ ≤ 1 / 2 := by nlinarith
    have h3 : 0 ≤ Cσ * r₁ := by positivity
    nlinarith
  · have h1 : (Cl + 1) * r₁ ≤ a₀ / 8 := by
      rw [le_div_iff₀ (by positivity)] at hr₁a'; linarith
    nlinarith

/-- Choice of `κ`. -/
theorem exists_kappa {r₁ B P : ℝ} (hr₁ : 0 < r₁) (hB : 0 < B) (hP : 0 ≤ P) :
    ∃ κ, 0 < κ ∧ κ < 1 ∧ 2 * κ ^ 2 ≤ r₁ ^ 2 ∧ P * κ ^ 2 < B := by
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min (1 / 2) (min (r₁ / 2) (B / (2 * (P + 1)))) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκ1 : κ ≤ 1 / 2 := by rw [hκ]; exact min_le_left _ _
  have hκr : κ ≤ r₁ / 2 := by rw [hκ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hκB : κ ≤ B / (2 * (P + 1)) := by
    rw [hκ]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨κ, hκ0, by linarith, by nlinarith, ?_⟩
  have h1 : κ ^ 2 ≤ κ := sq_le_of_le_one hκ0.le (by linarith) le_rfl
  have h2 : 2 * (P + 1) * κ ≤ B := by
    rw [le_div_iff₀ (by positivity)] at hκB; linarith
  nlinarith

/-- **Quadratic boundary separation, core form.** For `2 ≤ d` and constants
`μ, M, K₂, K₃, λ, C₆`, there is `ε > 0` such that for every `δ > 0` there is `ϱ > 0` with:
for every domain with `UniformBoundaryGeometry 1 Ω μ M ν Q`, every `z ∈ ∂Ω`, and every
`w ≥ 0` convex on `Ω̄`, continuous on `Ω`, with `det D²w ≥ λ` in `Ω`, `w ≤ C₆ |x|²` on `∂Ω`
and the third-order boundary expansion at `z` (constants `K₂, K₃`, error `ε |x|³` for
`|x| ≤ δ`), `ϱ |y - z|² ≤ w y` for all `y ∈ ∂Ω`. -/
theorem exists_separation_core (hd : 2 ≤ d) {μ M K₂ K₃ lam C₆ : ℝ} (hμ : 0 < μ) (hM : 0 ≤ M)
    (hK₂ : 0 < K₂) (hK₃ : 0 ≤ K₃) (hlam : 0 < lam) (hC₆ : 0 < C₆) :
    ∃ ε > 0, ∀ δ > 0, ∃ ϱ > 0, ∀ (Ω : Set (E d)) (ν : (E d) → E d)
      (Q : (E d) → (E d) →L[ℝ] (E d) →L[ℝ] ℝ), UniformBoundaryGeometry 1 Ω μ M ν Q →
      Bornology.IsBounded Ω → ∀ z ∈ frontier Ω, ∀ w : (E d) → ℝ,
      ConvexOn ℝ (closure Ω) w → ContinuousOn w Ω → MongeAmpere.DetHessianGE Ω w lam →
      (∀ y ∈ closure Ω, 0 ≤ w y) → (∀ y ∈ frontier Ω, w y ≤ C₆ * ‖y - z‖ ^ 2) →
      ∀ (H : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) (G : (E d) →L[ℝ] (E d) →L[ℝ] (E d) →L[ℝ] ℝ),
      (∀ a b : E d, |H a b| ≤ K₂ * ‖a‖ * ‖b‖) →
      (∀ a b c : E d, |G a b c| ≤ K₃ * ‖a‖ * ‖b‖ * ‖c‖) →
      (∀ y ∈ frontier Ω, ‖y - z‖ ≤ δ →
        |w y - H (y - z) (y - z) / 2 - G (y - z) (y - z) (y - z) / 6| ≤ ε * ‖y - z‖ ^ 3) →
      ∀ y ∈ frontier Ω, ϱ * ‖y - z‖ ^ 2 ≤ w y := by
  obtain ⟨ϑ, hϑ0, hϑμ, c7⟩ := exists_vartheta d hμ hK₂ hlam
  have hγ0 : 0 < K₂ * ϑ ^ 2 := by positivity
  refine ⟨K₂ * ϑ ^ 2 / 9, by positivity, fun δ hδ => ?_⟩
  obtain ⟨τ, hτ0, hτ1, c1, c2, c5⟩ := exists_tau hμ hδ hγ0
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 16 * (K₂ + K₃)) (sepConst_nonneg hμ hM))
  have c4 : ϑ * τ ≤ μ / 4 := by
    have := mul_le_mul hϑμ hτ1 hτ0.le (by positivity)
    nlinarith
  have hCσ0 : 0 ≤ μ⁻¹ / 2 + M := by positivity
  obtain ⟨r₁, hr₁0, hr₁δ, hr₁1, hr₁C, hr₁a⟩ := exists_r₁ hδ hCσ0
    (by positivity : 0 ≤ K₂ * ((μ⁻¹ / 2 + M) + (μ⁻¹ / 2 + M) ^ 2) + K₃ + K₂ * ϑ ^ 2 / 9)
    (by positivity : 0 < K₂ * ϑ ^ 2 * τ ^ 2)
  obtain ⟨κ, hκ0, hκ1, hκr2, hcond⟩ := exists_kappa hr₁0
    (by positivity : 0 < lam * (μ / 4) ^ (2 * (d - 1)) * μ ^ 2 * r₁ ^ 4 / 64)
    (by positivity : (0 : ℝ) ≤ (2 * C₆) ^ d)
  refine ⟨min (K₂ * ϑ ^ 2 * τ ^ 2 / 8) (C₆ * κ ^ 2 * μ ^ 2), by positivity, ?_⟩
  intro Ω ν Q h hΩb z hz w hwcv hwc hGE hw0 hup H G hH hG hexp y hy
  exact le_of_params hd h hΩb hz hwcv hwc hlam hGE hw0 hK₂.le hH hK₃ hG (by positivity) hexp
    hC₆.le hup hτ0 hϑ0 c1 c2 (by linarith) c4 c5 (by linarith) c7 hr₁0
    hr₁δ hr₁1 hr₁C hr₁a hκ0 hκ1 hκr2 hcond hy

end MongeAmpere.BoundarySeparation

end
