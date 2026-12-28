/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pointwise.SlidingRescaling
public import MongeAmpere.Boundary.Pointwise.SmallScaleBounds

/-!
# Savin's Lemma 7.4

Source: Savin, arXiv 1101.5436, Lemma 7.4 (pp. 29–30).

Given the localization theorem (`exists_ellipsoid_localization_of_widthBound`, conditional on
`LargeWeightWidthBound m`), for every `σ > 0` and `h ≤ h₀(M, σ)` the rescaling
`u_h(x) = h⁻¹ u(h^{1/2} A_h⁻¹ x)` on `Ω_h = h^{-1/2} A_h Ω` satisfies (`RescaledSetting`):

a) `B_k ∩ Ω̄_h ⊆ S₁(u_h) ⊆ B_{k⁻¹}` (with `Ω_h ⊆ {x_n > 0}`);
b) `det D²u_h = f_h := f ∘ T_h` (viscosity), `|f_h(x) - f(0)| ≤ σ |x|^α` in `Ω_h ∩ B̄_{k⁻¹}`;
c) on `∂Ω_h ∩ B̄_{k⁻¹}`: `|x_n - q_h(x')| ≤ σ |x|^{2+α}`, `‖q_h‖ ≤ σ`, `|u_h - p(x')| ≤ σ|x|^{2+α}`,
   with `q_h = h^{1/2} q`.

`k` comes from Theorem 3.1 and depends only on `(m, ρ, μ, λ, Λ)`; `h₀` depends in addition on
`α, M, ‖q‖, ‖p‖, σ`.

## Conventions and deviations

* Quadratic polynomials `p(x')`, `q(x')` are `B (tp e x) (tp e x)` with a continuous bilinear form
  `B`; their norms are bounded by parameters `Mq`, `Mp` (Savin: `‖D²p‖, ‖D²q‖ ≤ ρ⁻¹`, derived from
  (7.1), (7.4); here they are hypotheses and `h₀` depends on them).
* `f(0)` is kept general (Savin normalizes `f(0) = 1`).
* The hypotheses of Thm 7.1 are used on `Ω ∩ B_ρ` and `∂Ω ∩ B_ρ` (open ball), as in Savin.
* Savin's `|ν_h| ≤ k⁻¹ |log h|` is `|ν_h| ≤ C_ν (1 + |log h|)` (from
  `exists_ellipsoid_localization_of_widthBound`).
-/

public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryPointwise

open MongeAmpere MongeAmpere.BoundaryLocalization MongeAmpere.LocalizationClass

variable {m : ℕ}

local notation "F" => EuclideanSpace ℝ (Fin (m + 1))

/-- **The conclusion of [S] Lemma 7.4** for a function `w` (= `u_h`) on `D` (= `Ω_h`) with right
hand side `g` (= `f_h`), boundary quadratics `Bq` (= `q_h`), `Bp` (= `p`), error `σ`. -/
structure RescaledSetting (k σ α f₀ lam Lam : ℝ) (e : F) (D : Set F) (w g : F → ℝ)
    (Bq Bp : F →L[ℝ] F →L[ℝ] ℝ) : Prop where
  norm_e : ‖e‖ = 1
  k_pos : 0 < k
  isOpen : IsOpen D
  convex : Convex ℝ D
  /-- `Ω_h ⊆ {x_n > 0}`. -/
  inner_pos : ∀ x ∈ D, 0 < ⟪x, e⟫
  continuousOn : ContinuousOn w (closure D)
  convexOn : ConvexOn ℝ (closure D) w
  nonneg : ∀ x ∈ closure D, 0 ≤ w x
  zero : w 0 = 0
  detGE_lam : DetHessianGE D w lam
  detLE_Lam : DetHessianLE D w Lam
  /-- b) `det D²w ≥ g`. -/
  detGE : MongeAmpere.DetHessianGEFun D w g
  /-- b) `det D²w ≤ g`. -/
  detLE : MongeAmpere.DetHessianLEFun D w g
  /-- a) `B_k ∩ Ω̄_h ⊆ S₁`. -/
  sec_inner : ∀ x ∈ closure D, ‖x‖ ≤ k → w x < 1
  /-- a) `S₁ ⊆ B_{k⁻¹}`. -/
  sec_outer : ∀ x ∈ closure D, w x < 1 → ‖x‖ < k⁻¹
  /-- b) `|g - f(0)| ≤ σ|x|^α`. -/
  rhs : ∀ x ∈ D, ‖x‖ ≤ k⁻¹ → |g x - f₀| ≤ σ * ‖x‖ ^ α
  /-- c) `|x_n - q_h(x')| ≤ σ|x|^{2+α}`. -/
  bdry_q : ∀ x ∈ frontier D, ‖x‖ ≤ k⁻¹ →
    |⟪x, e⟫ - Bq (tp e x) (tp e x)| ≤ σ * ‖x‖ ^ (2 + α)
  /-- c) `‖q_h‖ ≤ σ`. -/
  q_small : ‖Bq‖ ≤ σ
  /-- c) `|w - p(x')| ≤ σ|x|^{2+α}`. -/
  bdry_p : ∀ x ∈ frontier D, ‖x‖ ≤ k⁻¹ →
    |w x - Bp (tp e x) (tp e x)| ≤ σ * ‖x‖ ^ (2 + α)

/-! ### Elementary estimates -/

theorem abs_bilin_le (B : F →L[ℝ] F →L[ℝ] ℝ) (a b : F) : |B a b| ≤ ‖B‖ * ‖a‖ * ‖b‖ := by
  rw [← Real.norm_eq_abs]; exact B.le_opNorm₂ a b

/-- `|B(v+d, v+d) - B(v, v)| ≤ ‖B‖ (2|v||d| + |d|²)`. -/
theorem abs_bilin_sub_le (B : F →L[ℝ] F →L[ℝ] ℝ) (v d : F) :
    |B (v + d) (v + d) - B v v| ≤ ‖B‖ * (2 * ‖v‖ * ‖d‖ + ‖d‖ ^ 2) := by
  have e1 : B (v + d) (v + d) - B v v = B v d + B d v + B d d := by
    simp only [map_add, add_apply]; ring
  rw [e1]
  have h1 := abs_bilin_le B v d
  have h2 := abs_bilin_le B d v
  have h3 := abs_bilin_le B d d
  have h4 := abs_add_le (B v d + B d v) (B d d)
  have h5 := abs_add_le (B v d) (B d v)
  nlinarith

/-- The deviation term with `|v| ≤ x ≤ R`, `|d| ≤ a x²`. -/
theorem abs_bilin_sub_le' (B : F →L[ℝ] F →L[ℝ] ℝ) {Mb a x R α : ℝ} (hB : ‖B‖ ≤ Mb)
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hxR : x ≤ R) (hR : 1 ≤ R) (hα : 0 < α) (hα1 : α ≤ 1)
    {v d : F} (hv : ‖v‖ ≤ x) (hd : ‖d‖ ≤ a * x ^ 2) :
    |B (v + d) (v + d) - B v v| ≤ Mb * (2 * a * R ^ 3 + a ^ 2 * R ^ 4) * x ^ (2 + α) := by
  have hMb : 0 ≤ Mb := (norm_nonneg B).trans hB
  have h3 := pow_le_mul_rpow hx hxR hR hα (j := 3) (by push_cast; linarith)
  have h4 := pow_le_mul_rpow hx hxR hR hα (j := 4) (by push_cast; linarith)
  have hP : 0 ≤ x ^ (2 + α) := Real.rpow_nonneg hx _
  have hd0 := norm_nonneg d
  have hin : 2 * ‖v‖ * ‖d‖ + ‖d‖ ^ 2 ≤ 2 * a * x ^ 3 + a ^ 2 * x ^ 4 := by
    have hA : ‖v‖ * ‖d‖ ≤ x * (a * x ^ 2) := mul_le_mul hv hd hd0 hx
    have hB2 : ‖d‖ ^ 2 ≤ (a * x ^ 2) ^ 2 := pow_le_pow_left₀ hd0 hd 2
    nlinarith
  have hin2 : 2 * a * x ^ 3 + a ^ 2 * x ^ 4 ≤ (2 * a * R ^ 3 + a ^ 2 * R ^ 4) * x ^ (2 + α) := by
    have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * a)
    have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ a ^ 2)
    nlinarith
  calc |B (v + d) (v + d) - B v v| ≤ ‖B‖ * (2 * ‖v‖ * ‖d‖ + ‖d‖ ^ 2) := abs_bilin_sub_le B v d
    _ ≤ Mb * (2 * a * x ^ 3 + a ^ 2 * x ^ 4) :=
        mul_le_mul hB hin (by positivity) hMb
    _ ≤ Mb * ((2 * a * R ^ 3 + a ^ 2 * R ^ 4) * x ^ (2 + α)) :=
        mul_le_mul_of_nonneg_left hin2 hMb
    _ = _ := by ring

variable {ρ μ lam Lam : ℝ} {e : EuclideanSpace ℝ (Fin (m + 1))}
  {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}

/-- `B(tp y, tp y) = h B(v + d, v + d)` for `y = T_h x`, `v = x'`, `d = x_n ν`. -/
theorem bilin_tp_rescaleMap {ν : F} (hν : ⟪e, ν⟫ = 0) {h : ℝ} (hh : 0 ≤ h)
    (B : F →L[ℝ] F →L[ℝ] ℝ) (x : F) :
    B (tp e (rescaleMap e ν h x)) (tp e (rescaleMap e ν h x)) =
      h * B (tp e x + ⟪x, e⟫ • ν) (tp e x + ⟪x, e⟫ • ν) := by
  rw [tp_rescaleMap hν]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, Real.mul_self_sqrt hh]

/-- The normal component of a rescaled boundary point: `|x_n ν| ≤ η/(2ρ) |x|²` when
`√h (1 + |ν|)³ ≤ η`. -/
theorem norm_xn_nu_le (hS : SavinSetting ρ μ lam Lam e Ω u) {ν : F}
    (hν : ⟪e, ν⟫ = 0) {h η : ℝ} (hh : 0 < h) (hη : Real.sqrt h * (1 + ‖ν‖) ^ 3 ≤ η) {x : F}
    (hx : rescaleMap e ν h x ∈ frontier Ω) :
    ‖⟪x, e⟫ • ν‖ ≤ η / (2 * ρ) * ‖x‖ ^ 2 := by
  have hρ := hS.rho_pos
  set q := Real.sqrt h with hq_def
  have hq : 0 < q := Real.sqrt_pos.2 hh
  have hq2 : q ^ 2 = h := Real.sq_sqrt hh.le
  set ℓ := 1 + ‖ν‖
  have hℓ1 : ‖ν‖ ≤ ℓ := by simp only [ℓ]; linarith
  have hν0 := norm_nonneg ν
  have hy0 := hS.inner_nonneg_of_mem_closure (frontier_subset_closure hx)
  rw [inner_rescaleMap hν] at hy0
  have hxn : 0 ≤ ⟪x, e⟫ := nonneg_of_mul_nonneg_right (by linarith) hq
  have h2ρ := hS.two_rho_inner_le hx
  rw [inner_rescaleMap hν] at h2ρ
  have hy := norm_rescaleMap_le (ν := ν) (h := h) hS.norm_e x
  have hy2 : ‖rescaleMap e ν h x‖ ^ 2 ≤ (q * ℓ * ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hy 2
  -- `2ρ x_n ≤ q ℓ² |x|²`
  have hA : 2 * ρ * ⟪x, e⟫ ≤ q * ℓ ^ 2 * ‖x‖ ^ 2 := by
    have : q * (2 * ρ * ⟪x, e⟫) ≤ q * (q * ℓ ^ 2 * ‖x‖ ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left this hq
  rw [norm_smul, Real.norm_of_nonneg hxn, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have hB : 2 * ρ * ⟪x, e⟫ * ‖ν‖ ≤ q * ℓ ^ 2 * ‖x‖ ^ 2 * ℓ :=
    mul_le_mul hA hℓ1 hν0 (by positivity)
  have hC : q * ℓ ^ 2 * ‖x‖ ^ 2 * ℓ = q * ℓ ^ 3 * ‖x‖ ^ 2 := by ring
  have hD : q * ℓ ^ 3 * ‖x‖ ^ 2 ≤ η * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hη (by positivity)
  nlinarith

/-- `|y|^{2+α} ≤ h η |x|^{2+α}` and `|y|^α ≤ η |x|^α` for `y = T_h x`, `h^{α/2}(1+|ν|)³ ≤ η`;
also `|y| ≤ η |x|`. -/
theorem norm_rescaleMap_rpow_le {ν : F} (he : ‖e‖ = 1) {h α η : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hα : 0 < α) (hα1 : α ≤ 1) (hη : h ^ (α / 2) * (1 + ‖ν‖) ^ 3 ≤ η) (x : F) :
    ‖rescaleMap e ν h x‖ ^ (2 + α) ≤ h * η * ‖x‖ ^ (2 + α) ∧
      ‖rescaleMap e ν h x‖ ^ α ≤ η * ‖x‖ ^ α ∧ ‖rescaleMap e ν h x‖ ≤ η * ‖x‖ ∧
        Real.sqrt h * (1 + ‖ν‖) ^ 3 ≤ η := by
  have hℓ : 1 ≤ 1 + ‖ν‖ := by linarith [norm_nonneg ν]
  obtain ⟨b1, b2, b3, b4⟩ := rpow_scale_bounds hh hh1 hℓ hα hα1
  have hy := norm_rescaleMap_le (ν := ν) (h := h) he x
  have hs0 : 0 ≤ Real.sqrt h * (1 + ‖ν‖) := by positivity
  have hx0 := norm_nonneg x
  refine ⟨?_, ?_, ?_, b3.trans hη⟩
  · calc ‖rescaleMap e ν h x‖ ^ (2 + α) ≤ (Real.sqrt h * (1 + ‖ν‖) * ‖x‖) ^ (2 + α) :=
          Real.rpow_le_rpow (norm_nonneg _) hy (by linarith)
      _ = (Real.sqrt h * (1 + ‖ν‖)) ^ (2 + α) * ‖x‖ ^ (2 + α) := Real.mul_rpow hs0 hx0
      _ ≤ h * η * ‖x‖ ^ (2 + α) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx0 _)
          have := mul_le_mul_of_nonneg_left hη hh.le
          linarith
  · calc ‖rescaleMap e ν h x‖ ^ α ≤ (Real.sqrt h * (1 + ‖ν‖) * ‖x‖) ^ α :=
          Real.rpow_le_rpow (norm_nonneg _) hy hα.le
      _ = (Real.sqrt h * (1 + ‖ν‖)) ^ α * ‖x‖ ^ α := Real.mul_rpow hs0 hx0
      _ ≤ η * ‖x‖ ^ α := mul_le_mul_of_nonneg_right (b2.trans hη) (Real.rpow_nonneg hx0 _)
  · exact hy.trans (mul_le_mul_of_nonneg_right (b4.trans hη) hx0)

end MongeAmpere.BoundaryPointwise

end
