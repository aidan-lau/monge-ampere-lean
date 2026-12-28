/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pointwise.RescaledSetting

/-!
# Savin's Lemma 7.4: the boundary estimates and the statement

Source: Savin, arXiv 1101.5436, Lemma 7.4 (pp. 29–30).

* `resc_bdry_q`, `resc_bdry_p`, `resc_rhs`: the three error estimates
  of c) and b) for given `h`, `ν`, with explicit coefficient
  `M η + ‖B‖ (2aR³ + a²R⁴)`, `a = η / (2ρ)`;
* `exists_rescaledSetting`: **[S] Lemma 7.4**, conditional on `LargeWeightWidthBound m` (Savin Prop
  5.1, through `exists_ellipsoid_localization_of_widthBound`).

## On the `ρ`-dependence

`k` and `C_ν` are produced by `exists_ellipsoid_localization_of_widthBound` after `ρ` is fixed
(`∀ ρ > 0, ∃ k Cν`). In [S] §7 the constant `ρ` of (7.1)–(7.4) is part of the data of Thm 7.1
("universal" = depending on `ρ, λ, Λ, n, α`, p. 28), and Thm 3.1 is applied **once**, to the
original `u`; neither Lemma 7.5 (compactness on the class of functions satisfying a)–c) with fixed
`k`) nor the iteration of Lemma 7.6 re-applies Thm 3.1 to a rescaled function. So the `ρ`-dependence
of `k, C_ν` (and of `K₃, c`) is harmless for Thm 7.1. For Thm 7.3 (all boundary points) `ρ` must be
uniform over the boundary points; it is (interior ball radius, diameter, and the global separation
constant).
-/

public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryPointwise

open MongeAmpere MongeAmpere.BoundaryLocalization MongeAmpere.LocalizationClass

variable {m : ℕ}

local notation "F" => EuclideanSpace ℝ (Fin (m + 1))

variable {ρ μ lam Lam : ℝ} {e : EuclideanSpace ℝ (Fin (m + 1))}
  {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}

theorem eta_nonneg_of {h α η : ℝ} {ν : F} (hh : 0 < h) (hη : h ^ (α / 2) * (1 + ‖ν‖) ^ 3 ≤ η) :
    0 ≤ η :=
  le_trans (by have := Real.rpow_pos_of_pos hh (α / 2); positivity) hη

/-- **[S] Lemma 7.4 c), first estimate**: `|x_n - h^{1/2} q(x')| ≲ |x|^{2+α}` on `∂Ω_h`. -/
theorem resc_bdry_q (hS : SavinSetting ρ μ lam Lam e Ω u) {ν : F}
    (hν : ⟪e, ν⟫ = 0) {h α η R M Mq : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hα : 0 < α)
    (hα1 : α ≤ 1) (hM : 0 ≤ M) {Bq : F →L[ℝ] F →L[ℝ] ℝ} (hBq : ‖Bq‖ ≤ Mq)
    (hη : h ^ (α / 2) * (1 + ‖ν‖) ^ 3 ≤ η) (hR : 1 ≤ R) (hηR : η * R < ρ)
    (hq : ∀ y ∈ frontier Ω, ‖y‖ < ρ → |⟪y, e⟫ - Bq (tp e y) (tp e y)| ≤ M * ‖y‖ ^ (2 + α))
    {x : F} (hx : rescaleMap e ν h x ∈ frontier Ω) (hxR : ‖x‖ ≤ R) :
    |⟪x, e⟫ - (Real.sqrt h • Bq) (tp e x) (tp e x)| ≤
      (M * η + Mq * (2 * (η / (2 * ρ)) * R ^ 3 + (η / (2 * ρ)) ^ 2 * R ^ 4)) *
        ‖x‖ ^ (2 + α) := by
  have hρ := hS.rho_pos
  have hη0 := eta_nonneg_of hh hη
  obtain ⟨b1, -, b3, b4⟩ := norm_rescaleMap_rpow_le hS.norm_e hh hh1 hα hα1 hη x
  have hyρ : ‖rescaleMap e ν h x‖ < ρ :=
    b3.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hxR hη0) hηR)
  have E := hq _ hx hyρ
  have hd := norm_xn_nu_le hS hν hh b4 hx
  have D := abs_bilin_sub_le' Bq hBq (by positivity) (norm_nonneg x) hxR hR hα hα1
    (norm_tp_le hS.norm_e x) hd
  have hP : 0 ≤ ‖x‖ ^ (2 + α) := Real.rpow_nonneg (norm_nonneg _) _
  have hq0 : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  have hq1 : Real.sqrt h ≤ 1 := Real.sqrt_le_one.2 hh1
  have key1 : ∀ q a b c : ℝ, 0 < q → a - q * b = q⁻¹ * (q * a - q * q * c) + q * (c - b) :=
    fun q a b c hq => by field_simp; ring
  have key2 : ∀ q c : ℝ, 0 < q → q⁻¹ * (M * (q * q * η * c)) = q * (M * η * c) :=
    fun q c hq => by field_simp
  have hsplit : ⟪x, e⟫ - (Real.sqrt h • Bq) (tp e x) (tp e x) =
      (Real.sqrt h)⁻¹ * (⟪rescaleMap e ν h x, e⟫ -
        Bq (tp e (rescaleMap e ν h x)) (tp e (rescaleMap e ν h x))) +
      Real.sqrt h * (Bq (tp e x + ⟪x, e⟫ • ν) (tp e x + ⟪x, e⟫ • ν) - Bq (tp e x) (tp e x)) := by
    rw [inner_rescaleMap hν, bilin_tp_rescaleMap hν hh.le]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have := key1 (Real.sqrt h) ⟪x, e⟫ (Bq (tp e x) (tp e x))
      (Bq (tp e x + ⟪x, e⟫ • ν) (tp e x + ⟪x, e⟫ • ν)) hq0
    rw [Real.mul_self_sqrt hh.le] at this
    exact this
  have t1 : (Real.sqrt h)⁻¹ * |⟪rescaleMap e ν h x, e⟫ -
      Bq (tp e (rescaleMap e ν h x)) (tp e (rescaleMap e ν h x))| ≤ M * η * ‖x‖ ^ (2 + α) := by
    have h1 := E.trans (mul_le_mul_of_nonneg_left b1 hM)
    have h2 := key2 (Real.sqrt h) (‖x‖ ^ (2 + α)) hq0
    rw [Real.mul_self_sqrt hh.le] at h2
    calc _ ≤ (Real.sqrt h)⁻¹ * (M * (h * η * ‖x‖ ^ (2 + α))) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hq0.le)
      _ = Real.sqrt h * (M * η * ‖x‖ ^ (2 + α)) := h2
      _ ≤ M * η * ‖x‖ ^ (2 + α) := mul_le_of_le_one_left (by positivity) hq1
  have t2 := (mul_le_of_le_one_left (abs_nonneg _) hq1).trans D
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hq0), abs_of_pos hq0]
  linarith

/-- **[S] Lemma 7.4 c), second estimate**: `|u_h - p(x')| ≲ |x|^{2+α}` on `∂Ω_h`. -/
theorem resc_bdry_p (hS : SavinSetting ρ μ lam Lam e Ω u) {ν : F}
    (hν : ⟪e, ν⟫ = 0) {h α η R M Mp : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hα : 0 < α)
    (hα1 : α ≤ 1) (hM : 0 ≤ M) {Bp : F →L[ℝ] F →L[ℝ] ℝ} (hBp : ‖Bp‖ ≤ Mp)
    (hη : h ^ (α / 2) * (1 + ‖ν‖) ^ 3 ≤ η) (hR : 1 ≤ R) (hηR : η * R < ρ)
    (hp : ∀ y ∈ frontier Ω, ‖y‖ < ρ → |u y - Bp (tp e y) (tp e y)| ≤ M * ‖y‖ ^ (2 + α))
    {x : F} (hx : rescaleMap e ν h x ∈ frontier Ω) (hxR : ‖x‖ ≤ R) :
    |rescFun e ν h u x - Bp (tp e x) (tp e x)| ≤
      (M * η + Mp * (2 * (η / (2 * ρ)) * R ^ 3 + (η / (2 * ρ)) ^ 2 * R ^ 4)) *
        ‖x‖ ^ (2 + α) := by
  have hρ := hS.rho_pos
  have hη0 := eta_nonneg_of hh hη
  obtain ⟨b1, -, b3, b4⟩ := norm_rescaleMap_rpow_le hS.norm_e hh hh1 hα hα1 hη x
  have hyρ : ‖rescaleMap e ν h x‖ < ρ :=
    b3.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hxR hη0) hηR)
  have E := hp _ hx hyρ
  have hd := norm_xn_nu_le hS hν hh b4 hx
  have D := abs_bilin_sub_le' Bp hBp (by positivity) (norm_nonneg x) hxR hR hα hα1
    (norm_tp_le hS.norm_e x) hd
  have hsplit : rescFun e ν h u x - Bp (tp e x) (tp e x) =
      h⁻¹ * (u (rescaleMap e ν h x) -
        Bp (tp e (rescaleMap e ν h x)) (tp e (rescaleMap e ν h x))) +
      (Bp (tp e x + ⟪x, e⟫ • ν) (tp e x + ⟪x, e⟫ • ν) - Bp (tp e x) (tp e x)) := by
    rw [bilin_tp_rescaleMap hν hh.le, rescFun]
    field_simp
    ring
  have t1 : h⁻¹ * |u (rescaleMap e ν h x) -
      Bp (tp e (rescaleMap e ν h x)) (tp e (rescaleMap e ν h x))| ≤ M * η * ‖x‖ ^ (2 + α) := by
    have h1 := E.trans (mul_le_mul_of_nonneg_left b1 hM)
    calc _ ≤ h⁻¹ * (M * (h * η * ‖x‖ ^ (2 + α))) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hh.le)
      _ = M * η * ‖x‖ ^ (2 + α) := by field_simp
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (inv_pos.2 hh)]
  linarith

/-- **[S] Lemma 7.4 b)**: `|f(T_h x) - f(0)| ≤ M η |x|^α` in `Ω_h ∩ B̄_R`. -/
theorem resc_rhs {ν : F} (he : ‖e‖ = 1) {h α η R M : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hα : 0 < α) (hα1 : α ≤ 1) (hM : 0 ≤ M) (hη : h ^ (α / 2) * (1 + ‖ν‖) ^ 3 ≤ η)
    (hηR : η * R < ρ) {f : F → ℝ}
    (hf : ∀ y ∈ Ω, ‖y‖ < ρ → |f y - f 0| ≤ M * ‖y‖ ^ α)
    {x : F} (hx : x ∈ rescDom e ν h Ω) (hxR : ‖x‖ ≤ R) :
    |f (rescaleMap e ν h x) - f 0| ≤ M * η * ‖x‖ ^ α := by
  have hη0 := eta_nonneg_of hh hη
  obtain ⟨-, b2, b3, -⟩ := norm_rescaleMap_rpow_le he hh hh1 hα hα1 hη x
  have hyρ : ‖rescaleMap e ν h x‖ < ρ :=
    b3.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hxR hη0) hηR)
  have := (hf _ hx hyρ).trans (mul_le_mul_of_nonneg_left b2 hM)
  linarith

/-- The coefficient bound: `M_b (2aR³ + a²R⁴) ≤ σ/2` when `a ≤ 1`, `6 a R⁴ N ≤ σ`, `M_b ≤ N`. -/
theorem coeff_le {a R N Mb σ : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hR : 1 ≤ R) (hMb : 0 ≤ Mb)
    (hMbN : Mb ≤ N) (haσ : a * (6 * R ^ 4 * N) ≤ σ) :
    Mb * (2 * a * R ^ 3 + a ^ 2 * R ^ 4) ≤ σ / 2 := by
  have hR3 : R ^ 3 ≤ R ^ 4 := pow_le_pow_right₀ hR (by norm_num)
  have ha2 : a ^ 2 ≤ a := by nlinarith
  have hR4 : 0 ≤ R ^ 4 := by positivity
  have h1 : 2 * a * R ^ 3 + a ^ 2 * R ^ 4 ≤ 3 * a * R ^ 4 := by nlinarith
  have h2 : 0 ≤ 2 * a * R ^ 3 + a ^ 2 * R ^ 4 := by positivity
  calc Mb * (2 * a * R ^ 3 + a ^ 2 * R ^ 4) ≤ N * (3 * a * R ^ 4) := mul_le_mul hMbN h1 h2
        (hMb.trans hMbN)
    _ = a * (6 * R ^ 4 * N) / 2 := by ring
    _ ≤ σ / 2 := by linarith

/-- The choice of `η` in Lemma 7.4. -/
theorem exists_eta {σ M Mq Mp ρ R : ℝ} (hσ : 0 < σ) (hM : 0 ≤ M) (hMq : 0 ≤ Mq) (hMp : 0 ≤ Mp)
    (hρ : 0 < ρ) (hR : 1 ≤ R) :
    ∃ η > 0, M * η ≤ σ / 2 ∧ η * R < ρ ∧ η / (2 * ρ) ≤ 1 ∧
      η / (2 * ρ) * (6 * R ^ 4 * (Mq + Mp + 1)) ≤ σ ∧ η * (Mq + Mp + 1) ≤ σ := by
  set N := Mq + Mp + 1
  have hN : 0 < N := by positivity
  have hR0 : 0 < R := by linarith
  set A := σ / (2 * (M + 1))
  set B := ρ / (2 * R)
  set Cc := 2 * ρ * min 1 (σ / (6 * R ^ 4 * N))
  set Dd := σ / N
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  have hC : 0 < Cc := by positivity
  have hD : 0 < Dd := by positivity
  refine ⟨min (min A B) (min Cc Dd), by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : min (min A B) (min Cc Dd) ≤ A := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : (M + 1) * A = σ / 2 := by simp only [A]; field_simp
    nlinarith
  · have h1 : min (min A B) (min Cc Dd) ≤ B := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : B * R = ρ / 2 := by simp only [B]; field_simp
    nlinarith
  · have h1 : min (min A B) (min Cc Dd) ≤ Cc := (min_le_right _ _).trans (min_le_left _ _)
    rw [div_le_one (by positivity)]
    have : Cc ≤ 2 * ρ * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    linarith
  · have h1 : min (min A B) (min Cc Dd) ≤ Cc := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : min (min A B) (min Cc Dd) / (2 * ρ) ≤ σ / (6 * R ^ 4 * N) := by
      rw [div_le_iff₀ (by positivity)]
      have : Cc ≤ 2 * ρ * (σ / (6 * R ^ 4 * N)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      linarith
    have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 6 * R ^ 4 * N)
    rwa [div_mul_cancel₀ _ (by positivity)] at this
  · have h1 : min (min A B) (min Cc Dd) ≤ Dd := (min_le_right _ _).trans (min_le_right _ _)
    have := mul_le_mul_of_nonneg_right h1 hN.le
    rwa [div_mul_cancel₀ _ hN.ne'] at this

/-- **[S] Lemma 7.4.** Fix `ρ` (the constant of (7.1)–(7.4)). There are `k > 0` and `C_ν > 0`
(depending only on `m, ρ, μ, λ, Λ`) such that for every `α ∈ (0, 1]`, `M, M_q, M_p ≥ 0` and
`σ > 0` there is `h₀ > 0` with: for every `(Ω, u)` in Savin's setting (3.1)–(3.4), with
`det D²u = f` (viscosity), `|f - f(0)| ≤ M|x|^α` in `Ω ∩ B_ρ`, and boundary data
`|x_n - q(x')| ≤ M|x|^{2+α}`, `|u - p(x')| ≤ M|x|^{2+α}` on `∂Ω ∩ B_ρ` (`‖q‖ ≤ M_q`,
`‖p‖ ≤ M_p`), and every `0 < h ≤ h₀`, there is `ν_h ⊥ e`, `|ν_h| ≤ C_ν(1 + |log h|)`, such that
`u_h = h⁻¹ u ∘ T_h` on `Ω_h = T_h⁻¹ Ω` (`T_h = h^{1/2} A_h⁻¹`) satisfies a)–c) with error `σ`
(`RescaledSetting`), `f_h = f ∘ T_h`, `q_h = h^{1/2} q`. Conditional on `LargeWeightWidthBound m`.
-/
theorem exists_rescaledSetting (h51 : LargeWeightWidthBound m) (hμ : 0 < μ) (hlam : 0 < lam) :
    ∀ ρ > 0, ∃ k > 0, ∃ Cν > 0, ∀ α M Mq Mp σ : ℝ, 0 < α → α ≤ 1 → 0 ≤ M → 0 ≤ Mq →
      0 ≤ Mp → 0 < σ → ∃ h₀ > 0, ∀ (e : F) (Ω : Set F) (u f : F → ℝ)
        (Bq Bp : F →L[ℝ] F →L[ℝ] ℝ), SavinSetting ρ μ lam Lam e Ω u →
        MongeAmpere.DetHessianGEFun Ω u f → MongeAmpere.DetHessianLEFun Ω u f →
        (∀ x ∈ Ω, ‖x‖ < ρ → |f x - f 0| ≤ M * ‖x‖ ^ α) →
        ‖Bq‖ ≤ Mq → ‖Bp‖ ≤ Mp →
        (∀ x ∈ frontier Ω, ‖x‖ < ρ → |⟪x, e⟫ - Bq (tp e x) (tp e x)| ≤ M * ‖x‖ ^ (2 + α)) →
        (∀ x ∈ frontier Ω, ‖x‖ < ρ → |u x - Bp (tp e x) (tp e x)| ≤ M * ‖x‖ ^ (2 + α)) →
        ∀ h, 0 < h → h ≤ h₀ → ∃ ν : F, ⟪e, ν⟫ = 0 ∧ ‖ν‖ ≤ Cν * (1 + |Real.log h|) ∧
          RescaledSetting k σ α (f 0) lam Lam e (rescDom e ν h Ω) (rescFun e ν h u)
            (fun x => f (rescaleMap e ν h x)) (Real.sqrt h • Bq) Bp := by
  obtain ⟨k₀, -, H⟩ := exists_ellipsoid_localization_of_widthBound (Lam := Lam) h51 hμ hlam
  intro ρ hρ
  obtain ⟨C, -, K, -, K₃, -, c, hc, k, hk, Cν, hCν, HH⟩ := H ρ hρ
  refine ⟨k, hk, Cν, hCν, fun α M Mq Mp σ hα hα1 hM hMq hMp hσ => ?_⟩
  set R := max 1 k⁻¹ with hR_def
  have hR : 1 ≤ R := le_max_left _ _
  have hkR : k⁻¹ ≤ R := le_max_right _ _
  obtain ⟨η, hη, hMη, hηR, ha1, haσ, hηN⟩ := exists_eta hσ hM hMq hMp hρ hR
  obtain ⟨h₁, hh₁, hh₁1, Hs⟩ := exists_small_scale hα hCν.le hη
  refine ⟨min c h₁, lt_min hc hh₁, fun e Ω u f Bq Bp hS hGE hLE hf hBq hBp hq hp h hh hhc => ?_⟩
  obtain ⟨ν, hD, hν, hin, hout⟩ := HH e Ω u hS h hh (hhc.trans (min_le_left _ _))
  have hνe : ⟪e, ν⟫ = 0 := by
    obtain ⟨D, mm, z₀, Q, lv, hRH, -⟩ := hD
    exact hRH.hd.inner_nu
  have hhh₁ : h ≤ h₁ := hhc.trans (min_le_right _ _)
  have hh1 : h ≤ 1 := hhh₁.trans hh₁1
  have hηh : h ^ (α / 2) * (1 + ‖ν‖) ^ 3 ≤ η :=
    Hs h hh hhh₁ (1 + ‖ν‖) (by positivity) (by linarith)
  have hq0 : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  have he := hS.norm_e
  set a := η / (2 * ρ)
  have ha0 : 0 ≤ a := by positivity
  have hcq : Mq * (2 * a * R ^ 3 + a ^ 2 * R ^ 4) ≤ σ / 2 :=
    coeff_le ha0 ha1 hR hMq (by linarith) haσ
  have hcp : Mp * (2 * a * R ^ 3 + a ^ 2 * R ^ 4) ≤ σ / 2 :=
    coeff_le ha0 ha1 hR hMp (by linarith) haσ
  have hsec : ∀ x, x ∈ closure (rescDom e ν h Ω) → rescaleMap e ν h x ∈ closure Ω := by
    intro x hx; rwa [closure_rescDom hνe hh] at hx
  have hfr : ∀ x, x ∈ frontier (rescDom e ν h Ω) → rescaleMap e ν h x ∈ frontier Ω := by
    intro x hx; rwa [frontier_rescDom hνe hh] at hx
  have hslide : ∀ x, ‖slide e ν (rescaleMap e ν h x)‖ = Real.sqrt h * ‖x‖ := fun x => by
    rw [slide_rescaleMap hνe, norm_smul, Real.norm_of_nonneg hq0.le]
  refine ⟨ν, hνe, hν, ?_⟩
  refine
    { norm_e := he
      k_pos := hk
      isOpen := isOpen_rescDom h hS.isOpen
      convex := convex_rescDom h hS.convex
      inner_pos := fun x hx => by
        have := hS.inner_pos _ hx
        rw [inner_rescaleMap hνe] at this
        exact pos_of_mul_pos_right this hq0.le
      continuousOn := by
        rw [closure_rescDom hνe hh]; exact continuousOn_rescFun hS.continuousOn
      convexOn := by
        rw [closure_rescDom hνe hh]; exact convexOn_rescFun hh hS.convexOn
      nonneg := fun x hx => mul_nonneg (inv_nonneg.2 hh.le) (hS.nonneg _ (hsec x hx))
      zero := by simp [rescFun, hS.zero]
      detGE_lam := detHessianGE_resc hνe hh hS.detGE
      detLE_Lam := detHessianLE_resc hνe hh hS.detLE
      detGE := detHessianGEFun_resc hνe hh hGE
      detLE := detHessianLEFun_resc hνe hh hLE
      sec_inner := fun x hx hxk => by
        have hmem := hin _ (hsec x hx) (by
          rw [hslide]; rw [mul_comm k]; exact mul_le_mul_of_nonneg_left hxk hq0.le)
        change h⁻¹ * u (rescaleMap e ν h x) < 1
        rw [inv_mul_lt_iff₀ hh, mul_one]; exact hmem.2
      sec_outer := fun x hx hxu => by
        have hu : u (rescaleMap e ν h x) < h := by
          have : h⁻¹ * u (rescaleMap e ν h x) < 1 := hxu
          rwa [inv_mul_lt_iff₀ hh, mul_one] at this
        have := hout _ ⟨hsec x hx, hu⟩
        rw [hslide, mul_comm k⁻¹] at this
        exact lt_of_mul_lt_mul_left this hq0.le
      rhs := fun x hx hxk => by
        have := resc_rhs he hh hh1 hα hα1 hM hηh hηR hf hx (hxk.trans hkR)
        have h2 : M * η * ‖x‖ ^ α ≤ σ * ‖x‖ ^ α :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
        linarith
      bdry_q := fun x hx hxk => by
        have := resc_bdry_q hS hνe hh hh1 hα hα1 hM hBq hηh hR hηR hq (hfr x hx)
          (hxk.trans hkR)
        refine this.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _))
        linarith
      q_small := by
        refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
        rw [Real.norm_of_nonneg hq0.le]
        have hs1 : Real.sqrt h ≤ η := by
          obtain ⟨-, -, -, b4⟩ := norm_rescaleMap_rpow_le (x := (0 : F)) he hh hh1 hα hα1 hηh
          have : 1 ≤ (1 + ‖ν‖) ^ 3 := one_le_pow₀ (by linarith [norm_nonneg ν])
          nlinarith
        have := mul_le_mul hs1 hBq (ContinuousLinearMap.opNorm_nonneg _) hη.le
        nlinarith
      bdry_p := fun x hx hxk => by
        have := resc_bdry_p hS hνe hh hh1 hα hα1 hM hBp hηh hR hηR hp (hfr x hx)
          (hxk.trans hkR)
        refine this.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _))
        linarith }

end MongeAmpere.BoundaryPointwise

end
