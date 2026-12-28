/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.AlignedJohnEllipsoid

/-!
# Steps of the proof of Savin's Proposition 4.1

Source: O. Savin, JAMS 26 (2013), arXiv 1101.5436, proof of Proposition 4.1 (p. 10–12). The
exponent `α = n/(n+1)` is handled through `τ = h^{1/(n+1)}`: `h = τ^{n+1}`, `h^α = τⁿ`,
`h^{1-α} = τ`, so all estimates use natural powers.

## Main results

* `SavinSetting.false_of_barrier`: a quadratic barrier `w ≥ δ x_n` with `det D²w ≥ Λ`, `w ≤ h`
  on `S̄_h` and `w ≤ u` on `∂Ω ∩ S̄_h` contradicts (3.3) ([S] p. 11, 12).
* `SavinSetting.center_height`: **[S] (4.2)** for the John centre, `c_n ≥ c₀ h^α`.
* `SavinSetting.slope_bound`: the sliding `ν` of the aligned John ellipsoid satisfies
  `|ν|² c_n ≤ C` ([S] p. 11, `|ν| ≤ C (x*_h · e_n)^{-1/2}`).
* `SavinSetting.frontier_est`: comparison of `|x|`, `|x̃'|` and `x_n` on `∂Ω ∩ S̄_h`
  ([S] p. 11, "part (iii) easily follows").
* `SavinSetting.graph_domain`: every `x̃'` with `|x̃'|² < μh/4` is the projection of a point of
  `∂Ω ∩ S_h` after sliding ([S] p. 12, "the domain of definition of `g_h` contains a ball").
-/

public section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryLocalization

open MongeAmpere

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-! ### Constants -/

/-- `Λ₁ = max Λ 1`. -/
@[expose] noncomputable def cL1 (Lam : ℝ) : ℝ := max Lam 1

/-- `C₂ = (2/μ)(1 + C₁(n+1))`: `|x|² ≤ C₂ h^α` on thin sections. -/
@[expose] noncomputable def cC2 (n : ℕ) (ρ μ Lam : ℝ) : ℝ :=
  2 / μ * (1 + c41 n ρ μ Lam * (n + 1))

/-- `P = (2C₂)^{n-1} Λ₁ (n+1)²`. -/
@[expose] noncomputable def cP (n : ℕ) (ρ μ Lam : ℝ) : ℝ :=
  (2 * cC2 n ρ μ Lam) ^ (n - 1) * cL1 Lam * (n + 1) ^ 2

/-- Savin's `c₀` of (4.2): `c₀ = min 1 (1/(2P))`. -/
@[expose] noncomputable def c42 (n : ℕ) (ρ μ Lam : ℝ) : ℝ := min 1 (1 / (2 * cP n ρ μ Lam))

theorem one_le_cL1 (Lam : ℝ) : 1 ≤ cL1 Lam := le_max_right _ _

theorem cC2_pos {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (Lam : ℝ) : 0 < cC2 n ρ μ Lam := by
  have := c41_pos (n := n) hρ hμ Lam
  unfold cC2; positivity

theorem cP_pos {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (Lam : ℝ) : 0 < cP n ρ μ Lam := by
  have := cC2_pos (n := n) hρ hμ Lam
  have := one_le_cL1 Lam
  unfold cP; positivity

theorem c42_pos {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (Lam : ℝ) : 0 < c42 n ρ μ Lam := by
  have := cP_pos (n := n) hρ hμ Lam
  exact lt_min one_pos (by positivity)

theorem c42_le_one (n : ℕ) (ρ μ Lam : ℝ) : c42 n ρ μ Lam ≤ 1 := min_le_left _ _

variable {ρ μ lam Lam : ℝ} {e : EuclideanSpace ℝ (Fin n)}
  {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}

/-! ### The barrier contradiction -/

/-- **[S] p. 11–12**: a quadratic barrier `w = κ/2 |L x|² + δ x_n` with `det D²w ≥ Λ`, `w ≤ h` on
`S̄_h` and `w ≤ u` on `∂Ω ∩ S̄_h` gives `u ≥ w ≥ δ x_n` on `S_h`, contradicting (3.3). -/
theorem SavinSetting.false_of_barrier [NeZero n] (hS : SavinSetting ρ μ lam Lam e Ω u)
    {h : ℝ} (hh : 0 < h) (L : E ≃L[ℝ] E) {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hdet : Lam ≤ κ ^ n * (L : E →L[ℝ] E).det ^ 2)
    (htop : ∀ x ∈ closure (secOpen Ω u h), quadBarrier L κ (δ • e) 0 x ≤ h)
    (hbot : ∀ x ∈ frontier Ω, x ∈ closure (secOpen Ω u h) →
      quadBarrier L κ (δ • e) 0 x ≤ u x) : False := by
  have hpos : 0 < κ ^ n * (L : E →L[ℝ] E).det ^ 2 := by
    have := det_continuousLinearEquiv_ne_zero L
    positivity
  have hle := hS.le_on_secOpen (convexOn_quadBarrier L hκ.le _ _)
    (continuous_quadBarrier L κ _ 0) (detHessianGE_quadBarrier L hκ _ 0 (hS.isOpen_secOpen h))
    hdet hpos htop hbot
  refine hS.false_of_le hh hδ fun x hx => le_trans ?_ (hle x hx)
  rw [quadBarrier_def, inner_smul_left, RCLike.conj_to_real, real_inner_comm e x]
  have : 0 ≤ κ / 2 * ‖L x‖ ^ 2 := by positivity
  linarith

/-! ### (4.2): the height of the John centre -/

/-- The algebra of the barrier of (4.2) (`h = τ^{n+1}`, `H = (n+1)c₀τⁿ`, `κ = τ/(2C₂)`,
`b = (2C₂)^{n-1}Λ₁/τ^{n-1}`, `δ = τ/(4(n+1)c₀)`). -/
theorem thin_barrier_algebra {τ C₂ L₁ c₀ ρ : ℝ} (hn : 1 ≤ n) (hτ : 0 < τ) (hC₂ : 0 < C₂)
    (hL₁ : 0 < L₁) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (hc₀P : c₀ ≤ 1 / (2 * ((2 * C₂) ^ (n - 1) * L₁ * (n + 1) ^ 2))) (hρ : 0 < ρ) :
    (τ / (2 * C₂)) ^ n * ((2 * C₂) ^ (n - 1) * L₁ / τ ^ (n - 1) / (τ / (2 * C₂))) = L₁ ∧
    τ / (2 * C₂) / 2 * (C₂ * τ ^ n) = τ ^ (n + 1) / 4 ∧
    (2 * C₂) ^ (n - 1) * L₁ / τ ^ (n - 1) / 2 * ((n + 1) * c₀ * τ ^ n) ^ 2 ≤ τ ^ (n + 1) / 4 ∧
    τ / (4 * (n + 1) * c₀) * ((n + 1) * c₀ * τ ^ n) = τ ^ (n + 1) / 4 ∧
    τ / (2 * C₂) / 2 + τ / (4 * (n + 1) * c₀) / ρ =
      τ * (1 / (4 * C₂) + 1 / (4 * (n + 1) * c₀ * ρ)) := by
  set P := (2 * C₂) ^ (n - 1) * L₁ * (n + 1) ^ 2 with hP
  have hP0 : 0 < P := by positivity
  have hpow : ∀ x : ℝ, x ^ n = x ^ (n - 1) * x := fun x => by
    rw [← pow_succ]; congr 1; omega
  have e2 : τ ^ n * τ ^ n = τ ^ (n + 1) * τ ^ (n - 1) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hτn1 : 0 < τ ^ (n - 1) := pow_pos hτ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hpow, div_pow]
    field_simp
  · rw [pow_succ]; field_simp; ring
  · have heq : (2 * C₂) ^ (n - 1) * L₁ / τ ^ (n - 1) / 2 * ((n + 1) * c₀ * τ ^ n) ^ 2 =
        P * c₀ ^ 2 * τ ^ (n + 1) / 2 := by
      have hsq : ((n + 1) * c₀ * τ ^ n) ^ 2 = (n + 1) ^ 2 * c₀ ^ 2 * τ ^ (n + 1) * τ ^ (n - 1) := by
        rw [mul_pow, mul_pow, sq (τ ^ n), e2]; ring
      rw [hsq, hP]
      field_simp
    rw [heq]
    have h1 : P * c₀ ≤ 1 / 2 := by
      rw [le_div_iff₀ (by positivity)] at hc₀P
      linarith
    have h2 : P * c₀ ^ 2 ≤ 1 / 2 := by
      have : c₀ ^ 2 ≤ c₀ := by nlinarith
      nlinarith
    have : 0 < τ ^ (n + 1) := pow_pos hτ _
    nlinarith
  · rw [pow_succ]; field_simp
  · field_simp; ring

/-- The pointwise check of the barrier of (4.2) on `S̄_h`. -/
theorem thin_barrier_top {κ b δ H X s h : ℝ} (hκ : 0 < κ) (hs0 : 0 ≤ s) (hsH : s ≤ H)
    (hδ : 0 < δ) (hA : κ / 2 * X ≤ h / 4) (hB : b / 2 * H ^ 2 ≤ h / 4) (hC : δ * H = h / 4) :
    κ / 2 * X + (b - κ) / 2 * s ^ 2 + δ * s ≤ h := by
  have h1 : s ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ hs0 hsH 2
  have h2 : 0 ≤ κ / 2 * s ^ 2 := by positivity
  have h3 : b / 2 * s ^ 2 ≤ b / 2 * H ^ 2 ∨ b < 0 := by
    rcases le_or_gt 0 b with hb | hb
    · exact Or.inl (mul_le_mul_of_nonneg_left h1 (by linarith))
    · exact Or.inr hb
  have h4 : δ * s ≤ δ * H := mul_le_mul_of_nonneg_left hsH hδ.le
  rcases h3 with h3 | h3
  · nlinarith
  · have : b / 2 * s ^ 2 ≤ 0 := by nlinarith
    have : 0 ≤ b / 2 * H ^ 2 ∨ True := Or.inr trivial
    nlinarith

/-- The pointwise check of the barrier of (4.2) on `∂Ω ∩ S̄_h`. -/
theorem thin_barrier_bot {κ b δ H X s ρ μ u : ℝ} (hκ : 0 < κ) (hb : 0 ≤ b) (hs0 : 0 ≤ s)
    (hsH : s ≤ H) (hH : 0 < H) (hδ : 0 < δ) (hρ : 0 < ρ) (hB : b / 2 * H ^ 2 ≤ δ * H)
    (h2ρ : 2 * ρ * s ≤ X) (hcoef : κ / 2 + δ / ρ ≤ μ) (hX : 0 ≤ X) (hu : μ * X ≤ u) :
    κ / 2 * X + (b - κ) / 2 * s ^ 2 + δ * s ≤ u := by
  have hbδ : b / 2 * H ≤ δ := by
    have : b / 2 * H * H ≤ δ * H := by rw [mul_assoc, ← sq]; exact hB
    exact le_of_mul_le_mul_right this hH
  have h1 : b / 2 * s ^ 2 ≤ δ * s := by
    have e1 : s ^ 2 ≤ H * s := by nlinarith
    calc b / 2 * s ^ 2 ≤ b / 2 * (H * s) := mul_le_mul_of_nonneg_left e1 (by positivity)
      _ = b / 2 * H * s := by ring
      _ ≤ δ * s := mul_le_mul_of_nonneg_right hbδ hs0
  have h2 : 0 ≤ κ / 2 * s ^ 2 := by positivity
  have h3 : 2 * δ * s ≤ δ / ρ * X := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
    nlinarith
  have h4 : (κ / 2 + δ / ρ) * X ≤ μ * X := mul_le_mul_of_nonneg_right hcoef hX
  nlinarith

/-- **[S] (4.2)**, for the John centre `c` of `S̄_h` (`h = τ^{n+1}`): `c_n ≥ c₀ τⁿ = c₀ h^α`. -/
theorem SavinSetting.center_height [NeZero n] (hS : SavinSetting ρ μ lam Lam e Ω u) {τ : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hτA : τ * (1 / (4 * cC2 n ρ μ Lam) + 1 / (4 * (n + 1) * c42 n ρ μ Lam * ρ)) ≤ μ)
    {M : E ≃L[ℝ] E} {c : E}
    (hJ : JohnFrame (closure (secOpen Ω u (τ ^ (n + 1)))) (secOpen Ω u (τ ^ (n + 1))) M c) :
    c42 n ρ μ Lam * τ ^ n ≤ ⟪c, e⟫ := by
  by_contra hlt
  push Not at hlt
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hμ := hS.mu_pos
  have hρ := hS.rho_pos
  have hC₁ : 0 < c41 n ρ μ Lam := c41_pos hρ hμ Lam
  have hC₂ : 0 < cC2 n ρ μ Lam := cC2_pos hρ hμ Lam
  have hL₁ : 1 ≤ cL1 Lam := one_le_cL1 Lam
  have hc₀ : 0 < c42 n ρ μ Lam := c42_pos hρ hμ Lam
  have hc₀1 : c42 n ρ μ Lam ≤ 1 := c42_le_one n ρ μ Lam
  have hc₀P : c42 n ρ μ Lam ≤ 1 / (2 * cP n ρ μ Lam) := min_le_right _ _
  obtain ⟨hdetA, hA, hB, hC, hcoef⟩ := thin_barrier_algebra (n := n) hn1 hτ hC₂
    (by linarith : (0 : ℝ) < cL1 Lam) hc₀ hc₀1 hc₀P hρ
  set h := τ ^ (n + 1) with hh_def
  set C₁ := c41 n ρ μ Lam
  set C₂ := cC2 n ρ μ Lam
  set c₀ := c42 n ρ μ Lam
  set L₁ := cL1 Lam
  have hh : 0 < h := pow_pos hτ _
  have hτn : 0 < τ ^ n := pow_pos hτ _
  have hK0 : ∀ x ∈ closure (secOpen Ω u h), 0 ≤ ⟪x, e⟫ := fun x hx =>
    hS.inner_nonneg_of_mem_closure (hS.closure_secOpen_subset hx)
  have hw := hJ.width_le_inner_center hS.norm_e hK0
  set H := (n + 1) * c₀ * τ ^ n with hH
  have hH0 : 0 < H := by positivity
  have hxH : ∀ x ∈ closure (secOpen Ω u h), ⟪x, e⟫ ≤ H := by
    intro x hx
    have h1 := hJ.inner_le (e := e) hx
    have h2 : (n : ℝ) * JohnFrame.width M e ≤ n * ⟪c, e⟫ :=
      mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg n)
    have h3 : (n + 1 : ℝ) * ⟪c, e⟫ ≤ (n + 1) * (c₀ * τ ^ n) :=
      mul_le_mul_of_nonneg_left hlt.le (by positivity)
    rw [hH]
    linarith
  have hxn : ∀ x ∈ closure (secOpen Ω u h), ‖x‖ ^ 2 ≤ C₂ * τ ^ n := by
    intro x hx
    have h1 := hS.norm_sq_le_of_le (hS.closure_secOpen_subset hx)
      (hS.le_of_mem_closure_secOpen hx)
    have hhτ : h ≤ τ ^ n := by
      rw [hh_def, pow_succ]
      exact mul_le_of_le_one_right hτn.le hτ1
    have h2 : ⟪x, e⟫ ≤ (n + 1) * τ ^ n := by
      refine (hxH x hx).trans ?_
      rw [hH, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hτn.le hc₀1) (by positivity)
    have h3 : μ * ‖x‖ ^ 2 ≤ 2 * (1 + C₁ * (n + 1)) * τ ^ n := by
      have : C₁ * ⟪x, e⟫ ≤ C₁ * ((n + 1) * τ ^ n) := mul_le_mul_of_nonneg_left h2 hC₁.le
      linarith
    calc ‖x‖ ^ 2 = (μ * ‖x‖ ^ 2) / μ := by field_simp
      _ ≤ (2 * (1 + C₁ * (n + 1)) * τ ^ n) / μ := by gcongr
      _ = C₂ * τ ^ n := by simp only [C₂, cC2]; ring
  -- the barrier
  set κ := τ / (2 * C₂) with hκ_def
  have hκ : 0 < κ := by positivity
  set b := (2 * C₂) ^ (n - 1) * L₁ / τ ^ (n - 1) with hb_def
  have hb : 0 < b := by positivity
  have ht2 : Real.sqrt (b / κ) ^ 2 = b / κ := Real.sq_sqrt (by positivity)
  have ht0 : Real.sqrt (b / κ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  set L := axialEquiv e hS.norm_e (Real.sqrt (b / κ)) ht0 with hL_def
  set δ := τ / (4 * (n + 1) * c₀) with hδ_def
  have hδ : 0 < δ := by positivity
  have hwx : ∀ x, quadBarrier L κ (δ • e) 0 x =
      κ / 2 * ‖x‖ ^ 2 + (b - κ) / 2 * ⟪x, e⟫ ^ 2 + δ * ⟪x, e⟫ := by
    intro x
    rw [quadBarrier_def, hL_def, axialEquiv_apply, norm_sq_axial hS.norm_e, ht2,
      inner_smul_left, RCLike.conj_to_real, real_inner_comm x e]
    field_simp
    ring
  have hdet : Lam ≤ κ ^ n * (L : E →L[ℝ] E).det ^ 2 := by
    have hcoe : (L : E →L[ℝ] E) = axial e (Real.sqrt (b / κ)) := rfl
    rw [hcoe, det_axial hS.norm_e, ht2, hdetA]
    exact le_max_left _ _
  refine hS.false_of_barrier hh L hκ hδ hdet (fun x hx => ?_) (fun x hxf hx => ?_)
  · rw [hwx]
    have hA' : κ / 2 * ‖x‖ ^ 2 ≤ h / 4 :=
      (mul_le_mul_of_nonneg_left (hxn x hx) (by positivity)).trans hA.le
    exact thin_barrier_top hκ (hK0 x hx) (hxH x hx) hδ hA' hB hC
  · rw [hwx]
    exact thin_barrier_bot hκ hb.le (hK0 x hx) (hxH x hx) hH0 hδ hρ (by rw [hC]; exact hB)
      (hS.two_rho_inner_le hxf) (by rw [hcoef]; exact hτA) (sq_nonneg _) (hS.sep_lower x hxf)

/-! ### The sliding -/

/-- **[S] p. 11**: the sliding `ν` of the aligned John ellipsoid satisfies
`|ν|² c_n ≤ 2(1 + C₁) n² / μ` when `h ≤ c_n`. -/
theorem SavinSetting.slope_bound [NeZero n] (hS : SavinSetting ρ μ lam Lam e Ω u) {h : ℝ}
    (hh : 0 < h) {M : E ≃L[ℝ] E} {c : E}
    (hJ : JohnFrame (closure (secOpen Ω u h)) (secOpen Ω u h) M c) (hhc : h ≤ ⟪c, e⟫) :
    ‖JohnFrame.slope M e‖ ^ 2 * ⟪c, e⟫ ≤ 2 * (1 + c41 n ρ μ Lam) * n ^ 2 / μ := by
  set C₁ := c41 n ρ μ Lam
  have hμ := hS.mu_pos
  have hC₁ : 0 < C₁ := c41_pos hS.rho_pos hμ Lam
  set w := JohnFrame.width M e with hw_def
  set g := JohnFrame.dir M e
  have hw0 : 0 < w := JohnFrame.width_pos M hS.norm_e
  have hK0 : ∀ x ∈ closure (secOpen Ω u h), 0 ≤ ⟪x, e⟫ := fun x hx =>
    hS.inner_nonneg_of_mem_closure (hS.closure_secOpen_subset hx)
  have hwc := hJ.width_le_inner_center hS.norm_e hK0
  have hcw := hJ.inner_le_mul_width (e := e) (hS.zero_mem_closure_secOpen hh)
  have hg1 : ‖g‖ = 1 := JohnFrame.norm_dir M hS.norm_e
  have hMg : ⟪M g, e⟫ = w := JohnFrame.inner_map_dir M hS.norm_e
  have hp := hJ.closed_in g hg1.le
  have hm := hJ.closed_in (-g) (by rw [norm_neg, hg1])
  have b1 := hS.norm_sq_le_of_le (hS.closure_secOpen_subset hp) (hS.le_of_mem_closure_secOpen hp)
  have b2 := hS.norm_sq_le_of_le (hS.closure_secOpen_subset hm) (hS.le_of_mem_closure_secOpen hm)
  rw [map_neg, ← sub_eq_add_neg] at b2
  rw [inner_add_left, hMg] at b1
  rw [inner_sub_left, hMg] at b2
  have hpar : ‖c + M g‖ ^ 2 + ‖c - M g‖ ^ 2 = 2 * ‖c‖ ^ 2 + 2 * ‖M g‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have hMg2 : μ * ‖M g‖ ^ 2 ≤ 2 * (1 + C₁) * ⟪c, e⟫ := by
    have : 0 ≤ μ * ‖c‖ ^ 2 := by positivity
    nlinarith
  -- `|ν|² = |M g|²/w² - 1`
  have hν : ‖JohnFrame.slope M e‖ ^ 2 * w ^ 2 ≤ ‖M g‖ ^ 2 := by
    have hwν : w • JohnFrame.slope M e = M g - w • e := by
      rw [JohnFrame.slope, smul_sub, smul_smul, mul_inv_cancel₀ hw0.ne', one_smul]
    have e1 : ‖w • JohnFrame.slope M e‖ ^ 2 = ‖JohnFrame.slope M e‖ ^ 2 * w ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hw0.le]; ring
    have e2 : ‖M g - w • e‖ ^ 2 = ‖M g‖ ^ 2 - w ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, hMg, norm_smul, Real.norm_of_nonneg hw0.le,
        hS.norm_e]
      ring
    rw [← e1, hwν, e2]
    nlinarith
  have hcn : ⟪c, e⟫ ^ 2 ≤ n ^ 2 * w ^ 2 := by
    have h0 : 0 ≤ ⟪c, e⟫ := hw0.le.trans hwc
    have := pow_le_pow_left₀ h0 hcw 2
    rwa [mul_pow] at this
  have hcpos : 0 < ⟪c, e⟫ := hw0.trans_le hwc
  have key : ‖JohnFrame.slope M e‖ ^ 2 * ⟪c, e⟫ ^ 2 * μ ≤
      2 * (1 + C₁) * n ^ 2 * ⟪c, e⟫ := by
    have h1 : ‖JohnFrame.slope M e‖ ^ 2 * ⟪c, e⟫ ^ 2 ≤ n ^ 2 * ‖M g‖ ^ 2 := by
      have : ‖JohnFrame.slope M e‖ ^ 2 * ⟪c, e⟫ ^ 2 ≤
          ‖JohnFrame.slope M e‖ ^ 2 * (n ^ 2 * w ^ 2) :=
        mul_le_mul_of_nonneg_left hcn (sq_nonneg _)
      nlinarith
    have h2 : (n : ℝ) ^ 2 * (μ * ‖M g‖ ^ 2) ≤ n ^ 2 * (2 * (1 + C₁) * ⟪c, e⟫) :=
      mul_le_mul_of_nonneg_left hMg2 (by positivity)
    nlinarith
  rw [le_div_iff₀ hμ]
  have : ‖JohnFrame.slope M e‖ ^ 2 * ⟪c, e⟫ * μ * ⟪c, e⟫ ≤
      2 * (1 + C₁) * n ^ 2 * ⟪c, e⟫ := by nlinarith
  exact le_of_mul_le_mul_right this hcpos

/-! ### Boundary points of the section -/

/-- **[S] p. 11, part (iii)**: for `x ∈ ∂Ω` with `u x ≤ h` and `x̃' = S_ν x - x_n e`,
`|x̃'|² ≤ 2|x|²`, `|x|² ≤ 2|x̃'|²`, `x_n ≤ ρ⁻¹|x̃'|²` and `x_n ≤ ρ`, provided `h ≤ ρ²μ/16` and
`h |ν|² ≤ ρ²μ/16`. -/
theorem SavinSetting.frontier_est (hS : SavinSetting ρ μ lam Lam e Ω u) {ν : E}
    {h : ℝ} (hsmall : h ≤ ρ ^ 2 * μ / 16) (hνs : h * ‖ν‖ ^ 2 ≤ ρ ^ 2 * μ / 16) {x : E}
    (hx : x ∈ frontier Ω) (hux : u x ≤ h) :
    ‖slide e ν x - ⟪x, e⟫ • e‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 ∧
      ‖x‖ ^ 2 ≤ 2 * ‖slide e ν x - ⟪x, e⟫ • e‖ ^ 2 ∧
      ⟪x, e⟫ ≤ ρ⁻¹ * ‖slide e ν x - ⟪x, e⟫ • e‖ ^ 2 ∧ ⟪x, e⟫ ≤ ρ := by
  have hμ := hS.mu_pos
  have hρ := hS.rho_pos
  set s := ⟪x, e⟫ with hs_def
  have hs0 : 0 ≤ s := hS.inner_nonneg_of_mem_closure (frontier_subset_closure hx)
  have h2ρ := hS.two_rho_inner_le hx
  have hX : μ * ‖x‖ ^ 2 ≤ h := (hS.sep_lower x hx).trans hux
  set X := ‖x‖ with hX_def
  have hX0 : 0 ≤ X := norm_nonneg _
  -- `64 s² ≤ |x|²` and `64 s² |ν|² ≤ |x|²`
  have hsq : 4 * ρ ^ 2 * s ^ 2 ≤ X ^ 2 * X ^ 2 := by
    have := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * ρ * s) h2ρ 2
    nlinarith
  have hs8 : 64 * s ^ 2 ≤ X ^ 2 := by
    have h1 : X ^ 2 * (μ * X ^ 2) ≤ X ^ 2 * h := mul_le_mul_of_nonneg_left hX (sq_nonneg _)
    have h2 : 4 * ρ ^ 2 * μ * s ^ 2 ≤ X ^ 2 * h := by nlinarith
    have h3 : X ^ 2 * h ≤ X ^ 2 * (ρ ^ 2 * μ / 16) := mul_le_mul_of_nonneg_left hsmall (sq_nonneg _)
    have h4 : 0 < ρ ^ 2 * μ := by positivity
    nlinarith
  have hsν8 : 64 * (s ^ 2 * ‖ν‖ ^ 2) ≤ X ^ 2 := by
    have h1 : X ^ 2 * (μ * X ^ 2) * ‖ν‖ ^ 2 ≤ X ^ 2 * h * ‖ν‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX (sq_nonneg _)) (sq_nonneg _)
    have h2 : 4 * ρ ^ 2 * μ * (s ^ 2 * ‖ν‖ ^ 2) ≤ X ^ 2 * (h * ‖ν‖ ^ 2) := by
      have := mul_le_mul_of_nonneg_right hsq (mul_nonneg hμ.le (sq_nonneg ‖ν‖))
      nlinarith
    have h3 : X ^ 2 * (h * ‖ν‖ ^ 2) ≤ X ^ 2 * (ρ ^ 2 * μ / 16) :=
      mul_le_mul_of_nonneg_left hνs (sq_nonneg _)
    have h4 : 0 < ρ ^ 2 * μ := by positivity
    nlinarith
  have hs8' : 8 * s ≤ X := by
    have : (8 * s) ^ 2 ≤ X ^ 2 := by nlinarith
    exact (sq_le_sq₀ (by positivity) hX0).1 this
  have hsν : ‖s • ν‖ ≤ X / 8 := by
    rw [norm_smul, Real.norm_of_nonneg hs0]
    have : (8 * (s * ‖ν‖)) ^ 2 ≤ X ^ 2 := by nlinarith
    have := (sq_le_sq₀ (by positivity) hX0).1 this
    linarith
  -- `x' = x - s e`, `x̃' = x' - s ν`
  have hy : slide e ν x - s • e = (x - s • e) - s • ν := by
    rw [slide_apply, real_inner_comm x e, ← hs_def]; abel
  have hx' : ‖x - s • e‖ ≤ X := by
    have : ‖x - s • e‖ ^ 2 = X ^ 2 - s ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, hS.norm_e, Real.norm_of_nonneg hs0,
        ← hs_def]
      ring
    have : ‖x - s • e‖ ^ 2 ≤ X ^ 2 := by nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) hX0).1 this
  have hxle : X ≤ ‖x - s • e‖ + s := by
    have : x = (x - s • e) + s • e := by abel
    calc X = ‖(x - s • e) + s • e‖ := by rw [← this]
      _ ≤ ‖x - s • e‖ + ‖s • e‖ := norm_add_le _ _
      _ = ‖x - s • e‖ + s := by rw [norm_smul, hS.norm_e, Real.norm_of_nonneg hs0, mul_one]
  set Y := ‖slide e ν x - s • e‖ with hY_def
  have hY1 : Y ≤ X + X / 8 := by
    rw [hY_def, hy]
    exact (norm_sub_le _ _).trans (add_le_add hx' hsν)
  have hY2 : X ≤ Y + X / 4 := by
    have : ‖x - s • e‖ ≤ Y + ‖s • ν‖ := by
      have : x - s • e = (slide e ν x - s • e) + s • ν := by rw [hy]; abel
      rw [this]; exact norm_add_le _ _
    linarith
  have hY0 : 0 ≤ Y := norm_nonneg _
  refine ⟨by nlinarith, by nlinarith, ?_, ?_⟩
  · rw [inv_mul_eq_div, le_div_iff₀ hρ]
    nlinarith
  · have : 2 * ρ * s ≤ h / μ := by
      rw [le_div_iff₀ hμ]; nlinarith
    have : h / μ ≤ ρ ^ 2 / 16 := by
      rw [div_le_iff₀ hμ]; linarith
    nlinarith

/-- **[S] p. 12**: every `z ⊥ e` with `|z|² < μh/4` is `x̃'` for a point `x ∈ ∂Ω ∩ S_h`:
`S_ν x = z + x_n e`. Proved by following the line `z + t (e + ν)` from the interior ball down to
`∂Ω`, assuming `2h(2|ν|² + 1) ≤ ρ²`. -/
theorem SavinSetting.graph_domain (hS : SavinSetting ρ μ lam Lam e Ω u) {ν : E}
    (hν : ⟪e, ν⟫ = 0) {h : ℝ} (hsmall : 2 * h * (2 * ‖ν‖ ^ 2 + 1) ≤ ρ ^ 2) {z : E}
    (hz : ⟪z, e⟫ = 0) (hzh : ‖z‖ ^ 2 < μ * h / 4) :
    ∃ x ∈ frontier Ω, u x < h ∧ slide e ν x = z + ⟪x, e⟫ • e := by
  have hμ := hS.mu_pos
  have hμ1 := hS.mu_le_one
  have hρ := hS.rho_pos
  have hee := hS.inner_self_e
  set Z := ‖z‖ ^ 2 with hZ
  have hZ0 : 0 ≤ Z := sq_nonneg _
  have hh : 0 < h := by
    by_contra h0; push Not at h0
    have : μ * h / 4 ≤ 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos hμ.le h0 (a := μ) (b := h); linarith
    linarith
  have hZh : Z ≤ h := by nlinarith
  have hZρ : 2 * Z * (2 * ‖ν‖ ^ 2 + 1) ≤ ρ ^ 2 := by
    have : 0 ≤ 2 * ‖ν‖ ^ 2 + 1 := by positivity
    nlinarith
  set T := 2 * Z / ρ with hT
  have hT0 : 0 ≤ T := by positivity
  have hTρ : T ≤ ρ := by
    rw [hT, div_le_iff₀ hρ]
    have : 0 ≤ Z * ‖ν‖ ^ 2 := by positivity
    nlinarith
  have hT2 : T ^ 2 * (2 * ‖ν‖ ^ 2 + 1) ≤ 2 * Z := by
    rw [hT, div_pow]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : 2 * Z * (2 * ‖ν‖ ^ 2 + 1) * (2 * Z) ≤ ρ ^ 2 * (2 * Z) :=
      mul_le_mul_of_nonneg_right hZρ (by positivity)
    nlinarith
  set d := e + ν with hd
  have hde : ⟪d, e⟫ = 1 := by rw [hd, inner_add_left, hee, real_inner_comm, hν, add_zero]
  have hline : ∀ t : ℝ, ⟪z + t • d, e⟫ = t := fun t => by
    rw [inner_add_left, hz, inner_smul_left, hde, RCLike.conj_to_real]; ring
  have hperp : ∀ t : ℝ, ⟪z + t • ν, e⟫ = 0 := fun t => by
    rw [inner_add_left, hz, inner_smul_left, real_inner_comm, hν]; simp
  have hsplit : ∀ t : ℝ, z + t • d = (z + t • ν) + t • e := fun t => by
    rw [hd, smul_add]; abel
  have hnorm2 : ∀ t : ℝ, ‖z + t • ν‖ ^ 2 ≤ 2 * Z + 2 * t ^ 2 * ‖ν‖ ^ 2 := fun t => by
    have h1 := norm_add_sq_real z (t • ν)
    have h2 := norm_sub_sq_real z (t • ν)
    have h3 : 0 ≤ ‖z - t • ν‖ ^ 2 := sq_nonneg _
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1 h2
    nlinarith
  -- the point `z + T d` lies in the closed interior ball
  have hq : z + T • d ∈ closure Ω := by
    have hball : z + T • d ∈ closedBall (ρ • e) ρ := by
      rw [mem_closedBall, dist_eq_norm]
      have e1 : z + T • d - ρ • e = (z + T • ν) + (T - ρ) • e := by
        rw [hsplit, sub_smul]; abel
      have e2 : ‖z + T • d - ρ • e‖ ^ 2 = ‖z + T • ν‖ ^ 2 + (T - ρ) ^ 2 := by
        rw [e1, norm_add_sq_real, inner_smul_right, hperp, norm_smul, hS.norm_e,
          Real.norm_eq_abs, mul_one, sq_abs]
        ring
      have e3 : ‖z + T • d - ρ • e‖ ^ 2 ≤ ρ ^ 2 := by
        rw [e2]
        have := hnorm2 T
        have hTρ' : T * ρ = 2 * Z := by rw [hT]; field_simp
        nlinarith
      exact (sq_le_sq₀ (norm_nonneg _) hρ.le).1 e3
    rw [← closure_ball _ hρ.ne'] at hball
    exact closure_mono hS.ball_subset hball
  obtain ⟨t, ⟨ht0, htT⟩, hb⟩ := hS.exists_frontier_on_line hz hT0 hq
  refine ⟨z + t • d, hb, ?_, ?_⟩
  · have hbn : ⟪z + t • d, e⟫ ≤ ρ := by rw [hline]; linarith
    have hup := hS.sep_upper _ hb hbn
    have hnb : ‖z + t • d‖ ^ 2 ≤ 4 * Z := by
      rw [hsplit, norm_add_sq_real, inner_smul_right, hperp, norm_smul, hS.norm_e,
        Real.norm_eq_abs, mul_one, sq_abs]
      have h1 := hnorm2 t
      have h2 : t ^ 2 * (2 * ‖ν‖ ^ 2 + 1) ≤ T ^ 2 * (2 * ‖ν‖ ^ 2 + 1) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht0 htT 2) (by positivity)
      nlinarith
    calc u (z + t • d) ≤ μ⁻¹ * ‖z + t • d‖ ^ 2 := hup
      _ ≤ μ⁻¹ * (4 * Z) := mul_le_mul_of_nonneg_left hnb (inv_nonneg.2 hμ.le)
      _ < h := by
        rw [inv_mul_lt_iff₀ hμ]; linarith
  · rw [hline, slide_apply, real_inner_comm (z + t • d) e, hline, hd, smul_add]
    abel

end MongeAmpere.BoundaryLocalization

end
