/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.AlignedEllipsoidBounds
public import MongeAmpere.Boundary.Viscosity.SectionVolumeUpperBound

/-!
# Savin's Proposition 4.1: localization of boundary sections

Source: O. Savin, *Pointwise C^{2,α} estimates at the boundary for the Monge–Ampère equation*,
JAMS 26 (2013), arXiv 1101.5436, Proposition 4.1 (p. 10–12).

Under the hypotheses (3.1)–(3.4) of [S] (`SavinSetting`), for every `h ≤ c` there is a sliding
`A_h x = x - x_n ν` along `e^⊥`, with `|ν|² ≤ C h^{-α}` (`α = n/(n+1)`), and a linear map `D`
preserving `e^⊥` and `ℝe` (the *aligned John ellipsoid* of `S_h`) such that

* `z₀ + D B₁ ⊆ A_h S_h ⊆ z₀ + n D B̄₁` (in place of `S_h ~ D B₁` up to the centre of mass);
* `D e = m e` with `m ≥ C⁻¹ h^α` (Savin's (4.2), `d_n ≥ c h^α`);
* `μ h |D⁻¹ y|² ≤ 32 n² |y|²` on `e^⊥` (Savin's `dᵢ ≥ c h^{1/2}`);
* `k₀ h^{n/2} ≤ |det D|, |S_h| ≤ k₀⁻¹ h^{n/2}` (Savin's (ii));
* on `∂Ω ∩ S̄_h` the coordinates `x̃' = A_h x - x_n e` satisfy `|x̃'|² ~ |x|²`, `x_n ≤ ρ⁻¹|x̃'|²`
  and `μ/2 |x̃'|² ≤ u ≤ 2μ⁻¹ |x̃'|²`, and every `|x̃'|² < μh/4` occurs (Savin's (iii)).

## Main results

* `SectionFrame`: the conclusion, for one `h`.
* `SavinSetting.exists_sectionFrame_tau`: the conclusion for `h = τ^{n+1}`, `0 < τ ≤ τ₀`.
* `exists_sectionFrame`: **[S] Proposition 4.1**: `∃ k₀ > 0, ∀ ρ > 0, ∃ C c > 0, ∀ (e, Ω, u)`
  satisfying `SavinSetting ρ μ λ Λ`, `∀ h ∈ (0, c]`, the data exist. `k₀` depends only on
  `n, μ, λ, Λ`.
-/

public section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryLocalization

open MongeAmpere

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-! ### Constants -/

/-- `C₃ = 2(1 + C₁) n²/μ`: `|ν|² c_n ≤ C₃`. -/
@[expose] noncomputable def cC3 (n : ℕ) (ρ μ Lam : ℝ) : ℝ := 2 * (1 + c41 n ρ μ Lam) * n ^ 2 / μ

/-- The smallness threshold for `s = τ/c₀`. -/
@[expose] noncomputable def tauS (n : ℕ) (ρ μ Lam : ℝ) : ℝ :=
  min 1 (min (μ / (1 / (4 * cC2 n ρ μ Lam) + 1 / (4 * ρ)))
    (min (ρ ^ 2 * μ / (16 * (cC3 n ρ μ Lam + 1)))
      (min (ρ ^ 2 / (4 * cC3 n ρ μ Lam + 2))
        (min (μ * ρ / (c2 n μ * n ^ 2 * (n + 1) + 1)) (μ * ρ)))))

/-- The threshold `τ₀ = c₀ s₀` for `τ = h^{1/(n+1)}`. -/
@[expose] noncomputable def tau0 (n : ℕ) (ρ μ Lam : ℝ) : ℝ := c42 n ρ μ Lam * tauS n ρ μ Lam

/-- The constant `C` of Proposition 4.1 (depends on `n, ρ, μ, Λ`). -/
@[expose] noncomputable def C41 (n : ℕ) (ρ μ Lam : ℝ) : ℝ :=
  max (cC3 n ρ μ Lam / c42 n ρ μ Lam) (n / c42 n ρ μ Lam)

/-- The constant `k₀` of Proposition 4.1 (depends only on `n, μ, λ, Λ`). -/
@[expose] noncomputable def k41 (n : ℕ) (μ lam Lam : ℝ) : ℝ :=
  min (min (Real.sqrt (c2 n μ ^ n / cL1 Lam))
      (Real.sqrt (c2 n μ ^ n / cL1 Lam) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal))
    (min ((volume (ball (0 : EuclideanSpace ℝ
    (Fin n)) 1)).toReal / BoundaryViscosity.volUpperConst n lam)
      (1 / BoundaryViscosity.volUpperConst n lam))

theorem cC3_pos {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (Lam : ℝ) (hn : (1 : ℝ) ≤ n) :
    0 < cC3 n ρ μ Lam := by
  have := c41_pos (n := n) hρ hμ Lam
  unfold cC3; positivity

theorem c2_pos {μ : ℝ} (hμ : 0 < μ) (hn : (1 : ℝ) ≤ n) : 0 < c2 n μ := by
  unfold c2; positivity

theorem tauS_pos {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (Lam : ℝ) (hn : (1 : ℝ) ≤ n) :
    0 < tauS n ρ μ Lam := by
  have := cC2_pos (n := n) hρ hμ Lam
  have := cC3_pos (n := n) hρ hμ Lam hn
  have := c2_pos (n := n) hμ hn
  unfold tauS
  refine lt_min one_pos (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))

theorem tauS_spec {ρ μ Lam s : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (hn : (1 : ℝ) ≤ n) (_hs : 0 ≤ s)
    (hsS : s ≤ tauS n ρ μ Lam) :
    s ≤ 1 ∧ s * (1 / (4 * cC2 n ρ μ Lam) + 1 / (4 * ρ)) ≤ μ ∧
      16 * (s * (cC3 n ρ μ Lam + 1)) ≤ ρ ^ 2 * μ ∧ s * (4 * cC3 n ρ μ Lam + 2) ≤ ρ ^ 2 ∧
      s * (c2 n μ * n ^ 2 * (n + 1) + 1) ≤ μ * ρ ∧ s ≤ μ * ρ := by
  have := cC2_pos (n := n) hρ hμ Lam
  have := cC3_pos (n := n) hρ hμ Lam hn
  have := c2_pos (n := n) hμ hn
  unfold tauS at hsS
  have h1 := hsS.trans (min_le_left _ _)
  have h2 := (hsS.trans (min_le_right _ _)).trans (min_le_left _ _)
  have h3 := ((hsS.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have h4 := (((hsS.trans (min_le_right _ _)).trans (min_le_right _ _)).trans
    (min_le_right _ _)).trans (min_le_left _ _)
  have h5 := ((((hsS.trans (min_le_right _ _)).trans (min_le_right _ _)).trans
    (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have h6 := ((((hsS.trans (min_le_right _ _)).trans (min_le_right _ _)).trans
    (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨h1, ?_, ?_, ?_, ?_, h6⟩
  · rwa [le_div_iff₀ (by positivity)] at h2
  · rw [le_div_iff₀ (by positivity)] at h3; linarith
  · rwa [le_div_iff₀ (by positivity)] at h4
  · rwa [le_div_iff₀ (by positivity)] at h5

theorem vol_ball_pos : 0 < (volume (ball (0 : E) 1)).toReal :=
  ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

theorem k41_pos [NeZero n] {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (Lam : ℝ) :
    0 < k41 n μ lam Lam := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have := c2_pos (n := n) hμ hn
  have := one_le_cL1 Lam
  have hv := vol_ball_pos (n := n)
  have hU := BoundaryViscosity.volUpperConst_pos (n := n) hlam
  have ha : 0 < Real.sqrt (c2 n μ ^ n / cL1 Lam) := Real.sqrt_pos.2 (by positivity)
  unfold k41
  exact lt_min (lt_min ha (by positivity)) (lt_min (by positivity) (by positivity))

/-! ### The conclusion -/

/-- The conclusion of **[S] Proposition 4.1** at the height `h`, with the sliding `A_h = S_ν`,
the aligned John map `D` (`D e = m e`, `D(e^⊥) ⊆ e^⊥`) and the centre `z₀ = A_h c`. -/
structure SectionFrame (ρ μ k₀ C h : ℝ) (e : E) (Ω : Set E) (u : E → ℝ) (ν : E)
    (D : E ≃L[ℝ] E) (m : ℝ) (z₀ : E) : Prop where
  inner_nu : ⟪e, ν⟫ = 0
  norm_nu : ‖ν‖ ^ 2 * h ^ ((n : ℝ) / (n + 1)) ≤ C
  m_pos : 0 < m
  map_e : D e = m • e
  map_perp : ∀ y, ⟪y, e⟫ = 0 → ⟪D y, e⟫ = 0
  m_lower : C⁻¹ * h ^ ((n : ℝ) / (n + 1)) ≤ m
  center : C⁻¹ * h ^ ((n : ℝ) / (n + 1)) ≤ ⟪z₀, e⟫
  incl_in : ∀ y : E, ‖y‖ < 1 → ∃ x ∈ secOpen Ω u h, slide e ν x = z₀ + D y
  incl_out : ∀ x ∈ sec Ω u h, ∃ y : E, ‖y‖ ≤ n ∧ slide e ν x = z₀ + D y
  symm_perp : ∀ y : E, ⟪y, e⟫ = 0 → μ * h * ‖D.symm y‖ ^ 2 ≤ 32 * n ^ 2 * ‖y‖ ^ 2
  det_lower : k₀ * h ^ ((n : ℝ) / 2) ≤ |(D : E →L[ℝ] E).det|
  det_upper : |(D : E →L[ℝ] E).det| ≤ k₀⁻¹ * h ^ ((n : ℝ) / 2)
  vol_lower : ENNReal.ofReal (k₀ * h ^ ((n : ℝ) / 2)) ≤ volume (sec Ω u h)
  vol_upper : volume (sec Ω u h) ≤ ENNReal.ofReal (k₀⁻¹ * h ^ ((n : ℝ) / 2))
  frontier_est : ∀ x ∈ frontier Ω, u x ≤ h →
    ‖slide e ν x - ⟪x, e⟫ • e‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ 2 * ‖slide e ν x - ⟪x, e⟫ • e‖ ^ 2 ∧
      ⟪x, e⟫ ≤ ρ⁻¹ * ‖slide e ν x - ⟪x, e⟫ • e‖ ^ 2 ∧ ⟪x, e⟫ ≤ ρ ∧
      μ / 2 * ‖slide e ν x - ⟪x, e⟫ • e‖ ^ 2 ≤ u x ∧
      u x ≤ 2 * μ⁻¹ * ‖slide e ν x - ⟪x, e⟫ • e‖ ^ 2
  graph : ∀ z : E, ⟪z, e⟫ = 0 → ‖z‖ ^ 2 < μ * h / 4 →
    ∃ x ∈ frontier Ω, u x < h ∧ slide e ν x = z + ⟪x, e⟫ • e

variable {ρ μ lam Lam : ℝ} {e : EuclideanSpace ℝ (Fin n)}
  {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}

theorem rpow_alpha {τ : ℝ} (hτ : 0 ≤ τ) : (τ ^ (n + 1)) ^ ((n : ℝ) / (n + 1)) = τ ^ n := by
  rw [← Real.rpow_natCast τ (n + 1), ← Real.rpow_mul hτ]
  have : ((n + 1 : ℕ) : ℝ) * ((n : ℝ) / (n + 1)) = (n : ℕ) := by push_cast; field_simp
  rw [this, Real.rpow_natCast]

theorem rpow_half_sq {h : ℝ} (hh : 0 ≤ h) : (h ^ ((n : ℝ) / 2)) ^ 2 = h ^ n := by
  rw [← Real.rpow_natCast (h ^ ((n : ℝ) / 2)) 2, ← Real.rpow_mul hh]
  have : (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = (n : ℕ) := by push_cast; ring
  rw [this, Real.rpow_natCast]

/-! ### The proposition -/

/-- **[S] Proposition 4.1** at `h = τ^{n+1}` (so `h^α = τⁿ`), for `0 < τ ≤ τ₀`. -/
theorem SavinSetting.exists_sectionFrame_tau [NeZero n] (hS : SavinSetting ρ μ lam Lam e Ω u)
    (hlam : 0 < lam) {τ : ℝ} (hτ : 0 < τ) (hτ0 : τ ≤ tau0 n ρ μ Lam) :
    ∃ (ν : E) (D : E ≃L[ℝ] E) (m : ℝ) (z₀ : E),
      SectionFrame ρ μ (k41 n μ lam Lam) (C41 n ρ μ Lam) (τ ^ (n + 1)) e Ω u ν D m z₀ := by
  have he := hS.norm_e
  have hμ := hS.mu_pos
  have hρ := hS.rho_pos
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hc₀ : 0 < c42 n ρ μ Lam := c42_pos hρ hμ Lam
  have hc₀1 : c42 n ρ μ Lam ≤ 1 := c42_le_one n ρ μ Lam
  have hC₂ := cC2_pos (n := n) hρ hμ Lam
  have hC₃ := cC3_pos (n := n) hρ hμ Lam hn
  set c₀ := c42 n ρ μ Lam with hc₀_def
  set C₂ := cC2 n ρ μ Lam
  set C₃ := cC3 n ρ μ Lam with hC₃_def
  set s := τ / c₀ with hs_def
  have hs0 : 0 ≤ s := by positivity
  have hτs : τ = c₀ * s := by rw [hs_def]; field_simp
  have hsS : s ≤ tauS n ρ μ Lam := by
    rw [hs_def, div_le_iff₀ hc₀, mul_comm]; exact hτ0
  obtain ⟨s1, s2, s4, s5, s6, s7⟩ := tauS_spec hρ hμ hn hs0 hsS
  have hτsle : τ ≤ s := by rw [hτs]; exact mul_le_of_le_one_left hs0 hc₀1
  have hτ1 : τ ≤ 1 := hτsle.trans s1
  set h := τ ^ (n + 1) with hh_def
  have hh : 0 < h := pow_pos hτ _
  have hτn : 0 < τ ^ n := pow_pos hτ _
  have hhτ : h = τ * τ ^ n := by rw [hh_def, pow_succ, mul_comm]
  have hhle : h ≤ τ := by rw [hhτ]; exact mul_le_of_le_one_right hτ.le (pow_le_one₀ hτ.le hτ1)
  have hτA : τ * (1 / (4 * C₂) + 1 / (4 * (n + 1) * c₀ * ρ)) ≤ μ := by
    have h1 : τ * (1 / (4 * C₂)) ≤ s * (1 / (4 * C₂)) :=
      mul_le_mul_of_nonneg_right hτsle (by positivity)
    have h2 : τ * (1 / (4 * (n + 1) * c₀ * ρ)) ≤ s * (1 / (4 * ρ)) := by
      rw [hτs]
      have : c₀ * s * (1 / (4 * (n + 1) * c₀ * ρ)) = s * (1 / (4 * ρ)) / (n + 1) := by
        field_simp
      rw [this]
      exact div_le_self (by positivity) (by linarith)
    nlinarith
  obtain ⟨M, c, hJ⟩ := hS.exists_johnFrame hh
  set cn := ⟪c, e⟫ with hcn_def
  have hcn : c₀ * τ ^ n ≤ cn := hS.center_height hτ hτ1 hτA hJ
  have hhs : h ≤ s * cn := by
    rw [hhτ]
    calc τ * τ ^ n = c₀ * s * τ ^ n := congrArg (· * τ ^ n) hτs
      _ = s * (c₀ * τ ^ n) := by ring
      _ ≤ s * cn := mul_le_mul_of_nonneg_left hcn hs0
  have hcnh : h ≤ cn := by
    have : 0 ≤ cn := (by positivity : (0 : ℝ) ≤ c₀ * τ ^ n).trans hcn
    exact hhs.trans (mul_le_of_le_one_left this s1)
  have hν : ‖JohnFrame.slope M e‖ ^ 2 * cn ≤ C₃ := hS.slope_bound hh hJ hcnh
  set ν := JohnFrame.slope M e with hν_def
  have hνh : h * ‖ν‖ ^ 2 ≤ s * C₃ := by
    calc h * ‖ν‖ ^ 2 ≤ s * cn * ‖ν‖ ^ 2 := mul_le_mul_of_nonneg_right hhs (sq_nonneg _)
      _ = s * (‖ν‖ ^ 2 * cn) := by ring
      _ ≤ s * C₃ := mul_le_mul_of_nonneg_left hν hs0
  have hsmall : h ≤ ρ ^ 2 * μ / 16 := by
    have : 16 * s ≤ 16 * (s * (C₃ + 1)) := by nlinarith
    linarith
  have hνs : h * ‖ν‖ ^ 2 ≤ ρ ^ 2 * μ / 16 := by
    have : 16 * (s * C₃) ≤ 16 * (s * (C₃ + 1)) := by nlinarith
    linarith
  have hgd : 2 * h * (2 * ‖ν‖ ^ 2 + 1) ≤ ρ ^ 2 := by
    have : 2 * h * (2 * ‖ν‖ ^ 2 + 1) = 4 * (h * ‖ν‖ ^ 2) + 2 * h := by ring
    rw [this]
    have : s * (4 * C₃ + 2) = 4 * (s * C₃) + 2 * s := by ring
    linarith
  obtain ⟨R, hR⟩ := JohnFrame.exists_rot M he
  set D := JohnFrame.alignedMap M he R with hD_def
  set w := JohnFrame.width M e with hw_def
  have hw : 0 < w := JohnFrame.width_pos M he
  have hK0 : ∀ x ∈ closure (secOpen Ω u h), 0 ≤ ⟪x, e⟫ := fun x hx =>
    hS.inner_nonneg_of_mem_closure (hS.closure_secOpen_subset hx)
  have hcw : cn ≤ n * w := hJ.inner_le_mul_width (hS.zero_mem_closure_secOpen hh)
  have hsym : ∀ y : E, ⟪y, e⟫ = 0 → μ * h * ‖D.symm y‖ ^ 2 ≤ 32 * n ^ 2 * ‖y‖ ^ 2 :=
    fun y hy => hS.symm_bound hh hJ hR hgd hy
  have hs6 : s * (c2 n μ * n ^ 2 * (n + 1)) ≤ μ * ρ := by linarith
  have hdetL := hS.det_lower_bound hh hJ hR hsmall hνs hsym hs0 hhs hs6 s7
  have hdetD : |(D : E →L[ℝ] E).det| = |(M : E →L[ℝ] E).det| :=
    JohnFrame.abs_det_alignedMap M he R
  -- constants
  have hC41 : n / c₀ ≤ C41 n ρ μ Lam := le_max_right _ _
  have hC41' : C₃ / c₀ ≤ C41 n ρ μ Lam := le_max_left _ _
  have hC41p : 0 < C41 n ρ μ Lam := lt_of_lt_of_le (by positivity) hC41
  have hCinv : (C41 n ρ μ Lam)⁻¹ ≤ c₀ / n := by
    rw [inv_le_comm₀ hC41p (by positivity), inv_div]; exact hC41
  have hα := rpow_alpha (n := n) hτ.le
  set k₀ := k41 n μ lam Lam with hk₀_def
  have hk₀ : 0 < k₀ := k41_pos hμ hlam Lam
  set a := Real.sqrt (c2 n μ ^ n / cL1 Lam) with ha_def
  set vB := (volume (ball (0 : E) 1)).toReal with hvB_def
  set VU := BoundaryViscosity.volUpperConst n lam with hVU_def
  have hvB : 0 < vB := vol_ball_pos
  have hVU : 0 < VU := BoundaryViscosity.volUpperConst_pos hlam
  have hka : k₀ ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hkav : k₀ ≤ a * vB := (min_le_left _ _).trans (min_le_right _ _)
  have hkvU : k₀ ≤ vB / VU := (min_le_right _ _).trans (min_le_left _ _)
  have hkU : k₀ ≤ 1 / VU := (min_le_right _ _).trans (min_le_right _ _)
  set H := h ^ ((n : ℝ) / 2) with hH_def
  have hH : 0 < H := Real.rpow_pos_of_pos hh _
  have hH2 : H ^ 2 = h ^ n := rpow_half_sq hh.le
  -- the determinant
  have hdetlow : a * H ≤ |(M : E →L[ℝ] E).det| := by
    have hL : (0 : ℝ) < cL1 Lam := lt_of_lt_of_le one_pos (one_le_cL1 Lam)
    have h1 : (a * H) ^ 2 ≤ |(M : E →L[ℝ] E).det| ^ 2 := by
      rw [mul_pow, hH2, ha_def, Real.sq_sqrt (by have := c2_pos (n := n) hμ hn; positivity),
        sq_abs, div_mul_eq_mul_div, div_le_iff₀ hL, ← mul_pow, mul_comm _ (cL1 Lam)]
      exact hdetL
    exact (pow_le_pow_iff_left₀ (by positivity) (abs_nonneg _) two_ne_zero).1 h1
  have hvolS := hJ.volume_le
  have hsub : secOpen Ω u h ⊆ sec Ω u h := secOpen_subset_sec
  have hvolU : volume (sec Ω u h) ≤ ENNReal.ofReal (VU * H) :=
    BoundaryViscosity.volume_section_le_rpow hS.isOpen hS.convex hS.isBounded
      (hS.convexOn.subset subset_closure hS.convex) hlam hS.detGE
      (fun x hx => hS.nonneg x (subset_closure hx)) (fun x hx => hx.1) (fun x hx => hx.1.2)
  have hball : volume (ball (0 : E) 1) = ENNReal.ofReal vB :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hdetvol : ENNReal.ofReal (|(M : E →L[ℝ] E).det| * vB) ≤ volume (sec Ω u h) := by
    rw [ENNReal.ofReal_mul (abs_nonneg _), ← hball]
    exact hvolS.trans (measure_mono hsub)
  have hdetup : |(M : E →L[ℝ] E).det| * vB ≤ VU * H :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hdetvol.trans hvolU)
  have hVUk : VU ≤ k₀⁻¹ := by
    rw [le_inv_comm₀ hVU hk₀, ← one_div]; exact hkU
  have hVUvk : VU / vB ≤ k₀⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hk₀, inv_div]; exact hkvU
  refine ⟨ν, D, w, slide e ν c, ⟨JohnFrame.inner_slope M he, ?_, hw,
    JohnFrame.alignedMap_e M he hR, fun y hy => JohnFrame.inner_alignedMap M he hR hy, ?_, ?_,
    fun y hy => hJ.alignedMap_in he R hy,
    fun x hx => hJ.alignedMap_out he R (hS.sec_subset_closure hx), hsym, ?_, ?_, ?_, ?_, ?_,
    fun z hz hzh => hS.graph_domain (JohnFrame.inner_slope M he) hgd hz hzh⟩⟩
  · -- `|ν|² h^α ≤ C`
    rw [hα]
    refine le_trans ?_ hC41'
    rw [le_div_iff₀ hc₀]
    calc ‖ν‖ ^ 2 * τ ^ n * c₀ = ‖ν‖ ^ 2 * (c₀ * τ ^ n) := by ring
      _ ≤ ‖ν‖ ^ 2 * cn := mul_le_mul_of_nonneg_left hcn (sq_nonneg _)
      _ ≤ C₃ := hν
  · -- `m ≥ C⁻¹ h^α`
    rw [hα]
    calc (C41 n ρ μ Lam)⁻¹ * τ ^ n ≤ c₀ / n * τ ^ n := mul_le_mul_of_nonneg_right hCinv hτn.le
      _ = (c₀ * τ ^ n) / n := by ring
      _ ≤ cn / n := by gcongr
      _ ≤ w := by rw [div_le_iff₀ (by positivity), mul_comm]; exact hcw
  · -- the centre
    rw [hα, inner_slide (JohnFrame.inner_slope M he)]
    calc (C41 n ρ μ Lam)⁻¹ * τ ^ n ≤ c₀ / n * τ ^ n := mul_le_mul_of_nonneg_right hCinv hτn.le
      _ ≤ c₀ * τ ^ n := by
          gcongr; exact div_le_self hc₀.le hn
      _ ≤ cn := hcn
  · -- `det` lower
    rw [hdetD]; exact (mul_le_mul_of_nonneg_right hka hH.le).trans hdetlow
  · -- `det` upper
    rw [hdetD]
    have : |(M : E →L[ℝ] E).det| ≤ VU / vB * H := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hvB]; exact hdetup
    exact this.trans (mul_le_mul_of_nonneg_right hVUvk hH.le)
  · -- volume lower
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hdetvol
    calc k₀ * H ≤ a * vB * H := mul_le_mul_of_nonneg_right hkav hH.le
      _ = vB * (a * H) := by ring
      _ ≤ vB * |(M : E →L[ℝ] E).det| := mul_le_mul_of_nonneg_left hdetlow hvB.le
      _ = |(M : E →L[ℝ] E).det| * vB := by ring
  · -- volume upper
    exact hvolU.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hVUk hH.le))
  · -- the boundary
    intro x hx hux
    obtain ⟨f1, f2, f3, f4⟩ := hS.frontier_est hsmall hνs hx hux
    have hsep := hS.sep_lower x hx
    have hup := hS.sep_upper x hx f4
    refine ⟨f1, f2, f3, f4, ?_, ?_⟩
    · calc μ / 2 * ‖slide e ν x - ⟪x, e⟫ • e‖ ^ 2 ≤ μ / 2 * (2 * ‖x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left f1 (by positivity)
        _ = μ * ‖x‖ ^ 2 := by ring
        _ ≤ u x := hsep
    · calc u x ≤ μ⁻¹ * ‖x‖ ^ 2 := hup
        _ ≤ μ⁻¹ * (2 * ‖slide e ν x - ⟪x, e⟫ • e‖ ^ 2) :=
          mul_le_mul_of_nonneg_left f2 (inv_nonneg.2 hμ.le)
        _ = 2 * μ⁻¹ * ‖slide e ν x - ⟪x, e⟫ • e‖ ^ 2 := by ring

/-- **[S] Proposition 4.1** (localization of boundary sections). Given `0 < μ` and `0 < λ` there is
`k₀ > 0` (depending on `n, μ, λ, Λ`) such that for every `ρ > 0` there are `C, c > 0` with: for
every `(e, Ω, u)` satisfying the hypotheses (3.1)–(3.4) (`SavinSetting ρ μ λ Λ e Ω u`) and every
`0 < h ≤ c`, the sliding `ν`, the aligned John map `D`, `m` and `z₀` of `SectionFrame` exist. -/
theorem exists_sectionFrame [NeZero n] {μ lam Lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    ∃ k₀ > 0, ∀ ρ > 0, ∃ C > 0, ∃ c > 0, ∀ (e : E) (Ω : Set E) (u : E → ℝ),
      SavinSetting ρ μ lam Lam e Ω u → ∀ h : ℝ, 0 < h → h ≤ c →
        ∃ (ν : E) (D : E ≃L[ℝ] E) (m : ℝ) (z₀ : E), SectionFrame ρ μ k₀ C h e Ω u ν D m z₀ := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  refine ⟨k41 n μ lam Lam, k41_pos hμ hlam Lam, fun ρ hρ => ?_⟩
  have hc₀ := c42_pos (n := n) hρ hμ Lam
  have ht0 : 0 < tau0 n ρ μ Lam := mul_pos hc₀ (tauS_pos hρ hμ Lam hn)
  have hC : 0 < C41 n ρ μ Lam :=
    lt_of_lt_of_le (by positivity) (le_max_right _ (n / c42 n ρ μ Lam))
  refine ⟨C41 n ρ μ Lam, hC, tau0 n ρ μ Lam ^ (n + 1), pow_pos ht0 _,
    fun e Ω u hS h hh hhc => ?_⟩
  have hn1 : n + 1 ≠ 0 := Nat.succ_ne_zero n
  set τ := h ^ (((n + 1 : ℕ) : ℝ)⁻¹) with hτ_def
  have hτ : 0 < τ := Real.rpow_pos_of_pos hh _
  have hτh : τ ^ (n + 1) = h := Real.rpow_inv_natCast_pow hh.le hn1
  have hτ0 : τ ≤ tau0 n ρ μ Lam := by
    have := Real.rpow_le_rpow hh.le hhc (inv_nonneg.2 (Nat.cast_nonneg (n + 1)))
    rwa [Real.pow_rpow_inv_natCast ht0.le hn1] at this
  have := hS.exists_sectionFrame_tau hlam hτ hτ0
  rwa [hτh] at this

end MongeAmpere.BoundaryLocalization

end
