/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.OuterEllipsoidInclusion

/-!
# Savin's Theorem 3.1: the inner inclusion `k E_h ∩ Ω̄ ⊆ S_h`

Source: Savin, arXiv 1101.5436, Theorem 3.1.

For `x ∈ Ω̄` with `|A_h x| ≤ k √h`, take `P ∈ S_h` with `P_n ≥ c₁ √h / 2` (Lemma 4.2) and follow
the ray from `P` through `x` to the last point `Y` of `Ω̄`. Then `Y ∈ ∂Ω` and `|A_h Y| ≤ k L √h`.
The vertical line through `Y` (direction `A_h⁻¹ e = e + ν`) meets `∂Ω` only once below
height `T = 2kL√h`, because `x̃' + T(e + ν) ∈ B_ρ(ρe)` when `T (2|ν|² + 1) < ρ`; this is where
`|ν_h| ≤ C |log h|` is used (the bound `|ν|² ≤ C h^{-α}` of Prop 4.1 is too weak). So `Y` is
the graph point of Prop 4.1, `u(Y) ≤ 2μ⁻¹ |x̃'|² < h`, and convexity gives `u(x) < h`.

* `SavinSetting.frontier_line_eq`: two points of `∂Ω` on a line through an interior point,
  both on the same side, coincide;
* `SavinSetting.vert_mem`: `z + T(e + ν) ∈ Ω` for `z ⊥ e`, `2|z|² < ρT`, `T(2|ν|² + 1) < ρ`;
* `SavinSetting.lower_incl`: the inner inclusion, for given data;
* `exists_ellipsoid_localization_of_widthBound`: **[S] Theorem 3.1** with
  `|ν_h| ≤ C_ν (1 + |log h|)`.
-/

public section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryLocalization

open MongeAmpere MongeAmpere.LocalizationClass

variable {m : ℕ}

local notation "F" => EuclideanSpace ℝ (Fin (m + 1))

variable {ρ μ lam Lam : ℝ} {e : EuclideanSpace ℝ (Fin (m + 1))}
  {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}

/-- Two points `z + tₐ d`, `z + t_b d` of `∂Ω` below an interior point `z + T d` coincide. -/
theorem SavinSetting.frontier_line_eq (hS : SavinSetting ρ μ lam Lam e Ω u) {z d a b : F}
    {ta tb T : ℝ} (hP : z + T • d ∈ Ω) (ha : a ∈ frontier Ω) (hb : b ∈ frontier Ω)
    (hae : a = z + ta • d) (hbe : b = z + tb • d) (haT : ta < T) (hbT : tb < T) : a = b := by
  have key : ∀ {a b : F} {ta tb : ℝ}, a ∈ frontier Ω → b ∈ frontier Ω → a = z + ta • d →
      b = z + tb • d → ta < tb → tb < T → False := by
    intro a b ta tb ha hb hae hbe hab hbT
    have hTa : 0 < T - ta := by linarith
    set s := (tb - ta) / (T - ta)
    have hs0 : 0 < s := div_pos (by linarith) hTa
    have hs1 : s ≤ 1 := (div_le_one hTa).2 (by linarith)
    have hint := hS.convex.combo_closure_interior_mem_interior (frontier_subset_closure ha)
      (by rw [hS.isOpen.interior_eq]; exact hP) (by linarith : (0 : ℝ) ≤ 1 - s) hs0
      (by ring)
    have heq : (1 - s) • a + s • (z + T • d) = b := by
      have hst : (1 - s) * ta + s * T = tb := by
        simp only [s]; field_simp; ring
      rw [hae, hbe, ← hst]; module
    rw [heq, hS.isOpen.interior_eq] at hint
    exact hS.not_mem_of_mem_frontier hb hint
  rcases lt_trichotomy ta tb with h | h | h
  · exact (key ha hb hae hbe h hbT).elim
  · rw [hae, hbe, h]
  · exact (key hb ha hbe hae h haT).elim

/-- Points of the vertical line `z + t(e + ν)` at moderate height lie in `B_ρ(ρe) ⊆ Ω`. -/
theorem SavinSetting.vert_mem (hS : SavinSetting ρ μ lam Lam e Ω u) {z ν : F}
    (hze : ⟪z, e⟫ = 0) (hν : ⟪e, ν⟫ = 0) {T : ℝ} (hT1 : 2 * ‖z‖ ^ 2 < ρ * T)
    (hT2 : T * (2 * ‖ν‖ ^ 2 + 1) < ρ) : z + T • (e + ν) ∈ Ω := by
  have he := hS.norm_e
  have hρ := hS.rho_pos
  have hT : 0 < T := by nlinarith [sq_nonneg ‖z‖]
  apply hS.ball_subset
  rw [mem_ball, dist_eq_norm]
  have e1 : z + T • (e + ν) - ρ • e = (z + T • ν) + (T - ρ) • e := by
    rw [smul_add, sub_smul]; abel
  have hzν : ⟪z + T • ν, e⟫ = 0 := by
    rw [inner_add_left, hze, inner_smul_left, real_inner_comm, hν]; simp
  have e2 : ‖z + T • (e + ν) - ρ • e‖ ^ 2 = ‖z + T • ν‖ ^ 2 + (T - ρ) ^ 2 := by
    rw [e1, norm_add_sq_real, inner_smul_right, hzν, norm_smul, he, Real.norm_eq_abs, mul_one,
      sq_abs]
    ring
  have e3 : ‖z + T • ν‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * T ^ 2 * ‖ν‖ ^ 2 := by
    have h1 := norm_add_sq_real z (T • ν)
    have h2 := norm_sub_sq_real z (T • ν)
    have h3 : 0 ≤ ‖z - T • ν‖ ^ 2 := sq_nonneg _
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1 h2
    nlinarith
  have e5 : ‖z + T • (e + ν) - ρ • e‖ ^ 2 < ρ ^ 2 := by
    rw [e2]; nlinarith
  exact (sq_lt_sq₀ (norm_nonneg _) hρ.le).1 e5

/-- The ray from `P ∈ Ω` through `x ∈ Ω̄`, going down in `x_n`, leaves `Ω̄` through `∂Ω`. -/
theorem SavinSetting.exists_ray_frontier (hS : SavinSetting ρ μ lam Lam e Ω u) {P x : F}
    (hx : x ∈ closure Ω) (hdn : ⟪x - P, e⟫ < 0) :
    ∃ τ : ℝ, 1 ≤ τ ∧ P + τ • (x - P) ∈ frontier Ω := by
  set d := x - P
  set S := {τ : ℝ | 1 ≤ τ ∧ P + τ • d ∈ closure Ω}
  have h1S : (1 : ℝ) ∈ S := ⟨le_rfl, by simp only [d, one_smul, add_sub_cancel]; exact hx⟩
  have hSbdd : BddAbove S := ⟨⟪P, e⟫ / (-⟪d, e⟫), fun τ hτ => by
    have h0 := hS.inner_nonneg_of_mem_closure hτ.2
    rw [inner_add_left, real_inner_smul_left] at h0
    rw [le_div_iff₀ (by linarith)]
    linarith⟩
  have hcont : Continuous fun τ : ℝ => P + τ • d :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hScl : IsClosed S := isClosed_Ici.inter (isClosed_closure.preimage hcont)
  have hτS : sSup S ∈ S := hScl.csSup_mem ⟨1, h1S⟩ hSbdd
  refine ⟨sSup S, hτS.1, ?_⟩
  rw [hS.isOpen.frontier_eq]
  refine ⟨hτS.2, fun hY => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hS.isOpen.preimage hcont) _ hY
  have hmem : sSup S + ε / 2 ∈ S := ⟨by linarith [hτS.1], subset_closure (hball (by
    rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith))⟩
  linarith [le_csSup hSbdd hmem]

/-- A point of `∂Ω` with `|A_h Y| ≤ r` small is the graph point of Prop 4.1, so `u(Y) < h`. -/
theorem SavinSetting.u_lt_of_frontier (hS : SavinSetting ρ μ lam Lam e Ω u) {k₀ C h mm : ℝ}
    {ν z₀ : F} {D : F ≃L[ℝ] F} (hd : SectionFrame ρ μ k₀ C h e Ω u ν D mm z₀) (hh : 0 < h)
    {Y : F} (hYfr : Y ∈ frontier Ω) {r : ℝ} (hr : 0 < r) (hsY : ‖slide e ν Y‖ ≤ r)
    (hr2 : r ^ 2 < μ * h / 4) (hρ1 : r < ρ) (hρ2 : 2 * r * (2 * ‖ν‖ ^ 2 + 1) < ρ) :
    u Y < h := by
  have hν := hd.inner_nu
  have he := hS.norm_e
  have hμ := hS.mu_pos
  have hρ := hS.rho_pos
  set z := slide e ν Y - ⟪Y, e⟫ • e with hz_def
  have hze : ⟪z, e⟫ = 0 := by
    rw [hz_def, inner_sub_left, inner_slide hν, real_inner_smul_left, real_inner_self_eq_norm_sq,
      he]
    ring
  have hzn : ‖z‖ ^ 2 ≤ r ^ 2 := by
    have h1 : slide e ν Y = z + ⟪Y, e⟫ • e := by rw [hz_def]; abel
    have h2 := norm_add_sq_real z (⟪Y, e⟫ • e)
    rw [real_inner_smul_right, hze, ← h1] at h2
    have h3 := pow_le_pow_left₀ (norm_nonneg _) hsY 2
    have h4 := sq_nonneg ‖⟪Y, e⟫ • e‖
    linarith
  have hzμ : ‖z‖ ^ 2 < μ * h / 4 := lt_of_le_of_lt hzn hr2
  obtain ⟨b, hbf, hub, hsb⟩ := hd.graph z hze hzμ
  have htb : slide e ν b - ⟪b, e⟫ • e = z := by rw [hsb]; abel
  obtain ⟨-, -, f3, -, -, f6⟩ := hd.frontier_est b hbf hub.le
  rw [htb] at f3 f6
  have hrep : ∀ y : F, y = (slide e ν y - ⟪y, e⟫ • e) + ⟪y, e⟫ • (e + ν) := fun y => by
    rw [slide_apply, real_inner_comm e y]; module
  have hYr : Y = z + ⟪Y, e⟫ • (e + ν) := hrep Y
  have hbr : b = z + ⟪b, e⟫ • (e + ν) := by conv_lhs => rw [hrep b, htb]
  have hT1 : 2 * ‖z‖ ^ 2 < ρ * (2 * r) := by nlinarith
  have hPT := hS.vert_mem hze hν hT1 hρ2
  have hYn : ⟪Y, e⟫ < 2 * r := by
    have : ⟪Y, e⟫ ≤ r := by rw [← inner_slide hν Y]; exact (hS.inner_le_norm _).trans hsY
    linarith
  have hbn : ⟪b, e⟫ < 2 * r := by
    have h1 : ρ⁻¹ * ‖z‖ ^ 2 < r := by
      rw [inv_mul_eq_div, div_lt_iff₀ hρ]; nlinarith
    linarith
  rw [hS.frontier_line_eq hPT hYfr hbf hYr hbr hYn hbn]
  refine f6.trans_lt ?_
  rw [show 2 * μ⁻¹ * ‖z‖ ^ 2 = 2 * ‖z‖ ^ 2 / μ by ring, div_lt_iff₀ hμ]
  linarith [mul_pos hμ hh]

/-- **The inner inclusion of [S] Theorem 3.1**, for given data: with `L = 1 + 4(1 + K₃)/c₁`,
`k ≤ min(1, c₁/4)`, `(kL)² < μ/4`, `kL√h < ρ` and `2kL√h (2|ν|² + 1) < ρ`, every `x ∈ Ω̄`
with `|A_h x| ≤ k √h` lies in `S_h`. -/
theorem SavinSetting.lower_incl (hS : SavinSetting ρ μ lam Lam e Ω u) {k₀ C h mm : ℝ}
    {ν z₀ : F} {D : F ≃L[ℝ] F} (hd : SectionFrame ρ μ k₀ C h e Ω u ν D mm z₀) (hh : 0 < h)
    {K₃ c₁ k : ℝ} (hK₃ : 0 ≤ K₃) (hc₁ : 0 < c₁) (hb : c₁ ≤ bU Ω u e h)
    (hup : ∀ x ∈ sec Ω u h, ‖slide e ν x‖ ≤ K₃ * Real.sqrt h)
    (hk : 0 < k) (hk1 : k ≤ 1) (hkc : k ≤ c₁ / 4)
    (hkL : (k * (1 + 4 * (1 + K₃) / c₁)) ^ 2 < μ / 4)
    (hρ1 : k * (1 + 4 * (1 + K₃) / c₁) * Real.sqrt h < ρ)
    (hρ2 : 2 * (k * (1 + 4 * (1 + K₃) / c₁) * Real.sqrt h) * (2 * ‖ν‖ ^ 2 + 1) < ρ)
    {x : F} (hx : x ∈ closure Ω) (hxk : ‖slide e ν x‖ ≤ k * Real.sqrt h) : x ∈ sec Ω u h := by
  have hν := hd.inner_nu
  obtain ⟨L, hL_def⟩ : ∃ L, L = 1 + 4 * (1 + K₃) / c₁ := ⟨_, rfl⟩
  rw [← hL_def] at hkL hρ1 hρ2
  obtain ⟨q, hq_def⟩ : ∃ q, q = Real.sqrt h := ⟨_, rfl⟩
  rw [← hq_def] at hup hρ1 hρ2 hxk
  have hq : 0 < q := hq_def ▸ Real.sqrt_pos.2 hh
  have hq2 : q ^ 2 = h := hq_def ▸ Real.sq_sqrt hh.le
  have hL0 : 0 ≤ 4 * (1 + K₃) / c₁ := by positivity
  have hL : 1 ≤ L := by rw [hL_def]; linarith
  -- a high point `P` of `S_h`
  have hsup : c₁ * q / 2 < sSup ((fun x => ⟪x, e⟫) '' secOpen Ω u h) := by
    unfold bU at hb
    rw [← hq_def, le_div_iff₀ hq] at hb
    linarith [mul_pos hc₁ hq]
  obtain ⟨_, ⟨P, hP, rfl⟩, hPe⟩ := exists_lt_of_lt_csSup ((hS.secOpen_nonempty hh).image _) hsup
  have hPA := hup P (secOpen_subset_sec hP)
  have hxn : ⟪x, e⟫ ≤ k * q := by
    rw [← inner_slide hν x]; exact (hS.inner_le_norm _).trans hxk
  have hdn : ⟪x - P, e⟫ ≤ -(c₁ * q / 4) := by
    have : k * q ≤ c₁ / 4 * q := mul_le_mul_of_nonneg_right hkc hq.le
    rw [inner_sub_left]; linarith
  have hcq : 0 < c₁ * q / 4 := by positivity
  obtain ⟨τ, hτ1, hYfr⟩ := hS.exists_ray_frontier hx (by linarith)
  have hYcl := frontier_subset_closure hYfr
  have hYx : P + τ • (x - P) = x + (τ - 1) • (x - P) := by module
  have hτb : τ - 1 ≤ 4 * k / c₁ := by
    have h0 := hS.inner_nonneg_of_mem_closure hYcl
    rw [hYx, inner_add_left, real_inner_smul_left] at h0
    have h2 : (τ - 1) * (c₁ * q / 4) ≤ k * q := by nlinarith
    rw [le_div_iff₀ hc₁]
    have h3 : (τ - 1) * c₁ * q ≤ 4 * k * q := by linarith
    exact le_of_mul_le_mul_right h3 hq
  have hsd : ‖slide e ν (x - P)‖ ≤ (1 + K₃) * q := by
    rw [map_sub]
    have := norm_sub_le (slide e ν x) (slide e ν P)
    have : k * q ≤ 1 * q := mul_le_mul_of_nonneg_right hk1 hq.le
    linarith
  have hsY : ‖slide e ν (P + τ • (x - P))‖ ≤ k * L * q := by
    rw [hYx, map_add, map_smul]
    have h1 := norm_add_le (slide e ν x) ((τ - 1) • slide e ν (x - P))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h1
    have h2 : (τ - 1) * ‖slide e ν (x - P)‖ ≤ 4 * k / c₁ * ((1 + K₃) * q) :=
      mul_le_mul hτb hsd (norm_nonneg _) (by positivity)
    have h3 : k * L * q = k * q + 4 * k / c₁ * ((1 + K₃) * q) := by
      rw [hL_def]; field_simp
    linarith
  have hkLq : 0 < k * L * q := by positivity
  have hr2 : (k * L * q) ^ 2 < μ * h / 4 := by
    rw [mul_pow, hq2]
    have := mul_lt_mul_of_pos_right hkL hh
    linarith
  have huY := hS.u_lt_of_frontier hd hh hYfr hkLq hsY hr2 hρ1 hρ2
  -- convexity along the segment `[P, Y] ∋ x`
  have hτ0 : 0 < τ := by linarith
  have hs0 : 0 < τ⁻¹ := inv_pos.2 hτ0
  have hs1 : τ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hτ1
  have hxeq : (1 - τ⁻¹) • P + τ⁻¹ • (P + τ • (x - P)) = x := by
    calc (1 - τ⁻¹) • P + τ⁻¹ • (P + τ • (x - P)) = P + (τ⁻¹ * τ) • (x - P) := by module
      _ = x := by rw [inv_mul_cancel₀ hτ0.ne', one_smul]; abel
  have hconv := hS.convexOn.2 (subset_closure hP.1) hYcl
    (by linarith : (0 : ℝ) ≤ 1 - τ⁻¹) hs0.le (by ring)
  rw [hxeq, smul_eq_mul, smul_eq_mul] at hconv
  refine ⟨hx, hconv.trans_lt ?_⟩
  have := mul_le_mul_of_nonneg_left hP.2.le (by linarith : (0 : ℝ) ≤ 1 - τ⁻¹)
  have := mul_lt_mul_of_pos_left huY hs0
  linarith

/-- `h^{1/2} (1 + |log h|)²`-type smallness: with `r = h^{1/8} ≤ 1`, `√h = r⁴` and
`r |log h| ≤ 8`. -/
theorem rpow_eighth_facts {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    0 < h ^ ((8 : ℕ) : ℝ)⁻¹ ∧ h ^ ((8 : ℕ) : ℝ)⁻¹ ≤ 1 ∧
      Real.sqrt h = (h ^ ((8 : ℕ) : ℝ)⁻¹) ^ 4 ∧
        h ^ ((8 : ℕ) : ℝ)⁻¹ * |Real.log h| ≤ 8 := by
  set r := h ^ ((8 : ℕ) : ℝ)⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos hh _
  have hr8 : r ^ 8 = h := Real.rpow_inv_natCast_pow hh.le (by norm_num)
  refine ⟨hr, Real.rpow_le_one hh.le hh1 (by positivity), ?_, ?_⟩
  · rw [show h = (r ^ 4) ^ 2 by rw [← hr8]; ring, Real.sqrt_sq (by positivity)]
  · have hlog := Real.neg_rpow_div_le_log hh.le (by positivity : (0 : ℝ) < ((8 : ℕ) : ℝ)⁻¹)
    rw [Real.rpow_neg hh.le] at hlog
    have hl0 : Real.log h ≤ 0 := Real.log_nonpos hh.le hh1
    rw [abs_of_nonpos hl0]
    have : -(r⁻¹) * 8 ≤ Real.log h := by
      have e1 : -r⁻¹ / ((8 : ℕ) : ℝ)⁻¹ = -(r⁻¹) * 8 := by push_cast; ring
      rw [← e1]; exact hlog
    have h2 : r * (-(r⁻¹) * 8) = -8 := by field_simp
    nlinarith

/-- **[S] Theorem 3.1** (from Proposition 5.1): there are `k, C_ν` and `c` such that for
`0 < h ≤ c` there is `ν_h ⊥ e` with `|ν_h| ≤ C_ν (1 + |log h|)` and
`k E_h ∩ Ω̄ ⊆ S_h ⊆ k⁻¹ E_h`, where `E_h = A_h⁻¹ B_{√h}` and `A_h = S_{ν_h}`
(`A_h x = x - x_n ν_h`). `LocalizedSectionFrame` also records Prop 4.1's frame with axes `≍ √h`. -/
theorem exists_ellipsoid_localization_of_widthBound (h51 : LargeWeightWidthBound m) (hμ : 0 < μ)
    (hlam : 0 < lam) :
    ∃ k₀ > 0, ∀ ρ > 0, ∃ C > 0, ∃ K > 0, ∃ K₃ > 0, ∃ c > 0, ∃ k > 0, ∃ Cν > 0,
      ∀ (e : F) (Ω : Set F) (u : F → ℝ), SavinSetting ρ μ lam Lam e Ω u →
        ∀ h, 0 < h → h ≤ c → ∃ ν : F, LocalizedSectionFrame ρ μ lam Lam k₀ C K K₃ h e Ω u ν ∧
          ‖ν‖ ≤ Cν * (1 + |Real.log h|) ∧
          (∀ x ∈ closure Ω, ‖slide e ν x‖ ≤ k * Real.sqrt h → x ∈ sec Ω u h) ∧
          ∀ x ∈ sec Ω u h, ‖slide e ν x‖ < k⁻¹ * Real.sqrt h := by
  obtain ⟨k₀, hk₀, H⟩ := exists_localizedSectionFrame (Lam := Lam) h51 hμ hlam
  refine ⟨k₀, hk₀, fun ρ hρ => ?_⟩
  obtain ⟨C, hC, c, hc, hc1, K, hK, K₃, hK₃, c₁, hc₁, Cν, hCν, HH⟩ := H ρ hρ
  obtain ⟨L, hL_def⟩ : ∃ L, L = 1 + 4 * (1 + K₃) / c₁ := ⟨_, rfl⟩
  have hL : 1 ≤ L := by
    have : 0 ≤ 4 * (1 + K₃) / c₁ := by positivity
    rw [hL_def]; linarith
  obtain ⟨k, hk_def⟩ : ∃ k, k = min (min 1 (c₁ / 4)) (min (Real.sqrt μ / (4 * L)) (1 / (2 * K₃))) :=
    ⟨_, rfl⟩
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hk : 0 < k := by rw [hk_def]; positivity
  have hk1 : k ≤ 1 := by rw [hk_def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hkc : k ≤ c₁ / 4 := by rw [hk_def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hkμ : k ≤ Real.sqrt μ / (4 * L) := by
    rw [hk_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hkK : k ≤ 1 / (2 * K₃) := by
    rw [hk_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hkL : (k * L) ^ 2 < μ / 4 := by
    have h1 : k * L ≤ Real.sqrt μ / 4 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * L)] at hkμ; linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [div_pow, Real.sq_sqrt hμ.le] at h2
    linarith
  obtain ⟨A, hA_def⟩ : ∃ A, A = 2 * (k * L) * (162 * Cν ^ 2 + 1) := ⟨_, rfl⟩
  have hA : 0 < A := by rw [hA_def]; positivity
  have hkLA : k * L ≤ A := by
    rw [hA_def]; have : 0 < k * L := by positivity
    nlinarith [sq_nonneg Cν]
  obtain ⟨s, hs_def⟩ : ∃ s, s = min 1 (ρ / (2 * A)) := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hs_def]; positivity
  have hs1 : s ≤ 1 := by rw [hs_def]; exact min_le_left _ _
  have hsA : A * s ≤ ρ / 2 := by
    have : s ≤ ρ / (2 * A) := by rw [hs_def]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  refine ⟨C, hC, K, hK, K₃, hK₃, min c (s ^ 8), lt_min hc (pow_pos hs 8), k, hk, Cν, hCν,
    fun e Ω u hS h hh hhc => ?_⟩
  have hhc' : h ≤ c := hhc.trans (min_le_left _ _)
  obtain ⟨hb, ν, hD, hν⟩ := HH e Ω u hS h hh hhc'
  have hD' := hD
  unfold LocalizedSectionFrame at hD'
  obtain ⟨D, mm, z₀, Q, lv, hR, -, -, -, hup⟩ := hD'
  refine ⟨ν, hD, hν, ?_, ?_⟩
  rotate_left
  · intro x hx
    have hq : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
    have hkinv : 2 * K₃ ≤ k⁻¹ := by
      rw [le_inv_comm₀ (by positivity) hk, ← one_div]; exact hkK
    have := hup x hx
    nlinarith
  obtain ⟨hr, hr1, hsq, hrlog⟩ := rpow_eighth_facts hh (hhc'.trans hc1)
  set r := h ^ ((8 : ℕ) : ℝ)⁻¹
  have hrs : r ≤ s := by
    have := Real.rpow_le_rpow hh.le (hhc.trans (min_le_right _ _))
      (inv_nonneg.2 (Nat.cast_nonneg 8))
    rwa [Real.pow_rpow_inv_natCast hs.le (by norm_num)] at this
  -- `r |ν| ≤ 9 C_ν`
  have hrν : r * ‖ν‖ ≤ 9 * Cν := by
    have h1 := mul_le_mul_of_nonneg_left hν hr.le
    have h2 : r * (Cν * (1 + |Real.log h|)) ≤ 9 * Cν := by
      have : r * (Cν * (1 + |Real.log h|)) = Cν * (r + r * |Real.log h|) := by ring
      rw [this]; nlinarith
    linarith
  have hrν2 : r ^ 2 * ‖ν‖ ^ 2 ≤ 81 * Cν ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hrν 2
    nlinarith
  have hr4 : r ^ 4 ≤ r ^ 2 := pow_le_pow_of_le_one hr.le hr1 (by norm_num)
  have hr2s : r ^ 2 ≤ s := (pow_le_of_le_one hr.le hr1 two_ne_zero).trans hrs
  have hmain : 2 * (k * L * Real.sqrt h) * (2 * ‖ν‖ ^ 2 + 1) ≤ A * r ^ 2 := by
    rw [hsq, hA_def]
    have hkL0 : 0 < k * L := by positivity
    have e1 : 2 * (k * L * r ^ 4) * (2 * ‖ν‖ ^ 2 + 1) =
        2 * (k * L) * (2 * r ^ 2 * (r ^ 2 * ‖ν‖ ^ 2) + r ^ 4) := by ring
    have hin : 2 * r ^ 2 * (r ^ 2 * ‖ν‖ ^ 2) + r ^ 4 ≤ (162 * Cν ^ 2 + 1) * r ^ 2 := by
      nlinarith
    rw [e1]
    calc 2 * (k * L) * (2 * r ^ 2 * (r ^ 2 * ‖ν‖ ^ 2) + r ^ 4)
        ≤ 2 * (k * L) * ((162 * Cν ^ 2 + 1) * r ^ 2) :=
          mul_le_mul_of_nonneg_left hin (by positivity)
      _ = 2 * (k * L) * (162 * Cν ^ 2 + 1) * r ^ 2 := by ring
  have hAr : A * r ^ 2 ≤ ρ / 2 := (mul_le_mul_of_nonneg_left hr2s hA.le).trans hsA
  have hρ2 : 2 * (k * L * Real.sqrt h) * (2 * ‖ν‖ ^ 2 + 1) < ρ := by linarith
  have hρ1 : k * L * Real.sqrt h < ρ := by
    have : k * L * Real.sqrt h ≤ A * r ^ 2 := by
      rw [hsq]; exact mul_le_mul hkLA hr4 (by positivity) hA.le
    linarith
  rw [hL_def] at hkL hρ1 hρ2
  exact fun x hx hxk => hS.lower_incl hR.hd hh hK₃.le hc₁ hb hup hk hk1 hkc hkL hρ1 hρ2 hx hxk

end MongeAmpere.BoundaryLocalization

end
