/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pointwise.LimitTaylorExpansionDetOne

/-!
# Savin's Lemma 7.5: Taylor expansion at the origin of the limit, any `f(0)`

Source: Savin, JAMS 2013 (arXiv 1101.5436), proof of Lemma 7.5, p. 31 ("From Pogorelov estimate
in half-domain (Theorem 6.4) there exists `c₀` universal such that `|u∞ - l∞ - P∞| ≤ c₀⁻¹|x|³`
in `B⁺_{c₀}`, ... `P∞(x') = p∞(x')`, `det D²P∞ = 1`"), and p. 28 ("we divide `u` by `f(0)`").

`limit_taylor`: for a convex viscosity solution `v` of `det D²v = f` (`f ∈ [λ, Λ]` constant) in
`Ω` with `B⁺_κ ⊆ Ω ⊆ B_{1/κ}`, `Ω ⊆ {x_n > 0}`, and Savin's data `savinDataQ q e`
(`q(x) = ⟪Q x, x⟫/2`, `a|x'|² ≤ q(x') ≤ b|x'|²`) on `∂Ω` (Def. 2.5), there are `γ` and a
symmetric `A` with `|γ|, ‖A‖ ≤ C`, `A ≥ c Id`, `det A = f`, `⟪A x', x'⟫ = ⟪Q x', x'⟫` on the
face, and `|v - γ x_n - ⟪A x, x⟫/2| ≤ C|x|³` in `Ω ∩ B_c`; `C, c` depend only on
`n, κ, λ, Λ, a, b`.

Route: normalization `ṽ(y) = v(s y)`, `s = f^{-1/(2n)}`, so that `det D²ṽ = 1` and the data
become `savinDataQ` of `s²Q`; then `core_taylor`
(`Boundary/Pointwise/LimitTaylorExpansionDetOne.lean`) with constants uniform in
`s ∈ [Λ^{-1/(2n)}, λ^{-1/(2n)}]`, and back.
-/

public section

open Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryExpansion

open MongeAmpere MongeAmpere.BoundaryViscosity MongeAmpere.HalfDomainViscosity

variable {m : ℕ}

local notation "F" => EuclideanSpace ℝ (Fin (m + 1))

/-- Savin's data under `x ↦ s x`: the face quadratic of `Q` becomes that of `s² Q`. -/
theorem savinDataQ_smul {s : ℝ} (hs : s ≠ 0) (Q : F →L[ℝ] F) (e x : F) :
    savinDataQ (fun y => ⟪Q y, y⟫ / 2) e (s • x) =
      savinDataQ (fun y => ⟪(s ^ 2 • Q) y, y⟫ / 2) e x := by
  unfold savinDataQ
  have h : ⟪s • x, e⟫ = 0 ↔ ⟪x, e⟫ = 0 := by
    rw [real_inner_smul_left]
    exact ⟨fun h => (mul_eq_zero.1 h).resolve_left hs, fun h => by rw [h, mul_zero]⟩
  by_cases hx : ⟪x, e⟫ = 0
  · rw [if_pos (h.2 hx), if_pos hx]
    have e1 : ⟪Q (s • x), s • x⟫ / 2 = ⟪(s ^ 2 • Q) x, x⟫ / 2 := by
      rw [map_smul, ContinuousLinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left]
      ring
    change min 1 (⟪Q (s • x), s • x⟫ / 2) = min 1 (⟪(s ^ 2 • Q) x, x⟫ / 2)
    rw [e1]
  · rw [if_neg (fun h' => hx (h.1 h')), if_neg hx]

/-- **Taylor expansion at `0` of the limit in [S] Lemma 7.5** (p. 31), for `det D²v = f`. -/
theorem limit_taylor {κ lam Lam a b : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hlam : 0 < lam)
    (hLam : lam ≤ Lam) (ha : 0 < a) (hab : a ≤ b) :
    ∃ C > 0, ∃ c > 0, ∀ (e : F) (Q : F →L[ℝ] F) (Ω : Set F) (v : F → ℝ) (f : ℝ),
      ‖e‖ = 1 → (∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫) →
      (∀ x, ⟪x, e⟫ = 0 → a * ‖x‖ ^ 2 ≤ ⟪Q x, x⟫ / 2) →
      (∀ x, ⟪x, e⟫ = 0 → ⟪Q x, x⟫ / 2 ≤ b * ‖x‖ ^ 2) → lam ≤ f → f ≤ Lam →
      IsOpen Ω → Convex ℝ Ω → (∀ x : F, ‖x‖ < κ → 0 < ⟪x, e⟫ → x ∈ Ω) →
      (∀ x ∈ Ω, ‖x‖ < κ⁻¹) → (∀ x ∈ Ω, 0 < ⟪x, e⟫) → ConvexOn ℝ Ω v →
      DetHessianGE Ω v f → DetHessianLE Ω v f →
      HasBdryData Ω v (fun x => (savinDataQ (fun y => ⟪Q y, y⟫ / 2) e x : EReal)) →
      ∃ γ : ℝ, |γ| ≤ C ∧ ∃ A : F →L[ℝ] F, (∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) ∧ ‖A‖ ≤ C ∧
        (∀ z, c * ‖z‖ ^ 2 ≤ ⟪A z, z⟫) ∧ A.det = f ∧
        (∀ x, ⟪x, e⟫ = 0 → ⟪A x, x⟫ = ⟪Q x, x⟫) ∧
        ∀ x ∈ Ω, ‖x‖ < c → |v x - γ * ⟪x, e⟫ - ⟪A x, x⟫ / 2| ≤ C * ‖x‖ ^ 3 := by
  -- the range of the normalizing factor `s = f^{-1/(2n)}`
  set p : ℝ := -(1 / (2 * ((m + 1 : ℕ) : ℝ))) with hp
  have hn0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hp0 : p ≤ 0 := by rw [hp]; exact neg_nonpos.2 (by positivity)
  have hpn : p * ((2 * (m + 1) : ℕ) : ℝ) = -1 := by
    rw [hp]; push_cast; field_simp
  set smin : ℝ := Lam ^ p with hsmin
  set smax : ℝ := lam ^ p with hsmax
  have hsmin0 : 0 < smin := Real.rpow_pos_of_pos (hlam.trans_le hLam) _
  have hsmax0 : 0 < smax := Real.rpow_pos_of_pos hlam _
  have hsle : smin ≤ smax := Real.rpow_le_rpow_of_nonpos hlam hLam hp0
  -- the normalized constants
  set k' : ℝ := min (κ * smin) (κ / smax) with hk'
  have hk'0 : 0 < k' := lt_min (by positivity) (by positivity)
  have hk'1 : k' ≤ 1 := by
    by_cases h1 : 1 ≤ smax
    · refine (min_le_right _ _).trans ?_
      rw [div_le_one hsmax0]; linarith
    · refine (min_le_left _ _).trans ?_
      have : smin ≤ 1 := by linarith
      nlinarith
  have hL0 : 0 < smin ^ 2 * a := by positivity
  have hL01 : smin ^ 2 * a ≤ smax ^ 2 * b :=
    mul_le_mul (pow_le_pow_left₀ hsmin0.le hsle 2) hab ha.le (by positivity)
  obtain ⟨c, hc, hcore⟩ := core_taylor (m := m) hk'0 hk'1 hL0 hL01
  set M : ℝ := (1 + smin⁻¹) ^ 3 with hM
  have hM1 : smin⁻¹ ≤ M := by
    have h1 : 1 ≤ 1 + smin⁻¹ := by have := inv_pos.2 hsmin0; linarith
    calc smin⁻¹ ≤ 1 + smin⁻¹ := by linarith
      _ ≤ (1 + smin⁻¹) ^ 3 := le_self_pow₀ h1 (by norm_num)
  have hM2 : smin⁻¹ ^ 2 ≤ M := by
    have h1 : 1 ≤ 1 + smin⁻¹ := by have := inv_pos.2 hsmin0; linarith
    calc smin⁻¹ ^ 2 ≤ (1 + smin⁻¹) ^ 2 :=
          pow_le_pow_left₀ (inv_pos.2 hsmin0).le (by linarith) 2
      _ ≤ (1 + smin⁻¹) ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
  have hM3 : smin⁻¹ ^ 3 ≤ M := pow_le_pow_left₀ (inv_pos.2 hsmin0).le (by linarith) 3
  refine ⟨c⁻¹ * M, by positivity, min (c * smin) (c / smax ^ 2),
    lt_min (by positivity) (by positivity), ?_⟩
  intro e Q Ω v f he hQ hlow hup hlf hfL hΩo hΩc hin hout hpos hvc hge hle hbd
  have hf0 : 0 < f := hlam.trans_le hlf
  set s : ℝ := f ^ p with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hf0 _
  have hs1 : smin ≤ s := Real.rpow_le_rpow_of_nonpos hf0 hfL hp0
  have hs2 : s ≤ smax := Real.rpow_le_rpow_of_nonpos hlam hlf hp0
  have hsf : s ^ (2 * (m + 1)) * f = 1 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hf0.le, hpn, Real.rpow_neg_one,
      inv_mul_cancel₀ hf0.ne']
  obtain ⟨L, hL, hLdet⟩ := BoundaryPointwise.exists_smulEquiv (n := m + 1) hs0.ne'
  -- the normalized function `ṽ = v ∘ L` on `L⁻¹ Ω`
  have hdet_symm : ((L.symm : F →L[ℝ] F).det ^ 2)⁻¹ = s ^ (2 * (m + 1)) := by
    rw [ContinuousLinearEquiv.det_coe_symm, hLdet, inv_pow, inv_inv, ← pow_mul, mul_comm]
  have hset : (fun x => L.symm x + 0) '' Ω = L ⁻¹' Ω := by
    simp only [add_zero]
    rw [L.symm.image_eq_preimage_symm, ContinuousLinearEquiv.symm_symm]
  have hfun : (fun X => 1 * v (L.symm.symm (X - 0)) + (⟪(0 : F), X⟫ + 0)) = fun x => v (L x) := by
    funext X
    simp
  have hrhs : (fun X => (1 : ℝ) ^ (m + 1) * (((L.symm : F →L[ℝ] F).det) ^ 2)⁻¹ *
      (fun _ => f) (L.symm.symm (X - 0))) = fun _ => (1 : ℝ) := by
    funext X
    rw [hdet_symm, one_pow, one_mul]
    exact hsf
  have k1 := MongeAmpere.detHessianGEFun_affine_image
    (hge : MongeAmpere.DetHessianGEFun Ω v fun _ => f) L.symm 0 0 0 one_pos
  have k2 := MongeAmpere.detHessianLEFun_affine_image
    (hle : MongeAmpere.DetHessianLEFun Ω v fun _ => f) L.symm 0 0 0 one_pos
  rw [hset, hfun, hrhs] at k1 k2
  have hbd' := hasBdryData_comp_linear L hbd
  have hdat : (fun x => ((savinDataQ (fun y => ⟪Q y, y⟫ / 2) e (L x) : ℝ) : EReal)) =
      fun x => ((savinDataQ (fun y => ⟪(s ^ 2 • Q) y, y⟫ / 2) e x : ℝ) : EReal) := by
    funext x
    rw [hL, savinDataQ_smul hs0.ne']
  rw [hdat] at hbd'
  have hQ' : ∀ x y, ⟪(s ^ 2 • Q) x, y⟫ = ⟪x, (s ^ 2 • Q) y⟫ := fun x y => by
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, real_inner_smul_left,
      real_inner_smul_right, hQ]
  have hlow' : ∀ x, ⟪x, e⟫ = 0 → smin ^ 2 * a * ‖x‖ ^ 2 ≤ ⟪(s ^ 2 • Q) x, x⟫ / 2 := by
    intro x hx
    rw [ContinuousLinearMap.smul_apply, real_inner_smul_left]
    have h1 := hlow x hx
    have h2 : smin ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hsmin0.le hs1 2
    have h3 : 0 ≤ a * ‖x‖ ^ 2 := by positivity
    have h4 : smin ^ 2 * (a * ‖x‖ ^ 2) ≤ s ^ 2 * (⟪Q x, x⟫ / 2) :=
      mul_le_mul h2 h1 h3 (by positivity)
    linarith
  have hup' : ∀ x, ⟪x, e⟫ = 0 → ⟪(s ^ 2 • Q) x, x⟫ / 2 ≤ smax ^ 2 * b * ‖x‖ ^ 2 := by
    intro x hx
    rw [ContinuousLinearMap.smul_apply, real_inner_smul_left]
    have h1 := hup x hx
    have h0 : 0 ≤ ⟪Q x, x⟫ / 2 := le_trans (by positivity) (hlow x hx)
    have h2 : s ^ 2 ≤ smax ^ 2 := pow_le_pow_left₀ hs0.le hs2 2
    have h4 : s ^ 2 * (⟪Q x, x⟫ / 2) ≤ smax ^ 2 * (b * ‖x‖ ^ 2) :=
      mul_le_mul h2 h1 h0 (by positivity)
    linarith
  have hin' : ∀ y : F, ‖y‖ < k' → 0 < ⟪y, e⟫ → y ∈ L ⁻¹' Ω := by
    intro y hy hye
    change L y ∈ Ω
    rw [hL]
    refine hin _ ?_ ?_
    · rw [norm_smul, Real.norm_of_nonneg hs0.le]
      have h1 : k' ≤ κ / smax := min_le_right _ _
      have h2 : s * ‖y‖ < s * (κ / smax) := mul_lt_mul_of_pos_left (hy.trans_le h1) hs0
      have h3 : s * (κ / smax) ≤ κ := by
        rw [mul_div_assoc', div_le_iff₀ hsmax0]; nlinarith
      linarith
    · rw [real_inner_smul_left]; positivity
  have hout' : ∀ y ∈ L ⁻¹' Ω, ‖y‖ < 1 / k' := by
    intro y hy
    have h1 := hout _ hy
    rw [hL, norm_smul, Real.norm_of_nonneg hs0.le] at h1
    have h2 : k' ≤ κ * s := (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hs1 hκ.le)
    rw [lt_div_iff₀ hk'0]
    calc ‖y‖ * k' ≤ ‖y‖ * (κ * s) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = κ * (s * ‖y‖) := by ring
      _ < κ * κ⁻¹ := mul_lt_mul_of_pos_left h1 hκ
      _ = 1 := mul_inv_cancel₀ hκ.ne'
  have hpos' : ∀ y ∈ L ⁻¹' Ω, 0 < ⟪y, e⟫ := by
    intro y hy
    have h1 := hpos _ hy
    rw [hL, real_inner_smul_left] at h1
    exact pos_of_mul_pos_right h1 hs0.le
  have hvc' : ConvexOn ℝ (L ⁻¹' Ω) (fun x => v (L x)) := hvc.comp_linearMap (L : F →ₗ[ℝ] F)
  obtain ⟨γ', hγ', A₀, hA₀s, hA₀n, hA₀l, hA₀d, hA₀f, hTay⟩ := hcore e (s ^ 2 • Q) (L ⁻¹' Ω)
    (fun x => v (L x)) he hQ' hlow' hup' (hΩo.preimage L.continuous)
    (hΩc.linear_preimage (L : F →ₗ[ℝ] F)) hin' hout' hpos' hvc' k1 k2 hbd'
  -- back to `v`
  have hsi : s⁻¹ ≤ smin⁻¹ := inv_anti₀ hsmin0 hs1
  have hsi0 : 0 < s⁻¹ := inv_pos.2 hs0
  refine ⟨γ' / s, ?_, (s ^ 2)⁻¹ • A₀, fun x y => ?_, ?_, fun z => ?_, ?_, fun x hx => ?_,
    fun x hx hxc => ?_⟩
  · rw [abs_div, abs_of_pos hs0, div_eq_mul_inv]
    calc |γ'| * s⁻¹ ≤ c⁻¹ * smin⁻¹ :=
          mul_le_mul hγ' hsi hsi0.le (by positivity)
      _ ≤ c⁻¹ * M := mul_le_mul_of_nonneg_left hM1 (by positivity)
  · rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, real_inner_smul_left,
      real_inner_smul_right, hA₀s]
  · refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_of_nonneg (by positivity), ← inv_pow]
    calc s⁻¹ ^ 2 * ‖A₀‖ ≤ smin⁻¹ ^ 2 * c⁻¹ :=
          mul_le_mul (pow_le_pow_left₀ hsi0.le hsi 2) hA₀n (norm_nonneg _) (by positivity)
      _ ≤ M * c⁻¹ := mul_le_mul_of_nonneg_right hM2 (by positivity)
      _ = c⁻¹ * M := mul_comm _ _
  · rw [ContinuousLinearMap.smul_apply, real_inner_smul_left]
    have h1 := hA₀l z
    have h2 : min (c * smin) (c / smax ^ 2) ≤ c / smax ^ 2 := min_le_right _ _
    have h3 : c / smax ^ 2 ≤ (s ^ 2)⁻¹ * c := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (by positivity) (pow_le_pow_left₀ hs0.le hs2 2)) hc.le
    calc min (c * smin) (c / smax ^ 2) * ‖z‖ ^ 2 ≤ (s ^ 2)⁻¹ * c * ‖z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (h2.trans h3) (sq_nonneg _)
      _ = (s ^ 2)⁻¹ * (c * ‖z‖ ^ 2) := by ring
      _ ≤ (s ^ 2)⁻¹ * ⟪A₀ z, z⟫ := mul_le_mul_of_nonneg_left h1 (by positivity)
  · rw [det_smul_clm, hA₀d, mul_one, ← inv_pow, ← pow_mul, inv_pow]
    have h2 : (s ^ (2 * (m + 1)))⁻¹ = f := by
      rw [inv_eq_iff_eq_inv]; exact eq_inv_of_mul_eq_one_left hsf
    exact h2
  · rw [ContinuousLinearMap.smul_apply, real_inner_smul_left, hA₀f x hx,
      ContinuousLinearMap.smul_apply, real_inner_smul_left, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
  · -- the expansion
    set y : F := s⁻¹ • x with hy
    have hLy : L y = x := by rw [hL, hy, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
    have hyΩ : y ∈ L ⁻¹' Ω := by change L y ∈ Ω; rw [hLy]; exact hx
    have hyn : ‖y‖ = s⁻¹ * ‖x‖ := by rw [hy, norm_smul, Real.norm_of_nonneg hsi0.le]
    have hyc : ‖y‖ < c := by
      rw [hyn]
      have h1 : ‖x‖ < c * smin := hxc.trans_le (min_le_left _ _)
      rw [inv_mul_lt_iff₀ hs0]
      calc ‖x‖ < c * smin := h1
        _ ≤ s * c := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hs1 hc.le
    have h := hTay y hyΩ hyc
    rw [hLy] at h
    have e1 : γ' * ⟪y, e⟫ = γ' / s * ⟪x, e⟫ := by
      rw [hy, real_inner_smul_left]; ring
    have e2 : ⟪A₀ y, y⟫ / 2 = ⟪((s ^ 2)⁻¹ • A₀) x, x⟫ / 2 := by
      rw [hy, map_smul, real_inner_smul_left, real_inner_smul_right,
        ContinuousLinearMap.smul_apply, real_inner_smul_left]
      ring
    rw [e1, e2, hyn] at h
    refine h.trans ?_
    calc c⁻¹ * (s⁻¹ * ‖x‖) ^ 3 = c⁻¹ * s⁻¹ ^ 3 * ‖x‖ ^ 3 := by ring
      _ ≤ c⁻¹ * M * ‖x‖ ^ 3 := by
          gcongr
          exact (pow_le_pow_left₀ hsi0.le hsi 3).trans hM3

end MongeAmpere.BoundaryExpansion

end
