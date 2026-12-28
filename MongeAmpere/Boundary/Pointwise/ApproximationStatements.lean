/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.SavinSetting
public import MongeAmpere.Viscosity.VariableDensity

/-!
# Savin's Theorem 7.1: settings and the premises from Lemmas 7.4–7.6

Source: Savin, JAMS 2013 (arXiv 1101.5436), §7, pp. 27–36.

The assembly of Theorem 7.1 uses Lemma 7.4 (already proved conditionally as
`BoundaryPointwise.exists_rescaledSetting`), Lemma 7.5 and Lemma 7.6. Lemmas 7.4 and 7.5 enter as
the explicit premises `RescaledDataExists`, `QuadraticApproximation`; `PolynomialApproximation` is
the statement proved in `Boundary/Pointwise/PolynomialApproximation.lean` from the one-step lemma.

* `tanPart`, `tMap`, `tDom`, `tFun`: copies (same bodies) of `tp`, `rescaleMap`, `rescDom`,
  `rescFun`; `RescaledData`: copy (same fields) of `RescaledSetting` (conclusion of Lemma 7.4).
* `PtData`: the estimates of the conclusion of [S] Lemma 7.5 (properties 1), 2) of p. 33), for a
  general value `f₀ = f(0)` of the right hand side at the origin; quadratic polynomials are
  `P(x) = ⟪A x, x⟫/2` with `A` self-adjoint (Savin's `P₀`; `p̃₀(x') = P₀(x')`).
* `PtSetting`: `PtData` with `f₀ = 1` plus the qualitative facts (open convex domain in
  `{x_n > 0}` with `0` on its boundary, `w` convex continuous, `det D²w = g` in the viscosity
  sense): the hypotheses of [S] Lemma 7.6.
* `RescaledDataExists`, `QuadraticApproximation`, `PolynomialApproximation`: the three premises.
* `PtData.mono_eps`, `PtData.scale`: monotonicity in `ε` and the normalization `f₀ ↦ 1`.
-/

public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryExpansion

open MongeAmpere MongeAmpere.BoundaryLocalization

variable {m : ℕ}

local notation "F" => EuclideanSpace ℝ (Fin (m + 1))

/-- The tangential part `x' = x - x_n e` (same body as `tp`). -/
@[expose] noncomputable def tanPart (e x : F) : F := x - ⟪x, e⟫ • e

/-- Savin's `T_h = h^{1/2} A_h⁻¹`: `x ↦ √h (x + x_n ν)` (same body as `rescaleMap`). -/
@[expose] noncomputable def tMap (e ν : F) (h : ℝ) : F →L[ℝ] F :=
  Real.sqrt h • slide e (-ν)

/-- `Ω_h = T_h⁻¹ Ω` (same body as `rescDom`). -/
@[expose] noncomputable def tDom (e ν : F) (h : ℝ) (Ω : Set F) : Set F := tMap e ν h ⁻¹' Ω

/-- `u_h = h⁻¹ u ∘ T_h` (same body as `rescFun`). -/
@[expose] noncomputable def tFun (e ν : F) (h : ℝ) (u : F → ℝ) : F → ℝ :=
  fun x => h⁻¹ * u (tMap e ν h x)

/-- **The conclusion of [S] Lemma 7.4** (same fields as `RescaledSetting`). -/
structure RescaledData (k σ α f₀ lam Lam : ℝ) (e : F) (D : Set F) (w g : F → ℝ)
    (Bq Bp : F →L[ℝ] F →L[ℝ] ℝ) : Prop where
  norm_e : ‖e‖ = 1
  k_pos : 0 < k
  isOpen : IsOpen D
  convex : Convex ℝ D
  inner_pos : ∀ x ∈ D, 0 < ⟪x, e⟫
  continuousOn : ContinuousOn w (closure D)
  convexOn : ConvexOn ℝ (closure D) w
  nonneg : ∀ x ∈ closure D, 0 ≤ w x
  zero : w 0 = 0
  detGE_lam : DetHessianGE D w lam
  detLE_Lam : DetHessianLE D w Lam
  detGE : MongeAmpere.DetHessianGEFun D w g
  detLE : MongeAmpere.DetHessianLEFun D w g
  sec_inner : ∀ x ∈ closure D, ‖x‖ ≤ k → w x < 1
  sec_outer : ∀ x ∈ closure D, w x < 1 → ‖x‖ < k⁻¹
  rhs : ∀ x ∈ D, ‖x‖ ≤ k⁻¹ → |g x - f₀| ≤ σ * ‖x‖ ^ α
  bdry_q : ∀ x ∈ frontier D, ‖x‖ ≤ k⁻¹ →
    |⟪x, e⟫ - Bq (tanPart e x) (tanPart e x)| ≤ σ * ‖x‖ ^ (2 + α)
  q_small : ‖Bq‖ ≤ σ
  bdry_p : ∀ x ∈ frontier D, ‖x‖ ≤ k⁻¹ →
    |w x - Bp (tanPart e x) (tanPart e x)| ≤ σ * ‖x‖ ^ (2 + α)

/-- **The estimates of [S] Lemma 7.5** (properties 1), 2) of [S] p. 33) for `w` (= `ũ`) on `D`
(= `Ω̃`) with right hand side `g` (= `f̃`), value `f₀` at the origin, quadratic polynomial
`P₀(x) = ⟪A x, x⟫/2`, boundary quadratic `Bq` (= `q̃`), constants `C₀` (universal), `δ` (= `δ₀`),
`ε` (= `ε₀`). Savin's `|x'|²/2 ≤ p̃₀ ≤ 2|x'|²` is `C₀⁻¹|x'|² ≤ P₀(x') ≤ C₀|x'|²`. -/
structure PtData (C₀ δ ε α f₀ : ℝ) (e : F) (D : Set F) (w g : F → ℝ) (A : F →L[ℝ] F)
    (Bq : F →L[ℝ] F →L[ℝ] ℝ) : Prop where
  /-- 1) `|f̃ - f₀| ≤ ε₀δ₀|x|^α` in `Ω̃ ∩ B₁`. -/
  rhs : ∀ x ∈ D, ‖x‖ < 1 → |g x - f₀| ≤ ε * δ * ‖x‖ ^ α
  /-- 1) `|ũ - P₀| ≤ δ₀` in `Ω̃ ∩ B₁`. -/
  close : ∀ x ∈ D, ‖x‖ < 1 → |w x - ⟪A x, x⟫ / 2| ≤ δ
  symm : ∀ v v', ⟪A v, v'⟫ = ⟪v, A v'⟫
  /-- `P₀` is convex (Savin's convention for `P`, p. 29). -/
  psd : ∀ v, 0 ≤ ⟪A v, v⟫
  /-- `det D²P₀ = f₀`. -/
  det_eq : A.det = f₀
  /-- `‖D²P₀‖ ≤ C₀`. -/
  norm_le : ‖A‖ ≤ C₀
  p_lower : ∀ x, C₀⁻¹ * ‖tanPart e x‖ ^ 2 ≤ ⟪A (tanPart e x), tanPart e x⟫ / 2
  p_upper : ∀ x, ⟪A (tanPart e x), tanPart e x⟫ / 2 ≤ C₀ * ‖tanPart e x‖ ^ 2
  /-- 2) `|x_n - q̃(x')| ≤ ε₀δ₀|x|^{2+α}` on `∂Ω̃ ∩ B₁`. -/
  bdry_q : ∀ x ∈ frontier D, ‖x‖ < 1 →
    |⟪x, e⟫ - Bq (tanPart e x) (tanPart e x)| ≤ ε * δ * ‖x‖ ^ (2 + α)
  /-- 2) `|q̃| ≤ ε₀δ₀`. -/
  q_small : ‖Bq‖ ≤ ε * δ
  /-- 2) `|ũ - p̃₀(x')| ≤ ε₀δ₀|x|^{2+α}` on `∂Ω̃ ∩ B₁`, `p̃₀(x') = P₀(x')`. -/
  bdry_p : ∀ x ∈ frontier D, ‖x‖ < 1 →
    |w x - ⟪A (tanPart e x), tanPart e x⟫ / 2| ≤ ε * δ * ‖x‖ ^ (2 + α)

/-- **The hypotheses of [S] Lemma 7.6**: properties 1), 2) of [S] p. 33 (normalized `f(0) = 1`),
with the qualitative facts on `Ω̃` and `ũ`. -/
structure PtSetting (C₀ δ ε α : ℝ) (e : F) (D : Set F) (w g : F → ℝ) (A : F →L[ℝ] F)
    (Bq : F →L[ℝ] F →L[ℝ] ℝ) : Prop extends PtData C₀ δ ε α 1 e D w g A Bq where
  norm_e : ‖e‖ = 1
  isOpen : IsOpen D
  convex : Convex ℝ D
  inner_pos : ∀ x ∈ D, 0 < ⟪x, e⟫
  zero_mem : (0 : F) ∈ closure D
  continuousOn : ContinuousOn w (closure D)
  convexOn : ConvexOn ℝ (closure D) w
  zero : w 0 = 0
  detGE : MongeAmpere.DetHessianGEFun D w g
  detLE : MongeAmpere.DetHessianLEFun D w g

variable (m) in
/-- **Premise: [S] Lemma 7.4**, in the shape of `BoundaryPointwise.exists_rescaledSetting` with its
premise `LargeWeightWidthBound m` discharged (`BoundaryLocalization.largeWeightWidthBound_holds`)
and after `0 < μ`, `0 < λ`. -/
@[expose] def RescaledDataExists (μ lam Lam : ℝ) : Prop :=
  ∀ ρ > 0, ∃ k > 0, ∃ Cν > 0, ∀ α M Mq Mp σ : ℝ, 0 < α → α ≤ 1 → 0 ≤ M → 0 ≤ Mq →
    0 ≤ Mp → 0 < σ → ∃ h₀ > 0, ∀ (e : F) (Ω : Set F) (u f : F → ℝ)
      (Bq Bp : F →L[ℝ] F →L[ℝ] ℝ), SavinSetting ρ μ lam Lam e Ω u →
      MongeAmpere.DetHessianGEFun Ω u f → MongeAmpere.DetHessianLEFun Ω u f →
      (∀ x ∈ Ω, ‖x‖ < ρ → |f x - f 0| ≤ M * ‖x‖ ^ α) →
      ‖Bq‖ ≤ Mq → ‖Bp‖ ≤ Mp →
      (∀ x ∈ frontier Ω, ‖x‖ < ρ →
        |⟪x, e⟫ - Bq (tanPart e x) (tanPart e x)| ≤ M * ‖x‖ ^ (2 + α)) →
      (∀ x ∈ frontier Ω, ‖x‖ < ρ → |u x - Bp (tanPart e x) (tanPart e x)| ≤ M * ‖x‖ ^ (2 + α)) →
      ∀ h, 0 < h → h ≤ h₀ → ∃ ν : F, ⟪e, ν⟫ = 0 ∧ ‖ν‖ ≤ Cν * (1 + |Real.log h|) ∧
        RescaledData k σ α (f 0) lam Lam e (tDom e ν h Ω) (tFun e ν h u)
          (fun x => f (tMap e ν h x)) (Real.sqrt h • Bq) Bp

variable (m) in
/-- **Premise: [S] Lemma 7.5**, for the constant `k` of Lemma 7.4. There is a universal `C₀ ≥ 1`
such that for all `δ₀, ε₀ > 0` there are `σ₀ > 0` and `ϱ₀ ∈ (0, 1]` with: if `w` (= `u_h`) satisfies
a)–c) of Lemma 7.4 with `σ₀` and `f₀ ∈ [λ, Λ]`, `0 ∈ ∂D` and the face quadratic satisfies
`ϱ_p|x'|² ≤ p(x') ≤ ϱ_p⁻¹|x'|²` ([S] p. 28, from (7.1), (7.4)), then for some `l_h = γ x_n`,
`|γ| ≤ C₀`, the rescaling `ũ(x) = (w - l_h)(ϱ₀x)/ϱ₀²` on `ϱ₀⁻¹ D` satisfies the estimates of
`PtData` (with the same `f₀`). The constants may depend on `ϱ_p`. (The first version, without
`0 ∈ closure D` and the face bounds, is false; see `QuadraticApproximationCounterexample.lean`.) -/
@[expose] def QuadraticApproximation (k α lam Lam ϱp : ℝ) : Prop :=
  0 < ϱp → ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ σ > 0, ∃ ϱ > 0, ϱ ≤ 1 ∧
    ∀ (f₀ : ℝ) (e : F) (D : Set F) (w g : F → ℝ) (Bq Bp : F →L[ℝ] F →L[ℝ] ℝ),
      lam ≤ f₀ → f₀ ≤ Lam → RescaledData k σ α f₀ lam Lam e D w g Bq Bp →
      (0 : F) ∈ closure D →
      (∀ x, ϱp * ‖tanPart e x‖ ^ 2 ≤ Bp (tanPart e x) (tanPart e x)) →
      (∀ x, Bp (tanPart e x) (tanPart e x) ≤ ϱp⁻¹ * ‖tanPart e x‖ ^ 2) →
      ∃ γ : ℝ, |γ| ≤ C₀ ∧ ∃ (A : F →L[ℝ] F) (Bq' : F →L[ℝ] F →L[ℝ] ℝ),
        PtData C₀ δ ε α f₀ e {x | ϱ • x ∈ D}
          (fun x => (w (ϱ • x) - γ * ⟪ϱ • x, e⟫) / ϱ ^ 2) (fun x => g (ϱ • x)) A Bq'

variable (m) in
/-- **[S] Lemma 7.6** in the shape used by the assembly, for a fixed direction `e` (proved in
`Boundary/Pointwise/PolynomialApproximation.lean` as `polynomialApproximation_holds` from the
one-step lemma). For every `C₀ ≥ 1` there are `δ₀, ε₀ > 0` and `r₀ ∈ (0, 1)` (depending on `C₀`,
`α`, `n`, and formally on `e` through the constants of the one-step lemma) such that under
`PtSetting` there are, for every `j`, `l_j = γ_j x_n` and `P_j(x) = ⟪A_j x, x⟫/2` (`A_j`
self-adjoint, `det A_j = 1`) with `|ũ - l_j - P_j| ≤ δ₀ r^{2+α}` in `Ω̃ ∩ B_r`, `r = r₀^j`. -/
@[expose] def PolynomialApproximation (α : ℝ) (e : F) : Prop :=
  ∀ C₀ : ℝ, 1 ≤ C₀ → ∃ δ > 0, ∃ ε > 0, ∃ r₀ > 0, r₀ < 1 ∧
    ∀ (D : Set F) (w g : F → ℝ) (A : F →L[ℝ] F) (Bq : F →L[ℝ] F →L[ℝ] ℝ),
      PtSetting C₀ δ ε α e D w g A Bq →
      ∀ j : ℕ, ∃ γ : ℝ, ∃ Aj : F →L[ℝ] F, (∀ v v', ⟪Aj v, v'⟫ = ⟪v, Aj v'⟫) ∧ Aj.det = 1 ∧
        ∀ x ∈ D, ‖x‖ < r₀ ^ j → |w x - γ * ⟪x, e⟫ - ⟪Aj x, x⟫ / 2| ≤ δ * (r₀ ^ j) ^ (2 + α)

/-! ### Monotonicity in `ε` and normalization of `f₀` -/

variable {C₀ δ ε α f₀ : ℝ} {e : EuclideanSpace ℝ (Fin (m + 1))}
  {D : Set (EuclideanSpace ℝ (Fin (m + 1)))} {w g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
  {A : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))}
  {Bq : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}

theorem PtData.mono_eps (H : PtData C₀ δ ε α f₀ e D w g A Bq) {ε' : ℝ} (hδ : 0 ≤ δ)
    (hε : ε ≤ ε') : PtData C₀ δ ε' α f₀ e D w g A Bq := by
  have h1 : ε * δ ≤ ε' * δ := mul_le_mul_of_nonneg_right hε hδ
  refine { H with rhs := ?_, bdry_q := ?_, q_small := ?_, bdry_p := ?_ }
  · intro x hx hx1
    exact (H.rhs x hx hx1).trans
      (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (norm_nonneg _) _))
  · intro x hx hx1
    exact (H.bdry_q x hx hx1).trans
      (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (norm_nonneg _) _))
  · exact H.q_small.trans h1
  · intro x hx hx1
    exact (H.bdry_p x hx hx1).trans
      (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (norm_nonneg _) _))

theorem PtSetting.mono_eps (H : PtSetting C₀ δ ε α e D w g A Bq) {ε' : ℝ} (hδ : 0 ≤ δ)
    (hε : ε ≤ ε') : PtSetting C₀ δ ε' α e D w g A Bq :=
  { H with toPtData := H.toPtData.mono_eps hδ hε }

theorem det_smul_clm (c : ℝ) (A : F →L[ℝ] F) : (c • A).det = c ^ (m + 1) * A.det := by
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
    finrank_euclideanSpace_fin, ← ContinuousLinearMap.det]

/-- **Normalization `f₀ ↦ 1`** ([S] p. 28, "we divide `u` by `f(0)`"): multiply `w` by `c` with
`c^n f₀ = 1`. -/
theorem PtData.scale (H : PtData C₀ δ ε α f₀ e D w g A Bq) {c C₀' δ' : ℝ} (hc : 0 < c)
    (hε : 0 ≤ ε) (hcf : c ^ (m + 1) * f₀ = 1) (hC1 : c * C₀ ≤ C₀')
    (hC2 : c⁻¹ * C₀ ≤ C₀') (hC0 : 0 < C₀) (hd1 : c * δ ≤ δ') (hd2 : c ^ (m + 1) * δ ≤ δ')
    (hd3 : δ ≤ δ') :
    PtData C₀' δ' ε α 1 e D (fun x => c * w x) (fun x => c ^ (m + 1) * g x) (c • A) Bq := by
  have hcn : 0 < c ^ (m + 1) := pow_pos hc _
  have hP : ∀ x : F, 0 ≤ ‖x‖ ^ (2 + α) := fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hPa : ∀ x : F, 0 ≤ ‖x‖ ^ α := fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hsm : ∀ x : F, (c • A) x = c • A x := fun x => rfl
  refine
    { rhs := fun x hx hx1 => ?_
      close := fun x hx hx1 => ?_
      symm := fun v v' => ?_
      psd := fun v => ?_
      det_eq := ?_
      norm_le := ?_
      p_lower := fun x => ?_
      p_upper := fun x => ?_
      bdry_q := fun x hx hx1 => ?_
      q_small := ?_
      bdry_p := fun x hx hx1 => ?_ }
  · have h1 := H.rhs x hx hx1
    have e1 : c ^ (m + 1) * g x - 1 = c ^ (m + 1) * (g x - f₀) := by rw [mul_sub, hcf]
    rw [e1, abs_mul, abs_of_pos hcn]
    calc c ^ (m + 1) * |g x - f₀| ≤ c ^ (m + 1) * (ε * δ * ‖x‖ ^ α) :=
          mul_le_mul_of_nonneg_left h1 hcn.le
      _ = ε * (c ^ (m + 1) * δ) * ‖x‖ ^ α := by ring
      _ ≤ ε * δ' * ‖x‖ ^ α := by gcongr
  · have h1 := H.close x hx hx1
    rw [hsm, real_inner_smul_left]
    have e1 : c * w x - c * ⟪A x, x⟫ / 2 = c * (w x - ⟪A x, x⟫ / 2) := by ring
    rw [e1, abs_mul, abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_left h1 hc.le).trans hd1
  · rw [hsm, hsm, real_inner_smul_left, real_inner_smul_right, H.symm]
  · rw [hsm, real_inner_smul_left]; exact mul_nonneg hc.le (H.psd v)
  · rw [det_smul_clm, H.det_eq, hcf]
  · refine (norm_smul_le c A).trans ?_
    rw [Real.norm_of_nonneg hc.le]
    exact (mul_le_mul_of_nonneg_left H.norm_le hc.le).trans hC1
  · have h1 := H.p_lower x
    rw [hsm, real_inner_smul_left]
    have hC' : 0 < C₀' := lt_of_lt_of_le (by positivity) hC2
    have h2 : C₀'⁻¹ ≤ c * C₀⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hC']
      have : c⁻¹ * C₀ * (c * C₀⁻¹) = 1 := by field_simp
      calc (1 : ℝ) = c⁻¹ * C₀ * (c * C₀⁻¹) := this.symm
        _ ≤ C₀' * (c * C₀⁻¹) := mul_le_mul_of_nonneg_right hC2 (by positivity)
        _ = c * C₀⁻¹ * C₀' := by ring
    calc C₀'⁻¹ * ‖tanPart e x‖ ^ 2 ≤ c * C₀⁻¹ * ‖tanPart e x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = c * (C₀⁻¹ * ‖tanPart e x‖ ^ 2) := by ring
      _ ≤ c * (⟪A (tanPart e x), tanPart e x⟫ / 2) := mul_le_mul_of_nonneg_left h1 hc.le
      _ = c * ⟪A (tanPart e x), tanPart e x⟫ / 2 := by ring
  · have h1 := H.p_upper x
    rw [hsm, real_inner_smul_left]
    calc c * ⟪A (tanPart e x), tanPart e x⟫ / 2 = c * (⟪A (tanPart e x), tanPart e x⟫ / 2) := by
          ring
      _ ≤ c * (C₀ * ‖tanPart e x‖ ^ 2) := mul_le_mul_of_nonneg_left h1 hc.le
      _ = c * C₀ * ‖tanPart e x‖ ^ 2 := by ring
      _ ≤ C₀' * ‖tanPart e x‖ ^ 2 := mul_le_mul_of_nonneg_right hC1 (sq_nonneg _)
  · exact (H.bdry_q x hx hx1).trans (by gcongr)
  · exact H.q_small.trans (by gcongr)
  · have h1 := H.bdry_p x hx hx1
    rw [hsm, real_inner_smul_left]
    have e1 : c * w x - c * ⟪A (tanPart e x), tanPart e x⟫ / 2 =
        c * (w x - ⟪A (tanPart e x), tanPart e x⟫ / 2) := by ring
    rw [e1, abs_mul, abs_of_pos hc]
    calc c * |w x - ⟪A (tanPart e x), tanPart e x⟫ / 2| ≤ c * (ε * δ * ‖x‖ ^ (2 + α)) :=
          mul_le_mul_of_nonneg_left h1 hc.le
      _ = ε * (c * δ) * ‖x‖ ^ (2 + α) := by ring
      _ ≤ ε * δ' * ‖x‖ ^ (2 + α) := by gcongr

end MongeAmpere.BoundaryExpansion

end
