/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.ClassD
public import MongeAmpere.Viscosity.ClassicalSolution
public import MongeAmpere.Dirichlet.Smooth.Estimate.BoundaryLinearAlgebra
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Convex.Mul

/-!
# Quadratic barriers for Savin's §5

Source: O. Savin, JAMS 2013 (arXiv 1101.5436), §5, p. 19–20 (barrier `v` of Lemma 5.4) and p. 20
(barrier `v` of Lemma 5.5).

All of Savin's barriers in §5 are quadratic polynomials
`Q(x) = α/2 ‖x‖² + γ/2 ⟪w, x⟫² + ⟪b, x⟫ + c` (`quadB`), whose Hessian is `α I + γ w ⊗ w` with
determinant `α^{n-1}(α + γ‖w‖²)` (`det_hessian_quadB`, from the library's
`MongeAmpere.det_smul_id_add_smul_rankOneSelf`).

## Main results

* `detHessianGE_quadB`: `det D²Q ≥ lam` in the viscosity sense (via the library's
  `detHessianGE_of_classical`).
* `coe_le_bdryValue_of_le_data`: a convex continuous `v ≤ φ` on `∂Ω` lies below the boundary
  values of `u` when `u = φ` on `∂Ω` in the sense of Definition 2.5 (the convex envelope `φ*`
  lies above every convex minorant of `φ`).
* `le_of_barrier`: Savin's Proposition 2.2 with a quadratic lower barrier.
* `lower_cone`: first step of Savin's Lemma 5.5: every `u ∈ D⁰_μ(∞, …, ∞)` satisfies
  `u ≥ δ|x'| - N x_n` with `δ = μ²/2`, `N = Λ δ^{-(n-1)} μ⁻¹`.
-/

public section

open Set Filter Topology Metric MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace

namespace MongeAmpere.LocalizationClass

open MongeAmpere.BoundaryViscosity

variable {m : ℕ}

/-! ### Coordinates and inner products -/

theorem inner_en (x : Ep m) : ⟪en m, x⟫ = xn x := by
  simp [en, xn, EuclideanSpace.inner_single_left]

theorem inner_en_right (x : Ep m) : ⟪x, en m⟫ = xn x := by
  rw [real_inner_comm, inner_en]

theorem tanPart_of_xn_eq_zero {e : Ep m} (he : xn e = 0) : tanPart e = e := by
  simp [tanPart, he]

/-- For `e` tangential, `⟪e, x⟫ = ⟪e, x'⟫`. -/
theorem inner_tan_eq {e : Ep m} (he : xn e = 0) (x : Ep m) : ⟪e, x⟫ = ⟪e, tanPart x⟫ := by
  conv_lhs => rw [← tanPart_add x]
  rw [inner_add_right, real_inner_smul_right, inner_en_right, he, mul_zero, add_zero]

theorem abs_inner_tan_le {e : Ep m} (he : xn e = 0) (he1 : ‖e‖ = 1) (x : Ep m) :
    |⟪e, x⟫| ≤ ‖tanPart x‖ := by
  rw [inner_tan_eq he]
  simpa [he1] using abs_real_inner_le_norm e (tanPart x)

/-- A unit tangential vector `e` with `⟪e, x⟫ = |x'|` (needs `n ≥ 2`). -/
theorem exists_unit_tangent (hm : 0 < m) (x : Ep m) :
    ∃ e : Ep m, ‖e‖ = 1 ∧ xn e = 0 ∧ ⟪e, x⟫ = ‖tanPart x‖ := by
  by_cases hx : tanPart x = 0
  · refine ⟨EuclideanSpace.single (Fin.castSucc ⟨0, hm⟩) 1, by simp, ?_, ?_⟩
    · simp [xn]; omega
    · rw [hx, norm_zero, EuclideanSpace.inner_single_left, ← tanPart_castSucc, hx]
      simp
  · have hpos : 0 < ‖tanPart x‖ := norm_pos_iff.2 hx
    refine ⟨‖tanPart x‖⁻¹ • tanPart x, ?_, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    · rw [xn_smul, xn_tanPart, mul_zero]
    · have he : xn (‖tanPart x‖⁻¹ • tanPart x) = 0 := by rw [xn_smul, xn_tanPart, mul_zero]
      rw [inner_tan_eq he, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp

/-- `‖e - q e_n‖² = 1 + q²` for a unit tangential `e`. -/
theorem norm_sq_tan_sub (e : Ep m) (he : xn e = 0) (he1 : ‖e‖ = 1) (q : ℝ) :
    ‖e - q • en m‖ ^ 2 = 1 + q ^ 2 := by
  rw [norm_sq_eq]
  have h1 : tanPart (e - q • en m) = e := by
    simp [tanPart, xn_sub, xn_smul, xn_en, he]
  rw [h1, he1, xn_sub, xn_smul, xn_en, he]
  ring

/-! ### Quadratic barriers -/

/-- `Q(x) = α/2 ‖x‖² + γ/2 ⟪w, x⟫² + ⟪b, x⟫ + c`. -/
@[expose] noncomputable def quadB (α γ : ℝ) (w b : Ep m) (c : ℝ) (x : Ep m) : ℝ :=
  α / 2 * ‖x‖ ^ 2 + γ / 2 * ⟪w, x⟫ ^ 2 + ⟪b, x⟫ + c

theorem hasFDerivAt_quadB (α γ : ℝ) (w b : Ep m) (c : ℝ) (y : Ep m) :
    HasFDerivAt (quadB α γ w b c)
      (InnerProductSpace.toDual ℝ (Ep m) (α • y + (γ * ⟪w, y⟫) • w + b)) y := by
  have h1 := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (α / 2)
  have h2 := (((innerSL ℝ w).hasFDerivAt (x := y)).pow 2).const_mul (γ / 2)
  have h3 := (innerSL ℝ b).hasFDerivAt (x := y)
  have h := ((h1.add h2).add h3).add_const c
  refine h.congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply]
  ring

theorem gradient_quadB (α γ : ℝ) (w b : Ep m) (c : ℝ) :
    gradient (quadB α γ w b c) = fun y => α • y + (γ * ⟪w, y⟫) • w + b := by
  funext y
  exact (hasGradientAt_iff_hasFDerivAt.2 (hasFDerivAt_quadB α γ w b c y)).gradient

theorem hessian_quadB (α γ : ℝ) (w b : Ep m) (c : ℝ) (x : Ep m) :
    MongeAmpere.hessian (quadB α γ w b c) x =
      α • ContinuousLinearMap.id ℝ (Ep m) + γ • MongeAmpere.rankOneSelf w := by
  rw [MongeAmpere.hessian_def, gradient_quadB]
  have h := (((hasFDerivAt_id x).const_smul α).add
    (((innerSL ℝ w).hasFDerivAt (x := x)).smul_const w |>.const_smul γ)).add_const b
  convert h.fderiv using 2
  funext y
  simp [smul_smul]

theorem det_hessian_quadB {α : ℝ} (hα : α ≠ 0) (γ : ℝ) (w b : Ep m) (c : ℝ) (x : Ep m) :
    (MongeAmpere.hessian (quadB α γ w b c) x).det = α ^ m * (α + γ * ‖w‖ ^ 2) := by
  rw [hessian_quadB, MongeAmpere.det_smul_id_add_smul_rankOneSelf hα]
  simp

theorem contDiff_quadB (α γ : ℝ) (w b : Ep m) (c : ℝ) : ContDiff ℝ 2 (quadB α γ w b c) := by
  unfold quadB
  refine (((contDiff_const.mul (contDiff_norm_sq ℝ)).add
    (contDiff_const.mul ((contDiff_const.inner ℝ contDiff_id).pow 2))).add
    (contDiff_const.inner ℝ contDiff_id)).add contDiff_const

theorem continuous_quadB (α γ : ℝ) (w b : Ep m) (c : ℝ) : Continuous (quadB α γ w b c) :=
  (contDiff_quadB α γ w b c).continuous

theorem convexOn_quadB {α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ) (w b : Ep m) (c : ℝ) :
    ConvexOn ℝ univ (quadB α γ w b c) := by
  have h1 : ConvexOn ℝ univ (fun x : Ep m => ‖x‖ ^ 2) :=
    (convexOn_norm convex_univ).pow (fun _ _ => norm_nonneg _) 2
  have h2 : ConvexOn ℝ univ (fun x : Ep m => ⟪w, x⟫ ^ 2) := by
    have := (Even.convexOn_pow (𝕜 := ℝ) (even_two)).comp_linearMap
      ((innerSL ℝ w : Ep m →L[ℝ] ℝ) : Ep m →ₗ[ℝ] ℝ)
    simpa [Function.comp_def] using this
  have h3 : ConvexOn ℝ univ (fun x : Ep m => ⟪b, x⟫ + c) :=
    (((innerSL ℝ b : Ep m →L[ℝ] ℝ) : Ep m →ₗ[ℝ] ℝ).convexOn convex_univ).add_const c
  have := ((h1.smul (by positivity : 0 ≤ α / 2)).add (h2.smul (by positivity : 0 ≤ γ / 2))).add h3
  refine this.congr fun x _ => ?_
  simp [quadB, smul_eq_mul]
  ring

/-- `det D²Q ≥ lam` in the viscosity sense on any open convex set. -/
theorem detHessianGE_quadB {U : Set (Ep m)} (hU : IsOpen U) (hUc : Convex ℝ U) {α γ lam : ℝ}
    (hα : 0 < α)
    (hγ : 0 ≤ γ) (w b : Ep m) (c : ℝ) (hdet : lam ≤ α ^ m * (α + γ * ‖w‖ ^ 2)) :
    MongeAmpere.DetHessianGE U (quadB α γ w b c) lam :=
  MongeAmpere.detHessianGE_of_classical hU (contDiff_quadB α γ w b c).contDiffOn
    ((convexOn_quadB hα.le hγ w b c).subset (subset_univ U) hUc)
    fun x _ => by rw [det_hessian_quadB hα.ne']; exact hdet

/-- The expansion of `quadB` used for Savin's barriers. -/
theorem quadB_apply (α γ : ℝ) (w b : Ep m) (c : ℝ) (x : Ep m) :
    quadB α γ w b c x = α / 2 * ‖x‖ ^ 2 + γ / 2 * ⟪w, x⟫ ^ 2 + ⟪b, x⟫ + c := rfl

/-! ### Barriers below boundary values -/

/-- Convex continuous minorants of the data lie below the boundary values (Definition 2.5): the
closed convex hull of the data graph lies in the epigraph of `v`. -/
theorem coe_le_bdryValue_of_le_data {Ω : Set (Ep m)} {u : Ep m → ℝ} {φ : Ep m → EReal}
    {v : Ep m → ℝ} (hv : ConvexOn ℝ univ v) (hvc : Continuous v) (hu : HasBdryData Ω u φ)
    (hle : ∀ z ∈ frontier Ω, (v z : EReal) ≤ φ z) {z : Ep m} (hz : z ∈ frontier Ω) :
    (v z : EReal) ≤ bdryValue Ω u z := by
  by_contra hlt
  push Not at hlt
  obtain ⟨t, ht1, ht2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  have hmem : (z, t) ∈ bdryGraph Ω u := mem_bdryGraph_iff.2 ⟨hz, ht1.le⟩
  rw [hu] at hmem
  have hsub : closedConvexHull ℝ (dataGraph Ω φ) ⊆ {p : Ep m × ℝ | v p.1 ≤ p.2} := by
    refine closedConvexHull_min ?_ ?_ ?_
    · rintro p ⟨hp1, hp2⟩
      exact EReal.coe_le_coe_iff.1 ((hle p.1 hp1).trans hp2)
    · simpa using hv.convex_epigraph
    · exact isClosed_le (hvc.comp continuous_fst) continuous_snd
  have := hsub hmem.1
  exact absurd (EReal.coe_lt_coe_iff.1 ht2) (not_lt.2 this)

/-- A continuous minorant of `u` on `D` lies below the boundary values of `u` on `D`. -/
theorem coe_le_bdryValue_of_le {D : Set (Ep m)} {u ℓ : Ep m → ℝ} (hℓ : Continuous ℓ)
    (hle : ∀ x ∈ D, ℓ x ≤ u x) (z : Ep m) : (ℓ z : EReal) ≤ bdryValue D u z := by
  refine coe_le_bdryValue_of_forall fun s hs => ?_
  have hsub : closure (upperGraph D u) ⊆ {p : Ep m × ℝ | ℓ p.1 ≤ p.2} :=
    closure_minimal (fun p hp => (hle p.1 hp.1).trans hp.2)
      (isClosed_le (hℓ.comp continuous_fst) continuous_snd)
  exact hsub hs

/-- Boundary values increase when the domain shrinks. -/
theorem bdryValue_mono {D Ω : Set (Ep m)} (hDΩ : D ⊆ Ω) (u : Ep m → ℝ) (z : Ep m) :
    bdryValue Ω u z ≤ bdryValue D u z :=
  Filter.liminf_le_liminf_of_le (nhdsWithin_mono z hDΩ)

/-- Proposition 2.2 with a quadratic lower barrier: if `det D²Q ≥ Λ ≥ det D²u` and `Q ≤ u` on `∂D`
(boundary values of `u`), then `Q ≤ u` in `D`. -/
theorem le_of_barrier {D : Set (Ep m)} {u : Ep m → ℝ} {Lam α γ c : ℝ} {w b : Ep m}
    (hDo : IsOpen D) (hDc : Convex ℝ D) (hDb : Bornology.IsBounded D) (hu : ConvexOn ℝ D u)
    (hLE : MongeAmpere.DetHessianLE D u Lam) (hLam : 0 < Lam) (hα : 0 < α) (hγ : 0 ≤ γ)
    (hdet : Lam ≤ α ^ m * (α + γ * ‖w‖ ^ 2))
    (hbd : ∀ z ∈ frontier D, (quadB α γ w b c z : EReal) ≤ bdryValue D u z) :
    ∀ x ∈ D, quadB α γ w b c x ≤ u x :=
  le_of_detHessianGE_of_detHessianLE hDo hDc hDb
    ((convexOn_quadB hα.le hγ w b c).subset (subset_univ D) hDc) hu hLam le_rfl
    (detHessianGE_quadB hDo hDc hα hγ w b c hdet) hLE
    (bdryLE_of_continuousOn (continuous_quadB α γ w b c).continuousOn hbd)

/-! ### Savin, Lemma 5.5, first step -/

theorem IsClassD.norm_le_of_mem_closure {μ σ lam Lam : ℝ} {a : Fin m → EReal} {Ω : Set (Ep m)}
    {u : Ep m → ℝ} {φ : Ep m → EReal} {G : Set (Ep m)} (hD : IsClassD μ σ lam Lam a Ω u φ G)
    {z : Ep m} (hz : z ∈ closure Ω) : ‖z‖ ≤ μ⁻¹ := by
  have := (closure_mono hD.sub_ball).trans closure_ball_subset_closedBall hz
  simpa using this

/-- **Savin, Lemma 5.5, first step** (p. 20): every `u ∈ D⁰_μ(∞, …, ∞)` satisfies
`u ≥ δ|x'| - N x_n` with `δ = μ²/2`, `N = Λ δ^{-(n-1)} μ⁻¹`. Barrier
`v = δ(⟪e, x'⟫ + ½|x|²) + Λ δ^{1-n} x_n² - N x_n` for each unit tangential `e` (Savin uses
`δ|x'|` directly; the family of smooth barriers gives the same bound). -/
theorem lower_cone (hm : 0 < m) {μ lam Lam : ℝ} {Ω : Set (Ep m)} {u : Ep m → ℝ}
    {φ : Ep m → EReal} {G : Set (Ep m)} (hLam : 0 < Lam)
    (hD : IsClassD μ 0 lam Lam (fun _ => ⊤) Ω u φ G) :
    ∀ x ∈ Ω, μ ^ 2 / 2 * ‖tanPart x‖ - Lam / (μ ^ 2 / 2) ^ m * μ⁻¹ * xn x ≤ u x := by
  have hμ := hD.μ_pos
  have hμ1 := hD.μ_le_one
  set δ : ℝ := μ ^ 2 / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  set K : ℝ := Lam / δ ^ m with hK
  have hK0 : 0 < K := by positivity
  have hKδ : δ ^ m * K = Lam := by rw [hK]; field_simp
  intro x hx
  obtain ⟨e, he1, he, hex⟩ := exists_unit_tangent hm x
  have hval : ∀ y, quadB δ (2 * K) (en m) (δ • e - (K * μ⁻¹) • en m) 0 y =
      δ / 2 * ‖y‖ ^ 2 + K * xn y ^ 2 + δ * ⟪e, y⟫ - K * μ⁻¹ * xn y := by
    intro y
    rw [quadB_apply, inner_en, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      inner_en]
    ring
  have hdet : Lam ≤ δ ^ m * (δ + 2 * K * ‖en m‖ ^ 2) := by
    rw [norm_en]
    nlinarith [pow_pos hδ0 m]
  have hbd : ∀ z ∈ frontier Ω, (quadB δ (2 * K) (en m) (δ • e - (K * μ⁻¹) • en m) 0 z : EReal) ≤
      bdryValue Ω u z := by
    intro z hz
    refine coe_le_bdryValue_of_le_data (convexOn_quadB hδ0.le (by positivity) _ _ _)
      (continuous_quadB _ _ _ _ _) hD.bdry (fun y hy => ?_) hz
    obtain ⟨h0, h1⟩ := hD.data_top
    by_cases hy0 : y = 0
    · subst hy0
      rw [h0, hval]
      simp [xn_zero]
    · rw [h1 y hy hy0, hval]
      have hcl := frontier_subset_closure hy
      have hy1 := hD.norm_le_of_mem_closure hcl
      have hxn0 := hD.xn_nonneg_closure hcl
      have hxn1 : xn y ≤ μ⁻¹ := (le_abs_self _).trans ((abs_xn_le_norm y).trans hy1)
      have hey : ⟪e, y⟫ ≤ μ⁻¹ := (real_inner_le_norm e y).trans (by rw [he1, one_mul]; exact hy1)
      have hny : ‖y‖ ^ 2 ≤ μ⁻¹ ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy1 2
      have hq : K * xn y ^ 2 - K * μ⁻¹ * xn y ≤ 0 := by
        have : xn y * (xn y - μ⁻¹) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hxn0 (by linarith)
        nlinarith
      have h2 : δ / 2 * ‖y‖ ^ 2 ≤ 1 / 4 := by
        calc δ / 2 * ‖y‖ ^ 2 ≤ δ / 2 * μ⁻¹ ^ 2 := by gcongr
          _ = 1 / 4 := by rw [hδ]; field_simp; ring
      have h3 : δ * ⟪e, y⟫ ≤ 1 / 2 := by
        calc δ * ⟪e, y⟫ ≤ δ * μ⁻¹ := by gcongr
          _ = μ / 2 := by rw [hδ]; field_simp
          _ ≤ 1 / 2 := by linarith
      have : δ / 2 * ‖y‖ ^ 2 + K * xn y ^ 2 + δ * ⟪e, y⟫ - K * μ⁻¹ * xn y ≤ 1 := by linarith
      exact_mod_cast this
  have hv := le_of_barrier hD.isOpen hD.convex hD.isBounded hD.convexOn hD.detLE hLam hδ0
    (by positivity) hdet hbd x hx
  rw [hval, hex] at hv
  nlinarith [sq_nonneg ‖x‖, sq_nonneg (xn x)]

end MongeAmpere.LocalizationClass

end
