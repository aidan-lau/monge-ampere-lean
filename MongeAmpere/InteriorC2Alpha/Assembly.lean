/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.InteriorC2Alpha.ExpansionAtPoint
public import MongeAmpere.InteriorC2Alpha.QuadraticExpansionIteration
public import MongeAmpere.Statements.InteriorW2p.HasC2AlphaBound
public import MongeAmpere.Statements.InteriorW2p.IsSmoothUniformlyConvexDomain
import MongeAmpere.Statements.StrictConvexity.ExistsForallDiamSectionLe
import MongeAmpere.Convex.BoundaryConvexEnvelope
import MongeAmpere.Convex.SupportingPlane
import MongeAmpere.Viscosity.ConstantBounds
import MongeAmpere.Convex.ClosureConvexEnvelope
import MongeAmpere.ModelSolution.DerivativeConvergence
import MongeAmpere.Section.NearUnitDensity.ModelNearMinimum
import MongeAmpere.InteriorC2Alpha.FirstNormalization
import MongeAmpere.W2p.InnerParallelSet

/-!
# Theorem 2, conditional on (F7), (F8a), (F8b), (F8c), (F9)

The proof of Theorem 2 (`w2p:thm:2`): the choice of the constants, Step 4 (`w2p:thm2:step4`,
conclusion by Lemma Q) and the assembly. Steps 1–3 are `first_normalization`,
`second_normalization`, `exists_quadratic_expansion_at_point`.

The five external inputs used (through Lemma M and Lemma I) enter as explicit hypotheses that
are their public statements verbatim: (F7) `MongeAmpere.existsUnique_smooth_dirichlet`,
(F8a) `MongeAmpere.exists_abs_mul_norm_hessian_le`,
(F8b) `MongeAmpere.exists_holder_hessian_of_concave_elliptic`,
(F8c) `MongeAmpere.existsUnique_alexandrov_dirichlet`,
(F9) `MongeAmpere.exists_hasC2AlphaBound_of_nondivergence`. The 1990 Corollary 2(b)
(`cor2:b`, proved in this library) is imported.

Constants (as in the source, with the review fix for `F = 0`): `σ = δ_T/6`,
`μ₀ = min{μ₇, 4c, (σ/(2C₇))²}`, `ε_a' = min{μ₀(σ/(2C₇))², δ_T/4} > 0`; the height `h_a` is
chosen by Corollary 2(b) so that every section `S_{h_a}(x₀)`, `x₀ ∈ Ω_ρ`, has diameter at most
`η`, where `η ≤ ρ/2` and `F λ₁⁻¹ η^α ≤ min{ε_a', E_T (2C_Π)^{-α}}`. `F` is replaced by
`max F 0`; if `λ₂ < λ₁` the hypotheses are contradictory.

## Main results

* `exists_hasC2AlphaBound_of_isModelFamily`: Theorem 2 from Lemma M (`IsModelFamily`) and the
  conclusion of Lemma I.
* `exists_hasC2AlphaBound_of_inputs`: Theorem 2 from the five proved inputs.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology InnerProductSpace MeasureTheory
open scoped InnerProductSpace ContDiff

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- The convexity bound used for `B_{r_a}(x₀) ⊆ S_{h_a}(x₀)`: if `B̄_ρ(x₀) ⊆ Ω`, `u` convex,
`u ≤ 0` and `u(x₀) ≥ -M` there, then `u(x) - u(x₀) ≤ M |x - x₀| / ρ` for `|x - x₀| ≤ ρ`. -/
theorem thm2_sub_le {n : ℕ} {Ω : Set (E n)} {u : (E n) → ℝ} (hcv : ConvexOn ℝ Ω u) {x₀ x : E n}
    {ρ M : ℝ} (hρ : 0 < ρ) (hball : closedBall x₀ ρ ⊆ Ω) (hnp : ∀ y ∈ closedBall x₀ ρ, u y ≤ 0)
    (hM : -M ≤ u x₀) (hx : ‖x - x₀‖ ≤ ρ) : u x - u x₀ ≤ M * ‖x - x₀‖ / ρ := by
  set s := ‖x - x₀‖ with hs
  rcases (norm_nonneg (x - x₀)).eq_or_lt with h0 | hpos
  · rw [← hs] at h0
    have : x = x₀ := sub_eq_zero.1 (norm_eq_zero.1 h0.symm)
    rw [this, ← h0]; simp
  set z := x₀ + (ρ / s) • (x - x₀) with hz
  have hzb : z ∈ closedBall x₀ ρ := by
    rw [mem_closedBall, dist_eq_norm, hz, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), div_mul_cancel₀ _ hpos.ne']
  have hxz : x = (1 - s / ρ) • x₀ + (s / ρ) • z := by
    have hs0 : s ≠ 0 := hpos.ne'
    have : s / ρ * (ρ / s) = 1 := by field_simp
    rw [hz, smul_add, smul_smul, this, one_smul]
    module
  have h1 : u ((1 - s / ρ) • x₀ + (s / ρ) • z) ≤ (1 - s / ρ) • u x₀ + (s / ρ) • u z :=
    hcv.2 (hball (mem_closedBall_self hρ.le)) (hball hzb)
      (by rw [sub_nonneg, div_le_one hρ]; exact hx) (by positivity) (by ring)
  rw [← hxz, smul_eq_mul, smul_eq_mul] at h1
  have h2 := hnp z hzb
  have : u x - u x₀ ≤ s / ρ * (u z - u x₀) := by linarith
  calc u x - u x₀ ≤ s / ρ * (u z - u x₀) := this
    _ ≤ s / ρ * M := by gcongr; linarith
    _ = M * s / ρ := by ring

/-- **Theorem 2, Step 4** (`w2p:thm2:step4`): conclusion by Lemma Q. Let `V = Ω_ρ`-like with
`B̄_ρ(x) ⊆ Ω` for `x ∈ V`, `u` convex on `Ω` with `-M₀ ≤ u ≤ 0`, and suppose that at every
`x₀ ∈ V` there is a quadratic polynomial `P_{x₀}` with `|u - P_{x₀}| ≤ C₀ |x - x₀|^{2+α}` for
`|x - x₀| < r₀` and `‖D²P_{x₀}‖ ≤ B`. Then `u ∈ C^{2,α}(V)` with norm at most
`max{M₀, M₀/ρ, B, C_Q C₀, 2B/(r₀/2)^α}` (`C_Q` the constant of Lemma Q). Graph dependencies:
`w2p:lem:Q`, `w2p:thm2:step3`, `w2p:thm1b:step1`, `ext:w2p:F:convex`, `w2p:lem:I`. -/
theorem hasC2AlphaBound_of_pointwise_expansions {n : ℕ} {CQ : ℝ}
    (hQ : ∀ (V : Set (E n)) (r₀ α C₀ : ℝ) (u : (E n) → ℝ), IsOpen V → 0 < r₀ → 0 < α → α < 1 →
      0 < C₀ →
      (∀ x₀ ∈ V, ∃ (c : ℝ) (p : E n) (A : (E n) →L[ℝ] (E n)),
        (∀ v w, ⟪A v, w⟫_ℝ = ⟪v, A w⟫_ℝ) ∧
        ∀ x, ‖x - x₀‖ < r₀ → |u x - quadPoly c p A x| ≤ C₀ * ‖x - x₀‖ ^ (2 + α)) →
      ContDiffOn ℝ 2 u V ∧
      (∀ x₀ ∈ V, ∀ (c : ℝ) (p : E n) (A : (E n) →L[ℝ] (E n)),
        (∀ v w, ⟪A v, w⟫_ℝ = ⟪v, A w⟫_ℝ) →
        (∀ x, ‖x - x₀‖ < r₀ → |u x - quadPoly c p A x| ≤ C₀ * ‖x - x₀‖ ^ (2 + α)) →
        gradient u x₀ = p + A x₀ ∧ fderiv ℝ (gradient u) x₀ = A) ∧
      ∀ x₀ ∈ V, ∀ x₁ ∈ V, ‖x₀ - x₁‖ < r₀ / 2 →
        ‖fderiv ℝ (gradient u) x₀ - fderiv ℝ (gradient u) x₁‖ ≤ CQ * C₀ * ‖x₀ - x₁‖ ^ α ∧
        ‖fderiv ℝ (fderiv ℝ u) x₀ - fderiv ℝ (fderiv ℝ u) x₁‖ ≤ CQ * C₀ * ‖x₀ - x₁‖ ^ α)
    {Ω V : Set (E n)} {u : (E n) → ℝ} {ρ α M₀ r₀ C₀ B : ℝ} (hρ₀ : 0 < ρ) (hα₀ : 0 < α)
    (hα₁ : α < 1) (hM₀ : 0 < M₀) (hr₀ : 0 < r₀) (hC₀ : 0 < C₀) (hB : 0 ≤ B) (hVo : IsOpen V)
    (hVΩ : V ⊆ Ω) (hucv : ConvexOn ℝ Ω u) (hnp : ∀ x ∈ Ω, u x ≤ 0)
    (hlow : ∀ x ∈ Ω, -M₀ ≤ u x) (hballV : ∀ x ∈ V, closedBall x ρ ⊆ Ω)
    (hexp : ∀ x₀ ∈ V, ∃ (c' : ℝ) (p' : E n) (A' : (E n) →L[ℝ] (E n)),
      (∀ v w, ⟪A' v, w⟫_ℝ = ⟪v, A' w⟫_ℝ) ∧
      (∀ x, ‖x - x₀‖ < r₀ → |u x - quadPoly c' p' A' x| ≤ C₀ * ‖x - x₀‖ ^ (2 + α)) ∧
      ‖A'‖ ≤ B) :
    MongeAmpere.HasC2AlphaBound V u α
      (max M₀ (max (M₀ / ρ) (max B (max (CQ * C₀) (2 * B / (r₀ / 2) ^ α))))) := by
  have hbdV : ∀ x ∈ V, ∀ y ∈ closedBall x ρ, u y - u x ≤ M₀ := fun x hx y hy => by
    have := hnp y (hballV x hx hy)
    have := hlow x (hVΩ hx)
    linarith
  obtain ⟨hC2, hid, hhol⟩ := hQ V r₀ α C₀ u hVo hr₀ hα₀ hα₁ hC₀ fun x₀ hx₀ => by
    obtain ⟨c', p', A', hs, he, -⟩ := hexp x₀ hx₀
    exact ⟨c', p', A', hs, he⟩
  have hD2 : ∀ x ∈ V, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ B := fun x hx => by
    obtain ⟨c', p', A', hs, he, hA'⟩ := hexp x hx
    rw [norm_fderiv_fderiv_eq_norm_hessian, hessian_def, (hid x hx c' p' A' hs he).2]
    exact hA'
  refine ⟨hVo, hC2, fun x hx y hy => ⟨?_, ?_, ?_, ?_⟩⟩
  · refine le_trans ?_ (le_max_left _ _)
    exact abs_le.2 ⟨hlow x (hVΩ hx), (hnp x (hVΩ hx)).trans hM₀.le⟩
  · refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    have hdx : DifferentiableAt ℝ u x :=
      (hC2.differentiableOn (by norm_num) x hx).differentiableAt (hVo.mem_nhds hx)
    have hsupp := isSupportingAt_gradient_of_convexOn hucv (hVΩ hx) hdx
    have := hsupp.mul_norm_le hρ₀.le (hballV x hx) (hbdV x hx)
    have heq : ‖gradient u x‖ = ‖fderiv ℝ u x‖ := by
      rw [gradient, LinearIsometryEquiv.norm_map]
    rw [le_div_iff₀ hρ₀, ← heq, mul_comm]; exact this
  · exact (hD2 x hx).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))
  · rw [dist_eq_norm]
    rcases lt_or_ge ‖x - y‖ (r₀ / 2) with hxy | hxy
    · refine (hhol x hx y hy hxy).2.trans ?_
      gcongr
      exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _)))
    · have h1 : ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ 2 * B :=
        (norm_sub_le (fderiv ℝ (fderiv ℝ u) x) (fderiv ℝ (fderiv ℝ u) y)).trans
          (by linarith [hD2 x hx, hD2 y hy])
      have h2 : (r₀ / 2) ^ α ≤ ‖x - y‖ ^ α :=
        Real.rpow_le_rpow (by positivity) hxy hα₀.le
      have h3 : 0 < (r₀ / 2) ^ α := Real.rpow_pos_of_pos (by positivity) _
      have h4 : 2 * B ≤ 2 * B / (r₀ / 2) ^ α * ‖x - y‖ ^ α := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h3]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      refine h1.trans (h4.trans ?_)
      gcongr
      exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _)))

/-- **Theorem 2, Steps 1–3 at one point** (`w2p:thm2:step1`–`w2p:thm2:step3`), with the
section given by Corollary 2(b) (`hcor`) and the ball `B_{r_a}(x₀) ⊆ S_{h}(x₀)`,
`r_a = hρ/(4M₀)`, from the bounds `-M₀ ≤ u ≤ 0` and (F1)/(F2) (`ext:w2p:F:convex`). -/
theorem thm2_expansion_at {n : ℕ} (hn : 2 ≤ n) {CP : ℝ → ℝ} (hCP : IsModelFamily CP n)
    {α δT ET CPi CI : ℝ} (hα₀ : 0 < α) (hCPi : 1 ≤ CPi)
    (hI : ∀ (Ω₀ : Set (E n)) (u₀ f₀ : (E n) → ℝ) (E₀ : ℝ), IsNearParaboloid δT (1 / 2) Ω₀ u₀ →
        MongeAmpere.DetHessianGEFun Ω₀ u₀ f₀ → MongeAmpere.DetHessianLEFun Ω₀ u₀ f₀ →
            ContinuousOn f₀ Ω₀ →
        (∀ y ∈ Ω₀, |f₀ y - 1| ≤ E₀ * ‖y‖ ^ α) → E₀ * (2 * CPi) ^ α ≤ ET →
        ∃ (a : ℝ) (b : E n) (H : (E n) →L[ℝ] (E n)), (∀ v w, ⟪H v, w⟫_ℝ = ⟪v, H w⟫_ℝ) ∧
          (∀ y : E n, ‖y‖ < 1 / CPi →
            |u₀ y - (a + ⟪b, y⟫_ℝ + ⟪H y, y⟫_ℝ / 2)| ≤ CI * ‖y‖ ^ (2 + α)) ∧
          |a| + ‖b‖ + ‖H‖ ≤ CI)
    {Ω : Set (E n)} {f u : (E n) → ℝ} {lam₁ F : ℝ} (hlam₁ : 0 < lam₁) (hF : 0 ≤ F)
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hcv : ConvexOn ℝ Ω u)
    (hf_cont : ContinuousOn f Ω) (hf_lb : ∀ x ∈ Ω, lam₁ ≤ f x)
    (hf_hol : ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ F * dist x y ^ α)
    (hge : MongeAmpere.DetHessianGEFun Ω u f) (hle : MongeAmpere.DetHessianLEFun Ω u f)
    {ε μ σ η h ρ M₀ : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hμ : 0 < μ) (hμ₇ : μ ≤ lem7μ CP n)
    (hμc : μ ≤ 4 * sectC CP n) (hθ : lem7C CP n * (Real.sqrt μ + Real.sqrt (ε / μ)) ≤ σ)
    (hσ : σ ≤ 1 / 64) (hδ : σ + 2 * ε ≤ δT) (hδ4 : δT ≤ 1 / 4) (hη : 0 ≤ η)
    (hFε : F / lam₁ * η ^ α ≤ ε) (hFE : F / lam₁ * η ^ α * (2 * CPi) ^ α ≤ ET)
    (hρ₀ : 0 < ρ) (hηρ : η ≤ ρ) (hh : 0 < h) (hM₀ : 0 < M₀) (hhM : h ≤ M₀)
    (hnp : ∀ x ∈ Ω, u x ≤ 0) (hlow : ∀ x ∈ Ω, -M₀ ≤ u x) {x₀ : E n} (hx₀ : x₀ ∈ Ω)
    (hball : closedBall x₀ ρ ⊆ Ω)
    (hcor : ∀ p, IsSupportingAt Ω u x₀ p →
      Metric.diam {x ∈ closure Ω | u x ≤ u x₀ + ⟪p, x - x₀⟫_ℝ + h} ≤ η) :
    ∃ (c' : ℝ) (p' : E n) (A' : (E n) →L[ℝ] (E n)), (∀ v w, ⟪A' v, w⟫_ℝ = ⟪v, A' w⟫_ℝ) ∧
      (∀ x, ‖x - x₀‖ < 1 / (CPi * (Real.sqrt (sectC₁ CP n) * (4 * n / (h * ρ / (4 * M₀))) /
          Real.sqrt μ)) →
        |u x - quadPoly c' p' A' x| ≤ μ * (h / sectM₁ n) * CI *
          (Real.sqrt (sectC₁ CP n) * (4 * n / (h * ρ / (4 * M₀))) / Real.sqrt μ) ^ (2 + α) *
            ‖x - x₀‖ ^ (2 + α)) ∧
      ‖A'‖ ≤ μ * (h / sectM₁ n) *
        (Real.sqrt (sectC₁ CP n) * (4 * n / (h * ρ / (4 * M₀))) / Real.sqrt μ) ^ 2 * CI := by
  obtain ⟨p, hp⟩ := exists_isSupportingAt hΩo hcv hx₀
  set S := sectionOf Ω u p (u x₀ - ⟪p, x₀⟫_ℝ + h) with hS
  have hmemS : ∀ x, x ∈ S ↔ x ∈ Ω ∧ u x < ⟪p, x⟫_ℝ + (u x₀ - ⟪p, x₀⟫_ℝ + h) :=
    fun x => Iff.rfl
  have hsub : S ⊆ {x ∈ closure Ω | u x ≤ u x₀ + ⟪p, x - x₀⟫_ℝ + h} := fun x hx => by
    obtain ⟨hx1, hx2⟩ := (hmemS x).1 hx
    refine ⟨subset_closure hx1, ?_⟩
    rw [inner_sub_right]
    linarith only [hx2]
  have hcb : Bornology.IsBounded {x ∈ closure Ω | u x ≤ u x₀ + ⟪p, x - x₀⟫_ℝ + h} :=
    hΩb.closure.subset (sep_subset _ _)
  have hSd : Metric.diam S ≤ η := (Metric.diam_mono hsub hcb).trans (hcor p hp)
  have hSb : Bornology.IsBounded S := hcb.subset hsub
  have hx₀S : x₀ ∈ S := (hmemS x₀).2 ⟨hx₀, by linarith only [hh]⟩
  have hScl : closure S ⊆ Ω := by
    refine (closure_minimal (fun x hx => ?_) isClosed_closedBall).trans
      ((closedBall_subset_closedBall hηρ).trans hball)
    exact mem_closedBall.2 ((dist_le_diam_of_mem hSb hx hx₀S).trans hSd)
  have hbd : ∀ y ∈ closedBall x₀ ρ, u y - u x₀ ≤ M₀ := fun y hy => by
    have := hnp y (hball hy)
    have := hlow x₀ hx₀
    linarith
  have hpn := hp.mul_norm_le hρ₀.le hball hbd
  have hr0 : 0 < h * ρ / (4 * M₀) := by positivity
  have hrS : ball x₀ (h * ρ / (4 * M₀)) ⊆ S := fun x hx => by
    have hxr : ‖x - x₀‖ < h * ρ / (4 * M₀) := mem_ball_iff_norm.1 hx
    have hrρ : h * ρ / (4 * M₀) ≤ ρ := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hxρ : ‖x - x₀‖ ≤ ρ := by linarith only [hxr, hrρ]
    have hxΩ : x ∈ Ω := hball (by rw [mem_closedBall, dist_eq_norm]; exact hxρ)
    have h1 := thm2_sub_le hcv hρ₀ hball (fun y hy => hnp y (hball hy)) (hlow x₀ hx₀) hxρ
    have h2 : -(‖p‖ * ‖x - x₀‖) ≤ ⟪p, x - x₀⟫_ℝ :=
      (abs_le.1 (abs_real_inner_le_norm p (x - x₀))).1
    have h3 : ‖p‖ ≤ M₀ / ρ := by rw [le_div_iff₀ hρ₀]; linarith only [hpn]
    have h4 : M₀ * ‖x - x₀‖ / ρ < h / 4 := by
      rw [div_lt_iff₀ hρ₀]
      have : M₀ * ‖x - x₀‖ < M₀ * (h * ρ / (4 * M₀)) := mul_lt_mul_of_pos_left hxr hM₀
      have e : M₀ * (h * ρ / (4 * M₀)) = h / 4 * ρ := by field_simp
      linarith only [this, e]
    have h5 : ‖p‖ * ‖x - x₀‖ ≤ M₀ * ‖x - x₀‖ / ρ := by
      rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    refine (hmemS x).2 ⟨hxΩ, ?_⟩
    have : ⟪p, x⟫_ℝ - ⟪p, x₀⟫_ℝ = ⟪p, x - x₀⟫_ℝ := (inner_sub_right _ _ _).symm
    linarith only [this, h1, h2, h4, h5, hh]
  exact exists_quadratic_expansion_at_point hn hCP hα₀ hCPi hI hlam₁ hF hΩo hcv hf_cont hf_lb hf_hol hge hle hε hε2 hμ
    hμ₇ hμc hθ hσ hδ hδ4 hη hFε hFE hx₀ hp hh hr0 hSb hScl hSd hrS

/-- The constants `σ = δ_T/6`, `μ₀ = min{μ₇, 4c, (σ/(2C₇))²}` and
`ε_a' = min{μ₀(σ/(2C₇))², δ_T/4}` of the proof of Theorem 2 (with a case the source omits:
`ε_a' > 0` even when `F = 0`): `θ = C₇(μ₀^{1/2} + (ε_a'/μ₀)^{1/2}) ≤ σ ≤ 1/64` and
`σ + 2ε_a' ≤ δ_T`. -/
theorem thm2_constants {n : ℕ} (hn : 2 ≤ n) {CP : ℝ → ℝ} (hCP : IsModelFamily CP n) {δT : ℝ}
    (hδT0 : 0 < δT) (hδT : δT ≤ 1 / 64) :
    ∃ σ μ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < μ ∧ μ ≤ lem7μ CP n ∧ μ ≤ 4 * sectC CP n ∧
      lem7C CP n * (Real.sqrt μ + Real.sqrt (ε / μ)) ≤ σ ∧ σ ≤ 1 / 64 ∧ σ + 2 * ε ≤ δT := by
  have : NeZero n := ⟨by omega⟩
  have hc0 := hCP.c_pos
  have hC₇0 : 0 < lem7C CP n := by
    have := hCP.sq_le_lem7C
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hσ0 : 0 < δT / 6 := by positivity
  have hq0 : 0 < δT / 6 / (2 * lem7C CP n) := by positivity
  have hμ₇0 : 0 < lem7μ CP n := by
    unfold lem7μ; have := sectRho₂_pos n; positivity
  set q := δT / 6 / (2 * lem7C CP n) with hq
  set μ₀ := min (lem7μ CP n) (min (4 * sectC CP n) (q ^ 2)) with hμ₀
  have hμ₀0 : 0 < μ₀ := lt_min hμ₇0 (lt_min (by positivity) (by positivity))
  set ε := min (μ₀ * q ^ 2) (δT / 4) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hεδ : ε ≤ δT / 4 := min_le_right _ _
  refine ⟨δT / 6, μ₀, ε, hε0, by linarith, hμ₀0, min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _), ?_, by linarith, by linarith⟩
  have h1 : Real.sqrt μ₀ ≤ q := by
    rw [Real.sqrt_le_left hq0.le]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have h2 : Real.sqrt (ε / μ₀) ≤ q := by
    rw [Real.sqrt_le_left hq0.le, div_le_iff₀ hμ₀0]
    linarith [min_le_left (μ₀ * q ^ 2) (δT / 4)]
  calc lem7C CP n * (Real.sqrt μ₀ + Real.sqrt (ε / μ₀)) ≤ lem7C CP n * (q + q) := by gcongr
    _ = δT / 6 := by rw [hq]; field_simp; ring

/-- The smallness `η` of the sections: `0 < η ≤ ρ`, `F λ₁⁻¹ η^α ≤ ε` and
`F λ₁⁻¹ η^α (2C_Π)^α ≤ E_T`. -/
theorem thm2_eta {α ε ET CPi F lam₁ ρ : ℝ} (hα₀ : 0 < α) (hε0 : 0 < ε) (hET0 : 0 < ET)
    (hCPi : 1 ≤ CPi) (hF : 0 ≤ F) (hlam₁ : 0 < lam₁) (hρ₀ : 0 < ρ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ρ ∧ F / lam₁ * η ^ α ≤ ε ∧ F / lam₁ * η ^ α * (2 * CPi) ^ α ≤ ET := by
  set X := F / lam₁ * (2 * CPi) ^ α with hX
  have hX0 : 0 ≤ X := by positivity
  have h2C : 1 ≤ (2 * CPi) ^ α := Real.one_le_rpow (by linarith) hα₀.le
  set m := min ε ET with hm
  have hm0 : 0 < m := lt_min hε0 hET0
  set η := min ρ ((m / (X + 1)) ^ (1 / α)) with hη
  have hη0 : 0 < η := lt_min hρ₀ (Real.rpow_pos_of_pos (by positivity) _)
  have hηα : η ^ α ≤ m / (X + 1) := by
    calc η ^ α ≤ ((m / (X + 1)) ^ (1 / α)) ^ α :=
          Real.rpow_le_rpow hη0.le (min_le_right _ _) hα₀.le
      _ = m / (X + 1) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα₀.ne', Real.rpow_one]
  have hXm : X * η ^ α ≤ m := by
    calc X * η ^ α ≤ X * (m / (X + 1)) := by gcongr
      _ ≤ m := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have e : F / lam₁ * η ^ α * (2 * CPi) ^ α = X * η ^ α := by rw [hX]; ring
  have h1 : F / lam₁ * η ^ α ≤ F / lam₁ * η ^ α * (2 * CPi) ^ α :=
    le_mul_of_one_le_right (by positivity) h2C
  refine ⟨η, hη0, min_le_left _ _, ?_, ?_⟩
  · linarith [min_le_left ε ET]
  · linarith [min_le_right ε ET]

/-- **Theorem 2** (`w2p:thm:2`) from Lemma M (`hCP : IsModelFamily CP n`) and the conclusion
`hI` of Lemma I (`exists_quadratic_expansion_at_zero`) with constants `δ_T ≤ 1/64`, `E_T > 0`, `C_Π
≥ 1`, `C_I`: the
statement of `MongeAmpere.exists_hasC2AlphaBound_of_holder_density`. Graph dependencies:
`w2p:thm2:step4`,
`w2p:thm2:step1`, `w2p:thm1b:step1`, `ext:1990:cor:2`, `ext:1990:lem:L`. -/
theorem exists_hasC2AlphaBound_of_isModelFamily {n : ℕ} (hn : 2 ≤ n) {CP : ℝ → ℝ}
    (hCP : IsModelFamily CP n)
    {α δT ET CPi CI : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hδT0 : 0 < δT) (hδT : δT ≤ 1 / 64)
    (hET0 : 0 < ET) (hCPi : 1 ≤ CPi) (hCI : 0 < CI)
    (hI : ∀ (Ω₀ : Set (E n)) (u₀ f₀ : (E n) → ℝ) (E₀ : ℝ), IsNearParaboloid δT (1 / 2) Ω₀ u₀ →
        MongeAmpere.DetHessianGEFun Ω₀ u₀ f₀ → MongeAmpere.DetHessianLEFun Ω₀ u₀ f₀ →
            ContinuousOn f₀ Ω₀ →
        (∀ y ∈ Ω₀, |f₀ y - 1| ≤ E₀ * ‖y‖ ^ α) → E₀ * (2 * CPi) ^ α ≤ ET →
        ∃ (a : ℝ) (b : E n) (H : (E n) →L[ℝ] (E n)), (∀ v w, ⟪H v, w⟫_ℝ = ⟪v, H w⟫_ℝ) ∧
          (∀ y : E n, ‖y‖ < 1 / CPi →
            |u₀ y - (a + ⟪b, y⟫_ℝ + ⟪H y, y⟫_ℝ / 2)| ≤ CI * ‖y‖ ^ (2 + α)) ∧
          |a| + ‖b‖ + ‖H‖ ≤ CI)
    {lam₁ lam₂ F ρ : ℝ} (hlam₁ : 0 < lam₁) (hρ₀ : 0 < ρ) :
    ∃ C : ℝ, ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) (f u : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen Ω → Convex ℝ Ω → Metric.ball 0 1 ⊆ Ω → Ω ⊆ Metric.ball 0 n →
      ContinuousOn f (closure Ω) → (∀ x ∈ closure Ω, lam₁ ≤ f x ∧ f x ≤ lam₂) →
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |f x - f y| ≤ F * dist x y ^ α) →
      ContinuousOn u (closure Ω) → ConvexOn ℝ Ω u →
      MongeAmpere.DetHessianGEFun Ω u f → MongeAmpere.DetHessianLEFun Ω u f →
      (∀ x ∈ frontier Ω, u x = 0) →
      MongeAmpere.HasC2AlphaBound {x ∈ Ω | ρ < Metric.infDist x (frontier Ω)} u α C := by
  have : NeZero n := ⟨by omega⟩
  -- the degenerate case `λ₂ < λ₁`
  rcases lt_or_ge lam₂ lam₁ with hlam | hlam
  · refine ⟨0, fun Ω f u _ _ hB1 _ _ hfb => ?_⟩
    have h0 := hfb 0 (subset_closure (hB1 (mem_ball_self one_pos)))
    exact absurd (h0.1.trans h0.2) (not_le.2 hlam)
  have hlam₂ : 0 < lam₂ := hlam₁.trans_le hlam
  have hF'0 : 0 ≤ max F 0 := le_max_right _ _
  obtain ⟨σ, μ₀, ε, hε0, hε2, hμ₀0, hμ₀₇, hμ₀c, hθ, hσ, hδ⟩ := thm2_constants hn hCP hδT0 hδT
  obtain ⟨η, hη0, hηρ, hFε, hFE⟩ := thm2_eta hα₀ hε0 hET0 hCPi hF'0 hlam₁ hρ₀
  -- Corollary 2(b) gives the height `h`
  have hδ₀0 : 0 < lam₁ ^ ((n : ℝ)⁻¹) * ρ ^ 2 / 2 := by
    have := Real.rpow_pos_of_pos hlam₁ ((n : ℝ)⁻¹); positivity
  obtain ⟨ρ₀, hρ₀0, hcor⟩ := MongeAmpere.exists_forall_diam_section_le (n := n)
    (R := n) (by exact_mod_cast (by omega : 0 < n)) hlam₁ hlam hδ₀0
    (fun _ _ _ _ _ => le_rfl : MonotoneOn (fun _ : ℝ => (0 : ℝ)) (Ici 0)) (fun _ _ => le_rfl) hη0
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, M₀ = lam₂ ^ ((n : ℝ)⁻¹) * n ^ 2 / 2 := ⟨_, rfl⟩
  have hM₀0 : 0 < M₀ := by
    have := Real.rpow_pos_of_pos hlam₂ ((n : ℝ)⁻¹)
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [hM₀]; positivity
  obtain ⟨h, hh0, hhρ₀, hhM⟩ : ∃ h : ℝ, 0 < h ∧ h < ρ₀ ∧ h ≤ M₀ :=
    ⟨min (ρ₀ / 2) M₀, lt_min (by positivity) hM₀0,
      lt_of_le_of_lt (min_le_left _ _) (by linarith), min_le_right _ _⟩
  -- the constants of Steps 3 and 4
  obtain ⟨K, hK⟩ : ∃ K : ℝ,
      K = Real.sqrt (sectC₁ CP n) * (4 * n / (h * ρ / (4 * M₀))) / Real.sqrt μ₀ := ⟨_, rfl⟩
  have hK0 : 0 < K := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have := Real.sqrt_pos.2 hμ₀0
    have := Real.sqrt_pos.2 (by linarith [hCP.one_le_C₁] : (0 : ℝ) < sectC₁ CP n)
    rw [hK]; positivity
  have hr₀ : 0 < 1 / (CPi * K) := by
    have : 0 < CPi := by linarith
    positivity
  have hC₀ : 0 < μ₀ * (h / sectM₁ n) * CI * K ^ (2 + α) := by
    have := sectM₁_pos n; have := Real.rpow_pos_of_pos hK0 (2 + α); positivity
  have hB : 0 ≤ μ₀ * (h / sectM₁ n) * K ^ 2 * CI := by have := sectM₁_pos n; positivity
  obtain ⟨CQ, -, hQ⟩ := exists_hessian_holder_of_pointwise_expansions (n := n)
  refine ⟨max M₀ (max (M₀ / ρ) (max (μ₀ * (h / sectM₁ n) * K ^ 2 * CI)
    (max (CQ * (μ₀ * (h / sectM₁ n) * CI * K ^ (2 + α)))
      (2 * (μ₀ * (h / sectM₁ n) * K ^ 2 * CI) / (1 / (CPi * K) / 2) ^ α)))),
    fun Ω f u hΩo hΩc hB1 hBn hfc hfb hfh huc hucv hge hle hu0 => ?_⟩
  have hΩb : Bornology.IsBounded Ω := isBounded_ball.subset hBn
  have hfΩ : ∀ x ∈ Ω, lam₁ ≤ f x := fun x hx => (hfb x (subset_closure hx)).1
  have hGE : DetHessianGE Ω u lam₁ := detHessianGE_of_detHessianGEFun hge hfΩ
  have hLE : DetHessianLE Ω u lam₂ :=
    detHessianLE_of_detHessianLEFun hle fun x hx => (hfb x (subset_closure hx)).2
  have hnp : ∀ x ∈ Ω, u x ≤ 0 := fun x hx => thm2_nonpos hΩb huc hucv hu0 x (subset_closure hx)
  have hlow : ∀ x ∈ Ω, -M₀ ≤ u x := by
    rw [hM₀]; exact thm2_neg_le hlam₂ hΩo hΩc hBn huc hu0 hLE
  have hfh' : ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ max F 0 * dist x y ^ α := fun x hx y hy =>
    (hfh x (subset_closure hx) y (subset_closure hy)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))
  have hballV : ∀ x ∈ {x ∈ Ω | ρ < infDist x (frontier Ω)}, closedBall x ρ ⊆ Ω := fun x hx =>
    (closedBall_subset_ball (by linarith [hx.2] : ρ < (ρ + infDist x (frontier Ω)) / 2)).trans
      (ball_subset_of_isOpen_of_lt_infDist_frontier hΩo hx.1 (by linarith [hx.2]))
  refine hasC2AlphaBound_of_pointwise_expansions hQ hρ₀ hα₀ hα₁ hM₀0 hr₀ hC₀ hB
      (isOpen_innerParallel hΩo ρ) (sep_subset _ _)
    hucv hnp hlow hballV fun x₀ hx₀ => ?_
  -- Corollary 2(b) at `x₀`
  have hcor' : ∀ p, IsSupportingAt Ω u x₀ p →
      Metric.diam {x ∈ closure Ω | u x ≤ u x₀ + ⟪p, x - x₀⟫_ℝ + h} ≤ η := fun p hp => by
    have henv : ((u x₀ + lam₁ ^ ((n : ℝ)⁻¹) * ρ ^ 2 / 2 : ℝ) : EReal) ≤
        convexEnvelope Ω (fun _ => 0) x₀ := by
      have h1 := thm2_le_neg hlam₁ hρ₀ (hballV x₀ hx₀)
        ((huc.mono subset_closure).mono (hballV x₀ hx₀))
        (fun y hy => hnp y (hballV x₀ hx₀ hy)) hGE
      have h2 := le_convexEnvelope_of_forall_le (Ω := Ω) (f := fun _ => (0 : ℝ)) (m := 0)
        (fun _ _ => le_rfl) x₀
      exact le_trans (EReal.coe_le_coe_iff.2 (by linarith)) h2
    exact hcor Ω (fun _ => 0) u x₀ p hΩo ⟨0, hB1 (mem_ball_self one_pos)⟩ hΩc hBn
      continuousOn_const (fun _ _ _ _ => by simp) huc hucv hGE hLE hu0 hx₀.1 henv hp h
      ⟨hh0, hhρ₀⟩
  have := thm2_expansion_at hn hCP hα₀ hCPi hI hlam₁ hF'0 hΩo hΩb hucv
    (hfc.mono subset_closure) hfΩ hfh' hge hle hε0 hε2 hμ₀0 hμ₀₇ hμ₀c hθ hσ hδ (by linarith)
    hη0.le hFε hFE hρ₀ hηρ hh0 hM₀0 hhM hnp hlow hx₀.1 (hballV x₀ hx₀) hcor'
  rw [← hK] at this
  exact this

/-- **Theorem 2** (`w2p:thm:2`), conditional on (F7), (F8a), (F8b), (F8c), (F9): the hypotheses
`hF7`, `hF8a`, `hF8b`, `hF8c`, `hF9` are the public statements of
`MongeAmpere.existsUnique_smooth_dirichlet`, `MongeAmpere.exists_abs_mul_norm_hessian_le`,
`MongeAmpere.exists_holder_hessian_of_concave_elliptic`,
`MongeAmpere.existsUnique_alexandrov_dirichlet` and
`MongeAmpere.exists_hasC2AlphaBound_of_nondivergence`, verbatim; the remaining binders and the
conclusion are those of the public `MongeAmpere.exists_hasC2AlphaBound_of_holder_density`. They are
used through Lemma M (`exists_model_bounds`, for Lemma 7) and Lemma I
(`exists_quadratic_expansion_at_zero`). Graph dependencies: `w2p:thm2:step4`, `w2p:thm:2.c2alpha`,
`w2p:def:visc.S1`, `w2p:def:visc.S2`, `w2p:notation#omega-rho`, `w2p:def:normalized`. -/
theorem exists_hasC2AlphaBound_of_inputs
    (hF7 : ∀ {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))},
      MongeAmpere.IsSmoothUniformlyConvexDomain U → ∀ {Λ : ℝ}, 0 < Λ →
      ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ ∞ g →
      ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w (closure U) ∧
        ConvexOn ℝ (closure U) w ∧ (∀ x ∈ U, (fderiv ℝ (gradient w) x).det = Λ) ∧
        (∀ x ∈ frontier U, w x = g x) ∧
        ∀ w' : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w' (closure U) →
          ConvexOn ℝ (closure U) w' → (∀ x ∈ U, (fderiv ℝ (gradient w') x).det = Λ) →
          (∀ x ∈ frontier U, w' x = g x) → EqOn w' w (closure U))
    (hF8a : ∀ {n : ℕ} [NeZero n] {M : ℝ}, 1 ≤ M →
      ∃ C : ℝ, ∀ (U : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n) → ℝ),
        MongeAmpere.IsSmoothUniformlyConvexDomain U → ContDiffOn ℝ 4 v (closure U) →
        ConvexOn ℝ (closure U) v → (∀ x ∈ U, (fderiv ℝ (gradient v) x).det = 1) →
        (∀ x ∈ frontier U, v x = 0) → (∀ x ∈ U, |v x| + ‖gradient v x‖ ≤ M) →
        ∀ x ∈ U, |v x| * ‖fderiv ℝ (gradient v) x‖ ≤ C)
    (hF8b : ∀ {n : ℕ} [NeZero n] {lam Lam : ℝ}, 0 < lam → lam ≤ Lam →
      ∃ αbar C : ℝ, 0 < αbar ∧ αbar < 1 ∧
        ∀ (F : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → ℝ)
          (v : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ),
          ConcaveOn ℝ {A | IsSelfAdjoint A} F →
          (∀ A P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n), IsSelfAdjoint A →
            P.IsPositive → lam * ‖P‖ ≤ F (A + P) - F A ∧ F (A + P) - F A ≤ Lam * ‖P‖) →
          ContDiffOn ℝ 4 v (Metric.ball 0 1) →
          (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
            F (fderiv ℝ (gradient v) x) = 0) →
          (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, |v x| ≤ M) →
          ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
            ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
              ‖fderiv ℝ (gradient v) x - fderiv ℝ (gradient v) y‖ ≤
                C * (M + |F 0|) * dist x y ^ αbar)
    (hF8c : ∀ {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}, IsOpen U →
      U.Nonempty → Convex ℝ U → Bornology.IsBounded U →
      ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn w (closure U) ∧ ConvexOn ℝ U w ∧
        MongeAmpere.IsAlexandrovMeasure U w (volume.restrict U) ∧
          (∀ x ∈ frontier U, w x = 0) ∧
        ∀ w' : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn w' (closure U) → ConvexOn ℝ U w' →
          MongeAmpere.IsAlexandrovMeasure U w' (volume.restrict U) →
            (∀ x ∈ frontier U, w' x = 0) → EqOn w' w (closure U))
    (hF9 : ∀ {n : ℕ} [NeZero n] {β θ : ℝ}, 0 < β → β < 1 → 0 < θ →
      ∃ C : ℝ, ∀ (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
        (g : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ),
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4), (a x).IsSymm) →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
          ∀ ξ : EuclideanSpace ℝ (Fin n),
            θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j ∧
              ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ θ⁻¹ * ‖ξ‖ ^ 2) →
        (∀ i j, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
          ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
            ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
              |a x i j| + |a y i j - a z i j| / dist y z ^ β ≤ θ⁻¹) →
        (∀ r : ℝ, r < 3 / 4 → ∃ C' : ℝ, MongeAmpere.HasC2AlphaBound (Metric.ball 0 r) g β C') →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
          ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) = 0) →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4), |g x| ≤ M) →
        MongeAmpere.HasC2AlphaBound (Metric.ball 0 (1 / 2)) g β (C * M))
    {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {lam₁ lam₂ F ρ : ℝ} (hlam₁ : 0 < lam₁) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1 / 2) :
    ∃ C : ℝ, ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) (f u : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen Ω → Convex ℝ Ω → Metric.ball 0 1 ⊆ Ω → Ω ⊆ Metric.ball 0 n →
      ContinuousOn f (closure Ω) → (∀ x ∈ closure Ω, lam₁ ≤ f x ∧ f x ≤ lam₂) →
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |f x - f y| ≤ F * dist x y ^ α) →
      ContinuousOn u (closure Ω) → ConvexOn ℝ Ω u →
      MongeAmpere.DetHessianGEFun Ω u f → MongeAmpere.DetHessianLEFun Ω u f →
      (∀ x ∈ frontier Ω, u x = 0) →
      MongeAmpere.HasC2AlphaBound {x ∈ Ω | ρ < Metric.infDist x (frontier Ω)} u α C := by
  have _hρ₁ := hρ₁
  obtain ⟨δT, ET, CPi, CI, hδT0, hδT, hET0, -, hCPi, hCI, hI⟩ :=
    exists_quadratic_expansion_at_zero hF7 hF8a hF8b hF8c hF9 hn hα₀ hα₁
  obtain ⟨CP, hCP⟩ := exists_model_bounds hF7 hF8a hF8b hF8c hF9 hn
  exact exists_hasC2AlphaBound_of_isModelFamily hn hCP hα₀ hα₁ hδT0 hδT hET0 hCPi hCI hI hlam₁ hρ₀

end MongeAmpere

end
