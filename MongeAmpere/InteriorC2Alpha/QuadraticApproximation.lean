/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.InteriorC2Alpha.NearParaboloidClass
public import MongeAmpere.Section.NearUnitDensity.ModelNearMinimum
public import MongeAmpere.InteriorC2Alpha.LinearizedCoefficients
import MongeAmpere.W2p.ContactSet.ModelComparison
import MongeAmpere.Viscosity.ClassicalSolution
import MongeAmpere.ModelSolution.SmoothRescaling
import MongeAmpere.ModelSolution.LinearizedEquation
import MongeAmpere.ModelSolution.DerivativeConvergence
import MongeAmpere.Basic.Hessian
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Lemma T: approximation of `u ∈ 𝒩(δ, ε)` by a quadratic polynomial

Lemma T (`w2p:lem:T`) and its Schauder step (`w2p:lem:T#apply-schauder`).

The proved inputs (F7), (F8a), (F8b), (F8c) (through Lemma M) and (F9) enter as explicit hypotheses,
their public statements verbatim.

## Main results

* `abs_sub_model_le_of_isNearParaboloid`: Lemma T (i).
* `exists_model_sub_paraboloid_hasC2AlphaBound` (`w2p:lem:T#apply-schauder`).
* `exists_quadratic_approximation` (`w2p:lem:T`).
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ContDiff

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-! ### The paraboloid -/

/-- The paraboloid `|x|²/2 + a` in the form of `MongeAmpere.hessian_quadratic`. -/
theorem lemT_paraboloid_eq (a : ℝ) (x : E n) :
    1 / 2 * ‖x - 0‖ ^ 2 + ⟪(0 : E n), x⟫_ℝ + a = ‖x‖ ^ 2 / 2 + a := by
  simp; ring

theorem lemT_paraboloid_facts (a : ℝ) :
    let q := fun x : E n => 1 / 2 * ‖x - 0‖ ^ 2 + ⟪(0 : E n), x⟫_ℝ + a
    ContDiff ℝ ∞ q ∧ (∀ x, (hessian q x).det = 1) ∧ ConvexOn ℝ univ q ∧
      ∀ x, hessian q x = 1 := by
  intro q
  have hc : ContDiff ℝ ∞ q := contDiff_quadratic _ _ _ _
  have hH : ∀ x, hessian q x = 1 := fun x => by
    rw [hessian_quadratic, one_smul]; rfl
  refine ⟨hc, fun x => by rw [det_hessian_quadratic]; simp, ?_, hH⟩
  refine MongeAmpere.convexOn_of_hessian_nonneg isOpen_univ convex_univ
    (hc.of_le (by simp)).contDiffOn fun x _ v => ?_
  rw [hH]
  exact real_inner_self_nonneg

/-! ### Lemma T (i) -/

/-- **Lemma T (i)** (`w2p:lem:T`): if `(Ω, u) ∈ 𝒩(δ, ε)` and `w = w_Ω` (`IsModelSolution Ω w`),
then `|u - (1 + w)| ≤ 2ε` and `|1 + w - P| ≤ δ` on `Ω`. (Lemma A(c), Lemma 4A with
`q = P ∓ δ`, and Lemma 4(d) for `u - 1`.) -/
theorem abs_sub_model_le_of_isNearParaboloid {δ ε : ℝ} {Ω : Set (E n)} {u : (E n) → ℝ}
    (h : IsNearParaboloid δ ε Ω u)
    {w : (E n) → ℝ} (hw : IsModelSolution Ω w) :
    ∀ x ∈ Ω, |u x - (1 + w x)| ≤ 2 * ε ∧ |1 + w x - ‖x‖ ^ 2 / 2| ≤ δ := by
  have hle := h.le_one
  obtain ⟨-, -, ⟨hΩo, hΩc, -, -⟩, hH, -⟩ := isNearParaboloid_domain_inclusions h
  obtain ⟨hn, hδ, hδ4, hε, hε2, -, -, hb, -, -, -, hfr, -, -, hP⟩ := h
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hGE, hLE⟩ := hw.detHessian hΩo hΩc
  have hd := abs_sub_model_le hH hw
  obtain ⟨hwc, -, -, -, hwbd⟩ := hw
  have hfrP : ∀ x ∈ frontier Ω, |1 - ‖x‖ ^ 2 / 2| ≤ δ := fun x hx => by
    have := hP x (frontier_subset_closure hx)
    rwa [hfr x hx] at this
  obtain ⟨hqc₁, hqd₁, hqcv₁, -⟩ := lemT_paraboloid_facts (n := n) (-δ - 1)
  have hlow := le_of_detHessianLE_of_det_ge (Lam :=
      1) one_pos hΩo hb hwc hLE hqc₁.continuous.continuousOn
    (hqc₁.of_le (by simp)).contDiffOn (hqcv₁.subset (subset_univ _) hΩc)
    (fun x _ => (hqd₁ x).ge) (fun x hx => by
      rw [lemT_paraboloid_eq, hwbd x hx]
      have := (abs_le.1 (hfrP x hx)).1
      linarith)
  obtain ⟨hqc₂, hqd₂, -, -⟩ := lemT_paraboloid_facts (n := n) (δ - 1)
  have hup := le_of_detHessianGE_of_le_det (lam :=
      1) one_pos hΩo hb hwc hGE hqc₂.continuous.continuousOn
    (hqc₂.of_le (by simp)).contDiffOn (fun x _ => (hqd₂ x).le) (fun x hx => by
      rw [lemT_paraboloid_eq, hwbd x hx]
      have := (abs_le.1 (hfrP x hx)).2
      linarith)
  intro x hx
  have h1 := hlow x hx
  have h2 := hup x hx
  rw [lemT_paraboloid_eq] at h1 h2
  have hPx : ‖x‖ ^ 2 / 2 ≤ 1 + δ := by
    have := (abs_le.1 (hP x (subset_closure hx))).1
    linarith [hle x (subset_closure hx)]
  have hwx : |w x| ≤ 2 := abs_le.2 ⟨by nlinarith [sq_nonneg ‖x‖], by linarith⟩
  refine ⟨?_, abs_le.2 ⟨by linarith, by linarith⟩⟩
  obtain ⟨-, -, h3, -⟩ := hd x hx
  have h4 : |u x - (1 + w x)| = |(fun x => u x - 1) x - w x| := by
    congr 1; simp only; ring
  rw [h4]
  exact h3.trans (by nlinarith [abs_nonneg (w x)])

/-! ### The Schauder step -/

/-- The Hessian of `g = 1 + w - P` is `D²w - I`. -/
theorem lemT_hessian_g {w : (E n) → ℝ} {x : E n} (hw : ContDiffAt ℝ 2 w x) :
    hessian (fun y => 1 + w y - ‖y‖ ^ 2 / 2) x = hessian w x - 1 := by
  obtain ⟨hqc, -, -, hqH⟩ := lemT_paraboloid_facts (n := n) 0
  set q := fun x : E n => 1 / 2 * ‖x - 0‖ ^ 2 + ⟪(0 : E n), x⟫_ℝ + 0 with hq
  have heq : (fun y => 1 + w y - ‖y‖ ^ 2 / 2) = (fun y => w y + 1) - q := by
    funext y; simp only [Pi.sub_apply, hq, lemT_paraboloid_eq]; ring
  rw [heq, hessian_sub (hw.add contDiffAt_const) (hqc.of_le (by simp)).contDiffAt, hqH,
    hessian_def, hessian_def, gradient_add_const']

/-- `D²g(x)(u, v) = ⟪(D²w(x) - I) u, v⟫` for `g = 1 + w - P`. -/
theorem lemT_fderiv_fderiv_g {w : (E n) → ℝ} {x : E n} (hw : ContDiffAt ℝ 2 w x) (u v : E n) :
    fderiv ℝ (fderiv ℝ fun y => 1 + w y - ‖y‖ ^ 2 / 2) x u v = ⟪(hessian w x - 1) u, v⟫_ℝ := by
  rw [← lemT_hessian_g hw, hessian_inner]

/-- `t ≤ 2 t^β` for `0 ≤ t ≤ 2`, `0 < β ≤ 1`. -/
theorem lemT_le_two_mul_rpow {t β : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    t ≤ 2 * t ^ β := by
  rcases ht0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  rcases le_or_gt t 1 with h1 | h1
  · have : t ≤ t ^ β := by
      calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
        _ ≤ t ^ β := Real.rpow_le_rpow_of_exponent_ge h0 h1 hβ1
    have : 0 ≤ t ^ β := Real.rpow_nonneg ht0 _
    linarith
  · have : 1 ≤ t ^ β := Real.one_le_rpow h1.le hβ0.le
    linarith

/-- **Lemma T, the Schauder step** (`w2p:lem:T#apply-schauder`). Let `n ≥ 2`, `0 < α < 1` and
`β = (1 + α)/2`. There is `C = C(n, α)` such that for `(Ω, u) ∈ 𝒩(δ, ε)` with `δ ≤ 1/64` and
`w = w_Ω` (`IsModelSolution Ω w`), `g = 1 + w - P` satisfies
`‖g‖_{C^{2,β}(B_{1/2})} ≤ C δ`. The coefficients fed to (F9) are
`a = ∫₀¹ (I + s D²g)⁻¹ ds` (see `InteriorC2Alpha/LinearizedCoefficients.lean`), uniformly elliptic
with a Lipschitz bound on `B_{3/4} ⊆ Ω_{1/5}` by (unifconv) and Lemma M, and `a_ij D_ij g = 0` since
`det D²w = 1`; `|g| ≤ δ` on `B_{3/4}` by Lemma T (i). `hF7`, …, `hF9` are the public statements of
(F7), (F8a), (F8b), (F8c), (F9), verbatim. Graph dependencies: `w2p:F:schauder`, `w2p:lem:model`,
`w2p:eq:unifconv`, `w2p:eq:Nballs`. -/
theorem exists_model_sub_paraboloid_hasC2AlphaBound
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
    (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, ∀ (δ ε : ℝ) (Ω : Set (E n)) (u : (E n) → ℝ), IsNearParaboloid δ ε Ω u → δ ≤ 1 / 64 →
      ∀ w : (E n) → ℝ, IsModelSolution Ω w →
        MongeAmpere.HasC2AlphaBound (ball 0 (1 / 2)) (fun x => 1 + w x - ‖x‖ ^ 2 / 2)
          ((1 + α) / 2) (C * δ) := by
  have hNZ : NeZero n := ⟨by omega⟩
  obtain ⟨CP, hCP, hmod⟩ := exists_model_bounds hF7 hF8a hF8b hF8c hF9 hn
  set ρ : ℝ := 1 / 5 with hρ
  have hρ0 : 0 < ρ := by norm_num
  have hCPρ : 1 ≤ CP ρ := hCP ρ hρ0
  set c := unifConvConst CP n ρ with hc
  have hc0 : 0 < c := unifConvConst_pos hCPρ
  set K := CP ρ with hK
  have hK0 : 0 ≤ K := by linarith
  set θ : ℝ := min (4 * c) (CP ρ)⁻¹ with hθ
  have hθ0 : 0 < θ := lt_min (by positivity) (inv_pos.2 (by linarith))
  have hθ1 : θ ≤ 1 := (min_le_right _ _).trans (inv_le_one_of_one_le₀ hCPρ)
  have hθCP : CP ρ ≤ θ⁻¹ := by
    rw [le_inv_comm₀ (by linarith) hθ0]; exact min_le_right _ _
  set Λ : ℝ := θ⁻¹ + 2 * (θ⁻¹ * θ⁻¹ * K) with hΛ
  have hθi : 0 < θ⁻¹ := inv_pos.2 hθ0
  have hΛθ : θ⁻¹ ≤ Λ := le_add_of_nonneg_right (by positivity)
  have hΛ0 : 0 < Λ := hθi.trans_le hΛθ
  set θ' : ℝ := Λ⁻¹ with hθ'
  have hθ'0 : 0 < θ' := inv_pos.2 hΛ0
  have hθ'θ : θ' ≤ θ := by rw [hθ', inv_le_comm₀ hΛ0 hθ0]; exact hΛθ
  have hθ'i : θ'⁻¹ = Λ := inv_inv Λ
  set β : ℝ := (1 + α) / 2 with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β < 1 := by rw [hβ]; linarith
  obtain ⟨C₉, hC₉⟩ := hF9 (n := n) hβ0 hβ1 hθ'0
  refine ⟨C₉, fun δ ε Ω u h hδ w hw => ?_⟩
  have hi := abs_sub_model_le_of_isNearParaboloid h hw
  obtain ⟨-, -, ⟨hΩo, hΩc, hB1, hBn⟩, -, hball⟩ := isNearParaboloid_domain_inclusions h
  have hball := hball hδ
  obtain ⟨hHb, hTb⟩ := (hmod Ω hΩo hΩc hB1 hBn).2 w hw
  have hw3 : ContDiffOn ℝ 3 w Ω := hw.2.1
  have hB34 : ∀ x ∈ ball (0 : E n) (3 / 4), x ∈ Ω := fun x hx => (hball hx).1
  have hw3x : ∀ x ∈ ball (0 : E n) (3 / 4), ContDiffAt ℝ 3 w x := fun x hx =>
    hw3.contDiffAt (hΩo.mem_nhds (hB34 x hx))
  -- ellipticity of `D²w` on `B_{3/4}`
  have hell : ∀ x ∈ ball (0 : E n) (3 / 4), IsEllipticOp θ (hessian w x) := by
    intro x hx
    refine ⟨hessian_inner_symm ((hw3x x hx).of_le (by norm_num)), fun v => ?_⟩
    obtain ⟨h1, h2⟩ := model_hessian_bounds hΩo hw hHb hρ0 hCPρ x (hball hx) v
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans h1,
      h2.trans (mul_le_mul_of_nonneg_right hθCP (sq_nonneg _))⟩
  -- Lipschitz bound for `D²w` on `B_{3/4}`
  have hlip : ∀ y ∈ ball (0 : E n) (3 / 4), ∀ z ∈ ball (0 : E n) (3 / 4),
      ‖hessian w y - hessian w z‖ ≤ K * dist y z := by
    intro y hy z hz
    rw [dist_eq_norm]
    refine (convex_ball (0 : E n) (3 / 4)).norm_image_sub_le_of_norm_fderiv_le
      (fun p hp => differentiableAt_hessian (hw3x p hp)) (fun p hp => ?_) hz hy
    exact norm_fderiv_hessian_le (hw3x p hp) hK0 fun e₁ e₂ e₃ h₁ h₂ h₃ =>
      hTb ρ hρ0 p (hball hp) e₁ e₂ e₃ h₁ h₂ h₃
  set a : (E n) → Matrix (Fin n) (Fin n) ℝ := fun x => linearizedCoeff (hessian w x) with ha
  set g : (E n) → ℝ := fun x => 1 + w x - ‖x‖ ^ 2 / 2 with hg
  have hg3 : ContDiffOn ℝ 3 g Ω :=
    (contDiffOn_const.add hw3).sub ((contDiff_id.norm_sq ℝ).div_const 2).contDiffOn
  -- the premises of (F9)
  have h1 : ∀ x ∈ ball (0 : E n) (3 / 4), (a x).IsSymm := fun x hx =>
    linearizedCoeff_isSymm (hell x hx) hθ0 hθ1
  have h2 : ∀ x ∈ ball (0 : E n) (3 / 4), ∀ ξ : E n,
      θ' * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ θ'⁻¹ * ‖ξ‖ ^ 2 := by
    intro x hx ξ
    obtain ⟨hl, hu⟩ := linearizedCoeff_elliptic (hell x hx) hθ0 hθ1 ξ
    rw [hθ'i]
    exact ⟨(mul_le_mul_of_nonneg_right hθ'θ (sq_nonneg _)).trans hl,
      hu.trans (mul_le_mul_of_nonneg_right hΛθ (sq_nonneg _))⟩
  have h3 : ∀ i j, ∀ x ∈ ball (0 : E n) (3 / 4), ∀ y ∈ ball (0 : E n) (3 / 4),
      ∀ z ∈ ball (0 : E n) (3 / 4), |a x i j| + |a y i j - a z i j| / dist y z ^ β ≤ θ'⁻¹ := by
    intro i j x hx y hy z hz
    have hax : |a x i j| ≤ θ⁻¹ := abs_linearizedCoeff_le (hell x hx) hθ0 hθ1 i j
    have hdyz : dist y z ≤ 2 := by
      have := dist_triangle y 0 z
      rw [dist_comm 0 z] at this
      have h1' : dist y 0 < 3 / 4 := hy
      have h2' : dist z 0 < 3 / 4 := hz
      linarith
    have hdiff : |a y i j - a z i j| ≤ 2 * (θ⁻¹ * θ⁻¹ * K) * dist y z ^ β := by
      refine (abs_linearizedCoeff_sub_le (hell y hy) (hell z hz) hθ0 hθ1 i j).trans ?_
      calc θ⁻¹ * θ⁻¹ * ‖hessian w y - hessian w z‖ ≤ θ⁻¹ * θ⁻¹ * (K * dist y z) := by
            gcongr; exact hlip y hy z hz
        _ ≤ θ⁻¹ * θ⁻¹ * (K * (2 * dist y z ^ β)) := by
            gcongr; exact lemT_le_two_mul_rpow dist_nonneg hdyz hβ0 hβ1.le
        _ = 2 * (θ⁻¹ * θ⁻¹ * K) * dist y z ^ β := by ring
    have hquot : |a y i j - a z i j| / dist y z ^ β ≤ 2 * (θ⁻¹ * θ⁻¹ * K) := by
      rcases (dist_nonneg (x := y) (y := z)).eq_or_lt with h0 | h0
      · rw [← h0, Real.zero_rpow hβ0.ne', div_zero]; positivity
      · rw [div_le_iff₀ (Real.rpow_pos_of_pos h0 _)]; exact hdiff
    rw [hθ'i, hΛ]
    linarith
  have h4 : ∀ r : ℝ, r < 3 / 4 → ∃ C' : ℝ,
      MongeAmpere.HasC2AlphaBound (Metric.ball 0 r) g β C' := by
    intro r hr
    refine exists_hasC2AlphaBound_of_contDiffOn hΩo hg3 (fun y hy => hB34 y ?_) hβ0.le hβ1.le
    exact mem_ball_zero_iff.2 (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hy) hr)
  have h5 : ∀ x ∈ ball (0 : E n) (3 / 4),
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) = 0 := by
    intro x hx
    simp_rw [hg, lemT_fderiv_fderiv_g ((hw3x x hx).of_le (by norm_num))]
    exact linearizedCoeff_sum_mul_eq_zero (hell x hx) hθ0 hθ1 (hw.2.2.2.1 x (hB34 x hx))
  have h6 : ∀ x ∈ ball (0 : E n) (3 / 4), |g x| ≤ δ := fun x hx => (hi x (hB34 x hx)).2
  exact hC₉ a g δ h1 h2 h3 h4 h5 h6

/-! ### Taylor's formula with a Hölder second derivative -/

/-- Taylor's formula with a Hölder remainder: if `g` is `C³` on an open `U ⊇ B̄_{1/2}` and
`‖D²g(y) - D²g(0)‖ ≤ A |y|^β` on `B_{1/2}` (`A ≥ 0`, `β > 0`), then for `|x| ≤ 1/2`,
`|g(x) - g(0) - Dg(0)x - D²g(0)(x, x)/2| ≤ A |x|^{2+β} / 2`. -/
theorem lemT_taylor {g : (E n) → ℝ} {U : Set (E n)} (hU : IsOpen U) (hg : ContDiffOn ℝ 3 g U)
    (hcl : closedBall (0 : E n) (1 / 2) ⊆ U) {β A : ℝ} (hβ0 : 0 < β) (hA : 0 ≤ A)
    (hS : ∀ y ∈ ball (0 : E n) (1 / 2),
      ‖fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ g) 0‖ ≤ A * dist y 0 ^ β)
    {x : E n} (hx : ‖x‖ ≤ 1 / 2) :
    |g x - g 0 - fderiv ℝ g 0 x - fderiv ℝ (fderiv ℝ g) 0 x x / 2| ≤ A * ‖x‖ ^ (2 + β) / 2 := by
  have hD2 : ContinuousOn (fderiv ℝ (fderiv ℝ g)) U :=
    ((hg.fderiv_of_isOpen hU (m := 2) (by norm_num)).fderiv_of_isOpen hU (m := 1)
      (by norm_num)).continuousOn
  -- the Hölder bound on the closed ball, by continuity
  have hext : ∀ y ∈ closedBall (0 : E n) (1 / 2), ∀ v : E n,
      |fderiv ℝ (fderiv ℝ g) y v v - fderiv ℝ (fderiv ℝ g) 0 v v| ≤ A * ‖y‖ ^ β * ‖v‖ ^ 2 := by
    intro y hy v
    have hyU := hcl hy
    have hc1 : ContinuousAt (fun t : ℝ => fderiv ℝ (fderiv ℝ g) (t • y)) 1 :=
      ContinuousAt.comp_of_eq ((hD2.continuousAt (hU.mem_nhds hyU))) (by fun_prop)
        (one_smul ℝ y)
    have hc2 : ContinuousAt
        (fun t : ℝ => |fderiv ℝ (fderiv ℝ g) (t • y) v v - fderiv ℝ (fderiv ℝ g) 0 v v|) 1 :=
      (((hc1.clm_apply continuousAt_const).clm_apply continuousAt_const).sub
        continuousAt_const).abs
    have hφ : Tendsto
        (fun t : ℝ => |fderiv ℝ (fderiv ℝ g) (t • y) v v - fderiv ℝ (fderiv ℝ g) 0 v v|)
        (𝓝[<] 1) (𝓝 |fderiv ℝ (fderiv ℝ g) y v v - fderiv ℝ (fderiv ℝ g) 0 v v|) := by
      have := hc2.tendsto
      simp only [one_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hψ : Tendsto (fun t : ℝ => A * ‖t • y‖ ^ β * ‖v‖ ^ 2) (𝓝[<] 1)
        (𝓝 (A * ‖y‖ ^ β * ‖v‖ ^ 2)) := by
      have hc : Continuous (fun t : ℝ => A * ‖t • y‖ ^ β * ‖v‖ ^ 2) :=
        (continuous_const.mul ((continuous_norm.comp
          (continuous_id.smul continuous_const)).rpow_const fun _ => Or.inr hβ0.le)).mul
          continuous_const
      have := hc.tendsto 1
      simp only [one_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto hφ hψ ?_
    have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < t := by
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht using ht.1
    filter_upwards [hev, self_mem_nhdsWithin] with t ht0 ht1
    have hty : t • y ∈ ball (0 : E n) (1 / 2) := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      have : ‖y‖ ≤ 1 / 2 := mem_closedBall_zero_iff.1 hy
      have ht1' : t < 1 := ht1
      nlinarith [norm_nonneg y]
    have h1 := hS _ hty
    rw [dist_zero_right] at h1
    rw [← sub_apply, ← sub_apply, ← Real.norm_eq_abs]
    calc ‖(fderiv ℝ (fderiv ℝ g) (t • y) - fderiv ℝ (fderiv ℝ g) 0) v v‖
        ≤ ‖fderiv ℝ (fderiv ℝ g) (t • y) - fderiv ℝ (fderiv ℝ g) 0‖ * ‖v‖ * ‖v‖ :=
          le_opNorm₂ _ _ _
      _ ≤ A * ‖t • y‖ ^ β * ‖v‖ * ‖v‖ := by gcongr
      _ = A * ‖t • y‖ ^ β * ‖v‖ ^ 2 := by ring
  -- the second-derivative bound along the segment
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (0 : E n) + t • x ∈ U := by
    intro t ht
    refine hcl ?_
    rw [zero_add, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [norm_nonneg x, ht.2]
  set R : ℝ := A * ‖x‖ ^ (2 + β) with hR
  have hxx : ∀ t ∈ Icc (0 : ℝ) 1,
      |fderiv ℝ (fderiv ℝ g) ((0 : E n) + t • x) x x - fderiv ℝ (fderiv ℝ g) 0 x x| ≤ R := by
    intro t ht
    have htx : t • x ∈ closedBall (0 : E n) (1 / 2) := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      nlinarith [norm_nonneg x, ht.2]
    rw [zero_add]
    have h1 := hext _ htx x
    have h2 : ‖t • x‖ ^ β ≤ ‖x‖ ^ β := by
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hβ0.le
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have h3 : ‖x‖ ^ (2 + β) = ‖x‖ ^ 2 * ‖x‖ ^ β := by
      rw [Real.rpow_add' (norm_nonneg _) (by linarith), Real.rpow_two]
    calc _ ≤ A * ‖t • x‖ ^ β * ‖x‖ ^ 2 := h1
      _ ≤ A * ‖x‖ ^ β * ‖x‖ ^ 2 := by gcongr
      _ = R := by rw [hR, h3]; ring
  have hg2 : ContDiffOn ℝ 2 g U := hg.of_le (by norm_num)
  have hup := taylor_two_upper hU hg2 hseg (b := fderiv ℝ (fderiv ℝ g) 0 x x + R)
    fun t ht => by linarith [(abs_le.1 (hxx t ht)).2]
  have hlow := taylor_two_lower hU hg2 hseg (a := fderiv ℝ (fderiv ℝ g) 0 x x - R)
    fun t ht => by linarith [(abs_le.1 (hxx t ht)).1]
  rw [zero_add] at hup hlow
  rw [abs_le]
  constructor <;> linarith

/-! ### Lemma T -/

/-- **Lemma T** (`w2p:lem:T`). Let `n ≥ 2`, `0 < α < 1` and `β = (1 + α)/2`. There are
`δ_T ∈ (0, 1/64]` and `C_T ≥ 1`, depending only on `n` and `α`, with `C_T δ_T ≤ 1/4`, such that
for `(Ω, u) ∈ 𝒩(δ, ε)` with `δ ≤ δ_T`, the function `W = 1 + w_Ω` (`w = w_Ω`,
`IsModelSolution Ω w`) and `a = W(0)`, `b = ∇W(0)`, `M = D²W(0)` satisfy:
(i) `|u - W| ≤ 2ε` and `|W - P| ≤ δ` on `Ω`;
(ii) `det M = 1`, `|a| ≤ δ`, `|b| ≤ C_T δ`, `‖M - I‖ ≤ C_T δ`;
(iii) `|u(x) - a - b·x - x·Mx/2| ≤ 2ε + C_T δ |x|^{2+β}` for `|x| ≤ 1/2`.
`hF7`, …, `hF9` are the public statements of (F7), (F8a), (F8b), (F8c), (F9), verbatim. Graph
dependencies: `w2p:def:N`, `w2p:lem:A.c`, `w2p:lem:4A`, `w2p:lem:4.d`, `w2p:eq:Nballs`,
`w2p:lem:model`, `w2p:lem:T#apply-schauder`. -/
theorem exists_quadratic_approximation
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
    (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ δT CT : ℝ, 0 < δT ∧ δT ≤ 1 / 64 ∧ 1 ≤ CT ∧ CT * δT ≤ 1 / 4 ∧
      ∀ (δ ε : ℝ) (Ω : Set (E n)) (u : (E n) → ℝ), IsNearParaboloid δ ε Ω u → δ ≤ δT →
      ∀ w : (E n) → ℝ, IsModelSolution Ω w →
        (∀ x ∈ Ω, |u x - (1 + w x)| ≤ 2 * ε ∧ |1 + w x - ‖x‖ ^ 2 / 2| ≤ δ) ∧
        (fderiv ℝ (gradient fun x => 1 + w x) 0).det = 1 ∧ |1 + w 0| ≤ δ ∧
        ‖gradient (fun x => 1 + w x) 0‖ ≤ CT * δ ∧
        ‖fderiv ℝ (gradient fun x => 1 + w x) 0 - 1‖ ≤ CT * δ ∧
        ∀ x : E n, ‖x‖ ≤ 1 / 2 →
          |u x - (1 + w 0) - ⟪gradient (fun x => 1 + w x) 0, x⟫_ℝ -
              ⟪fderiv ℝ (gradient fun x => 1 + w x) 0 x, x⟫_ℝ / 2| ≤
            2 * ε + CT * δ * ‖x‖ ^ (2 + (1 + α) / 2) := by
  obtain ⟨C, hC⟩ := exists_model_sub_paraboloid_hasC2AlphaBound hF7 hF8a hF8b hF8c hF9 hn hα0 hα1
  set CT : ℝ := max 1 C with hCT
  have hCT1 : 1 ≤ CT := le_max_left _ _
  set δT : ℝ := min (1 / 64) (1 / (4 * CT)) with hδT
  have hδT0 : 0 < δT := lt_min (by norm_num) (by positivity)
  refine ⟨δT, CT, hδT0, min_le_left _ _, hCT1, ?_, fun δ ε Ω u h hδ w hw => ?_⟩
  · calc CT * δT ≤ CT * (1 / (4 * CT)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
      _ = 1 / 4 := by field_simp
  have hδ64 : δ ≤ 1 / 64 := hδ.trans (min_le_left _ _)
  have hi := abs_sub_model_le_of_isNearParaboloid h hw
  have hS := hC δ ε Ω u h hδ64 w hw
  obtain ⟨-, -, ⟨hΩo, -, hB1, -⟩, -, -⟩ := isNearParaboloid_domain_inclusions h
  obtain ⟨-, hδ0, -, hε0, -⟩ := h
  have h0Ω : (0 : E n) ∈ Ω := hB1 (mem_ball_self one_pos)
  have hw3 : ContDiffOn ℝ 3 w Ω := hw.2.1
  have hw2_0 : ContDiffAt ℝ 2 w 0 := (hw3.contDiffAt (hΩo.mem_nhds h0Ω)).of_le (by norm_num)
  set g : (E n) → ℝ := fun x => 1 + w x - ‖x‖ ^ 2 / 2 with hg
  have hg3 : ContDiffOn ℝ 3 g Ω :=
    (contDiffOn_const.add hw3).sub ((contDiff_id.norm_sq ℝ).div_const 2).contDiffOn
  obtain ⟨-, -, hSb⟩ := hS
  have h0 : (0 : E n) ∈ ball (0 : E n) (1 / 2) := mem_ball_self (by norm_num)
  obtain ⟨hg0, hDg0, hD2g0, -⟩ := hSb 0 h0 0 h0
  have hCδ0 : 0 ≤ C * δ := (abs_nonneg _).trans hg0
  have hCδ : C * δ ≤ CT * δ := mul_le_mul_of_nonneg_right (le_max_right _ _) hδ0.le
  -- `D²W(0) = D²w(0)`
  have hW : (fun x => 1 + w x) = fun x => w x + 1 := funext fun x => add_comm _ _
  have hMw : fderiv ℝ (gradient fun x => 1 + w x) 0 = hessian w 0 := by
    rw [hW, gradient_add_const']
  -- `DW(0) = Dg(0)`
  obtain ⟨hqc, -, -, -⟩ := lemT_paraboloid_facts (n := n) 0
  set q := fun x : E n => 1 / 2 * ‖x - 0‖ ^ 2 + ⟪(0 : E n), x⟫_ℝ + 0 with hq
  have hWq : (fun x => 1 + w x) = fun x => g x + q x := by
    funext x; simp only [hg, hq, lemT_paraboloid_eq]; ring
  have hq0 : fderiv ℝ q 0 = 0 := by
    ext1 v
    rw [← inner_gradient_left, gradient_quadratic]
    simp
  have hgd : DifferentiableAt ℝ g 0 :=
    (hg3.contDiffAt (hΩo.mem_nhds h0Ω)).differentiableAt (by norm_num)
  have hDW : fderiv ℝ (fun x => 1 + w x) 0 = fderiv ℝ g 0 := by
    rw [hWq, fderiv_fun_add hgd
      (((hqc.of_le (by simp)).contDiffAt (n := 1)).differentiableAt (by norm_num)), hq0,
      add_zero]
  have hnormb : ‖gradient (fun x => 1 + w x) 0‖ = ‖fderiv ℝ g 0‖ := by
    rw [← hDW]
    exact (InnerProductSpace.toDual ℝ (E n)).symm.norm_map _
  have hinb : ∀ x, ⟪gradient (fun x => 1 + w x) 0, x⟫_ℝ = fderiv ℝ g 0 x := fun x => by
    rw [inner_gradient_left, hDW]
  -- `M - I = D²g(0)`
  have hMg : hessian w 0 - 1 = hessian g 0 := (lemT_hessian_g hw2_0).symm
  refine ⟨hi, ?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [hMw]; exact hw.2.2.2.1 0 h0Ω
  · simpa using (hi 0 h0Ω).2
  · rw [hnormb]; exact hDg0.trans hCδ
  · rw [hMw, hMg, ← norm_fderiv_fderiv_eq_norm_hessian]; exact hD2g0.trans hCδ
  · have hxΩ : x ∈ Ω := hB1 (mem_ball_zero_iff.2 (by linarith))
    have hT := lemT_taylor hΩo hg3 (fun y hy => hB1 (mem_ball_zero_iff.2
      (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hy) (by norm_num)))) (β := (1 + α) / 2)
      (by positivity) hCδ0 (fun y hy => (hSb y hy 0 h0).2.2.2) hx
    have hMx : ⟪fderiv ℝ (gradient fun x => 1 + w x) 0 x, x⟫_ℝ =
        fderiv ℝ (fderiv ℝ g) 0 x x + ‖x‖ ^ 2 := by
      rw [hMw, lemT_fderiv_fderiv_g hw2_0, sub_apply, inner_sub_left,
        one_apply_eq_self, real_inner_self_eq_norm_sq]
      ring
    have hg0' : g 0 = 1 + w 0 := by simp [hg]
    have hgx : g x = 1 + w x - ‖x‖ ^ 2 / 2 := rfl
    have hux := (hi x hxΩ).1
    rw [hinb, hMx]
    have hpow : 0 ≤ ‖x‖ ^ (2 + (1 + α) / 2) := Real.rpow_nonneg (norm_nonneg _) _
    have hfin : C * δ * ‖x‖ ^ (2 + (1 + α) / 2) / 2 ≤ CT * δ * ‖x‖ ^ (2 + (1 + α) / 2) := by
      have := mul_le_mul_of_nonneg_right hCδ hpow
      nlinarith [mul_nonneg hCδ0 hpow]
    rw [abs_le] at hT hux ⊢
    rw [hg0', hgx] at hT
    constructor <;> nlinarith

end MongeAmpere

end
