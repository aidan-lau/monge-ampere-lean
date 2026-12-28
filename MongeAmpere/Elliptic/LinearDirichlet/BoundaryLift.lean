/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.LinearDirichlet.UnitLiftKernel
public import MongeAmpere.Elliptic.LinearDirichlet.HolderBound
import MongeAmpere.Elliptic.LinearDirichlet.C2AlphaComposition
import MongeAmpere.Elliptic.LinearDirichlet.PolynomialApproximation
public import MongeAmpere.Statements.InteriorW2p.HasC2AlphaBound
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The lifting of the boundary datum of `Δ`

Step L5b of the linear Schauder theory used in the continuity method for (F7).
For a unit vector `e` and `f` with `CAlphaBound univ f α K`, the lifting
`liftQ e f x = t²/2 ∫ f (x - t z) ψ z dz`, `t = ⟪x, e⟫`, satisfies on the half ball
`B⁺ = B₁ ∩ {t > 0}`: `‖liftQ e f‖_{C^{2,α}(B⁺)} ≤ C K`, `|liftQ e f| ≤ C K t²`,
`‖D liftQ e f‖ ≤ C K t` and `|D² liftQ e f (v, w) - f ⟪v, e⟫ ⟪w, e⟫| ≤ C K t^α |v| |w|`;
in particular `liftQ e f = 0` and `∂ₑ² liftQ e f = f` on the flat part `T = {t = 0}`.

Proof: near `x₀` (height `t₀ > 0`) the scaling identity
`liftQ e f = t₀² unitQ e h (t₀⁻¹ (· - b)) + f x₀ · quad e`, with `b = x₀ - t₀ e` and
`h z = f (b + t₀ z) - f x₀` (so `|h| ≤ K (3 t₀)^α` on `B₃(e)`), and the unit-scale bound
`exists_unitQ_bound` give `‖Dᵏ (liftQ e f - f x₀ quad e)(x₀)‖ ≤ C K t₀^{2-k+α}` (`k ≤ 3`);
`D² quad e` is constant and `D³ quad e = 0`. Near pairs use the mean value theorem with the
`k = 3` bound, far pairs the `k = 2` bound.

## Main results

* `quad`, `liftQ`, `liftQ_eq_local`, `exists_norm_iteratedFDeriv_liftQ_sub_le`.
* `exists_lift`: the lifting estimate.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- The quadratic `quad e x = ⟪x, e⟫² / 2`. -/
noncomputable def quad (e : E n) (x : E n) : ℝ := inner ℝ x e ^ 2 / 2

/-- The scalar profile `s ↦ s² / 2`. -/
noncomputable def halfSq (s : ℝ) : ℝ := s ^ 2 / 2

theorem quad_eq_comp (e : E n) :
    quad e = halfSq ∘ (innerSL ℝ e : (E n) →L[ℝ] ℝ) := by
  funext x
  simp [quad, halfSq, real_inner_comm]

theorem contDiff_halfSq : ContDiff ℝ ∞ halfSq := by
  unfold halfSq; fun_prop

theorem iteratedDeriv_halfSq_one : iteratedDeriv 1 halfSq = fun s => s := by
  rw [iteratedDeriv_one]
  funext s
  unfold halfSq
  simp

theorem iteratedDeriv_halfSq_two : iteratedDeriv 2 halfSq = fun _ => 1 := by
  rw [iteratedDeriv_succ, iteratedDeriv_halfSq_one]
  funext s
  simp

theorem iteratedDeriv_halfSq_three : iteratedDeriv 3 halfSq = fun _ => 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_halfSq_two]
  funext s
  simp

theorem iteratedFDeriv_quad (e : E n) (k : ℕ) (x : E n) :
    iteratedFDeriv ℝ k (quad e) x =
      (iteratedFDeriv ℝ k halfSq (inner ℝ e x)).compContinuousLinearMap
        (fun _ => (innerSL ℝ e : (E n) →L[ℝ] ℝ)) := by
  rw [quad_eq_comp, ContinuousLinearMap.iteratedFDeriv_comp_right _ contDiff_halfSq x
    (by exact_mod_cast le_top)]
  rfl

theorem norm_iteratedFDeriv_quad_le (e : E n) (he : ‖e‖ = 1) (k : ℕ) (x : E n) :
    ‖iteratedFDeriv ℝ k (quad e) x‖ ≤ |iteratedDeriv k halfSq (inner ℝ e x)| := by
  rw [iteratedFDeriv_quad]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun _ _ => by rw [innerSL_apply_norm, he])

theorem iteratedFDeriv_quad_two_apply (e : E n) (x : E n) (m : Fin 2 → E n) :
    iteratedFDeriv ℝ 2 (quad e) x m = inner ℝ (m 0) e * inner ℝ (m 1) e := by
  rw [iteratedFDeriv_quad, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_halfSq_two]
  simp [Fin.prod_univ_two, real_inner_comm]

theorem iteratedFDeriv_quad_three (e : E n) (x : E n) :
    iteratedFDeriv ℝ 3 (quad e) x = 0 := by
  ext m
  rw [iteratedFDeriv_quad, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_halfSq_three]
  simp

/-- The lifting `liftQ e f x = t²/2 ∫ f (x - t z) ψ z dz`, `t = ⟪x, e⟫`. -/
noncomputable def liftQ (e : E n) (f : (E n) → ℝ) (x : E n) : ℝ :=
  inner ℝ x e ^ 2 / 2 * ∫ z, f (x - inner ℝ x e • z) * liftPsi z

theorem integrable_comp_mul_liftPsi {f : (E n) → ℝ} (hf : Continuous f) (x : E n) (t : ℝ) :
    Integrable fun z => f (x - t • z) * liftPsi z := by
  have hc : Continuous fun z => f (x - t • z) * liftPsi z := by
    have := continuous_liftPsi (n := n); fun_prop
  exact hc.integrable_of_hasCompactSupport hasCompactSupport_liftPsi.mul_left

/-- **Scaling identity**: near a point `x₀` at height `t₀ > 0`, `liftQ e f` is a rescaled
`unitQ` plus `f x₀ · quad e`. -/
theorem liftQ_eq_local (e : E n) (he : ‖e‖ = 1) {f : (E n) → ℝ} (hf : Continuous f)
    {x₀ : E n} (ht₀ : 0 < inner ℝ x₀ e) {x : E n} (hx : inner ℝ x₀ e / 4 ≤ inner ℝ x e) :
    liftQ e f x = inner ℝ x₀ e ^ 2 *
        unitQ e (fun z => f (x₀ - inner ℝ x₀ e • e + inner ℝ x₀ e • z) - f x₀)
          ((inner ℝ x₀ e)⁻¹ • (x - (x₀ - inner ℝ x₀ e • e))) +
      f x₀ * quad e x := by
  set t₀ := inner ℝ x₀ e with ht₀def
  set b := x₀ - t₀ • e with hb
  set s := inner ℝ x e with hs
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hbe : inner ℝ b e = (0 : ℝ) := by
    rw [hb, inner_sub_left, inner_smul_left, hee]; simp [ht₀def]
  have hA : inner ℝ (t₀⁻¹ • (x - b)) e = t₀⁻¹ * s := by
    rw [inner_smul_left, inner_sub_left, hbe]; simp [hs]
  have hσ : liftSigma (inner ℝ (t₀⁻¹ • (x - b)) e) = t₀⁻¹ * s := by
    rw [hA]; apply liftSigma_eq
    rw [le_inv_mul_iff₀ ht₀]; linarith
  rw [unitQ_eq, hσ]
  have hin : ∀ z : E n, b + t₀ • (t₀⁻¹ • (x - b) - (t₀⁻¹ * s) • z) = x - s • z := by
    intro z
    rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ ht₀.ne', ← mul_assoc,
      mul_inv_cancel₀ ht₀.ne', one_mul, one_smul]
    abel
  simp_rw [hin, sub_mul]
  rw [integral_sub (integrable_comp_mul_liftPsi hf x s)
    (continuous_liftPsi.integrable_of_hasCompactSupport hasCompactSupport_liftPsi |>.const_mul _),
    integral_const_mul, integral_liftPsi]
  unfold liftQ quad
  rw [← hs]
  field_simp
  ring

/-- **Derivative bounds for the lifting**: at a point at height `t₀ > 0`,
`‖Dᵏ liftQ e f - f x₀ Dᵏ quad e‖ ≤ C K t₀^α t₀² t₀⁻ᵏ`. -/
theorem exists_norm_iteratedFDeriv_liftQ_sub_le (e : E n) (he : ‖e‖ = 1) {α : ℝ}
    (hα₀ : 0 < α) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : (E n) → ℝ) (K : ℝ), CAlphaBound univ f α K →
      ∀ x₀ : E n, 0 < inner ℝ x₀ e →
        ContDiffAt ℝ ∞ (liftQ e f) x₀ ∧
        ‖iteratedFDeriv ℝ k (liftQ e f) x₀ - f x₀ • iteratedFDeriv ℝ k (quad e) x₀‖ ≤
          C * K * inner ℝ x₀ e ^ α * (inner ℝ x₀ e ^ 2 * (inner ℝ x₀ e)⁻¹ ^ k) := by
  obtain ⟨C₀, hC₀, hU⟩ := exists_unitQ_bound e he k
  refine ⟨C₀ * 3 ^ α, by positivity, ?_⟩
  intro f K hf x₀ ht₀
  have hfc : Continuous f := hf.continuous hα₀
  have hK : 0 ≤ K := (abs_nonneg _).trans (hf.abs_le (mem_univ x₀))
  set t₀ := inner ℝ x₀ e with ht₀def
  set b := x₀ - t₀ • e with hb
  set h : (E n) → ℝ := fun z => f (b + t₀ • z) - f x₀ with hh
  have hhc : Continuous h := by
    simp only [hh]; fun_prop
  have hUc : ContDiff ℝ ∞ (unitQ e h) := contDiff_unitQ e he hhc
  set G : (E n) → ℝ := fun y => unitQ e h (y + -(t₀⁻¹ • b)) with hG
  have hGc : ContDiff ℝ ∞ G := hUc.comp (contDiff_id.add contDiff_const)
  set Φ : (E n) → ℝ := fun x => t₀ ^ 2 • G (t₀⁻¹ • x) + f x₀ • quad e x with hΦ
  have hquad : ContDiff ℝ ∞ (quad e) := by
    rw [quad_eq_comp]; exact contDiff_halfSq.comp (innerSL ℝ e).contDiff
  have hΦc : ContDiff ℝ ∞ Φ :=
    ((hGc.comp (contDiff_const_smul _)).const_smul _).add (hquad.const_smul _)
  have heq : liftQ e f =ᶠ[𝓝 x₀] Φ := by
    have hopen : IsOpen {x : E n | t₀ / 4 < inner ℝ x e} :=
      isOpen_lt continuous_const (continuous_id.inner continuous_const)
    filter_upwards [hopen.mem_nhds (show t₀ / 4 < inner ℝ x₀ e by rw [← ht₀def]; linarith)]
      with x hx
    rw [liftQ_eq_local e he hfc ht₀ (le_of_lt hx)]
    change _ = t₀ ^ 2 * unitQ e h (t₀⁻¹ • x + -(t₀⁻¹ • b)) + f x₀ * quad e x
    rw [← smul_neg, ← smul_add, ← sub_eq_add_neg]
  refine ⟨hΦc.contDiffAt.congr_of_eventuallyEq heq, ?_⟩
  have hD : iteratedFDeriv ℝ k (liftQ e f) x₀ =
      t₀ ^ 2 • ((t₀⁻¹) ^ k • iteratedFDeriv ℝ k (unitQ e h) e) +
        f x₀ • iteratedFDeriv ℝ k (quad e) x₀ := by
    rw [(heq.iteratedFDeriv ℝ k).eq_of_nhds, hΦ]
    rw [show (fun x => t₀ ^ 2 • G (t₀⁻¹ • x) + f x₀ • quad e x) =
      (fun x => t₀ ^ 2 • G (t₀⁻¹ • x)) + (fun x => f x₀ • quad e x) from rfl]
    have h1 : ContDiffAt ℝ k (fun x => t₀ ^ 2 • G (t₀⁻¹ • x)) x₀ :=
      ((hGc.comp (contDiff_const_smul _)).const_smul _).contDiffAt.of_le
        (by exact_mod_cast le_top)
    have h2 : ContDiffAt ℝ k (fun x => f x₀ • quad e x) x₀ :=
      (hquad.const_smul _).contDiffAt.of_le (by exact_mod_cast le_top)
    have h3 : ContDiffAt ℝ k (fun x => G (t₀⁻¹ • x)) x₀ :=
      (hGc.comp (contDiff_const_smul _)).contDiffAt.of_le (by exact_mod_cast le_top)
    rw [iteratedFDeriv_add_apply (f := fun x => t₀ ^ 2 • G (t₀⁻¹ • x))
      (g := fun x => f x₀ • quad e x) h1 h2]
    rw [iteratedFDeriv_const_smul_apply' (f := fun x => G (t₀⁻¹ • x)) h3,
      iteratedFDeriv_const_smul_apply' (hquad.contDiffAt.of_le (by exact_mod_cast le_top))]
    congr 2
    rw [show (fun x => G (t₀⁻¹ • x)) = fun x => G (t₀⁻¹ • x) from rfl,
      iteratedFDeriv_comp_const_smul _ (hGc.of_le (by exact_mod_cast le_top))]
    simp only [hG]
    rw [iteratedFDeriv_comp_add_right]
    congr 2
    rw [← sub_eq_add_neg, ← smul_sub, sub_sub_cancel, smul_smul, inv_mul_cancel₀ ht₀.ne', one_smul]
  rw [hD, add_sub_cancel_right, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  have hM : ∀ y ∈ closedBall e 3, |h y| ≤ K * 3 ^ α * t₀ ^ α := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    refine (hf.abs_sub_le (mem_univ _) (mem_univ _)).trans ?_
    have hd : dist (b + t₀ • y) x₀ = t₀ * ‖y - e‖ := by
      rw [dist_eq_norm, hb, show x₀ - t₀ • e + t₀ • y - x₀ = t₀ • (y - e) by
        rw [smul_sub]; abel, norm_smul, Real.norm_of_nonneg ht₀.le]
    rw [hd, mul_assoc, ← Real.mul_rpow (by norm_num) ht₀.le]
    have h4 : t₀ * ‖y - e‖ ≤ 3 * t₀ := by nlinarith [norm_nonneg (y - e)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h4 hα₀.le) hK
  have := hU h (K * 3 ^ α * t₀ ^ α) hhc (by positivity) hM e (mem_ball_self (by norm_num))
  calc t₀ ^ 2 * ((t₀⁻¹) ^ k * ‖iteratedFDeriv ℝ k (unitQ e h) e‖)
      ≤ t₀ ^ 2 * ((t₀⁻¹) ^ k * (C₀ * (K * 3 ^ α * t₀ ^ α))) := by gcongr
    _ = C₀ * 3 ^ α * K * t₀ ^ α * (t₀ ^ 2 * t₀⁻¹ ^ k) := by ring

/-- The open half ball `B₁ ∩ {⟪x, e⟫ > 0}`. -/
noncomputable def unitHalfBall (e : E n) : Set (E n) := ball (0 : E n) 1 ∩ {x | 0 < inner ℝ x e}

theorem isOpen_unitHalfBall (e : E n) : IsOpen (unitHalfBall e) :=
  isOpen_ball.inter (isOpen_lt continuous_const (continuous_id.inner continuous_const))

theorem inner_lt_one_of_mem_halfBall {e : E n} (he : ‖e‖ = 1) {x : E n}
    (hx : x ∈ unitHalfBall e) : inner ℝ x e < 1 := by
  have h1 := real_inner_le_norm x e
  have h2 := hx.1
  rw [mem_ball, dist_zero_right] at h2
  rw [he, mul_one] at h1
  linarith

theorem norm_iteratedFDeriv_zero_sub_smul (F G : (E n) → ℝ) (c : ℝ) (x : E n) :
    ‖iteratedFDeriv ℝ 0 F x - c • iteratedFDeriv ℝ 0 G x‖ = |F x - c * G x| := by
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
  rw [← map_smul, ← map_sub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, smul_eq_mul]

theorem norm_fderiv_fderiv_sub_le (F : (E n) → ℝ) (x y : E n) :
    ‖fderiv ℝ (fderiv ℝ F) x - fderiv ℝ (fderiv ℝ F) y‖ ≤
      ‖iteratedFDeriv ℝ 2 F x - iteratedFDeriv ℝ 2 F y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg _) fun v w => ?_
  have := (iteratedFDeriv ℝ 2 F x - iteratedFDeriv ℝ 2 F y).le_opNorm ![v, w]
  rw [sub_apply, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply,
    Fin.prod_univ_two] at this
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
  rw [sub_apply, sub_apply, ← mul_assoc] at *
  exact this

/-- **The lifting estimate (L5b)**. -/
theorem exists_lift (e : E n) (he : ‖e‖ = 1) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : (E n) → ℝ) (K : ℝ), CAlphaBound univ f α K →
      MongeAmpere.HasC2AlphaBound (unitHalfBall e) (liftQ e f) α (C * K) ∧
      (∀ x ∈ unitHalfBall e, |liftQ e f x| ≤ C * K * inner ℝ x e ^ 2) ∧
      (∀ x ∈ unitHalfBall e, ‖fderiv ℝ (liftQ e f) x‖ ≤ C * K * inner ℝ x e) ∧
      (∀ x ∈ unitHalfBall e, ∀ v w : E n,
        |fderiv ℝ (fderiv ℝ (liftQ e f)) x v w - f x * inner ℝ v e * inner ℝ w e| ≤
          C * K * inner ℝ x e ^ α * ‖v‖ * ‖w‖) := by
  obtain ⟨C0, hC0, h0⟩ := exists_norm_iteratedFDeriv_liftQ_sub_le e he hα₀ 0
  obtain ⟨C1, hC1, h1⟩ := exists_norm_iteratedFDeriv_liftQ_sub_le e he hα₀ 1
  obtain ⟨C2, hC2, h2⟩ := exists_norm_iteratedFDeriv_liftQ_sub_le e he hα₀ 2
  obtain ⟨C3, hC3, h3⟩ := exists_norm_iteratedFDeriv_liftQ_sub_le e he hα₀ 3
  refine ⟨3 + C0 + C1 + 5 * C2 + C3, by positivity, ?_⟩
  intro f K hf
  have hK : ∀ x, |f x| ≤ K := fun x => hf.abs_le (mem_univ x)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  set q := liftQ e f with hq
  set C := 3 + C0 + C1 + 5 * C2 + C3 with hC
  have hinner : ∀ v : E n, |inner ℝ v e| ≤ ‖v‖ := fun v => by
    have := abs_real_inner_le_norm v e; rwa [he, mul_one] at this
  -- pointwise consequences at height `t > 0`
  have P0 : ∀ x : E n, 0 < inner ℝ x e →
      |q x - f x * quad e x| ≤ C0 * K * inner ℝ x e ^ α * inner ℝ x e ^ 2 := by
    intro x hx
    have := (h0 f K hf x hx).2
    rw [norm_iteratedFDeriv_zero_sub_smul] at this
    simpa using this
  have P1 : ∀ x : E n, 0 < inner ℝ x e → ‖fderiv ℝ q x‖ ≤
      K * inner ℝ x e + C1 * K * inner ℝ x e ^ α * inner ℝ x e := by
    intro x hx
    have := (h1 f K hf x hx).2
    have e1 : inner ℝ x e ^ 2 * (inner ℝ x e)⁻¹ ^ 1 = inner ℝ x e := by field_simp
    rw [e1] at this
    rw [← norm_iteratedFDeriv_one]
    calc ‖iteratedFDeriv ℝ 1 q x‖
        ≤ ‖f x • iteratedFDeriv ℝ 1 (quad e) x‖ +
          ‖iteratedFDeriv ℝ 1 q x - f x • iteratedFDeriv ℝ 1 (quad e) x‖ := norm_le_insert' _ _
      _ ≤ K * inner ℝ x e + C1 * K * inner ℝ x e ^ α * inner ℝ x e := by
        gcongr
        rw [norm_smul, Real.norm_eq_abs]
        refine mul_le_mul (hK x) ?_ (norm_nonneg _) hK0
        refine (norm_iteratedFDeriv_quad_le e he 1 x).trans ?_
        rw [iteratedDeriv_halfSq_one, real_inner_comm, abs_of_pos hx]
  have P2 : ∀ x : E n, 0 < inner ℝ x e → ∀ v w : E n,
      |fderiv ℝ (fderiv ℝ q) x v w - f x * inner ℝ v e * inner ℝ w e| ≤
        C2 * K * inner ℝ x e ^ α * ‖v‖ * ‖w‖ := by
    intro x hx v w
    have := (h2 f K hf x hx).2
    rw [inv_pow, mul_inv_cancel₀ (by positivity), mul_one] at this
    have happ := (iteratedFDeriv ℝ 2 q x - f x • iteratedFDeriv ℝ 2 (quad e) x).le_opNorm ![v, w]
    rw [sub_apply, smul_apply,
      iteratedFDeriv_two_apply, iteratedFDeriv_quad_two_apply, Fin.prod_univ_two] at happ
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Real.norm_eq_abs] at happ
    rw [mul_assoc (f x)]
    calc _ ≤ _ := happ
      _ ≤ C2 * K * inner ℝ x e ^ α * (‖v‖ * ‖w‖) := by gcongr
      _ = _ := by ring
  have P3 : ∀ x : E n, 0 < inner ℝ x e →
      ‖iteratedFDeriv ℝ 3 q x‖ ≤ C3 * K * inner ℝ x e ^ (α - 1) := by
    intro x hx
    have := (h3 f K hf x hx).2
    rw [iteratedFDeriv_quad_three, smul_zero, sub_zero] at this
    refine this.trans (le_of_eq ?_)
    rw [Real.rpow_sub hx, Real.rpow_one]
    field_simp
  have hcd : ∀ x : E n, 0 < inner ℝ x e → ContDiffAt ℝ ∞ q x := fun x hx => (h0 f K hf x hx).1
  -- assemble
  have hxt : ∀ x ∈ unitHalfBall e, 0 < inner ℝ x e ∧ inner ℝ x e < 1 := fun x hx =>
    ⟨hx.2, inner_lt_one_of_mem_halfBall he hx⟩
  have htα : ∀ x ∈ unitHalfBall e, inner ℝ x e ^ α ≤ 1 := fun x hx =>
    Real.rpow_le_one (hxt x hx).1.le (hxt x hx).2.le hα₀.le
  have hD2 : ∀ x ∈ unitHalfBall e, ‖fderiv ℝ (fderiv ℝ q) x‖ ≤ (1 + C2) * K := by
    intro x hx
    refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w => ?_
    have := P2 x (hxt x hx).1 v w
    have hv := hinner v
    have hw := hinner w
    have hfx := hK x
    have h1 : |f x * inner ℝ v e * inner ℝ w e| ≤ K * ‖v‖ * ‖w‖ := by
      rw [abs_mul, abs_mul]
      gcongr
    have h2 : C2 * K * inner ℝ x e ^ α * ‖v‖ * ‖w‖ ≤ C2 * K * ‖v‖ * ‖w‖ := by
      have := htα x hx
      have : 0 ≤ C2 * K * ‖v‖ * ‖w‖ := by positivity
      nlinarith
    rw [Real.norm_eq_abs]
    have h3 := abs_add_le (fderiv ℝ (fderiv ℝ q) x v w - f x * inner ℝ v e * inner ℝ w e)
      (f x * inner ℝ v e * inner ℝ w e)
    rw [sub_add_cancel] at h3
    nlinarith
  have hD1 : ∀ x ∈ unitHalfBall e, ‖fderiv ℝ q x‖ ≤ C * K * inner ℝ x e := by
    intro x hx
    have := P1 x (hxt x hx).1
    have h4 : C1 * K * inner ℝ x e ^ α * inner ℝ x e ≤ C1 * K * inner ℝ x e := by
      have := htα x hx
      have : 0 ≤ C1 * K * inner ℝ x e := mul_nonneg (mul_nonneg hC1 hK0) (hxt x hx).1.le
      nlinarith
    have : 0 ≤ (C - 1 - C1) * K * inner ℝ x e :=
      mul_nonneg (mul_nonneg (by rw [hC]; linarith) hK0) (hxt x hx).1.le
    nlinarith
  have hD0 : ∀ x ∈ unitHalfBall e, |q x| ≤ C * K * inner ℝ x e ^ 2 := by
    intro x hx
    have := P0 x (hxt x hx).1
    have h5 := abs_add_le (q x - f x * quad e x) (f x * quad e x)
    rw [sub_add_cancel] at h5
    have h6 : |f x * quad e x| ≤ K * inner ℝ x e ^ 2 := by
      rw [abs_mul, quad, abs_of_nonneg (by positivity : (0 : ℝ) ≤ inner ℝ x e ^ 2 / 2)]
      have := hK x
      have : 0 ≤ inner ℝ x e ^ 2 := by positivity
      nlinarith [abs_nonneg (f x)]
    have h7 : C0 * K * inner ℝ x e ^ α * inner ℝ x e ^ 2 ≤ C0 * K * inner ℝ x e ^ 2 := by
      have := htα x hx
      have : 0 ≤ C0 * K * inner ℝ x e ^ 2 := mul_nonneg (mul_nonneg hC0 hK0) (sq_nonneg _)
      nlinarith
    have : 0 ≤ (C - 1 - C0) * K * inner ℝ x e ^ 2 :=
      mul_nonneg (mul_nonneg (by rw [hC]; linarith) hK0) (sq_nonneg _)
    nlinarith
  have hHol : ∀ x ∈ unitHalfBall e, ∀ y ∈ unitHalfBall e,
      ‖fderiv ℝ (fderiv ℝ q) x - fderiv ℝ (fderiv ℝ q) y‖ ≤ C * K * dist x y ^ α := by
    intro x hx y hy
    obtain ⟨htx, -⟩ := hxt x hx
    obtain ⟨hty, -⟩ := hxt y hy
    set t := inner ℝ x e
    set s := inner ℝ y e
    set M := max t s
    have hM0 : 0 < M := lt_max_of_lt_left htx
    have hts : |t - s| ≤ dist x y := by
      rw [dist_eq_norm, ← inner_sub_left]; exact hinner _
    have hd0 : 0 ≤ dist x y := dist_nonneg
    by_cases hnear : dist x y < M / 2
    · -- near pair: mean value with the third derivative
      have hmin : M / 2 < t ∧ M / 2 < s := by
        rw [abs_le] at hts
        have hMt : M = t ∨ M = s := max_choice t s
        rcases hMt with h | h <;> rw [h] at hnear ⊢ <;> constructor <;> linarith
      set S : Set (E n) := {z | M / 2 < inner ℝ z e}
      have hlin : IsLinearMap ℝ (fun z : E n => inner ℝ z e) :=
        ⟨fun a b => inner_add_left a b e, fun c a => real_inner_smul_left a e c⟩
      have hSc : Convex ℝ S := convex_halfSpace_gt hlin _
      have hmem : ∀ z, M / 2 < inner ℝ z e → z ∈ S := fun z hz => hz
      have hSpos : ∀ z ∈ S, M / 2 < inner ℝ z e := fun z hz => hz
      have hdiff : ∀ z ∈ S, DifferentiableAt ℝ (iteratedFDeriv ℝ 2 q) z := fun z hz =>
        (hcd z (lt_trans (by linarith) (hSpos z hz))).differentiableAt_iteratedFDeriv
          (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top 2))
      have hbound : ∀ z ∈ S, ‖fderiv ℝ (iteratedFDeriv ℝ 2 q) z‖ ≤
          C3 * K * (M / 2) ^ (α - 1) := by
        intro z hz
        rw [norm_fderiv_iteratedFDeriv]
        refine (P3 z (lt_trans (by linarith) (hSpos z hz))).trans ?_
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (half_pos hM0)
          (hSpos z hz).le (by linarith : α - 1 ≤ 0)) (mul_nonneg hC3 hK0)
      have hmv := hSc.norm_image_sub_le_of_norm_fderiv_le hdiff hbound (hmem y hmin.2)
        (hmem x hmin.1)
      rw [← dist_eq_norm x y] at hmv
      have hdle : dist x y ≤ (M / 2) ^ (1 - α) * dist x y ^ α :=
        le_rpow_mul_rpow hd0 hnear.le hα₀ hα₁
      have hpow : (M / 2) ^ (α - 1) * (M / 2) ^ (1 - α) = 1 := by
        rw [← Real.rpow_add (by positivity)]; simp
      calc ‖fderiv ℝ (fderiv ℝ q) x - fderiv ℝ (fderiv ℝ q) y‖
          ≤ ‖iteratedFDeriv ℝ 2 q x - iteratedFDeriv ℝ 2 q y‖ := norm_fderiv_fderiv_sub_le q x y
        _ ≤ C3 * K * (M / 2) ^ (α - 1) * dist x y := hmv
        _ ≤ C3 * K * (M / 2) ^ (α - 1) * ((M / 2) ^ (1 - α) * dist x y ^ α) := by gcongr
        _ = C3 * K * dist x y ^ α := by
          rw [← mul_assoc, mul_assoc (C3 * K), hpow, mul_one]
        _ ≤ C * K * dist x y ^ α := by
          gcongr; rw [hC]; linarith
    · -- far pair: compare with the boundary profile
      replace hnear := not_lt.1 hnear
      have htd : t ≤ 2 * dist x y := by
        have : t ≤ M := le_max_left _ _; linarith
      have hsd : s ≤ 2 * dist x y := by
        have : s ≤ M := le_max_right _ _; linarith
      have h2pow : ∀ r : ℝ, 0 < r → r ≤ 2 * dist x y → r ^ α ≤ 2 * dist x y ^ α := by
        intro r hr hrd
        calc r ^ α ≤ (2 * dist x y) ^ α := Real.rpow_le_rpow hr.le hrd hα₀.le
          _ = 2 ^ α * dist x y ^ α := Real.mul_rpow (by norm_num) hd0
          _ ≤ 2 * dist x y ^ α := by
            gcongr
            calc (2 : ℝ) ^ α ≤ 2 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) hα₁
              _ = 2 := Real.rpow_one 2
      refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w => ?_
      rw [sub_apply, sub_apply, Real.norm_eq_abs]
      have ha := P2 x htx v w
      have hb := P2 y hty v w
      have hc : |(f x - f y) * inner ℝ v e * inner ℝ w e| ≤ K * dist x y ^ α * ‖v‖ * ‖w‖ := by
        rw [abs_mul, abs_mul]
        have := (hf.abs_sub_le (mem_univ x) (mem_univ y))
        have hv := hinner v
        have hw := hinner w
        gcongr
      have hsplit : fderiv ℝ (fderiv ℝ q) x v w - fderiv ℝ (fderiv ℝ q) y v w =
          (fderiv ℝ (fderiv ℝ q) x v w - f x * inner ℝ v e * inner ℝ w e) -
            (fderiv ℝ (fderiv ℝ q) y v w - f y * inner ℝ v e * inner ℝ w e) +
            (f x - f y) * inner ℝ v e * inner ℝ w e := by ring
      rw [hsplit]
      have hta := h2pow t htx htd
      have hsb := h2pow s hty hsd
      have hvw : 0 ≤ ‖v‖ * ‖w‖ := by positivity
      have e1 : C2 * K * t ^ α * ‖v‖ * ‖w‖ ≤ C2 * K * (2 * dist x y ^ α) * ‖v‖ * ‖w‖ := by
        have : 0 ≤ C2 * K := by positivity
        have := mul_le_mul_of_nonneg_left hta this
        nlinarith
      have e2 : C2 * K * s ^ α * ‖v‖ * ‖w‖ ≤ C2 * K * (2 * dist x y ^ α) * ‖v‖ * ‖w‖ := by
        have : 0 ≤ C2 * K := by positivity
        have := mul_le_mul_of_nonneg_left hsb this
        nlinarith
      have e3 : 0 ≤ (C - 4 * C2 - 1) * K * dist x y ^ α * (‖v‖ * ‖w‖) := by
        have : 0 ≤ C - 4 * C2 - 1 := by rw [hC]; linarith
        positivity
      calc _ ≤ |fderiv ℝ (fderiv ℝ q) x v w - f x * inner ℝ v e * inner ℝ w e -
            (fderiv ℝ (fderiv ℝ q) y v w - f y * inner ℝ v e * inner ℝ w e)| +
            |(f x - f y) * inner ℝ v e * inner ℝ w e| := abs_add_le _ _
        _ ≤ (|fderiv ℝ (fderiv ℝ q) x v w - f x * inner ℝ v e * inner ℝ w e| +
            |fderiv ℝ (fderiv ℝ q) y v w - f y * inner ℝ v e * inner ℝ w e|) +
            |(f x - f y) * inner ℝ v e * inner ℝ w e| := by gcongr; exact abs_sub _ _
        _ ≤ C * K * dist x y ^ α * ‖v‖ * ‖w‖ := by linarith
  have hCK : 0 ≤ C * K := mul_nonneg (by rw [hC]; linarith) hK0
  refine ⟨⟨isOpen_unitHalfBall e, fun x hx => (hcd x (hxt x hx).1).contDiffWithinAt.of_le
    (le_of_lt (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top 2))),
    fun x hx y hy => ⟨?_, ?_, ?_, hHol x hx y hy⟩⟩, hD0, hD1, fun x hx v w => ?_⟩
  · have h1 : inner ℝ x e ^ 2 ≤ 1 := by
      have := hxt x hx; nlinarith
    calc |q x| ≤ C * K * inner ℝ x e ^ 2 := hD0 x hx
      _ ≤ C * K * 1 := mul_le_mul_of_nonneg_left h1 hCK
      _ = C * K := mul_one _
  · calc ‖fderiv ℝ q x‖ ≤ C * K * inner ℝ x e := hD1 x hx
      _ ≤ C * K * 1 := mul_le_mul_of_nonneg_left (hxt x hx).2.le hCK
      _ = C * K := mul_one _
  · refine (hD2 x hx).trans ?_
    gcongr; rw [hC]; linarith
  · refine (P2 x (hxt x hx).1 v w).trans ?_
    have h9 : 0 ≤ K * inner ℝ x e ^ α * ‖v‖ * ‖w‖ :=
      mul_nonneg (mul_nonneg (mul_nonneg hK0 (Real.rpow_nonneg (hxt x hx).1.le _))
        (norm_nonneg _)) (norm_nonneg _)
    have h8 : C2 ≤ C := by rw [hC]; linarith
    have := mul_le_mul_of_nonneg_right h8 h9
    linarith

end MongeAmpere

end
