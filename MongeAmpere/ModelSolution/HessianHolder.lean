/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.ModelSolution.UniformEllipticity
public import MongeAmpere.ModelSolution.ConcaveLogDetExtension
import MongeAmpere.Basic.Hessian
import MongeAmpere.Viscosity.Stability
import MongeAmpere.Convex.ConvexGeometry
import MongeAmpere.Convex.LipschitzMinkowski
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Lemma M, Step 4: Hölder continuity of `D²w_j` (Evans–Krylov)

Step 4 of the proof of Lemma M (`w2p:lemM:step4`). The proved inputs (F8a)
(`MongeAmpere.exists_abs_mul_norm_hessian_le`, through Step 3) and (F8b)
(`MongeAmpere.exists_holder_hessian_of_concave_elliptic`) enter as explicit hypotheses, their public
statements verbatim. (F8b) is applied to the concave extension `F̃` of
`concaveLogDetExt_concaveOn_and_elliptic` and to the rescaling
`v(y) = r⁻² [w_j(x₀ + r y) - w_j(x₀) - r ∇w_j(x₀)·y]`, `r = ρ/2`.

The sup bound used for `v` is `|v| ≤ r⁻² (n² + r M_{ρ/2})` (from `-n²/2 ≤ w_j ≤ 0` and
`|∇w_j(x₀)| ≤ M_{ρ/2}`) in place of the source's Taylor bound `½ θ⁻¹`; both depend only on `n`
and `ρ`.

## Main results

* `exists_approximant_hessian_holder` (`w2p:lemM:step4`).
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace ContDiff

variable {n : ℕ}

/-- **Lemma M, Step 4** (`w2p:lemM:step4`). For `n ≥ 2` and `0 < ρ < 1` there are
`ᾱ ∈ (0, 1)` and `C`, depending only on `n` and `ρ`, such that in the situation of Step 3 with
`σ = ρ/2` (`j ≥ j₀(ρ/2)`): for `x₀ ∈ Ω_ρ` and `x, x' ∈ B_{ρ/4}(x₀)`,
`‖D²w_j(x) - D²w_j(x')‖ ≤ C |x - x'|^ᾱ` (the source's `C r^{-ᾱ}`, `r = ρ/2`, is absorbed into
`C`). `hF8a`, `hF8b` are the public statements of (F8a), (F8b). -/
theorem exists_approximant_hessian_holder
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
    (hn : 2 ≤ n) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ αbar C : ℝ, 0 < αbar ∧ αbar < 1 ∧
      ∀ Ω : Set (EuclideanSpace ℝ (Fin n)), IsOpen Ω → Convex ℝ Ω → ball 0 1 ⊆ Ω →
      Ω ⊆ ball 0 n → ∀ w : EuclideanSpace ℝ (Fin n) → ℝ, IsWeakModelSolution Ω w →
      ∀ τ : ℝ, τ < ρ / 2 / (4 * n) → ∀ Ωj : Set (EuclideanSpace ℝ (Fin n)),
      IsApproximatingDomain Ω τ Ωj → ∀ wj : EuclideanSpace ℝ (Fin n) → ℝ,
          IsApproximatingSolution Ωj wj →
      (∀ x ∈ frontier Ωj, |w x| ≤ ρ / 2 / (8 * n)) →
      ∀ x₀ ∈ {x ∈ Ω | ρ < infDist x (frontier Ω)}, ∀ x ∈ ball x₀ (ρ / 4),
        ∀ x' ∈ ball x₀ (ρ / 4),
          ‖fderiv ℝ (gradient wj) x - fderiv ℝ (gradient wj) x'‖ ≤ C * dist x x' ^ αbar := by
  have hNZ : NeZero n := ⟨by omega⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  set σ : ℝ := ρ / 2 with hσ
  have hσ0 : 0 < σ := by positivity
  have hσ1 : σ < 1 := by linarith
  set r : ℝ := ρ / 2 with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨θ, hθ0, hθ1, hstep3⟩ := exists_approximant_hessian_elliptic hF8a hn hσ0 hσ1
  have hθinv : 1 ≤ θ⁻¹ := one_le_inv₀ hθ0 |>.2 hθ1
  have hθLam : θ ≤ n * θ⁻¹ := by nlinarith
  obtain ⟨hFc, hFell, hFK⟩ := concaveLogDetExt_concaveOn_and_elliptic (n := n) hθ0 hθ1
  obtain ⟨αbar, C, hα0, hα1, hEK⟩ := hF8b (n := n) hθ0 hθLam
  set F := concaveLogDetExt (n := n) θ
  set Mσ := lemMGradBound n σ
  set Mv : ℝ := ((n : ℝ) ^ 2 + r * Mσ) / r ^ 2 with hMv
  refine ⟨αbar, C * (Mv + |F 0|) * r⁻¹ ^ αbar, hα0, hα1,
    fun Ω hΩo hΩc hB1 hBn w hw τ hτ Ωj hΩj wj hwj hη x₀ hx₀ x hx x' hx' => ?_⟩
  have hs3 := hstep3 Ω hΩo hΩc hB1 hBn w hw τ hτ Ωj hΩj wj hwj hη
  obtain ⟨-, -, hσU, -, -, -, -, -, -, -, -⟩ :=
    levelDomain_isSmoothUniformlyConvex hn hΩo hΩc hB1 hBn hw hσ0 hσ1 hτ hΩj hwj hη
  have hwjbd := lemM_eq_wj hn hΩo hΩc hB1 hBn hw hΩj hwj hη
  obtain ⟨⟨hΩjo, -⟩, -⟩ := id hΩj
  obtain ⟨hCj, -, hdetj, -⟩ := id hwj
  have hCΩj : ContDiffOn ℝ ∞ wj Ωj := hCj.mono subset_closure
  -- `B_r(x₀) ⊆ Ω_{ρ/2} ⊆ Ωj`
  have hball : ∀ p ∈ ball x₀ r, p ∈ {x ∈ Ω | σ < infDist x (frontier Ω)} := by
    intro p hp
    have hne : Ω ≠ univ := MongeAmpere.ne_univ_of_isBounded (isBounded_ball.subset hBn)
    have hpd : dist p x₀ < r := hp
    refine ⟨MongeAmpere.ball_infDist_frontier_subset hΩo hne hx₀.1
      (show dist p x₀ < infDist x₀ (frontier Ω) by linarith [hx₀.2]), ?_⟩
    have := infDist_le_infDist_add_dist (x := x₀) (y := p) (s := frontier Ω)
    rw [dist_comm] at this
    linarith [hx₀.2]
  have hballj : ∀ p ∈ ball x₀ r, p ∈ Ωj := fun p hp => (hσU (hball p hp)).1
  -- the rescaling
  set A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 r hr0.ne') with hA
  have hAy : ∀ y, A y = r • y := fun y => rfl
  have hAlin : (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      r • ContinuousLinearMap.id ℝ _ := by
    ext1 y; simp [hAy]
  set g₀ := gradient wj x₀
  set a : ℝ := wj x₀ - ⟪g₀, x₀⟫_ℝ
  set v : EuclideanSpace ℝ (Fin n) → ℝ := fun y => (wj (A y + x₀) - (⟪g₀, A y + x₀⟫_ℝ + a)) / r ^ 2
    with hv
  have hmaps : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, A y + x₀ ∈ ball x₀ r := by
    intro y hy
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right, hAy, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr0]
    have : ‖y‖ < 1 := mem_ball_zero_iff.1 hy
    nlinarith
  have hCat : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ContDiffAt ℝ 2 wj (A y + x₀) :=
    fun y hy => (hCΩj.contDiffAt (hΩjo.mem_nhds (hballj _ (hmaps y hy)))).of_le (by simp)
  -- the Hessian of `v`
  have hHv : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      fderiv ℝ (gradient v) y = hessian wj (A y + x₀) := by
    intro y hy
    have h := hessian_affine_comp A x₀ g₀ a (r ^ 2) (hCat y hy)
    rw [← hessian_def]
    refine h.trans ?_
    rw [hAlin, map_smul, ContinuousLinearMap.adjoint_id]
    ext1 z
    simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_smul]
    rw [show (r ^ 2)⁻¹ * (r * r) = 1 by field_simp, one_smul]
  -- hypotheses of (F8b)
  have hvC : ContDiffOn ℝ 4 v (ball 0 1) := by
    have hcomp : ContDiffOn ℝ 4 (fun y => wj (A y + x₀)) (ball 0 1) :=
      ((hCΩj.of_le (by simp)).comp (A.contDiff.add contDiff_const).contDiffOn
        fun y hy => hballj _ (hmaps y hy))
    exact (hcomp.sub ((contDiff_const.inner ℝ (A.contDiff.add contDiff_const)).add
      contDiff_const).contDiffOn).div_const _
  have hvF : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, F (fderiv ℝ (gradient v) y) = 0 := by
    intro y hy
    have hp := hball _ (hmaps y hy)
    rw [hHv y hy]
    have hK : hessian wj (A y + x₀) ∈ lemMEllK (n := n) θ :=
      ⟨isSelfAdjoint_hessian (hCat y hy), fun u => ((hs3 _ hp).1 u)⟩
    rw [hFK _ hK, hessian_def, hdetj _ (hballj _ (hmaps y hy)), Real.log_one]
  have hvM : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, |v y| ≤ Mv := by
    intro y hy
    have hp := hballj _ (hmaps y hy)
    have hx₀j : x₀ ∈ Ωj := hballj x₀ (mem_ball_self hr0)
    have h1 := hwjbd _ hp
    have h2 := hwjbd _ hx₀j
    have hg : ‖g₀‖ ≤ Mσ := (hs3 x₀ (hball x₀ (mem_ball_self hr0))).2.2
    have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.1 hy
    have hin : |⟪g₀, A y⟫_ℝ| ≤ r * Mσ := by
      rw [hAy, real_inner_smul_right, abs_mul, abs_of_pos hr0]
      refine mul_le_mul_of_nonneg_left ?_ hr0.le
      calc |⟪g₀, y⟫_ℝ| ≤ ‖g₀‖ * ‖y‖ := abs_real_inner_le_norm _ _
        _ ≤ Mσ * 1 := mul_le_mul hg hy1.le (norm_nonneg _) (le_trans (norm_nonneg _) hg)
        _ = Mσ := mul_one _
    have heq : v y = (wj (A y + x₀) - wj x₀ - ⟪g₀, A y⟫_ℝ) / r ^ 2 := by
      simp only [hv, inner_add_right, a]; ring_nf
    rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < r ^ 2), hMv]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [abs_le] at hin ⊢
    constructor <;> nlinarith [hin.1, hin.2, h1.2.2.1, h1.2.2.2, h2.2.2.1, h2.2.2.2]
  -- apply (F8b) and rescale back
  set y := r⁻¹ • (x - x₀)
  set y' := r⁻¹ • (x' - x₀)
  have hyx : A y + x₀ = x := by
    rw [hAy, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, sub_add_cancel]
  have hyx' : A y' + x₀ = x' := by
    rw [hAy, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, sub_add_cancel]
  have hyb : ∀ z, z ∈ ball x₀ (ρ / 4) →
      r⁻¹ • (z - x₀) ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) := by
    intro z hz
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0, ← dist_eq_norm]
    rw [inv_mul_lt_iff₀ hr0]
    have : dist z x₀ < ρ / 4 := hz
    linarith
  have hy := hyb x hx
  have hy' := hyb x' hx'
  have hhalf : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
      z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    fun z hz => ball_subset_ball (by norm_num) hz
  have key := hEK F v Mv hFc hFell hvC hvF hvM y hy y' hy'
  rw [hHv y (hhalf y hy), hHv y' (hhalf y' hy'), hyx, hyx', hessian_def, hessian_def] at key
  have hdist : dist y y' = r⁻¹ * dist x x' := by
    rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hr0), dist_eq_norm]
  rw [hdist, Real.mul_rpow (inv_pos.2 hr0).le dist_nonneg] at key
  calc ‖fderiv ℝ (gradient wj) x - fderiv ℝ (gradient wj) x'‖
      ≤ C * (Mv + |F 0|) * (r⁻¹ ^ αbar * dist x x' ^ αbar) := key
    _ = C * (Mv + |F 0|) * r⁻¹ ^ αbar * dist x x' ^ αbar := by ring

end MongeAmpere

end
