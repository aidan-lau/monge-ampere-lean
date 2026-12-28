/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.ModelSolution.HessianHolder
public import MongeAmpere.ModelSolution.LinearizedEquation
public import MongeAmpere.ModelSolution.SmoothRescaling
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import MongeAmpere.Convex.ConvexGeometry
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Lemma M, Step 5: third derivatives of `w_j` (Schauder)

Step 5 of the proof of Lemma M (`w2p:lemM:step5`). In the situation of Step 4 let `e` be a unit
vector and `h = D_e w_j`. Differentiating `det D²w_j = 1` in the direction `e` gives
`a_ik D_ik h = 0` with `a = (D²w_j)⁻¹` (`sum_inv_hessian_mul_fderiv_fderiv_dir_eq_zero`); by Steps 3
and 4, `θ I ≤ a ≤ θ⁻¹ I` and `a` is `ᾱ`-Hölder on `B_{ρ/4}(x₀)`. With `s = ρ/3`,
`H(y) = h(x₀ + s y)` and `A(y) = a(x₀ + s y)` on `B_{3/4}`, the Schauder estimate (F9)
(`MongeAmpere.exists_hasC2AlphaBound_of_nondivergence`) gives
`‖H‖_{C^{2,ᾱ}(B_{1/2})} ≤ C' sup_{B_{3/4}} |H| ≤ C' M_{ρ/2}`; rescaling back gives the bounds.

The proved inputs (F8a), (F8b) (through Steps 3 and 4) and (F9) enter as explicit hypotheses, their
public statements verbatim.

## Main results

* `exists_approximant_third_deriv_bound` (`w2p:lemM:step5`).
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology InnerProductSpace
open scoped InnerProductSpace ContDiff

variable {n : ℕ}

/-- An entry of an operator in the standard basis is bounded by its norm. -/
private theorem abs_inner_single_le (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (i j : Fin n) :
    |⟪T (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ| ≤ ‖T‖ := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h1 := T.le_opNorm (EuclideanSpace.single i (1 : ℝ))
  simp only [PiLp.norm_single, norm_one, mul_one] at h1 ⊢
  exact h1

/-- `c ‖A‖ ≤ X` from `‖c • A‖ ≤ X` for a bilinear form `A` and `c > 0` (stated through
`opNorm_le_bound`, since `norm_smul` is not found by instance search for bilinear forms). -/
private theorem mul_norm_le_of_norm_smul_le
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {c X : ℝ}
    (hc : 0 < c) (h : ‖c • A‖ ≤ X) : c * ‖A‖ ≤ X := by
  have hX : 0 ≤ X := (ContinuousLinearMap.opNorm_nonneg _).trans h
  have hb : ‖A‖ ≤ c⁻¹ * X := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    have h1 := (c • A).le_opNorm u
    rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hc] at h1
    have h2 : c * ‖A u‖ ≤ X * ‖u‖ := h1.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    rw [mul_assoc, le_inv_mul_iff₀ hc]
    exact h2
  calc c * ‖A‖ ≤ c * (c⁻¹ * X) := mul_le_mul_of_nonneg_left hb hc.le
    _ = X := by field_simp

/-- `c ‖A - B‖ ≤ X` from `‖c • A - c • B‖ ≤ X` for bilinear forms `A`, `B` and `c > 0`. -/
private theorem mul_norm_sub_le_of_norm_smul_sub_le
    {A B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {c X : ℝ}
    (hc : 0 < c) (h : ‖c • A - c • B‖ ≤ X) : c * ‖A - B‖ ≤ X := by
  have hX : 0 ≤ X := (ContinuousLinearMap.opNorm_nonneg _).trans h
  have hb : ‖A - B‖ ≤ c⁻¹ * X := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    have h1 := (c • A - c • B).le_opNorm u
    have heq : (c • A - c • B) u = c • ((A - B) u) := by
      simp only [sub_apply, smul_apply, smul_sub]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hc] at h1
    have h2 : c * ‖(A - B) u‖ ≤ X * ‖u‖ :=
      h1.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    rw [mul_assoc, le_inv_mul_iff₀ hc]
    exact h2
  calc c * ‖A - B‖ ≤ c * (c⁻¹ * X) := mul_le_mul_of_nonneg_left hb hc.le
    _ = X := by field_simp

/-- **Lemma M, Step 5** (`w2p:lemM:step5`). For `n ≥ 2` and `0 < ρ < 1` there are
`ᾱ ∈ (0, 1)` and `C`, depending only on `n` and `ρ`, such that in the situation of Step 4
(`j ≥ j₀(ρ/2)`): for `x₀ ∈ Ω_ρ` and unit vectors `e`, `e₂`, `e₃`,
`|D³w_j(x₀)[e, e₂, e₃]| ≤ C`, and `h = D_e w_j` satisfies
`‖D²h(x) - D²h(x')‖ ≤ C |x - x'|^ᾱ` for `x, x' ∈ B_{s/2}(x₀)`, `s = ρ/3`. (The source's
constants `s⁻² C' M_{ρ/2}` and `s^{-2-ᾱ} C' M_{ρ/2}` are absorbed into `C`.) `hF8a`, `hF8b`,
`hF9` are the public statements of (F8a), (F8b), (F9). -/
theorem exists_approximant_third_deriv_bound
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
    (hn : 2 ≤ n) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ αbar C : ℝ, 0 < αbar ∧ αbar < 1 ∧
      ∀ Ω : Set (EuclideanSpace ℝ (Fin n)), IsOpen Ω → Convex ℝ Ω → ball 0 1 ⊆ Ω →
      Ω ⊆ ball 0 n → ∀ w : EuclideanSpace ℝ (Fin n) → ℝ, IsWeakModelSolution Ω w →
      ∀ τ : ℝ, τ < ρ / 2 / (4 * n) → ∀ Ωj : Set (EuclideanSpace ℝ (Fin n)),
      IsApproximatingDomain Ω τ Ωj → ∀ wj : EuclideanSpace ℝ (Fin n) → ℝ,
          IsApproximatingSolution Ωj wj →
      (∀ x ∈ frontier Ωj, |w x| ≤ ρ / 2 / (8 * n)) →
      ∀ x₀ ∈ {x ∈ Ω | ρ < infDist x (frontier Ω)}, ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 →
        (∀ e₂ e₃ : EuclideanSpace ℝ (Fin n), ‖e₂‖ = 1 → ‖e₃‖ = 1 →
          |fderiv ℝ (fderiv ℝ (fderiv ℝ wj)) x₀ e e₂ e₃| ≤ C) ∧
        ∀ x ∈ ball x₀ (ρ / 6), ∀ x' ∈ ball x₀ (ρ / 6),
          ‖fderiv ℝ (fderiv ℝ fun y => fderiv ℝ wj y e) x -
              fderiv ℝ (fderiv ℝ fun y => fderiv ℝ wj y e) x'‖ ≤ C * dist x x' ^ αbar := by
  have hNZ : NeZero n := ⟨by omega⟩
  have hσ0 : 0 < ρ / 2 := by positivity
  have hσ1 : ρ / 2 < 1 := by linarith
  obtain ⟨θ, hθ0, -, hstep3⟩ := exists_approximant_hessian_elliptic hF8a hn hσ0 hσ1
  obtain ⟨αbar, C₄, hα0, hα1, hstep4⟩ := exists_approximant_hessian_holder hF8a hF8b hn hρ0 hρ1
  set s : ℝ := ρ / 3 with hs
  have hs0 : 0 < s := by positivity
  set K : ℝ := max C₄ 0 with hK
  have hK0 : 0 ≤ K := le_max_right _ _
  have hθi : 0 < θ⁻¹ := inv_pos.2 hθ0
  set Λ : ℝ := θ⁻¹ + θ⁻¹ * θ⁻¹ * K * s ^ αbar with hΛ
  have hΛθ : θ⁻¹ ≤ Λ := le_add_of_nonneg_right (by positivity)
  have hΛ0 : 0 < Λ := hθi.trans_le hΛθ
  set θ' : ℝ := Λ⁻¹ with hθ'
  have hθ'0 : 0 < θ' := inv_pos.2 hΛ0
  have hθ'θ : θ' ≤ θ := by
    rw [hθ', inv_le_comm₀ hΛ0 hθ0]
    exact hΛθ
  have hθ'i : θ'⁻¹ = Λ := inv_inv Λ
  obtain ⟨C₉, hC₉⟩ := hF9 (n := n) hα0 hα1 hθ'0
  set M : ℝ := lemMGradBound n (ρ / 2) with hM
  set B₀ : ℝ := s⁻¹ ^ 2 * (C₉ * M) with hB₀
  refine ⟨αbar, max B₀ (B₀ * s⁻¹ ^ αbar), hα0, hα1,
    fun Ω hΩo hΩc hB1 hBn w hw τ hτ Ωj hΩj wj hwj hη x₀ hx₀ e he => ?_⟩
  have hs3 := hstep3 Ω hΩo hΩc hB1 hBn w hw τ hτ Ωj hΩj wj hwj hη
  have hs4 := hstep4 Ω hΩo hΩc hB1 hBn w hw τ hτ Ωj hΩj wj hwj hη x₀ hx₀
  obtain ⟨-, -, hσU, -, -, -, -, -, -, -, -⟩ :=
    levelDomain_isSmoothUniformlyConvex hn hΩo hΩc hB1 hBn hw hσ0 hσ1 hτ hΩj hwj hη
  obtain ⟨⟨hΩjo, -⟩, -⟩ := id hΩj
  obtain ⟨hCj, -, hdetj, -⟩ := id hwj
  have hCΩj : ContDiffOn ℝ ∞ wj Ωj := hCj.mono subset_closure
  have hC4 : ContDiffOn ℝ 4 wj Ωj := hCΩj.of_le (by simp)
  have hC3 : ContDiffOn ℝ 3 wj Ωj := hC4.of_le (by norm_num)
  -- `B_{ρ/2}(x₀) ⊆ Ω_{ρ/2} ⊆ Ωj`
  have hball : ∀ p ∈ ball x₀ (ρ / 2), p ∈ {x ∈ Ω | ρ / 2 < infDist x (frontier Ω)} := by
    intro p hp
    have hne : Ω ≠ univ := MongeAmpere.ne_univ_of_isBounded (isBounded_ball.subset hBn)
    have hpd : dist p x₀ < ρ / 2 := hp
    refine ⟨MongeAmpere.ball_infDist_frontier_subset hΩo hne hx₀.1
      (show dist p x₀ < infDist x₀ (frontier Ω) by linarith [hx₀.2]), ?_⟩
    have := infDist_le_infDist_add_dist (x := x₀) (y := p) (s := frontier Ω)
    rw [dist_comm] at this
    linarith [hx₀.2]
  have hballj : ∀ p ∈ ball x₀ (ρ / 2), p ∈ Ωj := fun p hp => (hσU (hball p hp)).1
  have hq2 : ∀ p ∈ ball x₀ (ρ / 4), p ∈ ball x₀ (ρ / 2) :=
    fun p hp => ball_subset_ball (by linarith) hp
  -- the rescaling `y ↦ x₀ + s y`
  have hmap : ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ < 3 / 4 → x₀ + s • y ∈ ball x₀ (ρ / 4) := by
    intro y hy
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs0]
    nlinarith
  have hdist : ∀ y z : EuclideanSpace ℝ (Fin n), dist (x₀ + s • y) (x₀ + s • z) = s * dist y z := by
    intro y z
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos hs0]
  -- the inverse Hessian `a = (D²w_j)⁻¹`
  set P : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun p => Ring.inverse (hessian wj p) with hP
  have hPp : ∀ p ∈ ball x₀ (ρ / 2), P p * hessian wj p = 1 ∧ hessian wj p * P p = 1 ∧
      (∀ u v, ⟪P p u, v⟫_ℝ = ⟪u, P p v⟫_ℝ) ∧
      (∀ ξ, θ * ‖ξ‖ ^ 2 ≤ ⟪P p ξ, ξ⟫_ℝ ∧ ⟪P p ξ, ξ⟫_ℝ ≤ θ⁻¹ * ‖ξ‖ ^ 2) ∧ ‖P p‖ ≤ θ⁻¹ := by
    intro p hp
    have hpj := hballj p hp
    have hu := isUnit_hessian_of_det_eq_one (φ := wj) (hdetj p hpj)
    have hBA : P p * hessian wj p = 1 := Ring.inverse_mul_cancel _ hu
    have hAB : hessian wj p * P p = 1 := Ring.mul_inverse_cancel _ hu
    have hsym := hessian_inner_symm
      ((hC3.contDiffAt (hΩjo.mem_nhds hpj)).of_le (by norm_num) : ContDiffAt ℝ 2 wj p)
    have hell := (hs3 p (hball p hp)).1
    exact ⟨hBA, hAB, inner_inv_symm hsym hBA hAB, inner_inv_bounds hθ0 hsym hell hBA hAB,
      norm_inv_le hθ0 hell hAB⟩
  have hPhol : ∀ p ∈ ball x₀ (ρ / 4), ∀ q ∈ ball x₀ (ρ / 4),
      ‖P p - P q‖ ≤ θ⁻¹ * θ⁻¹ * K * dist p q ^ αbar := by
    intro p hp q hq
    obtain ⟨hBAp, -, -, -, hnp⟩ := hPp p (hq2 p hp)
    obtain ⟨-, hABq, -, -, hnq⟩ := hPp q (hq2 q hq)
    have h1 := norm_inv_sub_inv_le hBAp hABq
    have h2 : ‖hessian wj p - hessian wj q‖ ≤ K * dist p q ^ αbar :=
      (hs4 p hp q hq).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg dist_nonneg _))
    calc ‖P p - P q‖ ≤ ‖P p‖ * ‖hessian wj p - hessian wj q‖ * ‖P q‖ := h1
      _ ≤ θ⁻¹ * (K * dist p q ^ αbar) * θ⁻¹ := by
        gcongr
      _ = θ⁻¹ * θ⁻¹ * K * dist p q ^ αbar := by ring
  set a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun y => Matrix.of fun i j =>
    ⟪P (x₀ + s • y) (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ with ha
  set h : EuclideanSpace ℝ (Fin n) → ℝ := fun p => fderiv ℝ wj p e with hh
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun y => h (x₀ + s • y) with hg
  have hh2 : ContDiffOn ℝ 3 h Ωj :=
    (hC4.fderiv_of_isOpen hΩjo (m := 3) (by norm_num)).clm_apply contDiffOn_const
  have hmem : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4), x₀ + s • y ∈ ball x₀ (ρ / 4) :=
    fun y hy => hmap y (mem_ball_zero_iff.1 hy)
  -- the premises of (F9)
  have h1 : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4), (a x).IsSymm := by
    intro y hy
    obtain ⟨-, -, hsym, -, -⟩ := hPp _ (hq2 _ (hmem y hy))
    refine Matrix.IsSymm.ext fun i j => ?_
    simp only [ha, Matrix.of_apply]
    rw [hsym, real_inner_comm]
  have h2 : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4), ∀ ξ : EuclideanSpace ℝ (Fin n),
      θ' * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ θ'⁻¹ * ‖ξ‖ ^ 2 := by
    intro y hy ξ
    obtain ⟨-, -, -, hell, -⟩ := hPp _ (hq2 _ (hmem y hy))
    have hsum := sum_inner_single_mul_mul (P (x₀ + s • y)) ξ
    simp only [ha, Matrix.of_apply]
    rw [hsum, hθ'i]
    obtain ⟨hl, hu⟩ := hell ξ
    exact ⟨(mul_le_mul_of_nonneg_right hθ'θ (by positivity)).trans hl,
      hu.trans (mul_le_mul_of_nonneg_right hΛθ (by positivity))⟩
  have h3 : ∀ i j, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
        ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
          |a x i j| + |a y i j - a z i j| / dist y z ^ αbar ≤ θ'⁻¹ := by
    intro i j x hx y hy z hz
    obtain ⟨-, -, -, -, hnx⟩ := hPp _ (hq2 _ (hmem x hx))
    have hax : |a x i j| ≤ θ⁻¹ := (abs_inner_single_le _ i j).trans hnx
    have hdiff : |a y i j - a z i j| ≤ θ⁻¹ * θ⁻¹ * K * s ^ αbar * dist y z ^ αbar := by
      have he : a y i j - a z i j = ⟪(P (x₀ + s • y) - P (x₀ + s • z))
          (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ := by
        simp only [ha, Matrix.of_apply, sub_apply, inner_sub_left]
      rw [he]
      refine (abs_inner_single_le _ i j).trans ((hPhol _ (hmem y hy) _ (hmem z hz)).trans ?_)
      rw [hdist, Real.mul_rpow hs0.le dist_nonneg]
      ring_nf
      exact le_rfl
    have hquot : |a y i j - a z i j| / dist y z ^ αbar ≤ θ⁻¹ * θ⁻¹ * K * s ^ αbar := by
      rcases (dist_nonneg (x := y) (y := z)).eq_or_lt with h0 | h0
      · rw [← h0, Real.zero_rpow hα0.ne', div_zero]
        positivity
      · rw [div_le_iff₀ (Real.rpow_pos_of_pos h0 _)]
        exact hdiff
    rw [hθ'i, hΛ]
    linarith
  have h4 : ∀ r : ℝ, r < 3 / 4 → ∃ C' : ℝ,
      MongeAmpere.HasC2AlphaBound (Metric.ball 0 r) g αbar C' := by
    intro r hr
    set U : Set (EuclideanSpace ℝ (Fin n)) := {y | x₀ + s • y ∈ Ωj} with hU
    have haff : ContDiff ℝ 3 (fun y : EuclideanSpace ℝ (Fin n) => x₀ + s • y) := by fun_prop
    have hUo : IsOpen U := hΩjo.preimage haff.continuous
    have hgU : ContDiffOn ℝ 3 g U := hh2.comp haff.contDiffOn fun y hy => hy
    have hKU : closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ U := by
      intro y hy
      have hy' : ‖y‖ < 3 / 4 := lt_of_le_of_lt (mem_closedBall_zero_iff.1 hy) hr
      exact hballj _ (hq2 _ (hmap y hy'))
    exact exists_hasC2AlphaBound_of_contDiffOn hUo hgU hKU hα0.le hα1.le
  have hD2g : ∀ y, x₀ + s • y ∈ Ωj →
      fderiv ℝ (fderiv ℝ g) y = (s * s) • fderiv ℝ (fderiv ℝ h) (x₀ + s • y) :=
    fun y hy => fderiv_fderiv_comp_affine_model hΩjo (hh2.of_le (by norm_num)) hy
  have h5 : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) = 0 := by
    intro y hy
    have hpj := hballj _ (hq2 _ (hmem y hy))
    have hJ := sum_inv_hessian_mul_fderiv_fderiv_dir_eq_zero hΩjo hC3 hdetj hpj e
    rw [hD2g y hpj]
    simp only [ha, Matrix.of_apply, smul_apply, smul_eq_mul]
    calc ∑ i, ∑ j, ⟪P (x₀ + s • y) (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ *
          (s * s * fderiv ℝ (fderiv ℝ h) (x₀ + s • y) (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1))
        = (s * s) * ∑ i, ∑ j,
          ⟪Ring.inverse (hessian wj (x₀ + s • y)) (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ *
          fderiv ℝ (fderiv ℝ fun p => fderiv ℝ wj p e) (x₀ + s • y)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [hP, hh]
          ring
      _ = 0 := by rw [hJ, mul_zero]
  have h6 : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4), |g x| ≤ M := by
    intro y hy
    have hp := hq2 _ (hmem y hy)
    have hgr := (hs3 _ (hball _ hp)).2.2
    have hnorm : ‖gradient wj (x₀ + s • y)‖ = ‖fderiv ℝ wj (x₀ + s • y)‖ :=
      ((toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.norm_map _)
    have hle := (fderiv ℝ wj (x₀ + s • y)).le_opNorm e
    rw [he, mul_one] at hle
    rw [← Real.norm_eq_abs]
    exact hle.trans (hnorm ▸ hgr)
  obtain ⟨-, -, hb⟩ := hC₉ a g M h1 h2 h3 h4 h5 h6
  -- rescale back
  have hscale : ∀ X Y : ℝ, s * s * X ≤ Y → X ≤ s⁻¹ ^ 2 * Y := by
    intro X Y hXY
    have hX : X = s⁻¹ ^ 2 * (s * s * X) := by field_simp
    rw [hX]
    exact mul_le_mul_of_nonneg_left hXY (by positivity)
  have hss : 0 < s * s := mul_pos hs0 hs0
  have hx₀j : x₀ ∈ Ωj := hballj x₀ (mem_ball_self hσ0)
  refine ⟨fun e₂ e₃ he₂ he₃ => ?_, fun x hx x' hx' => ?_⟩
  · have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) :=
      mem_ball_self (by norm_num)
    have hb0 := (hb 0 h0 0 h0).2.2.1
    rw [hD2g 0 (by simpa using hx₀j), smul_zero, add_zero] at hb0
    have hD2h := hscale _ _ (mul_norm_le_of_norm_smul_le hss hb0)
    rw [← fderiv_fderiv_dir_apply hΩjo hC3 hx₀j e e₂ e₃]
    have hop := (fderiv ℝ (fderiv ℝ h) x₀).le_opNorm₂ e₂ e₃
    rw [he₂, he₃, mul_one, mul_one] at hop
    rw [← Real.norm_eq_abs]
    exact (hop.trans hD2h).trans (le_max_left _ _)
  · set y : EuclideanSpace ℝ (Fin n) := s⁻¹ • (x - x₀) with hy
    set y' : EuclideanSpace ℝ (Fin n) := s⁻¹ • (x' - x₀) with hy'
    have hyx : ∀ z, x₀ + s • (s⁻¹ • (z - x₀)) = z := fun z => by
      rw [smul_smul, mul_inv_cancel₀ hs0.ne', one_smul, add_sub_cancel]
    have hyb : ∀ z ∈ ball x₀ (ρ / 6),
        s⁻¹ • (z - x₀) ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) := by
      intro z hz
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs0,
        ← dist_eq_norm, inv_mul_lt_iff₀ hs0]
      have : dist z x₀ < ρ / 6 := hz
      linarith
    have hbx := (hb y (hyb x hx) y' (hyb x' hx')).2.2.2
    rw [hD2g y (by rw [hy, hyx]; exact hballj x (ball_subset_ball (by linarith) hx)),
      hD2g y' (by rw [hy', hyx]; exact hballj x' (ball_subset_ball (by linarith) hx')),
      hy, hy', hyx, hyx] at hbx
    replace hbx := mul_norm_sub_le_of_norm_smul_sub_le hss hbx
    have hdyy : dist (s⁻¹ • (x - x₀)) (s⁻¹ • (x' - x₀)) = s⁻¹ * dist x x' := by
      rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hs0), dist_eq_norm]
    rw [hdyy, Real.mul_rpow (inv_pos.2 hs0).le dist_nonneg] at hbx
    have hfin := hscale _ _ hbx
    calc ‖fderiv ℝ (fderiv ℝ h) x - fderiv ℝ (fderiv ℝ h) x'‖
        ≤ s⁻¹ ^ 2 * (C₉ * M * (s⁻¹ ^ αbar * dist x x' ^ αbar)) := hfin
      _ = B₀ * s⁻¹ ^ αbar * dist x x' ^ αbar := by rw [hB₀]; ring
      _ ≤ max B₀ (B₀ * s⁻¹ ^ αbar) * dist x x' ^ αbar :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)

end MongeAmpere

end
