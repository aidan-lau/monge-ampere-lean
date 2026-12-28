/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorW2p.IsSmoothUniformlyConvexDomain
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# (F7) on balls

The application node `w2p:lem:3#apply-cns-balls` (Lemma 3, Step 1 of (b) and of (c)): a ball is a
smooth uniformly convex domain in the sense of the public encoding
`MongeAmpere.IsSmoothUniformlyConvexDomain` (`w2p:F:cns.domain`; left implicit in the source, proved
here with the defining function `ρ x = ‖x - x₀‖² - r²`), so (F7) (`w2p:F:cns`,
`MongeAmpere.existsUnique_smooth_dirichlet`) gives smooth convex solutions of `det D²w = Λ` on balls
with smooth boundary values.

(F7) is proved in this library; here it enters `exists_smooth_dirichlet_ball` as the explicit
hypothesis `hF7`, its public statement verbatim (quantified over every dimension, hypothesis names
dropped).

## Main results

* `isSmoothUniformlyConvexDomain_ball`: a ball satisfies the public domain encoding.
* `exists_smooth_dirichlet_ball`: the node `w2p:lem:3#apply-cns-balls`.
-/

public section

namespace MongeAmpere

open Set Metric
open scoped InnerProductSpace ContDiff

variable {n : ℕ}

private theorem hasGradientAt_normSq_sub (x₀ y : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    HasGradientAt (fun x : EuclideanSpace ℝ (Fin n) => ‖x - x₀‖ ^ 2 - c)
      ((2 : ℝ) • (y - x₀)) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (((hasFDerivAt_id y).sub_const x₀).norm_sq).sub_const c
  refine h.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, ContinuousLinearMap.coe_comp,
    ContinuousLinearMap.coe_id', Pi.smul_apply, Function.comp_apply, id_eq, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, real_inner_smul_left, nsmul_eq_mul,
    Nat.cast_ofNat]

private theorem gradient_normSq_sub (x₀ : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    gradient (fun x : EuclideanSpace ℝ (Fin n) => ‖x - x₀‖ ^ 2 - c) =
      fun y => (2 : ℝ) • (y - x₀) :=
  funext fun y => (hasGradientAt_normSq_sub x₀ y c).gradient

/-- `w2p:F:cns.domain` for a ball (left implicit in `w2p:lem:3#apply-cns-balls`): an open ball of
positive radius is a bounded convex domain with `C^∞` boundary of positive principal curvatures, in
the public encoding by the defining function `ρ x = ‖x - x₀‖² - r²` on `O = ℝⁿ`. -/
theorem isSmoothUniformlyConvexDomain_ball (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    MongeAmpere.IsSmoothUniformlyConvexDomain (ball x₀ r) := by
  refine ⟨isOpen_ball, ⟨x₀, mem_ball_self hr⟩, isBounded_ball, convex_ball x₀ r, univ,
    fun x => ‖x - x₀‖ ^ 2 - r ^ 2, isOpen_univ, subset_univ _, ?_, ?_, ?_⟩
  · exact (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub
      contDiff_const).contDiffOn
  · ext x
    simp only [mem_ball, dist_eq_norm, mem_univ, true_and, mem_ofPred_eq, sub_neg]
    exact (sq_lt_sq₀ (norm_nonneg _) hr.le).symm
  · intro x hx
    rw [frontier_ball x₀ hr.ne', mem_sphere, dist_eq_norm] at hx
    rw [gradient_normSq_sub]
    have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => (2 : ℝ) • (y - x₀)) x =
        (2 : ℝ) • ContinuousLinearMap.id ℝ _ :=
      (((hasFDerivAt_id x).sub_const x₀).const_smul (2 : ℝ)).fderiv
    refine ⟨fun h => ?_, fun v hv _ => ?_⟩
    · have : x - x₀ = 0 := by
        have h2 := congrArg (fun z => (1 / 2 : ℝ) • z) h
        simpa [smul_smul] using h2
      rw [this, norm_zero] at hx
      exact hr.ne' hx.symm
    · rw [hfd]
      simp only [smul_apply, ContinuousLinearMap.id_apply,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
      have : 0 < ‖v‖ := norm_pos_iff.2 hv
      positivity

/-- `w2p:lem:3#apply-cns-balls`: (F7) on a ball. For an open ball `B = ball x₀ r` (`r > 0`), a
constant `Λ > 0` and smooth boundary data `g` (in the source, polynomials `g_k`), there is a
convex `w ∈ C^∞(closure B)` with `det D²w = Λ` in `B` and `w = g` on `∂B`. The hypothesis `hF7`
is (F7), `MongeAmpere.existsUnique_smooth_dirichlet`, verbatim; only existence is used. -/
theorem exists_smooth_dirichlet_ball [NeZero n]
    (hF7 : ∀ {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))},
      MongeAmpere.IsSmoothUniformlyConvexDomain U → ∀ {Λ : ℝ}, 0 < Λ →
      ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ ∞ g →
      ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w (closure U) ∧
        ConvexOn ℝ (closure U) w ∧ (∀ x ∈ U, (fderiv ℝ (gradient w) x).det = Λ) ∧
        (∀ x ∈ frontier U, w x = g x) ∧
        ∀ w' : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w' (closure U) →
          ConvexOn ℝ (closure U) w' → (∀ x ∈ U, (fderiv ℝ (gradient w') x).det = Λ) →
          (∀ x ∈ frontier U, w' x = g x) → EqOn w' w (closure U))
    (x₀ : EuclideanSpace ℝ (Fin n)) {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w (closedBall x₀ r) ∧
      ConvexOn ℝ (closedBall x₀ r) w ∧
      (∀ x ∈ ball x₀ r, (fderiv ℝ (gradient w) x).det = Λ) ∧
      ∀ x ∈ sphere x₀ r, w x = g x := by
  obtain ⟨w, hw1, hw2, hw3, hw4, -⟩ := hF7 (isSmoothUniformlyConvexDomain_ball x₀ hr) hΛ hg
  rw [closure_ball x₀ hr.ne'] at hw1 hw2
  rw [frontier_ball x₀ hr.ne'] at hw4
  exact ⟨w, hw1, hw2, hw3, hw4⟩

end MongeAmpere

end
