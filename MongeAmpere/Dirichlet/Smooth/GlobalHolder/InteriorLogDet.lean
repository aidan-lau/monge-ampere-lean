/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Basic.Hessian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.InteriorEvansKrylov
import MongeAmpere.ModelSolution.ConcaveLogDetExtension
import MongeAmpere.Dirichlet.Smooth.Estimate.HessianBoundOfBoundary
import MongeAmpere.Dirichlet.Smooth.Estimate.Comparison

/-!
# Interior `C^{2,α}` estimate for `log det D²w = h`

Step E1 of the global `C^{2,α}` estimate along the continuity path.

`exists_interior_holder_logdet`: if `w ∈ C⁴(B_r(z))` with `μ ≤ D²w ≤ K`,
`|log det D²w(x) - log det D²w(y)| ≤ H₁ |x - y|`, `D²(log det D²w) ≥ -H₂` and
`osc_{B_r(z)} D²w ≤ Θ`, then
`‖D²w(x) - D²w(y)‖ ≤ C (Θ + r H₁ + r² H₂) (|x - y| / r)^α` on `B_{r/2}(z)`, with `α, C`
depending only on `n, μ, K`. Proof: `holder_hessian_of_concave_rhs` for the concave elliptic
extension `concaveLogDetExt θ` of `log det` (`concaveLogDetExt_concaveOn_and_elliptic`),
`θ = min μ (min K⁻¹ 1)`.
-/

public section

namespace MongeAmpere

open Set Metric
open scoped InnerProductSpace RealInnerProductSpace

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **E1** (interior Evans–Krylov estimate for `log det D²w = h`, oscillation form). -/
theorem exists_interior_holder_logdet [NeZero n] {μ K : ℝ} (hμ : 0 < μ) (hμK : μ ≤ K) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 ≤ C ∧
      ∀ (w : E → ℝ) (z : E) (r Θ H₁ H₂ : ℝ), 0 < r → 0 ≤ H₁ → 0 ≤ H₂ →
        ContDiffOn ℝ 4 w (ball z r) →
        (∀ x ∈ ball z r, ∀ v : E, μ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient w) x v, v⟫ ∧
          ⟪fderiv ℝ (gradient w) x v, v⟫ ≤ K * ‖v‖ ^ 2) →
        (∀ x ∈ ball z r, ∀ y ∈ ball z r,
          |Real.log (fderiv ℝ (gradient w) x).det - Real.log (fderiv ℝ (gradient w) y).det| ≤
            H₁ * dist x y) →
        (∀ x ∈ ball z r, ∀ e : E, -(H₂ * ‖e‖ ^ 2) ≤
          ⟪hessian (fun y => Real.log (fderiv ℝ (gradient w) y).det) x e, e⟫) →
        (∀ x ∈ ball z r, ∀ y ∈ ball z r,
          ‖fderiv ℝ (gradient w) x - fderiv ℝ (gradient w) y‖ ≤ Θ) →
        ∀ x ∈ ball z (r / 2), ∀ y ∈ ball z (r / 2),
          ‖fderiv ℝ (gradient w) x - fderiv ℝ (gradient w) y‖ ≤
            C * (Θ + r * H₁ + r ^ 2 * H₂) * (dist x y / r) ^ α := by
  set θ : ℝ := min μ (min K⁻¹ 1) with hθ
  have hK : 0 < K := hμ.trans_le hμK
  have hθ0 : 0 < θ := lt_min hμ (lt_min (inv_pos.2 hK) one_pos)
  have hθ1 : θ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hθμ : θ ≤ μ := min_le_left _ _
  have hθK : K ≤ θ⁻¹ := by
    have : θ ≤ K⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_inv_comm₀ hK hθ0]; exact this
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hLam : θ ≤ n * θ⁻¹ := by
    have h1 : 1 ≤ θ⁻¹ := one_le_inv₀ hθ0 |>.2 hθ1
    nlinarith
  obtain ⟨hconc, hell, hlog⟩ := concaveLogDetExt_concaveOn_and_elliptic (n := n) hθ0 hθ1
  obtain ⟨α, C, hα0, hα1, hC, hmain⟩ := holder_hessian_of_concave_rhs (n := n) hθ0 hLam
  refine ⟨α, C, hα0, hα1, hC, fun w z r Θ H₁ H₂ hr hH₁ hH₂ hw hell' hH₁b hH₂b hΘ => ?_⟩
  have hU : IsOpen (ball z r) := isOpen_ball
  have hw2 : ∀ x ∈ ball z r, ContDiffAt ℝ 2 w x := fun x hx =>
    ((hw.of_le (by norm_num)).contDiffAt (hU.mem_nhds hx))
  have hdet : ∀ x ∈ ball z r, 0 < (hessian w x).det := fun x hx =>
    lt_of_lt_of_le (pow_pos hμ n)
      (pow_le_det_of_inner_ge (hessian_inner_symm (hw2 x hx)) hμ.le fun v => (hell' x hx v).1)
  have hF : ∀ x ∈ ball z r, concaveLogDetExt θ (hessian w x) =
      Real.log (fderiv ℝ (gradient w) x).det := fun x hx =>
    hlog _ ⟨isSelfAdjoint_hessian (hw2 x hx), fun v => ⟨
      (mul_le_mul_of_nonneg_right hθμ (sq_nonneg _)).trans (hell' x hx v).1,
      (hell' x hx v).2.trans (mul_le_mul_of_nonneg_right hθK (sq_nonneg _))⟩⟩
  exact hmain (concaveLogDetExt θ) w (fun y => Real.log (fderiv ℝ (gradient w) y).det) z r Θ H₁
    H₂ hconc hell hr hH₁ hH₂ hw (contDiffOn_log_det_hessian hU hw hdet) hF hH₁b hH₂b hΘ

end MongeAmpere

end
