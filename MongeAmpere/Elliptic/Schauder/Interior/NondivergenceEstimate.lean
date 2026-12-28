/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorW2p.HasC2AlphaBound
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import MongeAmpere.Elliptic.Schauder.Interior.WeightedIteration

/-!
# Proof of `MongeAmpere.exists_hasC2AlphaBound_of_nondivergence`

This module proves the public statement `MongeAmpere.exists_hasC2AlphaBound_of_nondivergence`
(stated in `MongeAmpere.Statements.Classical.ExistsHasC2AlphaBoundOfNondivergence`),
in namespace `MongeAmpere`.
It does not import the statement module.

## Plan of the proof (interior Schauder estimate, [G-T, Corollary 6.3])

The proof avoids blow-up, compactness and a Liouville theorem: the qualitative hypothesis
`g ∈ C^{2,β}(B_r)` (`r < 3/4`) makes a weighted Hölder seminorm finite, and a quantitative
mean-value identity for constant-coefficient operators lets that seminorm absorb itself.

1. *Mean-value identity* (`SchauderKernel`, `SchauderMeanValue`). For `S = T⁻¹` symmetric
   elliptic, `Q(z) = ⟪Sz, z⟫/2`, `ρ = 2(1-Q)₊`, `ψ = (1-Q)₊²` (so `Dψ = -ρ ⟪Sz, ·⟫`), one
   integration by parts gives `d/ds ∫ w(x+sz) ρ = s ∫ L_T w(x+sz) ψ`, hence
   `|(∫ρ) w(x) - ∫ w(x+Rz) ρ(z) dz| ≤ R² sup|L_T w| |B̄_{2/θ}|` (`abs_integral_kerRho_mul_sub_le`).
2. *Two-point estimate* (`SchauderLine`, `SchauderTwoPoint`). Apply 1 to second differences
   `w = Δ²_h u`, `h = κ δ e`, `R = δ/κ`, comparing the means at `x` and `y` through the Lipschitz
   bound of `ρ`: `|D²u(x)ee - D²u(y)ee| ≤ (K₁ κ^{β-4} F + (K₂ κ^{1-β} + 4 κ^β) H) |x-y|^β`,
   where `F` is the `β`-Hölder constant of `L_T u` and `H` that of `D²u`
   (`abs_hess_sub_le_twoPoint`).
3. *Freezing* (`SchauderFreeze`). With `T = matOp (a x)`, the equation gives
   `L_T g = Σ (a(x) - a(p)) : D²g`, which is `β`-Hölder (`abs_opL_matOp_sub_le`).
4. *Weighted absorption* (`SchauderWeighted`, `SchauderNear`, `SchauderStep`). On `B_{5/8}`
   with `d_x = 5/8 - |x|`, `WeightedHolder g β Φ` says `d_x^{2+β} |D²g(y) - D²g(x)| ≤ Φ |y-x|^β`
   for `|y-x| < d_x/2`. Interpolation (`SchauderInterp`) bounds `d_x² |D²g(x)|`; near pairs use
   2 and 3 on `B_{μ d_x}(x)`, far pairs the sup bound. Choosing `κ`, then `μ`, then `τ` small
   gives `WeightedHolder g β Φ → WeightedHolder g β (Φ/2 + C₅ M)` (`weightedHolder_half_add`).
5. *Assembly* (`SchauderAssembly`). The hypothesis at `r = 5/8` gives some finite `Φ₀`;
   iterating gives `Φ = 2 C₅ M`, and on `B_{1/2}` (`d ≥ 1/8`) this yields the bounds on `g`,
   `Dg`, `D²g` and its Hölder seminorm. If `θ > 1` the ellipticity hypothesis is contradictory
   (`n ≥ 1`), so any `C` works.
-/

public section

namespace MongeAmpere

open Set

/-- (F9) (`w2p:F:schauder`): the interior Schauder estimate for `a_ij D_ij g = 0`. -/
theorem Proofs.exists_hasC2AlphaBound_of_nondivergence {n : ℕ} [NeZero n] {β θ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hθ : 0 < θ) :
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
      MongeAmpere.HasC2AlphaBound (Metric.ball 0 (1 / 2)) g β (C * M) := by
  by_cases hθ1 : θ ≤ 1
  · obtain ⟨C₅, hC₅, hstep⟩ := weightedHolder_half_add (n := n) hθ hθ1 hβ₀ hβ₁
    refine ⟨1 + (16 + 256 * (128 + 4 * (2 * C₅)) / 16) + 256 * (128 + 4 * (2 * C₅)) +
      512 * (2 * C₅) + 32 * (256 * (128 + 4 * (2 * C₅))), ?_⟩
    intro a g M hsym hell h3 hreg heq hM
    obtain ⟨C', hC'⟩ := hreg (5 / 8) (by norm_num)
    have hg := hC'.2.1
    have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (5 / 8) ⊆ Metric.ball 0 (3 / 4) :=
      Metric.ball_subset_ball (by norm_num)
    have hM5 : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (5 / 8), |g x| ≤ M :=
      fun x hx => hM x (hsub hx)
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (Metric.mem_ball_self (by norm_num)))
    have hP := weightedHolder_of_step hC₅ hM0 (le_max_right C' 0)
      (weightedHolder_init hβ₀ hC')
      (fun Φ hΦ hP => hstep a g M Φ hsym hell h3 hg heq hM5 hΦ hP)
    have key := hasC2AlphaBound_of_weighted hβ₀ hβ₁.le hg hM5 (by positivity) hP
    convert key using 1
    ring
  · refine ⟨0, fun a g M hsym hell _ _ _ _ => ?_⟩
    exfalso
    set e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero
      (NeZero.ne n)⟩ 1
    have he : ‖e‖ = 1 := by simp [e]
    obtain ⟨h1, h2⟩ := hell 0 (Metric.mem_ball_self (by norm_num)) e
    rw [he] at h1 h2
    have : θ ≤ θ⁻¹ := by linarith
    have h3 : θ * θ ≤ 1 := by
      calc θ * θ ≤ θ * θ⁻¹ := mul_le_mul_of_nonneg_left this hθ.le
        _ = 1 := mul_inv_cancel₀ hθ.ne'
    nlinarith

end MongeAmpere

end
