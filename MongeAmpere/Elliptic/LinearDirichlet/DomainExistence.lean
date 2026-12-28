/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Smooth.Domain.DirichletTransfer
public import MongeAmpere.Elliptic.LinearDirichlet.BallExistence
public import MongeAmpere.Elliptic.LinearDirichlet.HalfBallLaplace

/-!
# The linear Dirichlet problem on a smooth uniformly convex domain

Step L10 of the linear Schauder theory used in the continuity method for (F7).
Take the diffeomorphism `Ψ : B̄ ≃ closure U` of `exists_diffeo_ball` (inverse `Φ`), pull the
coefficients back (`exists_chart_coeff_diffeo`), pull the data back
(`exists_data_pullback_diffeo`, and `h ∘ Ψ` by `CAlphaBound.comp_lipschitz`), solve on the ball
(`exists_linear_dirichlet_ball_bdry`) and push the solution forward
(`exists_solution_transfer_diffeo`). Uniqueness is the maximum principle `eqOn_of_linOp_eq`.

The right-hand side is only required to be `C^α` on the open set `U` (rather than on
`closure U`): this is the form the Newton iteration of the openness step
(`Dirichlet/Smooth/Continuity/Openness.lean`) uses.

## Main results

* `exists_linear_dirichlet_domain`: existence with the global Schauder estimate, constant
  depending only on `U, n, α, θ`.
* `eqOn_linear_dirichlet_domain`: uniqueness among `C(closure U) ∩ C²(U)` solutions.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped ContDiff

variable {n : ℕ}

/-- **L10 (existence and estimate).** For a smooth uniformly convex domain `U`, the Dirichlet
problem `linOp a b v = h` in `U`, `v = φ` on `∂U`, with symmetric `θ`-elliptic `C^α(closure U)`
coefficients, `h ∈ C^α(U)` and `φ ∈ C^{2,α}` near `closure U`, has a solution
`v ∈ C(closure U) ∩ C^{2,α}(U)` with `‖v‖_{C^{2,α}(U)} ≤ C K`, `C` depending only on
`U, n, α, θ`. -/
theorem exists_linear_dirichlet_domain [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : MongeAmpere.IsSmoothUniformlyConvexDomain U) {α θ : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
      (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (h φ : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ),
      (∀ x ∈ closure U, (a x).IsSymm) →
      (∀ x ∈ closure U, ∀ ξ : EuclideanSpace ℝ (Fin n),
        θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
      (∀ i j, CAlphaBound (closure U) (fun x => a x i j) α θ⁻¹) →
      (∀ i, CAlphaBound (closure U) (fun x => b x i) α θ⁻¹) →
      CAlphaBound U h α K →
      (∃ O, IsOpen O ∧ closure U ⊆ O ∧ MongeAmpere.HasC2AlphaBound O φ α K) →
      ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn v (closure U) ∧ ContDiffOn ℝ 2 v U ∧
        (∀ x ∈ U, linOp a b v x = h x) ∧ (∀ x ∈ frontier U, v x = φ x) ∧
        MongeAmpere.HasC2AlphaBound U v α (C * K) := by
  obtain ⟨Ψ, Φ, hΨ, hΦ, hΦΨ, hΨΦ, hU1, hU2, hU3, -, -⟩ := exists_diffeo_ball hU
  have hΨ3 : ContDiff ℝ 3 Ψ := hΨ.of_le (by norm_num)
  have hΦ3 : ContDiff ℝ 3 Φ := hΦ.of_le (by norm_num)
  have hΨB : MapsTo Ψ (closedBall 0 1) (closure U) := fun y hy => by
    rw [hU2]; exact mem_closedBall_zero_iff.1 hy
  obtain ⟨θ', hθ', hcoef⟩ := exists_chart_coeff_diffeo hU.2.2.1 hΨ3 hΦ3 hΦΨ hΨB hα₀ hα₁.le hθ
  obtain ⟨Cb, hCb, hball⟩ := exists_linear_dirichlet_ball_bdry (n := n) hα₀ hα₁ hθ'
  obtain ⟨-, C₂, -, hC₂, -, hpull⟩ := exists_data_pullback_diffeo hΨ3 hU2 hα₀ hα₁.le
  obtain ⟨Ct, hCt, htr⟩ := exists_solution_transfer_diffeo hU hΦ3 hΨΦ hU1 hU2 hU3 hα₀ hα₁.le
  obtain ⟨LΨ, hLΨ1, hLΨ⟩ := exists_c3_bounds_diffeo hΨ3 1
  set M := max 1 (LΨ ^ α) with hM
  have hM0 : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
  refine ⟨Ct * (Cb * (M + C₂)), by positivity, fun a b h φ K hsym hell ha hb hh hφ => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hU.2.1
  have hK : 0 ≤ K := hh.nonneg hx₀
  obtain ⟨hsym', hell', ha', hb'⟩ := hcoef a b hsym hell ha hb
  -- pull back `h`
  have hhB : CAlphaBound (ball (0 : EuclideanSpace ℝ (Fin n)) 1) (fun y => h (Ψ y)) α (K * M) :=
    hh.comp_lipschitz hα₀.le (by linarith) (fun y hy => (hU1 y).2 (mem_ball_zero_iff.1 hy))
      fun y hy z hz => by
        rw [dist_eq_norm (Ψ y)]
        exact (hLΨ y (ball_subset_closedBall hy) z (ball_subset_closedBall hz)).1
  -- pull back `φ`
  obtain ⟨O, hO, hUO, hφO⟩ := hφ
  obtain ⟨O', hO', hBO', hφ'⟩ := hpull O φ K hO hUO hφO
  have hφc : ContinuousOn (fun y => φ (Ψ y)) (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (hφ'.2.1.continuousOn).mono hBO'
  have hφB : MongeAmpere.HasC2AlphaBound (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      (fun y => φ (Ψ y)) α (C₂ * K) :=
    hasC2AlphaBound_mono_set hφ' isOpen_ball (ball_subset_closedBall.trans hBO')
  set K' := (M + C₂) * K with hK'
  have h1 : K * M ≤ K' := by rw [hK']; nlinarith
  have h2 : C₂ * K ≤ K' := by rw [hK']; nlinarith
  obtain ⟨w, hwc, hw, hwbd, hwL⟩ := hball _ _ (fun y => h (Ψ y)) (fun y => φ (Ψ y)) K'
    hsym' hell' ha' hb' (hhB.mono h1) hφc (hasC2AlphaBound_mono_const hφB h2)
  obtain ⟨hvc, hv2, hvL, hvbd, hvb⟩ := htr a b h φ w (Cb * K') hwc hw hwL hwbd
  refine ⟨fun x => w (Φ x), hvc, hv2, hvL, hvbd, ?_⟩
  refine hasC2AlphaBound_mono_const hvb (le_of_eq ?_)
  rw [hK']; ring

/-- **L10 (uniqueness).** Two `C(closure U) ∩ C²(U)` solutions of the same Dirichlet problem
agree on `closure U` (maximum principle L1). -/
theorem eqOn_linear_dirichlet_domain [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : MongeAmpere.IsSmoothUniformlyConvexDomain U) {θ : ℝ} (hθ : 0 < θ)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h φ u v : EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ}
    (hell : ∀ x ∈ closure U, ∀ ξ : EuclideanSpace ℝ (Fin n),
      θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb : ∀ i, CAlphaBound (closure U) (fun x => b x i) α θ⁻¹)
    (huc : ContinuousOn u (closure U)) (hu : ContDiffOn ℝ 2 u U)
    (hLu : ∀ x ∈ U, linOp a b u x = h x) (hbu : ∀ x ∈ frontier U, u x = φ x)
    (hvc : ContinuousOn v (closure U)) (hv : ContDiffOn ℝ 2 v U)
    (hLv : ∀ x ∈ U, linOp a b v x = h x) (hbv : ∀ x ∈ frontier U, v x = φ x) :
    EqOn u v (closure U) :=
  eqOn_of_linOp_eq hU.1 hU.2.2.1 hθ (fun x hx => hell x (subset_closure hx))
    (fun x hx i => (hb i).abs_le (subset_closure hx)) huc hu hvc hv
    (fun x hx => by rw [hLu x hx, hLv x hx]) fun x hx => by rw [hbu x hx, hbv x hx]

end MongeAmpere

end
