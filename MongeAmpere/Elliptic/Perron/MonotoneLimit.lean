/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.Perron.PerronBoundaryValues
public import Mathlib.Topology.UniformSpace.Dini
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Perron's method for `existsUnique_dirichlet_of_elliptic`: interior regularity

* `monotone_limit_solution`: an increasing, bounded sequence of classical solutions on a ball
  `B̄_r(x₀) ⊆ Ω` converges on `B_{r/4}(x₀)` to a classical solution. The limit is Lipschitz on
  `B_{r/2}(x₀)` by (P2'), the convergence is uniform on `∂B_{r/4}(x₀)` by Dini's theorem, and the
  limit coincides with the solution of (P2) with these boundary values by (P1) ([GT, §6.3] use
  Arzelà–Ascoli and the interior Schauder estimate instead).
* `exists_seq_rep`: for every sequence of points `q`, a classical solution on `B_{r/4}(x₀)`
  agreeing with the Perron function at the `q k` in that ball (lifted increasing sequences).
* `exists_local_rep`: the Perron function is a classical solution near every point of `Ω`.
-/

@[expose] public section

open Set Metric Filter
open scoped NNReal ContDiff Topology

namespace MongeAmpere.LinearDirichlet.Perron

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

variable {α : ℝ≥0} {Ω : Set (E d)} {a : (E d) → Matrix (Fin d) (Fin d) ℝ} {b : (E d) → E d}
  {c f φ : (E d) → ℝ}

/-- An increasing bounded sequence of classical solutions on `B̄_r(x₀) ⊆ Ω` converges on
`B_{r/4}(x₀)` to a classical solution. -/
theorem monotone_limit_solution (H : PerronHyp α Ω a b c f φ) {x₀ : E d} {r : ℝ} (hr : 0 < r)
    (hB : closedBall x₀ r ⊆ Ω) {M : ℝ} (W : ℕ → (E d) → ℝ)
    (hmono : ∀ n, ∀ x ∈ closedBall x₀ r, W n x ≤ W (n + 1) x)
    (hcont : ∀ n, ContinuousOn (W n) (closedBall x₀ r))
    (hcd : ∀ n, ContDiffOn ℝ 2 (W n) (ball x₀ r))
    (hhol : ∀ n, IsLocallyHolderOn α (ball x₀ r) (iteratedFDeriv ℝ 2 (W n)))
    (hsol : ∀ n, ∀ x ∈ ball x₀ r, perronOp a b c (W n) x = f x)
    (hbd : ∀ n, ∀ x ∈ ball x₀ r, |W n x| ≤ M) :
    ∃ Z : (E d) → ℝ, ContDiffOn ℝ 2 Z (ball x₀ (r / 4)) ∧
      IsLocallyHolderOn α (ball x₀ (r / 4)) (iteratedFDeriv ℝ 2 Z) ∧
      (∀ x ∈ ball x₀ (r / 4), perronOp a b c Z x = f x) ∧
      ∀ x ∈ ball x₀ (r / 4), Tendsto (fun n => W n x) atTop (𝓝 (Z x)) := by
  obtain ⟨C, hC⟩ := H.lipschitz x₀ r hr hB M
  have hLip : ∀ n, LipschitzOnWith C (W n) (ball x₀ (r / 2)) := fun n =>
    hC (W n) (hcd n) (hhol n) (hsol n) (hbd n)
  have hr2 : ball x₀ (r / 2) ⊆ ball x₀ r := ball_subset_ball (by linarith)
  have hmon : ∀ x ∈ closedBall x₀ r, Monotone fun n => W n x := fun x hx =>
    monotone_nat_of_le_succ fun n => hmono n x hx
  have hbdd : ∀ x ∈ ball x₀ r, BddAbove (range fun n => W n x) := fun x hx =>
    ⟨M, by rintro _ ⟨n, rfl⟩; exact (abs_le.1 (hbd n x hx)).2⟩
  set V : (E d) → ℝ := fun x => ⨆ n, W n x with hVdef
  have hT : ∀ x ∈ ball x₀ r, Tendsto (fun n => W n x) atTop (𝓝 (V x)) := fun x hx =>
    tendsto_atTop_ciSup (hmon x (ball_subset_closedBall hx)) (hbdd x hx)
  have hVLip : LipschitzOnWith C V (ball x₀ (r / 2)) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    exact le_of_tendsto' ((hT x (hr2 hx)).dist (hT y (hr2 hy)))
      fun n => (hLip n).dist_le_mul x hx y hy
  have hs : sphere x₀ (r / 4) ⊆ ball x₀ (r / 2) := fun x hx => by
    rw [mem_sphere] at hx; rw [mem_ball, hx]; linarith
  have hsr : sphere x₀ (r / 4) ⊆ ball x₀ r := hs.trans hr2
  have hr4 : 0 < r / 4 := by positivity
  have hB4 : closedBall x₀ (r / 4) ⊆ Ω :=
    (closedBall_subset_closedBall (by linarith)).trans hB
  have hB4' : closedBall x₀ (r / 4) ⊆ ball x₀ r := closedBall_subset_ball (by linarith)
  have hVs : ContinuousOn V (sphere x₀ (r / 4)) := hVLip.continuousOn.mono hs
  -- Dini: uniform convergence on the sphere
  have hunif : TendstoUniformlyOn W V atTop (sphere x₀ (r / 4)) :=
    Monotone.tendstoUniformlyOn_of_forall_tendsto (isCompact_sphere x₀ (r / 4))
      (fun n => (hcont n).mono (hsr.trans ball_subset_closedBall))
      (fun x hx => hmon x (ball_subset_closedBall (hsr hx))) hVs (fun x hx => hT x (hsr hx))
  obtain ⟨Z, hZc, hZd, hZh, hZL, hZb⟩ := H.ballSolvable x₀ (r / 4) hr4 hB4 V hVs
  -- `W n ≤ Z`
  have hup : ∀ n, ∀ x ∈ closedBall x₀ (r / 4), W n x ≤ Z x := fun n =>
    comparison_ball H.comparison hr4 hB4 ((hcont n).mono (hB4'.trans ball_subset_closedBall))
      ((hcd n).mono (ball_subset_closedBall.trans hB4')) hZc hZd
      (fun x hx => by rw [hZL x hx, hsol n x (hB4' (ball_subset_closedBall hx))])
      (fun x hx => by rw [hZb x hx]; exact le_ciSup (hbdd x (hsr hx)) n)
  -- `Z - ε ≤ W n` eventually
  have hlow : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ closedBall x₀ (r / 4), Z x + -ε ≤ W n x := by
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif ε hε] with n hn
    refine comparison_ball H.comparison hr4 hB4 (hZc.add continuousOn_const)
      (hZd.add contDiffOn_const) ((hcont n).mono (hB4'.trans ball_subset_closedBall))
      ((hcd n).mono (ball_subset_closedBall.trans hB4')) (fun x hx => ?_) (fun x hx => ?_)
    · have hZx : ContDiffAt ℝ 2 Z x := hZd.contDiffAt (isOpen_ball.mem_nhds hx)
      rw [perronOp_add_const a b c hZx, hZL x hx, hsol n x (hB4' (ball_subset_closedBall hx))]
      have hc0 := H.c_nonpos x (hB4 (ball_subset_closedBall hx))
      nlinarith
    · have h1 := hn x hx
      rw [Real.dist_eq] at h1
      rw [hZb x hx]
      linarith [(abs_lt.1 h1).2]
  refine ⟨Z, hZd, hZh, hZL, fun x hx => ?_⟩
  refine tendsto_order.2 ⟨fun t ht => ?_, fun t ht => ?_⟩
  · filter_upwards [hlow ((Z x - t) / 2) (by linarith)] with n hn
    have := hn x (ball_subset_closedBall hx)
    linarith
  · exact Eventually.of_forall fun n => (hup n x (ball_subset_closedBall hx)).trans_lt ht

end MongeAmpere.LinearDirichlet.Perron

end
