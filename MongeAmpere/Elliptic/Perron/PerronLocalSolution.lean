/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.Perron.MonotoneLimit

/-!
# Perron's method for `existsUnique_dirichlet_of_elliptic`: local representation

* `exists_seq_rep`: for a ball `B̄_r(x₀) ⊆ Ω` and a sequence of points `q`, a classical solution
  on `B_{r/4}(x₀)` equal to the Perron function at every `q k` in that ball. Subfunctions
  approximating `u` at `q 0, …, q n` up to `1/(n+1)` are combined by `max` into an increasing
  sequence, lifted on `B_r(x₀)`, and `monotone_limit_solution` is applied.
* `exists_local_rep`: near every point of `Ω`, `u` coincides with a classical solution
  (apply `exists_seq_rep` to `y, D₀, D₁, …` with `D` dense; two such solutions agree on `D`).
-/

@[expose] public section

open Set Metric Filter TopologicalSpace
open scoped NNReal ContDiff Topology

namespace MongeAmpere.LinearDirichlet.Perron

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

variable {α : ℝ≥0} {Ω : Set (E d)} {a : (E d) → Matrix (Fin d) (Fin d) ℝ} {b : (E d) → E d}
  {c f φ : (E d) → ℝ}

/-- A classical solution on `B_{r/4}(x₀)` equal to the Perron function at the points of a
given sequence lying in that ball. -/
theorem exists_seq_rep (H : PerronHyp α Ω a b c f φ) {x₀ : E d} {r : ℝ} (hr : 0 < r)
    (hB : closedBall x₀ r ⊆ Ω) (q : ℕ → E d) :
    ∃ Z : (E d) → ℝ, ContDiffOn ℝ 2 Z (ball x₀ (r / 4)) ∧
      IsLocallyHolderOn α (ball x₀ (r / 4)) (iteratedFDeriv ℝ 2 Z) ∧
      (∀ x ∈ ball x₀ (r / 4), perronOp a b c Z x = f x) ∧
      ∀ k, q k ∈ ball x₀ (r / 4) → Z (q k) = perronFn Ω a b c f φ (q k) := by
  classical
  obtain ⟨σ₀, hσ₀⟩ := H.exists_sub
  obtain ⟨S, hSc, hS⟩ := H.exists_upper
  obtain ⟨M₁, hM₁⟩ := H.isCompact_closure.exists_bound_of_continuousOn hSc
  obtain ⟨M₂, hM₂⟩ := H.isCompact_closure.exists_bound_of_continuousOn hσ₀.1
  have happrox : ∀ n : ℕ, ∃ τ, IsPerronSub Ω a b c f φ τ ∧
      ∀ p ∈ (Finset.range (n + 1)).image q,
        perronFn Ω a b c f φ p - 1 / ((n : ℝ) + 1) < τ p :=
    fun n => exists_finset_approx H _ (by positivity)
  choose τ hτ hτa using happrox
  let w : ℕ → (E d) → ℝ := fun n => Nat.rec σ₀ (fun m wm => fun x => max (wm x) (τ m x)) n
  have hws : ∀ n, w (n + 1) = fun x => max (w n x) (τ n x) := fun n => rfl
  have hwsub : ∀ n, IsPerronSub Ω a b c f φ (w n) := by
    intro n
    induction n with
    | zero => exact hσ₀
    | succ n ih => rw [hws]; exact isPerronSub_max ih (hτ n)
  have hwmono : ∀ n x, w n x ≤ w (n + 1) x := fun n x => by rw [hws]; exact le_max_left _ _
  have hwτ : ∀ n x, τ n x ≤ w (n + 1) x := fun n x => by rw [hws]; exact le_max_right _ _
  have hwσ : ∀ n x, σ₀ x ≤ w n x := by
    intro n x
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact ih.trans (hwmono n x)
  have hlift : ∀ n, ∃ W, IsPerronSub Ω a b c f φ W ∧ IsBallLift α Ω a b c f x₀ r (w n) W :=
    fun n => exists_ballLift H.comparison H.ballSolvable (hwsub n) hr hB
  choose W hWsub hWl using hlift
  have hWmono : ∀ n, ∀ x ∈ closure Ω, W n x ≤ W (n + 1) x := fun n =>
    ballLift_mono H.comparison hr hB (hWl n) (hWl (n + 1)) (fun x _ => hwmono n x)
  have hbx : ∀ x ∈ ball x₀ r, x ∈ closure Ω := fun x hx =>
    closedBall_subset_closure hB (ball_subset_closedBall hx)
  have hWbd : ∀ n, ∀ x ∈ ball x₀ r, |W n x| ≤ M₁ + M₂ := by
    intro n x hx
    have h1 := hS (W n) (hWsub n) x (hbx x hx)
    have h2 := (hwσ n x).trans ((hWl n).le x (hbx x hx))
    have h3 := hM₁ x (hbx x hx)
    have h4 := hM₂ x (hbx x hx)
    rw [Real.norm_eq_abs] at h3 h4
    have h5 := abs_le.1 h3
    have h6 := abs_le.1 h4
    rw [abs_le]
    constructor <;> linarith [abs_nonneg (S x), abs_nonneg (σ₀ x)]
  obtain ⟨Z, hZd, hZh, hZL, hZT⟩ := monotone_limit_solution H hr hB W
    (fun n x hx => hWmono n x (closedBall_subset_closure hB hx)) (fun n => (hWl n).cont)
    (fun n => (hWl n).contDiff) (fun n => (hWl n).holder) (fun n => (hWl n).sol) hWbd
  refine ⟨Z, hZd, hZh, hZL, fun k hk => ?_⟩
  have hqc : q k ∈ closure Ω := hbx _ (ball_subset_ball (by linarith) hk)
  have hT := hZT (q k) hk
  have hmon : Monotone fun n => W n (q k) :=
    monotone_nat_of_le_succ fun n => hWmono n _ hqc
  apply le_antisymm
  · exact le_of_tendsto' hT fun n => le_perronFn H (hWsub n) hqc
  · have h1 : Tendsto (fun n : ℕ => Z (q k) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (Z (q k))) := by
      simpa using (tendsto_const_nhds (x := Z (q k))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine ge_of_tendsto h1 ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    have h2 := hτa n (q k) (Finset.mem_image_of_mem q (Finset.mem_range.2 (by omega)))
    have h3 := (hwτ n (q k)).trans ((hWl (n + 1)).le _ hqc)
    have h4 := hmon.ge_of_tendsto hT (n + 1)
    linarith

/-- **Interior regularity**: near every point of `Ω`, the Perron function is a classical
solution. -/
theorem exists_local_rep (H : PerronHyp α Ω a b c f φ) {x₀ : E d} (hx₀ : x₀ ∈ Ω) :
    ∃ s > 0, ball x₀ s ⊆ Ω ∧ ∃ Z : (E d) → ℝ, ContDiffOn ℝ 2 Z (ball x₀ s) ∧
      IsLocallyHolderOn α (ball x₀ s) (iteratedFDeriv ℝ 2 Z) ∧
      (∀ x ∈ ball x₀ s, perronOp a b c Z x = f x) ∧
      EqOn (perronFn Ω a b c f φ) Z (ball x₀ s) := by
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 H.isOpen x₀ hx₀
  have hr : 0 < ε / 2 := half_pos hε
  have hB : closedBall x₀ (ε / 2) ⊆ Ω := (closedBall_subset_ball (half_lt_self hε)).trans hεΩ
  let D := denseSeq (E d)
  let q : (E d) → ℕ → E d := fun y k => Nat.casesOn k y fun j => D j
  have hrep := fun y => exists_seq_rep H hr hB (q y)
  choose Z hZd hZh hZL hZq using hrep
  have hs : ball x₀ (ε / 2 / 4) ⊆ Ω :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans hB)
  refine ⟨ε / 2 / 4, by positivity, hs, Z x₀, hZd x₀, hZh x₀, hZL x₀, fun y hy => ?_⟩
  have hagree : EqOn (Z y) (Z x₀) (ball x₀ (ε / 2 / 4)) := by
    refine Set.EqOn.of_subset_closure (s := ball x₀ (ε / 2 / 4) ∩ range D) ?_
      (hZd y).continuousOn (hZd x₀).continuousOn inter_subset_left
      ((denseRange_denseSeq (E d)).open_subset_closure_inter isOpen_ball)
    rintro _ ⟨hp, j, rfl⟩
    have h1 : Z y (D j) = perronFn Ω a b c f φ (D j) := hZq y (j + 1) hp
    have h2 : Z x₀ (D j) = perronFn Ω a b c f φ (D j) := hZq x₀ (j + 1) hp
    exact h1.trans h2.symm
  have h0 : Z y y = perronFn Ω a b c f φ y := hZq y 0 hy
  exact h0.symm.trans (hagree hy)

end MongeAmpere.LinearDirichlet.Perron

end
