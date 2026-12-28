/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.Perron.PerronSubfunction

/-!
# Perron's method for `existsUnique_dirichlet_of_elliptic`: the subfunction class

Properties of the class `IsPerronSub` under the premises `PerronHyp` ([GT, §6.3, §2.8]):

* `isPerronSub_max`: closed under `max`.
* `isPerronSub_of_sub`: classical subsolutions with `σ ≤ φ` on `∂Ω` are subfunctions (P1).
* `exists_ballLift`: lifting on a ball `B̄ ⊆ Ω` (P1, P2); `ballLift_mono`: lifts are monotone.
* `barrier_bounds`: the barrier sub/supersolutions `φ(y) ∓ ε ∓ k w` at a frontier point (P3).
* `le_perronFn`, `perronFn_le`, `exists_lt_of_lt_perronFn`, `exists_finset_approx`.
-/

@[expose] public section

open Set Metric Filter
open scoped NNReal ContDiff Topology

namespace MongeAmpere.LinearDirichlet.Perron

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

variable {α : ℝ≥0} {Ω : Set (E d)} {a : (E d) → Matrix (Fin d) (Fin d) ℝ} {b : (E d) → E d}
  {c f φ : (E d) → ℝ}

/-- `IsLocallyHolderOn` only depends on the values on the set. -/
theorem isLocallyHolderOn_congr {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {β : ℝ≥0} {U : Set X} {g h : X → Y} (hg : IsLocallyHolderOn β U g) (heq : EqOn h g U) :
    IsLocallyHolderOn β U h := by
  intro K hK hKc
  obtain ⟨C, hC⟩ := hg K hK hKc
  refine ⟨C, fun x hx y hy => ?_⟩
  rw [heq (hK hx), heq (hK hy)]
  exact hC x hx y hy

theorem closedBall_subset_closure {x₀ : E d} {r : ℝ} (hB : closedBall x₀ r ⊆ Ω) :
    closedBall x₀ r ⊆ closure Ω :=
  hB.trans subset_closure

theorem sphere_subset_closure {x₀ : E d} {r : ℝ} (hB : closedBall x₀ r ⊆ Ω) :
    sphere x₀ r ⊆ closure Ω :=
  sphere_subset_closedBall.trans (closedBall_subset_closure hB)

theorem ball_subset_of_closedBall {x₀ : E d} {r : ℝ} (hB : closedBall x₀ r ⊆ Ω) :
    ball x₀ r ⊆ Ω :=
  ball_subset_closedBall.trans hB

/-- (P1) on a ball. -/
theorem comparison_ball (hP : PerronComparison Ω a b c) {x₀ : E d} {r : ℝ} (hr : 0 < r)
    (hB : closedBall x₀ r ⊆ Ω) {u v : (E d) → ℝ}
    (huc : ContinuousOn u (closedBall x₀ r)) (hu : ContDiffOn ℝ 2 u (ball x₀ r))
    (hvc : ContinuousOn v (closedBall x₀ r)) (hv : ContDiffOn ℝ 2 v (ball x₀ r))
    (hL : ∀ x ∈ ball x₀ r, perronOp a b c v x ≤ perronOp a b c u x)
    (hbd : ∀ x ∈ sphere x₀ r, u x ≤ v x) : ∀ x ∈ closedBall x₀ r, u x ≤ v x := by
  have h := hP (ball x₀ r) isOpen_ball (ball_subset_of_closedBall hB) u v
    (by rwa [closure_ball x₀ hr.ne']) hu (by rwa [closure_ball x₀ hr.ne']) hv hL
    (by rwa [frontier_ball x₀ hr.ne'])
  rwa [closure_ball x₀ hr.ne'] at h

/-- The class is closed under `max`. -/
theorem isPerronSub_max {σ τ : (E d) → ℝ} (hσ : IsPerronSub Ω a b c f φ σ)
    (hτ : IsPerronSub Ω a b c f φ τ) :
    IsPerronSub Ω a b c f φ (fun x => max (σ x) (τ x)) := by
  refine ⟨continuous_max.comp_continuousOn (hσ.1.prodMk hτ.1),
    fun x₀ r hr hB h hhc hh hL hbd x hx => ?_, fun S hSc hS hL hbd x hx => ?_⟩
  · exact max_le (hσ.2.1 x₀ r hr hB h hhc hh hL (fun y hy => (le_max_left _ _).trans (hbd y hy))
      x hx) (hτ.2.1 x₀ r hr hB h hhc hh hL (fun y hy => (le_max_right _ _).trans (hbd y hy)) x hx)
  · exact max_le (hσ.2.2 S hSc hS hL hbd x hx) (hτ.2.2 S hSc hS hL hbd x hx)

/-- Classical subsolutions below `φ` on `∂Ω` are subfunctions. -/
theorem isPerronSub_of_sub (hP : PerronComparison Ω a b c) (hΩo : IsOpen Ω) {σ : (E d) → ℝ}
    (hσc : ContinuousOn σ (closure Ω)) (hσ : ContDiffOn ℝ 2 σ Ω)
    (hL : ∀ x ∈ Ω, f x ≤ perronOp a b c σ x) (hbd : ∀ x ∈ frontier Ω, σ x ≤ φ x) :
    IsPerronSub Ω a b c f φ σ := by
  refine ⟨hσc, fun x₀ r hr hB h hhc hh hLh hbdh x hx => ?_,
    fun S hSc hS hLS hbdS x hx => ?_⟩
  · exact comparison_ball hP hr hB (hσc.mono (closedBall_subset_closure hB))
      (hσ.mono (ball_subset_of_closedBall hB)) hhc hh
      (fun y hy => (hLh y hy).le.trans (hL y (ball_subset_of_closedBall hB hy))) hbdh x
      (ball_subset_closedBall hx)
  · exact hP Ω hΩo le_rfl σ S hσc hσ hSc hS (fun y hy => (hLS y hy).trans (hL y hy))
      (fun y hy => (hbd y hy).trans (hbdS y hy)) x hx

/-- `σ'` is a lift of `σ` on the ball `B_r(x₀)`: `σ' ≥ σ`, `σ' = σ` off the ball, and `σ'` is a
classical solution in the ball. -/
structure IsBallLift (α : ℝ≥0) (Ω : Set (E d)) (a : (E d) → Matrix (Fin d) (Fin d) ℝ)
    (b : (E d) → E d) (c f : (E d) → ℝ) (x₀ : E d) (r : ℝ) (σ σ' : (E d) → ℝ) : Prop where
  le : ∀ x ∈ closure Ω, σ x ≤ σ' x
  eq_off : ∀ x, x ∉ ball x₀ r → σ' x = σ x
  cont : ContinuousOn σ' (closedBall x₀ r)
  contDiff : ContDiffOn ℝ 2 σ' (ball x₀ r)
  holder : IsLocallyHolderOn α (ball x₀ r) (iteratedFDeriv ℝ 2 σ')
  sol : ∀ x ∈ ball x₀ r, perronOp a b c σ' x = f x

/-- **Lifting** a subfunction on a ball `B̄ ⊆ Ω` ([GT, §6.3]). -/
theorem exists_ballLift (hP : PerronComparison Ω a b c) (hS : PerronBallSolvable α Ω a b c f)
    {σ : (E d) → ℝ} (hσ : IsPerronSub Ω a b c f φ σ) {x₀ : E d} {r : ℝ} (hr : 0 < r)
    (hB : closedBall x₀ r ⊆ Ω) :
    ∃ σ', IsPerronSub Ω a b c f φ σ' ∧ IsBallLift α Ω a b c f x₀ r σ σ' := by
  classical
  obtain ⟨h, hhc, hh, hhol, hhL, hhb⟩ :=
    hS x₀ r hr hB σ (hσ.1.mono (sphere_subset_closure hB))
  set σ' := (ball x₀ r).piecewise h σ with hσ'def
  have hin : ∀ x ∈ ball x₀ r, σ' x = h x := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have hout : ∀ x, x ∉ ball x₀ r → σ' x = σ x := fun x hx => piecewise_eq_of_notMem _ _ _ hx
  have hcl : EqOn σ' h (closedBall x₀ r) := by
    intro x hx
    by_cases hxb : x ∈ ball x₀ r
    · exact hin x hxb
    · rw [hout x hxb, hhb x ?_]
      rw [← closedBall_sdiff_ball]
      exact ⟨hx, hxb⟩
  have hnhds : ∀ x ∈ ball x₀ r, σ' =ᶠ[𝓝 x] h := fun x hx =>
    eventually_of_mem (isOpen_ball.mem_nhds hx) hin
  -- `σ ≤ h` on the closed ball
  have hσh : ∀ x ∈ closedBall x₀ r, σ x ≤ h x := by
    intro x hx
    by_cases hxb : x ∈ ball x₀ r
    · exact hσ.2.1 x₀ r hr hB h hhc hh hhL (fun y hy => (hhb y hy).symm.le) x hxb
    · have : x ∈ sphere x₀ r := by rw [← closedBall_sdiff_ball]; exact ⟨hx, hxb⟩
      exact (hhb x this).symm.le
  have hle : ∀ x ∈ closure Ω, σ x ≤ σ' x := by
    intro x _
    by_cases hxb : x ∈ ball x₀ r
    · rw [hin x hxb]; exact hσh x (ball_subset_closedBall hxb)
    · rw [hout x hxb]
  have hcont : ContinuousOn σ' (closure Ω) := by
    refine ContinuousOn.piecewise (fun x hx => ?_) (hhc.mono ?_) (hσ.1.mono inter_subset_left)
    · rw [frontier_ball x₀ hr.ne'] at hx
      exact (hhb x hx.2)
    · rw [closure_ball x₀ hr.ne']; exact inter_subset_right
  have hlift : IsBallLift α Ω a b c f x₀ r σ σ' :=
    { le := hle
      eq_off := hout
      cont := hcont.mono (closedBall_subset_closure hB)
      contDiff := hh.congr hin
      holder := isLocallyHolderOn_congr hhol fun x hx =>
        ((hnhds x hx).iteratedFDeriv ℝ 2).eq_of_nhds
      sol := fun x hx => by rw [perronOp_congr a b c (hnhds x hx)]; exact hhL x hx }
  refine ⟨σ', ⟨hcont, fun x₁ r₁ hr₁ hB₁ h₁ hh₁c hh₁ hL₁ hbd₁ x hx => ?_,
    fun S hSc hSd hLS hbdS x hx => ?_⟩, hlift⟩
  · -- comparison with a solution on another ball
    have hσh₁ : ∀ y ∈ closedBall x₁ r₁, σ y ≤ h₁ y := by
      intro y hy
      by_cases hyb : y ∈ ball x₁ r₁
      · exact hσ.2.1 x₁ r₁ hr₁ hB₁ h₁ hh₁c hh₁ hL₁
          (fun z hz => (hle z (sphere_subset_closure hB₁ hz)).trans (hbd₁ z hz)) y hyb
      · have : y ∈ sphere x₁ r₁ := by rw [← closedBall_sdiff_ball]; exact ⟨hy, hyb⟩
        exact (hle y (sphere_subset_closure hB₁ this)).trans (hbd₁ y this)
    by_cases hxb : x ∈ ball x₀ r
    · set U := ball x₀ r ∩ ball x₁ r₁
      have hUcl : closure U ⊆ closedBall x₀ r ∩ closedBall x₁ r₁ := by
        refine (closure_inter_subset_inter_closure _ _).trans ?_
        rw [closure_ball x₀ hr.ne', closure_ball x₁ hr₁.ne']
      have hcmp := hP U (isOpen_ball.inter isOpen_ball)
        (inter_subset_left.trans (ball_subset_of_closedBall hB)) h h₁
        (hhc.mono (hUcl.trans inter_subset_left)) (hh.mono inter_subset_left)
        (hh₁c.mono (hUcl.trans inter_subset_right)) (hh₁.mono inter_subset_right)
        (fun y hy => by rw [hL₁ y hy.2, hhL y hy.1]) (fun y hy => ?_) x
        (subset_closure ⟨hxb, hx⟩)
      · rw [hin x hxb]; exact hcmp
      · rcases frontier_inter_subset _ _ hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
        · rw [frontier_ball x₀ hr.ne'] at hy1
          rw [closure_ball x₁ hr₁.ne'] at hy2
          rw [hhb y hy1]; exact hσh₁ y hy2
        · rw [closure_ball x₀ hr.ne'] at hy1
          rw [frontier_ball x₁ hr₁.ne'] at hy2
          rw [← hcl hy1]; exact hbd₁ y hy2
    · rw [hout x hxb]; exact hσh₁ x (ball_subset_closedBall hx)
  · -- comparison with a global supersolution
    by_cases hxb : x ∈ ball x₀ r
    · rw [hin x hxb]
      refine comparison_ball hP hr hB hhc hh (hSc.mono (closedBall_subset_closure hB))
        (hSd.mono (ball_subset_of_closedBall hB))
        (fun y hy => by rw [hhL y hy]; exact hLS y (ball_subset_of_closedBall hB hy))
        (fun y hy => ?_) x (ball_subset_closedBall hxb)
      rw [hhb y hy]; exact hσ.2.2 S hSc hSd hLS hbdS y (sphere_subset_closure hB hy)
    · rw [hout x hxb]; exact hσ.2.2 S hSc hSd hLS hbdS x hx

/-- Lifts on the same ball are monotone. -/
theorem ballLift_mono (hP : PerronComparison Ω a b c) {x₀ : E d} {r : ℝ} (hr : 0 < r)
    (hB : closedBall x₀ r ⊆ Ω) {σ₁ σ₂ σ₁' σ₂' : (E d) → ℝ}
    (h₁ : IsBallLift α Ω a b c f x₀ r σ₁ σ₁') (h₂ : IsBallLift α Ω a b c f x₀ r σ₂ σ₂')
    (h12 : ∀ x ∈ closure Ω, σ₁ x ≤ σ₂ x) : ∀ x ∈ closure Ω, σ₁' x ≤ σ₂' x := by
  intro x hx
  by_cases hxb : x ∈ ball x₀ r
  · refine comparison_ball hP hr hB h₁.cont h₁.contDiff h₂.cont h₂.contDiff
      (fun y hy => by rw [h₁.sol y hy, h₂.sol y hy]) (fun y hy => ?_) x
      (ball_subset_closedBall hxb)
    have hy' : y ∉ ball x₀ r := by
      rw [mem_sphere] at hy; rw [mem_ball]; exact hy.symm ▸ lt_irrefl r
    rw [h₁.eq_off y hy', h₂.eq_off y hy']
    exact h12 y (sphere_subset_closure hB hy)
  · rw [h₁.eq_off x hxb, h₂.eq_off x hxb]; exact h12 x hx

end MongeAmpere.LinearDirichlet.Perron

end
