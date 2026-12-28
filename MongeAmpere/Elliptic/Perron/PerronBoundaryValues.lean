/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.Perron.PerronSubfunctionLattice

/-!
# Perron's method for `existsUnique_dirichlet_of_elliptic`: barriers and boundary values

* `barrier_bounds`: at `y ∈ ∂Ω`, for `ε > 0`, `φ(y) - ε - k w` is a subfunction and every
  subfunction is `≤ φ(y) + ε + k w` ([GT, §6.3]; `w` the barrier (P3)).
* `le_perronFn`, `perronFn_le`, `exists_lt_of_lt_perronFn`, `exists_finset_approx`: the Perron
  function is a finite supremum, approximated on finite sets by single subfunctions.
* `perronFn_frontier`: `u = φ` on `∂Ω` and `u` is continuous on `Ω̄` at frontier points.
-/

@[expose] public section

open Set Metric Filter
open scoped NNReal ContDiff Topology

namespace MongeAmpere.LinearDirichlet.Perron

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

variable {α : ℝ≥0} {Ω : Set (E d)} {a : (E d) → Matrix (Fin d) (Fin d) ℝ} {b : (E d) → E d}
  {c f φ : (E d) → ℝ}

theorem PerronHyp.isCompact_closure (H : PerronHyp α Ω a b c f φ) : IsCompact (closure Ω) :=
  H.isBounded.isCompact_closure

theorem PerronHyp.isCompact_frontier (H : PerronHyp α Ω a b c f φ) : IsCompact (frontier Ω) :=
  H.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure

/-- A bounded nonempty open subset of `ℝ^d`, `d > 0`, has nonempty frontier. -/
theorem PerronHyp.frontier_nonempty (H : PerronHyp α Ω a b c f φ) : (frontier Ω).Nonempty := by
  have : NeZero d := ⟨H.pos.ne'⟩
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hcl : IsClopen Ω := isClopen_iff_frontier_eq_empty.2 hne
  have huniv := hcl.eq_univ H.nonempty
  have hb := H.isBounded
  rw [huniv] at hb
  exact NormedSpace.unbounded_univ ℝ (E d) hb

theorem abs_mul_bound {p t K T : ℝ} (hp : |p| ≤ K) (ht : |t| ≤ T) (hK : 0 ≤ K) :
    -(K * T) ≤ p * t ∧ p * t ≤ K * T := by
  have : |p * t| ≤ K * T := by
    rw [abs_mul]; exact mul_le_mul hp ht (abs_nonneg _) hK
  exact abs_le.1 this

/-- **Barrier sub- and supersolutions** at a frontier point ([GT, §6.3]). -/
theorem barrier_bounds (H : PerronHyp α Ω a b c f φ) {y : E d} (hy : y ∈ frontier Ω) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ w : (E d) → ℝ, ∃ k : ℝ, ContinuousOn w (closure Ω) ∧ w y = 0 ∧
      IsPerronSub Ω a b c f φ (fun x => φ y - ε - k * w x) ∧
      ∀ σ, IsPerronSub Ω a b c f φ σ → ∀ x ∈ closure Ω, σ x ≤ φ y + ε + k * w x := by
  obtain ⟨w, hwc, hw, hwy, hwpos, hLw⟩ := H.barrier y hy
  have hw0 : ∀ x ∈ closure Ω, 0 ≤ w x := fun x hx => by
    by_cases hxy : x = y
    · rw [hxy, hwy]
    · exact (hwpos x hx hxy).le
  obtain ⟨K, hK⟩ := H.bound
  set K' := max K 0 with hK'def
  have hK'0 : 0 ≤ K' := le_max_right _ _
  have hcK : ∀ x ∈ Ω, |c x| ≤ K' := fun x hx => (hK x hx).1.trans (le_max_left _ _)
  have hfK : ∀ x ∈ Ω, |f x| ≤ K' := fun x hx => (hK x hx).2.trans (le_max_left _ _)
  obtain ⟨M, hM⟩ := H.isCompact_frontier.exists_bound_of_continuousOn H.contφ
  set M' := max M 0 with hM'def
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hφM : ∀ x ∈ frontier Ω, |φ x| ≤ M' := fun x hx =>
    (by simpa [Real.norm_eq_abs] using hM x hx : |φ x| ≤ M).trans (le_max_left _ _)
  obtain ⟨δ, hδ, hφδ⟩ := Metric.continuousWithinAt_iff.1 (H.contφ y hy) ε hε
  -- a positive lower bound of `w` away from `y`
  obtain ⟨κ, hκ, hwκ⟩ : ∃ κ > 0, ∀ x ∈ closure Ω, δ ≤ dist x y → κ ≤ w x := by
    have hT : IsCompact (closure Ω \ ball y δ) := H.isCompact_closure.diff isOpen_ball
    have hmemT : ∀ x ∈ closure Ω, δ ≤ dist x y → x ∈ closure Ω \ ball y δ := fun x hx hxy =>
      ⟨hx, fun h => (not_le.2 (mem_ball.1 h)) hxy⟩
    rcases (closure Ω \ ball y δ).eq_empty_or_nonempty with hTe | hTne
    · refine ⟨1, one_pos, fun x hx hxy => ?_⟩
      have := hmemT x hx hxy
      rw [hTe] at this
      exact absurd this (notMem_empty x)
    · obtain ⟨x₁, hx₁, hmin⟩ := hT.exists_isMinOn hTne (hwc.mono sdiff_subset)
      have hx₁y : x₁ ≠ y := fun h => hx₁.2 (h ▸ mem_ball_self hδ)
      exact ⟨w x₁, hwpos x₁ hx₁.1 hx₁y, fun x hx hxy => isMinOn_iff.1 hmin x (hmemT x hx hxy)⟩
  set k := 2 * M' / κ + K' * (|φ y| + ε) + K' + 1 with hk
  have hk2 : 0 ≤ 2 * M' / κ := by positivity
  have hKφ : 0 ≤ K' * (|φ y| + ε) := mul_nonneg hK'0 (by positivity)
  have hk0 : 0 ≤ k := by rw [hk]; linarith
  have hfar : ∀ x ∈ closure Ω, δ ≤ dist x y → 2 * M' ≤ k * w x := by
    intro x hx hxy
    calc 2 * M' = 2 * M' / κ * κ := by field_simp
      _ ≤ 2 * M' / κ * w x := mul_le_mul_of_nonneg_left (hwκ x hx hxy) hk2
      _ ≤ k * w x := mul_le_mul_of_nonneg_right (by rw [hk]; linarith) (hw0 x hx)
  have hφy := hφM y hy
  have hφy' : |φ y - ε| ≤ |φ y| + ε :=
    abs_le.2 ⟨by linarith [neg_abs_le (φ y)], by linarith [le_abs_self (φ y)]⟩
  have hφy'' : |φ y + ε| ≤ |φ y| + ε :=
    abs_le.2 ⟨by linarith [neg_abs_le (φ y)], by linarith [le_abs_self (φ y)]⟩
  -- boundary comparisons
  have hbd : ∀ x ∈ frontier Ω, φ y - ε - k * w x ≤ φ x ∧ φ x ≤ φ y + ε + k * w x := by
    intro x hx
    have hxc := frontier_subset_closure hx
    have hkw := mul_nonneg hk0 (hw0 x hxc)
    by_cases hxy : dist x y < δ
    · have h1 := hφδ hx hxy
      rw [Real.dist_eq] at h1
      have h2 := abs_lt.1 h1
      constructor <;> linarith
    · have h1 := hfar x hxc (not_lt.1 hxy)
      have h2 := abs_le.1 (hφM x hx)
      have h3 := abs_le.1 hφy
      constructor <;> linarith
  have hwd : ∀ x ∈ Ω, ContDiffAt ℝ 2 w x := fun x hx => hw.contDiffAt (H.isOpen.mem_nhds hx)
  refine ⟨w, k, hwc, hwy, ?_, fun σ hσ x hx => ?_⟩
  · have e : (fun x => φ y - ε - k * w x) = fun x => (φ y - ε) + (-k) * w x := by
      funext x; ring
    refine isPerronSub_of_sub H.comparison H.isOpen
      (continuousOn_const.sub (continuousOn_const.mul hwc))
      (contDiffOn_const.sub (contDiffOn_const.mul hw)) (fun x hx => ?_) (fun x hx => (hbd x hx).1)
    rw [e, perronOp_affine a b c (hwd x hx)]
    have h1 := (abs_mul_bound (hcK x hx) hφy' hK'0).1
    have h2 := mul_le_mul_of_nonneg_left (hLw x hx) hk0
    have h3 := (abs_le.1 (hfK x hx)).2
    rw [hk] at h2 ⊢
    nlinarith
  · refine hσ.2.2 (fun x => φ y + ε + k * w x) (continuousOn_const.add (continuousOn_const.mul hwc))
      (contDiffOn_const.add (contDiffOn_const.mul hw)) (fun x hx => ?_)
      (fun x hx => (hbd x hx).2) x hx
    rw [perronOp_affine a b c (hwd x hx)]
    have h1 := (abs_mul_bound (hcK x hx) hφy'' hK'0).2
    have h2 := mul_le_mul_of_nonneg_left (hLw x hx) hk0
    have h3 := (abs_le.1 (hfK x hx)).1
    rw [hk] at h2 ⊢
    nlinarith

theorem PerronHyp.exists_sub (H : PerronHyp α Ω a b c f φ) :
    ∃ σ, IsPerronSub Ω a b c f φ σ := by
  obtain ⟨y, hy⟩ := H.frontier_nonempty
  obtain ⟨w, k, -, -, hsub, -⟩ := barrier_bounds H hy one_pos
  exact ⟨_, hsub⟩

theorem PerronHyp.exists_upper (H : PerronHyp α Ω a b c f φ) :
    ∃ S : (E d) → ℝ, ContinuousOn S (closure Ω) ∧
      ∀ σ, IsPerronSub Ω a b c f φ σ → ∀ x ∈ closure Ω, σ x ≤ S x := by
  obtain ⟨y, hy⟩ := H.frontier_nonempty
  obtain ⟨w, k, hwc, -, -, hsup⟩ := barrier_bounds H hy one_pos
  exact ⟨_, continuousOn_const.add (continuousOn_const.mul hwc), hsup⟩

theorem perronFn_bddAbove (H : PerronHyp α Ω a b c f φ) {x : E d} (hx : x ∈ closure Ω) :
    BddAbove {t | ∃ σ, IsPerronSub Ω a b c f φ σ ∧ σ x = t} := by
  obtain ⟨S, -, hS⟩ := H.exists_upper
  exact ⟨S x, by rintro _ ⟨σ, hσ, rfl⟩; exact hS σ hσ x hx⟩

theorem perronFn_nonempty (H : PerronHyp α Ω a b c f φ) (x : E d) :
    {t | ∃ σ, IsPerronSub Ω a b c f φ σ ∧ σ x = t}.Nonempty := by
  obtain ⟨σ, hσ⟩ := H.exists_sub
  exact ⟨σ x, σ, hσ, rfl⟩

theorem le_perronFn (H : PerronHyp α Ω a b c f φ) {σ : (E d) → ℝ}
    (hσ : IsPerronSub Ω a b c f φ σ) {x : E d} (hx : x ∈ closure Ω) :
    σ x ≤ perronFn Ω a b c f φ x :=
  le_csSup (perronFn_bddAbove H hx) ⟨σ, hσ, rfl⟩

theorem perronFn_le (H : PerronHyp α Ω a b c f φ) {x : E d} {t : ℝ}
    (h : ∀ σ, IsPerronSub Ω a b c f φ σ → σ x ≤ t) : perronFn Ω a b c f φ x ≤ t :=
  csSup_le (perronFn_nonempty H x) (by rintro _ ⟨σ, hσ, rfl⟩; exact h σ hσ)

theorem exists_lt_of_lt_perronFn (H : PerronHyp α Ω a b c f φ) {x : E d} {t : ℝ}
    (ht : t < perronFn Ω a b c f φ x) : ∃ σ, IsPerronSub Ω a b c f φ σ ∧ t < σ x := by
  obtain ⟨_, ⟨σ, hσ, rfl⟩, h⟩ := exists_lt_of_lt_csSup (perronFn_nonempty H x) ht
  exact ⟨σ, hσ, h⟩

/-- One subfunction approximates the Perron function on a finite set. -/
theorem exists_finset_approx (H : PerronHyp α Ω a b c f φ) (F : Finset (E d)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ τ, IsPerronSub Ω a b c f φ τ ∧ ∀ p ∈ F, perronFn Ω a b c f φ p - ε < τ p := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨σ, hσ⟩ := H.exists_sub
    exact ⟨σ, hσ, by simp⟩
  | insert p F _ ih =>
    obtain ⟨τ, hτ, hτF⟩ := ih
    obtain ⟨σ, hσ, hσp⟩ := exists_lt_of_lt_perronFn H (sub_lt_self (perronFn Ω a b c f φ p) hε)
    refine ⟨_, isPerronSub_max hτ hσ, fun q hq => ?_⟩
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact hσp.trans_le (le_max_right _ _)
    · exact (hτF q hq).trans_le (le_max_left _ _)

/-- **Boundary values**: `u = φ` on `∂Ω` and `u` is continuous on `Ω̄` at frontier points. -/
theorem perronFn_frontier (H : PerronHyp α Ω a b c f φ) {y : E d} (hy : y ∈ frontier Ω) :
    perronFn Ω a b c f φ y = φ y ∧
      ContinuousWithinAt (perronFn Ω a b c f φ) (closure Ω) y := by
  have hyc : y ∈ closure Ω := frontier_subset_closure hy
  have key : ∀ ε > 0, ∃ g : (E d) → ℝ, ContinuousWithinAt g (closure Ω) y ∧ g y = 0 ∧
      ∀ x ∈ closure Ω, |perronFn Ω a b c f φ x - φ y| ≤ ε + |g x| := by
    intro ε hε
    obtain ⟨w, k, hwc, hwy, hsub, hsup⟩ := barrier_bounds H hy hε
    refine ⟨fun x => k * w x, (continuousOn_const.mul hwc) y hyc, by simp [hwy],
      fun x hx => ?_⟩
    have h1 := le_perronFn H hsub hx
    have h2 := perronFn_le H (x := x) (fun σ hσ => hsup σ hσ x hx)
    rw [abs_le]
    constructor <;> linarith [le_abs_self (k * w x), neg_abs_le (k * w x)]
  have hval : perronFn Ω a b c f φ y = φ y := by
    refine sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
      (abs_nonneg _)))
    obtain ⟨g, -, hg0, hg⟩ := key ε hε
    simpa [hg0] using hg y hyc
  refine ⟨hval, Metric.continuousWithinAt_iff.2 fun ε hε => ?_⟩
  obtain ⟨g, hgc, hg0, hg⟩ := key (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, hgδ⟩ := Metric.continuousWithinAt_iff.1 hgc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun {x} hx hxy => ?_⟩
  have h1 := hgδ hx hxy
  rw [hg0, Real.dist_eq, sub_zero] at h1
  rw [Real.dist_eq, hval]
  linarith [hg x hx]

end MongeAmpere.LinearDirichlet.Perron

end
