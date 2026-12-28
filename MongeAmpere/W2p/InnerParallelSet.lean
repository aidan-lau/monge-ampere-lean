/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The inner parallel set `Ω_ρ`

The notation `w2p:notation#omega-rho`: `Ω_ρ = {x ∈ Ω | dist(x, ∂Ω) > ρ}`, and the claim (left
implicit in the source) that `Ω_ρ` is open, and convex when `Ω` is open and convex.

## Main results

* `isOpen_innerParallel`: `Ω_ρ` is open for `Ω` open.
* `ball_subset_of_lt_infDist_frontier`, `le_infDist_frontier_of_ball_subset`: `ρ < dist(x, ∂Ω)`
  iff some ball `B_r(x)` with `r > ρ` lies in `Ω`.
* `convex_innerParallel`: `Ω_ρ` is convex for `Ω` open and convex.
-/

public section

namespace MongeAmpere

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- `Ω_ρ` (`w2p:notation#omega-rho`) is open when `Ω` is open. -/
theorem isOpen_innerParallel {Ω : Set E} (hΩ : IsOpen Ω) (ρ : ℝ) :
    IsOpen {x ∈ Ω | ρ < infDist x (frontier Ω)} :=
  hΩ.inter (isOpen_lt continuous_const (continuous_infDist_pt _))

/-- If `x ∈ Ω` (open) and `r < dist(x, ∂Ω)`, then `B_r(x) ⊆ Ω`. -/
theorem ball_subset_of_isOpen_of_lt_infDist_frontier {Ω : Set E} (hΩ : IsOpen Ω) {x : E}
    (hx : x ∈ Ω)
    {r : ℝ} (hr : r < infDist x (frontier Ω)) : ball x r ⊆ Ω := by
  rcases le_or_gt r 0 with hr0 | hr0
  · rw [ball_eq_empty.2 hr0]; exact empty_subset _
  have hdisj : Disjoint Ω (closure Ω)ᶜ := disjoint_compl_right.mono_right
    (compl_subset_compl.2 subset_closure)
  refine (convex_ball x r).isPreconnected.subset_left_of_subset_union hΩ
    isClosed_closure.isOpen_compl hdisj (fun y hy => ?_) ⟨x, mem_ball_self hr0, hx⟩
  have hyf : y ∉ frontier Ω := notMem_of_dist_lt_infDist ((mem_ball'.1 hy).trans hr)
  by_cases hyc : y ∈ closure Ω
  · left
    by_contra hyΩ
    exact hyf ⟨hyc, by rwa [hΩ.interior_eq]⟩
  · exact Or.inr hyc

omit [NormedSpace ℝ E] in
/-- If `B_r(x) ⊆ Ω` (open) and `∂Ω ≠ ∅`, then `r ≤ dist(x, ∂Ω)`. -/
theorem le_infDist_frontier_of_ball_subset {Ω : Set E} (hΩ : IsOpen Ω)
    (hne : (frontier Ω).Nonempty) {x : E} {r : ℝ} (hr : ball x r ⊆ Ω) :
    r ≤ infDist x (frontier Ω) := by
  refine (le_infDist hne).2 fun y hy => ?_
  by_contra h
  have hyΩ : y ∈ Ω := hr (mem_ball'.2 (not_le.1 h))
  have := hy.2
  rw [hΩ.interior_eq] at this
  exact this hyΩ

/-- `Ω_ρ` (`w2p:notation#omega-rho`) is convex when `Ω` is open and convex. -/
theorem convex_innerParallel {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω) (ρ : ℝ) :
    Convex ℝ {x ∈ Ω | ρ < infDist x (frontier Ω)} := by
  rcases (frontier Ω).eq_empty_or_nonempty with hfe | hne
  · simp only [hfe, infDist_empty]
    by_cases hρ : ρ < 0
    · simpa [hρ] using hΩc
    · simp [hρ, convex_empty]
  rintro x ⟨hxΩ, hx⟩ y ⟨hyΩ, hy⟩ a b ha hb hab
  obtain ⟨r, hρr, hr⟩ : ∃ r, ρ < r ∧ r < min (infDist x (frontier Ω)) (infDist y (frontier Ω)) :=
    exists_between (lt_min hx hy)
  have hbx := ball_subset_of_isOpen_of_lt_infDist_frontier hΩ hxΩ (hr.trans_le (min_le_left _ _))
  have hby := ball_subset_of_isOpen_of_lt_infDist_frontier hΩ hyΩ (hr.trans_le (min_le_right _ _))
  have hball : ball (a • x + b • y) r ⊆ Ω := by
    intro w hw
    have hw' : w = a • (x + (w - (a • x + b • y))) + b • (y + (w - (a • x + b • y))) := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
      abel
    rw [hw']
    refine hΩc (hbx ?_) (hby ?_) ha hb hab
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; rwa [mem_ball, dist_eq_norm] at hw
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; rwa [mem_ball, dist_eq_norm] at hw
  exact ⟨hΩc hxΩ hyΩ ha hb hab,
    hρr.trans_le (le_infDist_frontier_of_ball_subset hΩ hne hball)⟩

end MongeAmpere

end
