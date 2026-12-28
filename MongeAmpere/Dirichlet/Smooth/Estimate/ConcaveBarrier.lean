/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
import MongeAmpere.Convex.ConvexGeometry

/-!
# Concave upper barriers for convex functions (for (F7))

A convex function lies below every concave function that dominates it on the boundary
(`le_of_concaveOn_of_frontier_le`). With the concave barrier `g - K ρ` (`ρ` a uniformly convex
defining function, `K` large) this is the upper half of the `C⁰` and boundary-gradient
estimates (`Dirichlet/Smooth/Estimate/GradientBound.lean`); no Laplace Dirichlet problem is needed.
-/

public section

namespace MongeAmpere

open Set

/-- **Concave upper barrier.** Let `K` be a compact set in a nontrivial real normed space, `w`
convex on `K` and `φ` concave on `K` with `w ≤ φ` on `∂K`. Then `w ≤ φ` on `K`. -/
theorem le_of_concaveOn_of_frontier_le_of_isCompact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {K : Set E} (hK : IsCompact K) {w φ : E → ℝ}
    (hw : ConvexOn ℝ K w) (hφ : ConcaveOn ℝ K φ) (hbd : ∀ x ∈ frontier K, w x ≤ φ x) :
    ∀ x ∈ K, w x ≤ φ x := by
  intro x hx
  have := MongeAmpere.convexOn_nonpos_of_frontier_nonpos hK (hw.sub hφ)
    (fun y hy => sub_nonpos.2 (hbd y hy)) x hx
  simpa [sub_nonpos] using this

/-- **Concave upper barrier on `closure U`.** Let `U` be a bounded set in `ℝⁿ`, `n ≥ 1`, `w`
convex and `φ` concave on `closure U`, with `w ≤ φ` on `∂U`. Then `w ≤ φ` on `closure U`. -/
theorem le_of_concaveOn_of_frontier_le {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUb : Bornology.IsBounded U) {w φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ConvexOn ℝ (closure U) w) (hφ : ConcaveOn ℝ (closure U) φ)
    (hbd : ∀ x ∈ frontier U, w x ≤ φ x) : ∀ x ∈ closure U, w x ≤ φ x :=
  le_of_concaveOn_of_frontier_le_of_isCompact hUb.isCompact_closure hw hφ
    fun y hy => hbd y (frontier_closure_subset hy)

end MongeAmpere

end
