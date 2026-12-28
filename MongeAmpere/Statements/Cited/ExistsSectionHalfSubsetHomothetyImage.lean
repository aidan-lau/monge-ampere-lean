/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.WithDensity
public import MongeAmpere.Defs.MongeAmpereSection
public import MongeAmpere.Defs.HessianMatrix
public import MongeAmpere.Statements.Cited.Proofs.ExistsSectionHalfSubsetHomothetyImage

/-!
# Geometric shrinking of sections

C. E. Gutiérrez, *The Monge–Ampère Equation*, Theorem 3.3.8. Proved in
this library: the proof is `MongeAmpere.Proofs.exists_section_half_subset_homothety_image`, in
`Statements/Cited/Proofs/ExistsSectionHalfSubsetHomothetyImage.lean`.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Matrix

namespace MongeAmpere

/-- Gutiérrez, Theorem 3.3.8. Geometric shrinking of sections on normalized domains: there are
`δ ∈ (0,1)` and `t_g ∈ (0,1]`, depending only on `d, λ, Λ, D`, such that for `G`, `V` as in
`exists_interior_c1Alpha_bound`, `x ∈ B_{1/2}` and `0 < t ≤ t_g`, `S_t(V, x) ⋐ G` and
`S_{t/2}(V, x) - x ⊆ (1 - δ)(S_t(V, x) - x)`. -/
theorem exists_section_half_subset_homothety_image {d : ℕ} {lam Λ D : ℝ} (hlam : 0 < lam)
    (hlamΛ : lam ≤ Λ) :
    ∃ δ t_g : ℝ, δ ∈ Ioo 0 1 ∧ t_g ∈ Ioc 0 1 ∧
      ∀ (G : Set (EuclideanSpace ℝ (Fin d))) (V : EuclideanSpace ℝ (Fin d) → ℝ),
        IsOpen G → Convex ℝ G → Metric.ball 0 1 ⊆ G → G ⊆ Metric.ball 0 D →
        ConvexOn ℝ G V → ContDiffOn ℝ 2 V G → ContinuousOn V (closure G) →
        (∀ y ∈ frontier G, V y = 0) →
        (∀ y ∈ G, lam ≤ (hessianMatrix V y).det ∧ (hessianMatrix V y).det ≤ Λ) →
        ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ∀ t : ℝ, 0 < t → t ≤ t_g →
          closure (mongeAmpereSection G V x t) ⊆ G ∧
            mongeAmpereSection G V x (t / 2) ⊆
              AffineMap.homothety x (1 - δ) '' mongeAmpereSection G V x t :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.exists_section_half_subset_homothety_image hlam hlamΛ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere

end
-- FROZEN_ANCHOR_SUFFIX_END
