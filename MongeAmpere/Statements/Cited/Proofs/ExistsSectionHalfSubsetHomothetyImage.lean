/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.WithDensity
public import MongeAmpere.Defs.MongeAmpereSection
public import MongeAmpere.Defs.HessianMatrix
public import MongeAmpere.Section.GeometricShrinking

/-!
# Proof of `MongeAmpere.exists_section_half_subset_homothety_image`

Exports `MongeAmpere.Proofs.exists_section_half_subset_homothety_image`, the proof of the public
theorem `MongeAmpere.exists_section_half_subset_homothety_image`.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Matrix

namespace MongeAmpere.Proofs

/-- Gutiérrez, Theorem 3.3.8 (geometric shrinking of sections), proved from the `MongeAmpere`
library (`SectionShrinking.shrinking`: Corollary 2(b) and
`exists_volume_subgradientImage_bounds_of_centroid_mass` on the John normalization). -/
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
  SectionShrinking.shrinking hlam hlamΛ

end MongeAmpere.Proofs

end
