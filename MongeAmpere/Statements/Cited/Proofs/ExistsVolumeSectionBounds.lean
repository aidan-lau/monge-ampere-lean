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
public import MongeAmpere.Section.VolumeBounds

/-!
# Proof of `MongeAmpere.exists_volume_section_bounds`

Exports `MongeAmpere.Proofs.exists_volume_section_bounds`, the proof of the public theorem
`MongeAmpere.exists_volume_section_bounds`.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Matrix

namespace MongeAmpere.Proofs

/-- Figalli, Lemma 4.6 (volume of sections), proved from the `MongeAmpere` library
(`SectionVolume.volume_section_bounds`: John normalization and
`exists_volume_subgradientImage_bounds_of_centroid_mass`). -/
theorem exists_volume_section_bounds {d : ℕ} {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (G : Set (EuclideanSpace ℝ (Fin d))) (V : EuclideanSpace ℝ (Fin d) → ℝ)
        (x : EuclideanSpace ℝ (Fin d)) (t : ℝ),
        IsOpen G → Convex ℝ G → ConvexOn ℝ G V → ContDiffOn ℝ 2 V G →
        (∀ y ∈ G, lam ≤ (hessianMatrix V y).det ∧ (hessianMatrix V y).det ≤ Λ) →
        x ∈ G → 0 < t → Bornology.IsBounded (mongeAmpereSection G V x t) →
        closure (mongeAmpereSection G V x t) ⊆ G →
        c * t ^ ((d : ℝ) / 2) ≤ (volume (mongeAmpereSection G V x t)).toReal ∧
          (volume (mongeAmpereSection G V x t)).toReal ≤ C * t ^ ((d : ℝ) / 2) :=
  SectionVolume.volume_section_bounds hlam hlamΛ

end MongeAmpere.Proofs

end
