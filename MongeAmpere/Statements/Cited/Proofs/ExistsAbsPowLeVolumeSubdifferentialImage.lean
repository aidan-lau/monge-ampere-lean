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
public import MongeAmpere.Defs.SubdifferentialImage
public import MongeAmpere.AlexandrovMeasure.MaximumPrinciple

/-!
# Proof of `MongeAmpere.exists_abs_pow_le_volume_subdifferentialImage`

Exports `MongeAmpere.Proofs.exists_abs_pow_le_volume_subdifferentialImage`, the proof of the public
theorem `MongeAmpere.exists_abs_pow_le_volume_subdifferentialImage`.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Matrix

namespace MongeAmpere.Proofs

/-- Figalli, Theorem 2.8 (Aleksandrov's maximum principle), proved from the `MongeAmpere`
library (`AlexandrovMaximumPrinciple.exists_abs_pow_le_infDist_mul_volume`). -/
theorem exists_abs_pow_le_volume_subdifferentialImage {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, ∀ (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ),
      IsOpen Ω → Bornology.IsBounded Ω → Convex ℝ Ω →
      ConvexOn ℝ Ω u → ContinuousOn u (closure Ω) → (∀ x ∈ frontier Ω, u x = 0) →
      ∀ x ∈ Ω, ENNReal.ofReal (|u x| ^ d) ≤
        ENNReal.ofReal (C * Metric.diam Ω ^ (d - 1) * Metric.infDist x (frontier Ω)) *
          volume (subdifferentialImage Ω u Ω) :=
  AlexandrovMaximumPrinciple.exists_abs_pow_le_infDist_mul_volume hd

end MongeAmpere.Proofs

end
