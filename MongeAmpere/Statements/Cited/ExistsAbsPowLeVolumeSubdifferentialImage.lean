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
public import MongeAmpere.Defs.SubdifferentialImage
public import MongeAmpere.Statements.Cited.Proofs.ExistsAbsPowLeVolumeSubdifferentialImage

/-!
# Aleksandrov's maximum principle

A. Figalli, *The Monge–Ampère Equation and Its Applications*, Theorem 2.8.
Proved in this library: the proof is
`MongeAmpere.Proofs.exists_abs_pow_le_volume_subdifferentialImage`, in
`Statements/Cited/Proofs/ExistsAbsPowLeVolumeSubdifferentialImage.lean`.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Matrix

namespace MongeAmpere

/-- Figalli, Theorem 2.8. Aleksandrov's maximum principle: there is `C = C(d)` such that for
every bounded open convex `Ω` and every convex `u ∈ C(Ω̄)` with `u = 0` on `∂Ω`,
`|u(x)|^d ≤ C diam(Ω)^{d-1} dist(x, ∂Ω) |∂u(Ω)|` for `x ∈ Ω`. The inequality is stated in
`ℝ≥0∞`, so that it keeps its meaning when `|∂u(Ω)| = ∞`. -/
theorem exists_abs_pow_le_volume_subdifferentialImage {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, ∀ (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ),
      IsOpen Ω → Bornology.IsBounded Ω → Convex ℝ Ω →
      ConvexOn ℝ Ω u → ContinuousOn u (closure Ω) → (∀ x ∈ frontier Ω, u x = 0) →
      ∀ x ∈ Ω, ENNReal.ofReal (|u x| ^ d) ≤
        ENNReal.ofReal (C * Metric.diam Ω ^ (d - 1) * Metric.infDist x (frontier Ω)) *
          volume (subdifferentialImage Ω u Ω) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.exists_abs_pow_le_volume_subdifferentialImage hd
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere

end
-- FROZEN_ANCHOR_SUFFIX_END
