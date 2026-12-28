/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import MongeAmpere.AlexandrovMeasure.LipschitzImage

/-!
# Area formula for Lipschitz maps ((F3)(ii))

Proved in this library: the classical input (F3)(ii) (`w2p:F:area`) ([EG, Section 3.3]).
-/

public section

namespace MongeAmpere

open MeasureTheory
open scoped NNReal

/-- (F3)(ii) (`w2p:F:area`): if `Φ : ℝⁿ → ℝⁿ` is Lipschitz and `F` is Lebesgue measurable, then
`Φ(F)` is Lebesgue measurable and `|Φ(F)| ≤ ∫_F |det DΦ(q)| dq`. (`DΦ` exists almost everywhere
by Rademacher's theorem; `fderiv` is `0` on the null set where `Φ` is not differentiable, which
does not change the integral.) -/
theorem nullMeasurableSet_image_and_volume_image_le_of_lipschitzWith {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ≥0}
    (hΦ : LipschitzWith L Φ) {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : NullMeasurableSet F volume) :
    NullMeasurableSet (Φ '' F) volume ∧
      volume (Φ '' F) ≤ ∫⁻ q in F, ENNReal.ofReal |(fderiv ℝ Φ q).det| :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.nullMeasurableSet_image_and_volume_image_le_of_lipschitzWith hΦ hF
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere

end
-- FROZEN_ANCHOR_SUFFIX_END
