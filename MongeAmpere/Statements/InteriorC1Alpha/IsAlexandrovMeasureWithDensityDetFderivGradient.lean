/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import MongeAmpere.C1Alpha.SectionDefs
public import MongeAmpere.Statements.InteriorC1Alpha.IsAlexandrovMeasure
public import MongeAmpere.AlexandrovMeasure.SmoothDensity

public section

namespace MongeAmpere

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

/-- For `u ∈ C²(D)` the Monge–Ampère measure has density `det D²u` (`srp:bounded-density.smooth`),
proved in this library. -/
theorem isAlexandrovMeasure_withDensity_det_fderiv_gradient {n : ℕ} [NeZero n]
    {D : Set (Space n)} {u : Space n → ℝ}
    (hD : IsOpen D) (hDne : D.Nonempty) (hu : ConvexOn ℝ D u)
    (hC₂ : ContDiffOn ℝ 2 u D) :
    IsAlexandrovMeasure D u ((volume.restrict D).withDensity
      (fun x ↦ ENNReal.ofReal (LinearMap.det (fderiv ℝ (gradient u) x).toLinearMap))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.isAlexandrovMeasure_withDensity_det_fderiv_gradient hD hDne hu hC₂
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere
-- FROZEN_ANCHOR_SUFFIX_END
