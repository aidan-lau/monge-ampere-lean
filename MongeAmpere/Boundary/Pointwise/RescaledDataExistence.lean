/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pointwise.ApproximationStatements
public import MongeAmpere.Boundary.Pointwise.RescaledEstimates
public import MongeAmpere.Boundary.Localization.LocalizationTheorem

/-!
# The premise `RescaledDataExists`

`rescaledDataExists_holds`: `BoundaryPointwise.exists_rescaledSetting` ([S] Lemma 7.4) with its
premise `LargeWeightWidthBound` discharged by `BoundaryLocalization.largeWeightWidthBound_holds`,
restated with the copies `tanPart`, `tMap`, `tDom`, `tFun`, `RescaledData` of
`Boundary/Pointwise/ApproximationStatements.lean` (same bodies and fields as `tp`, `rescaleMap`,
`rescDom`, `rescFun`, `RescaledSetting`).
-/

public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryExpansion

open MongeAmpere MongeAmpere.BoundaryLocalization

variable {m : ℕ}

/-- **[S] Lemma 7.4**, unconditional, in the shape of the premise `RescaledDataExists`. -/
theorem rescaledDataExists_holds {μ lam Lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    RescaledDataExists m μ lam Lam := by
  intro ρ hρ
  obtain ⟨k, hk, Cν, hCν, H⟩ :=
    BoundaryPointwise.exists_rescaledSetting (Lam := Lam)
        (largeWeightWidthBound_holds m) hμ hlam ρ hρ
  refine ⟨k, hk, Cν, hCν, fun α M Mq Mp σ hα hα1 hM hMq hMp hσ => ?_⟩
  obtain ⟨h₀, hh₀, H'⟩ := H α M Mq Mp σ hα hα1 hM hMq hMp hσ
  refine ⟨h₀, hh₀, fun e Ω u f Bq Bp hS hGE hLE hf hBq hBp hq hp h hh hhh => ?_⟩
  obtain ⟨ν, hν, hνb, hR⟩ := H' e Ω u f Bq Bp hS hGE hLE hf hBq hBp hq hp h hh hhh
  exact ⟨ν, hν, hνb,
    { norm_e := hR.norm_e, k_pos := hR.k_pos, isOpen := hR.isOpen, convex := hR.convex,
      inner_pos := hR.inner_pos, continuousOn := hR.continuousOn, convexOn := hR.convexOn,
      nonneg := hR.nonneg, zero := hR.zero, detGE_lam := hR.detGE_lam,
      detLE_Lam := hR.detLE_Lam, detGE := hR.detGE, detLE := hR.detLE,
      sec_inner := hR.sec_inner, sec_outer := hR.sec_outer, rhs := hR.rhs,
      bdry_q := hR.bdry_q, q_small := hR.q_small, bdry_p := hR.bdry_p }⟩

end MongeAmpere.BoundaryExpansion

end
