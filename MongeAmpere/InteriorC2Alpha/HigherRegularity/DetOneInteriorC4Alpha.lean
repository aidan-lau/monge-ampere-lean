/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Defs.HolderNormLE
public import MongeAmpere.Defs.IsLocallyHolderOn
public import MongeAmpere.Defs.IsConvexDirichletSolution
import MongeAmpere.AlexandrovMeasure.HessianDetBounds
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Interior bootstrap for solutions of `det D²u = 1` -/

public section

open Set Metric
open scoped NNReal ENNReal ContDiff

namespace MongeAmpere

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option linter.unusedVariables false in
/-- Interior `C^{4,α}` regularity, conditional on the proved input
`contDiffOn_infty_of_det_hessianMatrix_eq_one`. Starting regularity is the `C^{2,α}`
estimate produced by the Trudinger–Wang or Savin input. -/
theorem contDiffOn_four_and_holder_of_det_eq_one
    (h1716 : ∀ (d : ℕ) (α : ℝ≥0) (hα : α ∈ Ioo (0 : ℝ≥0) 1)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ) (hΩ : IsOpen Ω)
      (hu : ContDiffOn ℝ 2 u Ω) (huα : IsLocallyHolderOn α Ω (iteratedFDeriv ℝ 2 u))
      (hpos : ∀ x ∈ Ω, (hessianMatrix u x).PosDef) (hdet : ∀ x ∈ Ω, (hessianMatrix u x).det = 1),
      ContDiffOn ℝ ∞ u Ω)
    {α K : ℝ≥0} (hα : α ∈ Ioo (0 : ℝ≥0) 1) {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩc : Convex ℝ Ω) {v : E → ℝ} (hv : IsConvexDirichletSolution Ω (fun _ => 1) v)
    (hv₂ : HolderNormLE 2 α Ω v K) :
    ContDiffOn ℝ 4 v Ω ∧ IsLocallyHolderOn α Ω (iteratedFDeriv ℝ 4 v) := by
  have hpos (x : E) (hx : x ∈ Ω) : (hessianMatrix v x).PosDef :=
    posDef_hessianMatrix_of_det_pos hΩ (hv.convexOn.subset subset_closure hΩc) hv.contDiffOn hx
      ((hv.det_hessian x hx).symm ▸ zero_lt_one)
  have hsmooth := h1716 d α hα Ω v hΩ hv.contDiffOn
    (fun s hs _ => ⟨K, hv₂.2.2.mono hs⟩) hpos hv.det_hessian
  refine ⟨hsmooth.of_le (by simp), fun s hs hcompact => ?_⟩
  have h₁ : ContDiffOn ℝ 1 (iteratedFDeriv ℝ 4 v) Ω := fun x hx =>
    (((hsmooth x hx).contDiffAt (hΩ.mem_nhds hx)).iteratedFDeriv_right (by simp)).contDiffWithinAt
  obtain ⟨C, hC⟩ := ((h₁.locallyLipschitzOn hΩc).mono hs).exists_lipschitzOnWith_of_compact hcompact
  refine ⟨_, hC.holderOnWith.of_le (D := (ediam s).toNNReal) (fun x hx y hy => ?_) hα.2.le⟩
  rw [ENNReal.coe_toNNReal hcompact.isBounded.ediam_ne_top]
  exact edist_le_ediam_of_mem hx hy

end MongeAmpere

end
