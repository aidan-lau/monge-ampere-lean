/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.SmoothApprox.HalfDomainApproximantSolutions
public import MongeAmpere.Boundary.Viscosity.BoundaryValues
public import MongeAmpere.Compat.Viscosity
public import MongeAmpere.Compat.Hessian
import MongeAmpere.Boundary.Compactness.GraphConvergence

/-!
# The approximating solutions in Savin's viscosity framework

The smooth solutions of `Boundary/SmoothApprox/HalfDomainApproximantSolutions.lean` enter the
compactness theorem (`BoundaryViscosity.detHessian_and_hasBdryData_of_hasBdryData`,
`BoundaryViscosity.exists_subseq_tendsto_of_detHessian_bounds`) as viscosity solutions with boundary
data in the sense of [S] Def. 2.1 and Def. 2.5.

* `detHessianGE_detHessianLE_of_classical`: a convex function, `C²` on an open convex `D`, with
  `det D²u = Λ > 0` there, satisfies `Λ ≤ det D²u ≤ Λ` in the viscosity sense
  (bridge B5, `Compat.detHessianGE_of_le_det_hessianMatrix`, `…LE…`).
* `hasBdryData_of_continuousOn`: a convex `u` continuous on `D̄` has `u = u|_{∂D}` on `∂D` in the
  sense of [S] Def. 2.5 (the data graph is already the trace of a closed convex set).
* `viscosity_of_dirichlet`: the solution `u` of `halfDomainSetting_of_dirichlet` /
  `exists_dirichlet_extension` satisfies `DetHessianGE D u 1`, `DetHessianLE D u 1`,
  `HasBdryValues D u g` and `HasBdryData D u g` (data `fun z => (g z : EReal)`).
-/

public section

open Set Metric Filter Topology
open scoped ContDiff

namespace MongeAmpere.SmoothApproximation

open MongeAmpere MongeAmpere.BoundaryViscosity

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- A classical convex solution of `det D²u = Λ > 0` on an open convex set is a viscosity
solution of `Λ ≤ det D²u ≤ Λ`. -/
theorem detHessianGE_detHessianLE_of_classical [NeZero n] {D : Set E} {u : E → ℝ}
    (hDo : IsOpen D) (hDc : Convex ℝ D) (hu : ConvexOn ℝ D u) (hu2 : ContDiffOn ℝ 2 u D)
    {Λ : ℝ} (hΛ : 0 < Λ) (hdet : ∀ x ∈ D, (hessian u x).det = Λ) :
    DetHessianGE D u Λ ∧ DetHessianLE D u Λ := by
  have hm : ∀ x ∈ D, (hessianMatrix u x).det = Λ := fun x hx => by
    rw [← Compat.det_fderiv_gradient_eq_det_hessianMatrix hDo hu2 hx]
    exact hdet x hx
  exact ⟨Compat.detHessianGE_of_le_det_hessianMatrix hDo hDc hu hu2 hΛ
      fun x hx => (hm x hx).ge,
    Compat.detHessianLE_of_det_hessianMatrix_le hDo hDc hu hu2 hΛ fun x hx => (hm x hx).le⟩

/-- For `u` convex on the open convex `D` and continuous on `D̄`, `u = u|_{∂D}` on `∂D` in the
sense of [S] Def. 2.5: the closed convex hull of the data graph adds no boundary points. -/
theorem hasBdryData_of_continuousOn {D : Set E} {u : E → ℝ}
    (hu : ConvexOn ℝ D u) (huc : ContinuousOn u (closure D)) :
    HasBdryData D u fun z => (u z : EReal) := by
  have hval := hasBdryValues_of_continuousOn huc
  unfold HasBdryValues at hval
  unfold HasBdryData envelopeGraph
  refine le_antisymm ?_ ?_
  · rw [hval]
    exact subset_inter subset_closedConvexHull (fun p hp => ⟨hp.1, mem_univ _⟩)
  · rintro p ⟨hp, hpf⟩
    have hsub : closedConvexHull ℝ (dataGraph D fun z => (u z : EReal)) ⊆
        closure (upperGraph D u) := by
      refine closedConvexHull_min ?_ (hu.convex_epigraph.closure) isClosed_closure
      rw [← hval]
      exact inter_subset_left
    exact ⟨hsub hp, hpf⟩

/-- **The approximating solutions are viscosity solutions with Def. 2.1 / Def. 2.5 data.** A
convex `u`, `C²` on a set `V ⊇ D̄` (`D` open and convex), with `det D²u = 1` in `D` and `u = g`
on `∂D`, satisfies `1 ≤ det D²u ≤ 1` in `D` (viscosity sense), `HasBdryValues D u g` and
`HasBdryData D u g`. -/
theorem viscosity_of_dirichlet [NeZero n] {D V : Set E} {u g : E → ℝ} (hDo : IsOpen D)
    (hDc : Convex ℝ D) (hDV : closure D ⊆ V) (hu2 : ContDiffOn ℝ 2 u V)
    (hu : ConvexOn ℝ (closure D) u) (hdet : ∀ x ∈ D, (hessian u x).det = 1)
    (hbd : ∀ x ∈ frontier D, u x = g x) :
    DetHessianGE D u 1 ∧ DetHessianLE D u 1 ∧
      HasBdryValues D u (fun z => (g z : EReal)) ∧ HasBdryData D u (fun z => (g z : EReal)) := by
  have huD : ConvexOn ℝ D u := hu.subset subset_closure hDc
  have hu2D : ContDiffOn ℝ 2 u D := hu2.mono (subset_closure.trans hDV)
  have huc : ContinuousOn u (closure D) := hu2.continuousOn.mono hDV
  obtain ⟨hGE, hLE⟩ := detHessianGE_detHessianLE_of_classical hDo hDc huD hu2D one_pos hdet
  have hdata : dataGraph D (fun z => (g z : EReal)) = dataGraph D (fun z => (u z : EReal)) := by
    ext p
    simp only [dataGraph, mem_ofPred_eq]
    constructor
    · rintro ⟨hp, hle⟩; exact ⟨hp, by rw [hbd _ hp]; exact hle⟩
    · rintro ⟨hp, hle⟩; exact ⟨hp, by rw [← hbd _ hp]; exact hle⟩
  have hval := hasBdryValues_of_continuousOn huc
  have hdat := hasBdryData_of_continuousOn huD huc
  refine ⟨hGE, hLE, ?_, ?_⟩
  · unfold HasBdryValues at hval ⊢; rw [hdata]; exact hval
  · unfold HasBdryData envelopeGraph at hdat ⊢; rw [hdata]; exact hdat

end MongeAmpere.SmoothApproximation

end
