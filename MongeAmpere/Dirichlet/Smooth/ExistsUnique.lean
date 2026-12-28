/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorW2p.IsSmoothUniformlyConvexDomain
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.Module.Determinant
import MongeAmpere.Dirichlet.Smooth.ExistsUniqueOfRegularity
import MongeAmpere.Dirichlet.Smooth.BoundaryRegularity.SmoothExtension

/-!
# Proof of (F7): existence and uniqueness of smooth solutions of the Dirichlet problem

Proof of the public statement `MongeAmpere.existsUnique_smooth_dirichlet`
(`MongeAmpere/Statements/Classical/ExistsUniqueSmoothDirichlet.lean`), stated here in namespace
`MongeAmpere`. This module does not import the public statement.
-/

public section

namespace MongeAmpere

open Set
open scoped ContDiff

/-- (F7) (`w2p:F:cns`): existence and uniqueness of a convex `w ∈ C^∞(closure U)` with
`det D²w = Λ` in `U` and `w = g` on `∂U`. The continuity method
(`Dirichlet/Smooth/ExistsUniqueOfRegularity.lean`) with regularity up to the boundary
(`exists_contDiffOn_extension_of_solution`,
`Dirichlet/Smooth/BoundaryRegularity/SmoothExtension.lean`). -/
theorem Proofs.existsUnique_smooth_dirichlet {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : MongeAmpere.IsSmoothUniformlyConvexDomain U) {Λ : ℝ} (hΛ : 0 < Λ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w (closure U) ∧
      ConvexOn ℝ (closure U) w ∧ (∀ x ∈ U, (fderiv ℝ (gradient w) x).det = Λ) ∧
      (∀ x ∈ frontier U, w x = g x) ∧
      ∀ w' : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w' (closure U) →
        ConvexOn ℝ (closure U) w' → (∀ x ∈ U, (fderiv ℝ (gradient w') x).det = Λ) →
        (∀ x ∈ frontier U, w' x = g x) → EqOn w' w (closure U) :=
  existsUnique_smooth_dirichlet_of_regularity
    (fun {_} hU {_} hS hUS {_} hf hfpos {_} hg {_} {_ _} hα₀ hα₁ hvc hv hconv hdet hbd m =>
      exists_contDiffOn_extension_of_solution hU hS hUS hf hfpos hg hα₀ hα₁ hvc hv hconv hdet
        hbd m) hU hΛ hg

end MongeAmpere

end
