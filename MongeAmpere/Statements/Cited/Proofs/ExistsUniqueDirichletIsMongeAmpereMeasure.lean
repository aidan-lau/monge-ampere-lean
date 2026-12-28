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
public import MongeAmpere.Defs.IsMongeAmpereMeasure
public import MongeAmpere.Dirichlet.Alexandrov.General.FiniteMeasureDirichlet

/-!
# Proof of `MongeAmpere.existsUnique_dirichlet_isMongeAmpereMeasure`

Exports `MongeAmpere.Proofs.existsUnique_dirichlet_isMongeAmpereMeasure`, the proof of the public
theorem `MongeAmpere.existsUnique_dirichlet_isMongeAmpereMeasure`. It follows from
`AlexandrovDirichlet.dirichlet_existsUnique`: existence by discrete approximation and compactness
(Alexandrov's construction, with weights `μ(P_j)`), uniqueness by the comparison principle for
general `μ` (`Dirichlet/Alexandrov/General/FiniteMeasureComparison.lean`).
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Matrix

namespace MongeAmpere.Proofs

/-- Figalli, Theorem 2.13. Existence and uniqueness for the Dirichlet problem in the
Aleksandrov sense, proved in `AlexandrovDirichlet.dirichlet_existsUnique`. -/
theorem existsUnique_dirichlet_isMongeAmpereMeasure {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_convex : Convex ℝ Ω)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (hμ : μ Ω < ⊤)
    (ℓ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    (∃ u : EuclideanSpace ℝ (Fin d) → ℝ, ConvexOn ℝ Ω u ∧ ContinuousOn u (closure Ω) ∧
      IsMongeAmpereMeasure Ω u μ ∧ ∀ x ∈ frontier Ω, u x = ℓ x) ∧
    ∀ u v : EuclideanSpace ℝ (Fin d) → ℝ,
      ConvexOn ℝ Ω u → ContinuousOn u (closure Ω) → IsMongeAmpereMeasure Ω u μ →
      (∀ x ∈ frontier Ω, u x = ℓ x) →
      ConvexOn ℝ Ω v → ContinuousOn v (closure Ω) → IsMongeAmpereMeasure Ω v μ →
      (∀ x ∈ frontier Ω, v x = ℓ x) →
      EqOn u v (closure Ω) :=
  AlexandrovDirichlet.dirichlet_existsUnique hd hΩ_open hΩ_bdd hΩ_convex μ hμ ℓ

end MongeAmpere.Proofs

end
