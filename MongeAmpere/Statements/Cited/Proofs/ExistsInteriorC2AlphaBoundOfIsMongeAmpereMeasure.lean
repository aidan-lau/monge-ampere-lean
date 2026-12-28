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
public import MongeAmpere.Defs.HolderNormLE
public import MongeAmpere.Defs.IsMongeAmpereMeasure
public import MongeAmpere.InteriorC2Alpha.Applications.NormalizedDomainRegularity

/-!
# Proof of `MongeAmpere.exists_interior_c2Alpha_bound_of_isMongeAmpereMeasure`

Exports `MongeAmpere.Proofs.exists_interior_c2Alpha_bound_of_isMongeAmpereMeasure`, the proof of the
public theorem `MongeAmpere.exists_interior_c2Alpha_bound_of_isMongeAmpereMeasure`.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Matrix

namespace MongeAmpere.Proofs

/-- Caffarelli's interior `C^{2,γ}` estimate, proved from the `MongeAmpere` library
(`InteriorC2Alpha.interior_C2alpha`: Theorem 2 `exists_hasC2AlphaBound_of_holder_density` after John
normalization for `d ≥ 2`; an elementary comparison argument for `d = 1`; `d = 0` trivial). -/
theorem exists_interior_c2Alpha_bound_of_isMongeAmpereMeasure {d : ℕ} {lam Λ D ϱ : ℝ} {γ K : ℝ≥0}
    (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) (hγ : γ ∈ Ioo (0 : ℝ≥0) 1) (hϱ : 0 < ϱ) :
    ∃ C : ℝ≥0, ∀ (G : Set (EuclideanSpace ℝ (Fin d))) (V F : EuclideanSpace ℝ (Fin d) → ℝ),
      IsOpen G → Convex ℝ G → Metric.ball 0 1 ⊆ G → G ⊆ Metric.ball 0 D →
      StrictConvexOn ℝ G V → ContinuousOn V (closure G) → (∀ x ∈ frontier G, V x = 0) →
      (∀ x ∈ G, lam ≤ F x ∧ F x ≤ Λ) → HolderNormLE 0 γ G F K →
      IsMongeAmpereMeasure G V (volume.withDensity fun x => ENNReal.ofReal (F x)) →
      ContDiffOn ℝ 2 V G ∧
        (∀ x ∈ G, ϱ < Metric.infDist x (frontier G) → ‖iteratedFDeriv ℝ 2 V x‖ ≤ C) ∧
        HolderOnWith C γ (iteratedFDeriv ℝ 2 V)
          {x | x ∈ G ∧ ϱ < Metric.infDist x (frontier G)} :=
  InteriorC2Alpha.interior_C2alpha hlam hlamΛ hγ hϱ

end MongeAmpere.Proofs

end
