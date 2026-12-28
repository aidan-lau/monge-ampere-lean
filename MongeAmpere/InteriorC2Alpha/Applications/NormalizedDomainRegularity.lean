/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.InteriorC2Alpha.Applications.NormalizedDomainEstimate
public import MongeAmpere.InteriorC2Alpha.Applications.OneDimensional
public import MongeAmpere.InteriorC2Alpha.Applications.EstimateOfPointwise

/-!
# Caffarelli's interior `C^{2,γ}` estimate

`InteriorC2Alpha.interior_C2alpha`: the statement of
`exists_interior_c2Alpha_bound_of_isMongeAmpereMeasure`, by cases on the dimension: `d = 0`
(`interior_zero`), `d = 1` (`core_one`), `d ≥ 2` (`core`, from the library's Theorem 2), packaged by
`of_core`.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Matrix

namespace MongeAmpere.InteriorC2Alpha

theorem interior_C2alpha {d : ℕ} {lam Λ D ϱ : ℝ} {γ K : ℝ≥0}
    (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) (hγ : γ ∈ Ioo (0 : ℝ≥0) 1) (hϱ : 0 < ϱ) :
    ∃ C : ℝ≥0, ∀ (G : Set (EuclideanSpace ℝ (Fin d))) (V F : EuclideanSpace ℝ (Fin d) → ℝ),
      IsOpen G → Convex ℝ G → Metric.ball 0 1 ⊆ G → G ⊆ Metric.ball 0 D →
      StrictConvexOn ℝ G V → ContinuousOn V (closure G) → (∀ x ∈ frontier G, V x = 0) →
      (∀ x ∈ G, lam ≤ F x ∧ F x ≤ Λ) → HolderNormLE 0 γ G F K →
      IsMongeAmpereMeasure G V (volume.withDensity fun x => ENNReal.ofReal (F x)) →
      ContDiffOn ℝ 2 V G ∧
        (∀ x ∈ G, ϱ < Metric.infDist x (frontier G) → ‖iteratedFDeriv ℝ 2 V x‖ ≤ C) ∧
        HolderOnWith C γ (iteratedFDeriv ℝ 2 V)
          {x | x ∈ G ∧ ϱ < Metric.infDist x (frontier G)} := by
  rcases Nat.lt_or_ge d 2 with hd | hd
  · interval_cases d
    · exact interior_zero
    · exact of_core hϱ fun ϱ' hϱ' => core_one hlam hlamΛ hγ ϱ' hϱ'
  · have : NeZero d := ⟨by omega⟩
    exact of_core hϱ fun ϱ' hϱ' => core hd hlam hlamΛ hγ hϱ'

end MongeAmpere.InteriorC2Alpha

end
