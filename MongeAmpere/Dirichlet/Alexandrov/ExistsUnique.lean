/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorC1Alpha.IsAlexandrovMeasure
import MongeAmpere.Dirichlet.Alexandrov.Existence
import MongeAmpere.Dirichlet.Alexandrov.General.FiniteMeasureComparison

/-!
# Proof of `MongeAmpere.existsUnique_alexandrov_dirichlet`

This module proves the public statement `MongeAmpere.existsUnique_alexandrov_dirichlet`
(stated in `MongeAmpere.Statements.Classical.ExistsUniqueAlexandrovDirichlet`),
in namespace `MongeAmpere`.
It does not import the statement module.
-/


public section

namespace MongeAmpere

open Set MeasureTheory

/-- (F8c): existence (discrete approximation, Arzelà–Ascoli, weak continuity of Alexandrov
measures) and uniqueness (comparison with `λ w' - δ`) of the Alexandrov solution of
`MA_w = |·|` in `U`, `w = 0` on `∂U`. -/
theorem Proofs.existsUnique_alexandrov_dirichlet {n : ℕ} [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_conv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U) :
    ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn w (closure U) ∧ ConvexOn ℝ U w ∧
      MongeAmpere.IsAlexandrovMeasure U w (volume.restrict U) ∧ (∀ x ∈ frontier U, w x = 0) ∧
      ∀ w' : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn w' (closure U) → ConvexOn ℝ U w' →
        MongeAmpere.IsAlexandrovMeasure U w' (volume.restrict U) → (∀ x ∈ frontier U, w' x = 0) →
        EqOn w' w (closure U) := by
  obtain ⟨w, hwc, hw, hwA, hwf⟩ := exists_alexandrov_solution hU_open hU_ne hU_conv hU_bdd
  exact ⟨w, hwc, hw, hwA, hwf, fun w' hw'c hw' hw'A hw'f ↦
    AlexandrovDirichlet.eqOn_of_isAlexandrovMeasure hU_open hU_bdd hU_bdd.measure_lt_top.ne
      hwc hw hwA hwf hw'c hw' hw'A hw'f⟩

end MongeAmpere
