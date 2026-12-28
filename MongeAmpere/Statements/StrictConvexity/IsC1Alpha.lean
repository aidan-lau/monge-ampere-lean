/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Functions of class `C^{1,α}`

Definition used in the public statements: `F ∈ C^{1,α}(ℝⁿ)` of §1.6.
-/

@[expose] public section

namespace MongeAmpere

open Topology

/-- §1.6: `F ∈ C^{1,α}(ℝⁿ)`: `F` is `C¹` and its derivative is `α`-Hölder on bounded sets. -/
def IsC1Alpha {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ) : Prop :=
  ContDiff ℝ 1 F ∧ ∀ r : ℝ, ∃ C : ℝ, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
    ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      ‖fderiv ℝ F x - fderiv ℝ F z‖ ≤ C * dist x z ^ α

end MongeAmpere

end
