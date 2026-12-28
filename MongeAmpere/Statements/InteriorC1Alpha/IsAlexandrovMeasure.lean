/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.C1Alpha.SectionDefs
public import MongeAmpere.Statements.InteriorC1Alpha.SubgradientImage

public section

namespace MongeAmpere

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

variable {n : ℕ}

/-- `μ` is the Monge–Ampère measure of `u` in `D` (`srp:setup.measureFormula`): `μ E` is the volume
of the subgradient image of `E`. -/
@[expose] def IsAlexandrovMeasure (D : Set (Space n)) (u : Space n → ℝ)
    (μ : Measure (Space n)) : Prop :=
  ∀ E : Set (Space n), MeasurableSet E →
    μ E = volume (subgradientImage D u E)

end MongeAmpere
