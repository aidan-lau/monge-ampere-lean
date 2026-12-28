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

/-- The section doubling property (P1) (`srp:p1`): the Monge–Ampère mass of a section compactly
contained in `D` is at most `A` times the mass of its half-size contraction about the centroid. -/
@[expose] def HasSectionDoubling (D : Set (Space n)) (u : Space n → ℝ)
    (A : ℝ) : Prop :=
  1 ≤ A ∧ ∀ (ℓ : Space n →ᵃ[ℝ] ℝ),
    let s := {x ∈ D | u x < ℓ x}
    s.Nonempty → IsCompact (closure s) → closure s ⊆ D →
      volume (subgradientImage D u s) ≤
        ENNReal.ofReal A * volume (subgradientImage D u (centroidContraction s (1 / 2)))

end MongeAmpere
