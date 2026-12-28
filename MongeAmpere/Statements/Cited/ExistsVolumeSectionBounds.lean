/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.WithDensity
public import MongeAmpere.Defs.MongeAmpereSection
public import MongeAmpere.Defs.HessianMatrix
public import MongeAmpere.Statements.Cited.Proofs.ExistsVolumeSectionBounds

/-!
# Volume of sections

A. Figalli, *The Monge–Ampère Equation and Its Applications*, Lemma 4.6.
Proved in this library: the proof is `MongeAmpere.Proofs.exists_volume_section_bounds`, in
`Statements/Cited/Proofs/ExistsVolumeSectionBounds.lean`.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Matrix

namespace MongeAmpere

/-- Figalli, Lemma 4.6. Volume of sections: there are `c, C > 0` depending only on
`d, λ, Λ` such that for a convex `V ∈ C²(G)` with `λ ≤ det D²V ≤ Λ` in an open convex `G` and a
section `S_t(V, x) ⋐ G`, `c t^{d/2} ≤ |S_t(V, x)| ≤ C t^{d/2}`. -/
theorem exists_volume_section_bounds {d : ℕ} {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (G : Set (EuclideanSpace ℝ (Fin d))) (V : EuclideanSpace ℝ (Fin d) → ℝ)
        (x : EuclideanSpace ℝ (Fin d)) (t : ℝ),
        IsOpen G → Convex ℝ G → ConvexOn ℝ G V → ContDiffOn ℝ 2 V G →
        (∀ y ∈ G, lam ≤ (hessianMatrix V y).det ∧ (hessianMatrix V y).det ≤ Λ) →
        x ∈ G → 0 < t → Bornology.IsBounded (mongeAmpereSection G V x t) →
        closure (mongeAmpereSection G V x t) ⊆ G →
        c * t ^ ((d : ℝ) / 2) ≤ (volume (mongeAmpereSection G V x t)).toReal ∧
          (volume (mongeAmpereSection G V x t)).toReal ≤ C * t ^ ((d : ℝ) / 2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.exists_volume_section_bounds hlam hlamΛ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere

end
-- FROZEN_ANCHOR_SUFFIX_END
