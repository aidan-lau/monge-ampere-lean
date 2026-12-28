/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.Convex.Function
public import MongeAmpere.Statements.InteriorC1Alpha.IsAlexandrovMeasure
public import MongeAmpere.Dirichlet.Alexandrov.ExistsUnique

/-!
# Alexandrov solutions of the Dirichlet problem ((F8c))

Proved in this library: the classical result (F8c) (`w2p:F:alexandrov`) ([DPF, Theorem 2.9 and the
uniqueness before Theorem 2.8]).
-/

public section

namespace MongeAmpere

open Set MeasureTheory

/-- (F8c) (`w2p:F:alexandrov`): let `n ≥ 1` and `U` a bounded convex domain. There is a unique
convex `w ∈ C(closure U)` with `MA_w(E) = |E|` for all Borel `E ⊆ U` and `w = 0` on `∂U` (unique
as a function on `closure U`). `MA_w(E) = |∂w(E)|` with `∂w` relative to `U`
(`MongeAmpere.IsAlexandrovMeasure`); the Alexandrov measure `volume.restrict U` gives `|E|` on
Borel `E ⊆ U`. -/
theorem existsUnique_alexandrov_dirichlet {n : ℕ} [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_conv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U) :
    ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn w (closure U) ∧ ConvexOn ℝ U w ∧
      MongeAmpere.IsAlexandrovMeasure U w (volume.restrict U) ∧ (∀ x ∈ frontier U, w x = 0) ∧
      ∀ w' : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn w' (closure U) → ConvexOn ℝ U w' →
        MongeAmpere.IsAlexandrovMeasure U w' (volume.restrict U) → (∀ x ∈ frontier U, w' x = 0) →
        EqOn w' w (closure U) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.existsUnique_alexandrov_dirichlet hU_open hU_ne hU_conv hU_bdd
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere

end
-- FROZEN_ANCHOR_SUFFIX_END
