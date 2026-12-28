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
public import MongeAmpere.Defs.HolderNormLE
public import MongeAmpere.Defs.IsMongeAmpereMeasure
public import MongeAmpere.Statements.Cited.Proofs.ExistsInteriorC2AlphaBoundOfIsMongeAmpereMeasure

/-!
# Caffarelli's interior `C^{2,γ}` estimate

L. A. Caffarelli, *Interior W^{2,p} estimates for solutions of the Monge–Ampère equation*, interior
`C^{2,α}` estimate. Proved in this library: the proof is
`MongeAmpere.Proofs.exists_interior_c2Alpha_bound_of_isMongeAmpereMeasure`, in
`Statements/Cited/Proofs/ExistsInteriorC2AlphaBoundOfIsMongeAmpereMeasure.lean`.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Matrix

namespace MongeAmpere

/-- Caffarelli's interior `C^{2,γ}` estimate: let `G`
be a `D`-normalized bounded open convex set (`B_1 ⊆ G ⊆ B_D`) and `V ∈ C(Ḡ)` a strictly convex
Aleksandrov solution of `det D²V = F` in `G`, `V = 0` on `∂G`, with `λ ≤ F ≤ Λ` and
`‖F‖_{C^γ(G)} ≤ K`. Then `V ∈ C²(G)` and, on `G_ϱ = {x ∈ G : dist(x, ∂G) > ϱ}`,
`‖D²V‖_{L^∞(G_ϱ)} ≤ C` and `[D²V]_{C^γ(G_ϱ)} ≤ C` with `C = C(d, λ, Λ, γ, D, ϱ, K)`. -/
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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.exists_interior_c2Alpha_bound_of_isMongeAmpereMeasure hlam hlamΛ hγ hϱ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere

end
-- FROZEN_ANCHOR_SUFFIX_END
