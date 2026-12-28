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
public import MongeAmpere.Statements.Cited.Proofs.ExistsHarnackLinearizedMongeAmpere

/-!
# The Caffarelli–Gutiérrez Harnack inequality

L. A. Caffarelli and C. E. Gutiérrez, *Properties of the solutions of the linearized Monge–Ampère
equation*, Theorem 5. Proved in this library: the proof is
`MongeAmpere.Proofs.exists_harnack_linearized_mongeAmpere`, in
`Statements/Cited/Proofs/ExistsHarnackLinearizedMongeAmpere.lean`.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Matrix

namespace MongeAmpere

/-- Caffarelli–Gutiérrez, Theorem 5. Caffarelli–Gutiérrez interior Harnack inequality for the
linearized Monge–Ampère operator, determinant-bounded local form: there is `C ≥ 1`, depending only
on `d, λ₁, Λ₁`, such that for a bounded open convex `Ω₀`, a convex `u ∈ C²(Ω₀)` with
`λ₁ ≤ det D²u ≤ Λ₁`, a section with `closure S_{2h}(u, x₀) ⊆ Ω₀` and `v ≥ 0` solving
`cof(D²u) : D²v = 0` in `S_{2h}(u, x₀)`, `sup_{S_h} v ≤ C inf_{S_h} v`. Stated for `v ∈ C²`
instead of `v ∈ W^{2,d}_loc`. -/
theorem exists_harnack_linearized_mongeAmpere {d : ℕ} (hd : 2 ≤ d) {lam₁ Λ₁ : ℝ} (hlam₁ : 0 < lam₁)
    (hlamΛ₁ : lam₁ ≤ Λ₁) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (Ω₀ : Set (EuclideanSpace ℝ (Fin d))) (u v : EuclideanSpace ℝ (Fin d) → ℝ)
        (x₀ : EuclideanSpace ℝ (Fin d)) (h : ℝ),
        IsOpen Ω₀ → Bornology.IsBounded Ω₀ → Convex ℝ Ω₀ →
        ConvexOn ℝ Ω₀ u → ContDiffOn ℝ 2 u Ω₀ →
        (∀ y ∈ Ω₀, lam₁ ≤ (hessianMatrix u y).det ∧ (hessianMatrix u y).det ≤ Λ₁) →
        x₀ ∈ Ω₀ → 0 < h → closure (mongeAmpereSection Ω₀ u x₀ (2 * h)) ⊆ Ω₀ →
        ContDiffOn ℝ 2 v (mongeAmpereSection Ω₀ u x₀ (2 * h)) →
        (∀ y ∈ mongeAmpereSection Ω₀ u x₀ (2 * h), 0 ≤ v y) →
        (∀ y ∈ mongeAmpereSection Ω₀ u x₀ (2 * h),
          ∑ i, ∑ j, (hessianMatrix u y).adjugateᵀ i j * hessianMatrix v y i j = 0) →
        ∀ y ∈ mongeAmpereSection Ω₀ u x₀ h, ∀ z ∈ mongeAmpereSection Ω₀ u x₀ h,
          v y ≤ C * v z :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.exists_harnack_linearized_mongeAmpere hd hlam₁ hlamΛ₁
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere

end
-- FROZEN_ANCHOR_SUFFIX_END
