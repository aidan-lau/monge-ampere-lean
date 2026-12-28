/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.StrictConvexity.DetHessianGE
public import MongeAmpere.Statements.StrictConvexity.DetHessianLE
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Standing data of Sections 2–3: the model solution and the hypothesis `(H_ε)`

Predicates for Sections 2–3:

* `IsModelSolution Ω w`: `w` has the properties of `w_Ω` from Lemma M (`w2p:lem:model`):
  `w ∈ C(closure Ω) ∩ C³(Ω)`, convex, `det D²w = 1` in `Ω` classically, `w = 0` on `∂Ω`.
* `HasModelHessianBound CP Ω w`: the interior Hessian bound of Lemma M,
  `‖D²w(x)‖ ≤ C_P(ρ)` for `x ∈ Ω_ρ`, `ρ > 0`.
* `IsNearUnitSolution ε Ω u`: Definition 0.5 (`w2p:def:H`), the standing hypothesis `(H_ε)`.

`MongeAmpere.exists_model_solution` produces, for every normalized `Ω`, a `w` with both
`IsModelSolution Ω w` and `HasModelHessianBound CP Ω w` for a `C_P` fixed before `Ω`. The lemmas
built on these predicates are stated for every such `w`; by Lemma 4(c)
(`eqOn_model_of_det_eq_one` in `W2p/ContactSet/ModelComparison.lean`) there is only one on
`closure Ω`.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric

variable {n : ℕ}

/-- The defining properties of the model solution `w = w_Ω` of Lemma M (`w2p:lem:model`): `w` is
continuous on `closure Ω`, `C³` on `Ω`, convex on `closure Ω`, `det D²w = 1` in `Ω` classically,
and `w = 0` on `∂Ω`. -/
def IsModelSolution (Ω : Set (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ) :
    Prop :=
  ContinuousOn w (closure Ω) ∧ ContDiffOn ℝ 3 w Ω ∧ ConvexOn ℝ (closure Ω) w ∧
    (∀ x ∈ Ω, (fderiv ℝ (gradient w) x).det = 1) ∧ ∀ x ∈ frontier Ω, w x = 0

/-- The interior Hessian bound of Lemma M (`w2p:lem:model`): `‖D²w(x)‖ ≤ C_P(ρ)` for every
`ρ > 0` and `x ∈ Ω_ρ = {x ∈ Ω | dist(x, ∂Ω) > ρ}`. -/
def HasModelHessianBound (CP : ℝ → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ x ∈ {x ∈ Ω | ρ < infDist x (frontier Ω)},
    ‖fderiv ℝ (gradient w) x‖ ≤ CP ρ

/-- Definition 0.5 (`w2p:def:H`): `(Ω, u)` satisfies `(H_ε)` if `n ≥ 2`, `0 < ε ≤ 1/2`, `Ω` is a
normalized domain (`Ω` open convex, `B₁ ⊆ Ω ⊆ Bₙ`), `u ∈ C(closure Ω)` is convex on `Ω`, `u = 0`
on `∂Ω`, and `1 - ε ≤ det D²u ≤ 1 + ε` in `Ω` in the viscosity sense (Definition 0.3 with
constant right-hand sides, i.e. (V1), (V2) of the 1990 `def:viscosity`). -/
def IsNearUnitSolution (ε : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    Prop :=
  2 ≤ n ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧ IsOpen Ω ∧ Convex ℝ Ω ∧ ball 0 1 ⊆ Ω ∧ Ω ⊆ ball 0 n ∧
    ContinuousOn u (closure Ω) ∧ ConvexOn ℝ Ω u ∧ (∀ x ∈ frontier Ω, u x = 0) ∧
    DetHessianGE Ω u (1 - ε) ∧ DetHessianLE Ω u (1 + ε)

end MongeAmpere

end
