/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import MongeAmpere.Defs.IsLocallyHolderOn
public import MongeAmpere.Defs.HessianMatrix
public import MongeAmpere.Elliptic.Perron.LinearDirichlet

/-!
# Proof of `MongeAmpere.existsUnique_dirichlet_of_elliptic`

Exports `MongeAmpere.Proofs.existsUnique_dirichlet_of_elliptic`, the proof of the public theorem
`MongeAmpere.existsUnique_dirichlet_of_elliptic`.
-/

public section

open MeasureTheory Set Filter Metric Matrix
open scoped NNReal ENNReal Topology ContDiff Pointwise

namespace MongeAmpere.Proofs

/-- Gilbarg–Trudinger, Theorem 6.13 (Dirichlet problem with Hölder coefficients): in a bounded
domain with an exterior sphere at every boundary point, for `L = a^{ij}D_{ij} + b^iD_i + c` strictly
elliptic with `c ≤ 0`, `f` and the coefficients bounded and in `C^α(Ω)`, and `φ ∈ C(∂Ω)`, the
problem `Lu = f` in `Ω`, `u = φ` on `∂Ω` has a solution `u ∈ C⁰(Ω̄) ∩ C^{2,α}(Ω)`, unique in that
class. Proved by Perron's method (`LinearDirichlet.existsUnique_linear_dirichlet`): maximum
principle, exterior-sphere barriers
and the Dirichlet problem on balls (method of continuity), Perron's method, and the interior
Schauder estimate for the full operator with the ball problem for continuous data. -/
theorem existsUnique_dirichlet_of_elliptic (d : ℕ) (hd : 0 < d) (α : ℝ≥0) (hα : α ∈ Ioo (0 : ℝ≥0) 1)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c f φ : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ)
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω)
    (hext : ∀ y ∈ frontier Ω, ∃ z, ∃ R > 0, closedBall z R ∩ closure Ω = {y})
    (hlam : 0 < lam) (hell : ∀ x ∈ Ω, ∀ ξ : Fin d → ℝ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (a x *ᵥ ξ))
    (hc : ∀ x ∈ Ω, c x ≤ 0)
    (hbdd : ∃ K : ℝ, ∀ x ∈ Ω,
      (∀ i j, |a x i j| ≤ K) ∧ (∀ i, |b x i| ≤ K) ∧ |c x| ≤ K ∧ |f x| ≤ K)
    (ha : ∀ i j, IsLocallyHolderOn α Ω (fun x => a x i j))
    (hb : ∀ i, IsLocallyHolderOn α Ω (fun x => b x i))
    (hcα : IsLocallyHolderOn α Ω c) (hf : IsLocallyHolderOn α Ω f)
    (hφ : ContinuousOn φ (frontier Ω)) :
    ∃ u : EuclideanSpace ℝ (Fin d) → ℝ,
      (ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 2 u Ω ∧
        IsLocallyHolderOn α Ω (iteratedFDeriv ℝ 2 u) ∧
        (∀ x ∈ Ω, ∑ i, ∑ j, a x i j * hessianMatrix u x i j +
          ∑ i, b x i * fderiv ℝ u x (EuclideanSpace.single i 1) + c x * u x = f x) ∧
        ∀ x ∈ frontier Ω, u x = φ x) ∧
      ∀ w : EuclideanSpace ℝ (Fin d) → ℝ,
        ContinuousOn w (closure Ω) → ContDiffOn ℝ 2 w Ω →
        IsLocallyHolderOn α Ω (iteratedFDeriv ℝ 2 w) →
        (∀ x ∈ Ω, ∑ i, ∑ j, a x i j * hessianMatrix w x i j +
          ∑ i, b x i * fderiv ℝ w x (EuclideanSpace.single i 1) + c x * w x = f x) →
        (∀ x ∈ frontier Ω, w x = φ x) → EqOn w u (closure Ω) :=
  LinearDirichlet.existsUnique_linear_dirichlet d hd α hα Ω a b c f φ lam hΩo hΩc hΩb hext hlam hell hc hbdd ha hb hcα
    hf hφ

end MongeAmpere.Proofs

end
