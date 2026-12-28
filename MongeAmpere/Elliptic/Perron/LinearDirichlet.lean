/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.Perron.DirichletOfBallSolvable
public import MongeAmpere.Elliptic.Perron.ContinuousBallDirichlet

/-!
# `existsUnique_dirichlet_of_elliptic`, unconditional

Perron's method (`Perron.existsUnique_linear_dirichlet_of_ballSolvable`) with its two remaining
premises discharged:
(P2) `perronBallSolvable_of_hyp` and (P2') `perronInteriorLipschitz_of_hyp`, both from the interior
Schauder estimate for the full operator (`exists_interior_ball`).
-/

@[expose] public section

open MeasureTheory Set Filter Metric Matrix
open scoped NNReal ENNReal Topology ContDiff Pointwise

namespace MongeAmpere.LinearDirichlet

/-- **`existsUnique_linear_dirichlet`** ([GT, Thm 6.13]), in the form of the public statement. -/
theorem existsUnique_linear_dirichlet (d : ℕ) (hd : 0 < d) (α : ℝ≥0) (hα : α ∈ Ioo (0 : ℝ≥0) 1)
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
  have H : BallHyp α Ω a b c f lam := ⟨hd, hα, hΩo, hlam, hell, hc, hbdd, ha, hb, hcα, hf⟩
  Perron.existsUnique_linear_dirichlet_of_ballSolvable d hd α hα Ω a b c f φ lam hΩo hΩc hΩb hext hlam hell hc
    hbdd ha hb hcα hf hφ (perronBallSolvable_of_hyp H) (perronInteriorLipschitz_of_hyp H)

end MongeAmpere.LinearDirichlet

end
