/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.Perron.PerronSolution
public import MongeAmpere.Elliptic.Perron.ExteriorSphereBarrier

/-!
# `existsUnique_dirichlet_of_elliptic` from ball solvability

The premises (P1) `PerronComparison` and (P3) `PerronBarrier` of Perron's method are discharged by
`le_of_ellOp_le` and `barrier_of_exterior` (`ellOp` is definitionally `perronOp`). What remains are
(P2) `PerronBallSolvable` (continuous boundary data on balls) and (P2') `PerronInteriorLipschitz`
(interior Lipschitz bound for the full operator).

* `perronComparison_of_hyp`, `perronBarrier_of_hyp`: (P1), (P3) under the hypotheses of the public
  statement.
* `existsUnique_linear_dirichlet_of_ballSolvable`: the statement of
  `existsUnique_dirichlet_of_elliptic` conditional on (P2), (P2').
-/

@[expose] public section

open Set Metric Matrix
open scoped NNReal ContDiff

namespace MongeAmpere.LinearDirichlet.Perron

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- (P1) from the maximum principle. -/
theorem perronComparison_of_hyp (hd : 0 < d) {Ω : Set (E d)}
    {a : (E d) → Matrix (Fin d) (Fin d) ℝ} {b : (E d) → E d} {c : (E d) → ℝ} {lam : ℝ}
    (hΩb : Bornology.IsBounded Ω) (hlam : 0 < lam)
    (hell : ∀ x ∈ Ω, ∀ ξ : Fin d → ℝ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (a x *ᵥ ξ))
    (hc : ∀ x ∈ Ω, c x ≤ 0) (hb : ∃ K : ℝ, ∀ x ∈ Ω, ∀ i, |b x i| ≤ K) :
    PerronComparison Ω a b c := by
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨K, hK⟩ := hb
  intro U hUo hUΩ u v huc hu hvc hv hL hbd
  exact le_of_ellOp_le hUo (hΩb.subset hUΩ) hlam
    (fun x hx => sum_mul_mul_of_dotProduct (hell x (hUΩ hx))) (fun x hx => hK x (hUΩ hx))
    (fun x hx => hc x (hUΩ hx)) huc hu hvc hv hL hbd

/-- (P3) from the exterior-sphere barrier. -/
theorem perronBarrier_of_hyp {Ω : Set (E d)} {a : (E d) → Matrix (Fin d) (Fin d) ℝ}
    {b : (E d) → E d} {c f : (E d) → ℝ} {lam : ℝ} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω)
    (hext : ∀ y ∈ frontier Ω, ∃ z, ∃ R > 0, closedBall z R ∩ closure Ω = {y})
    (hlam : 0 < lam) (hell : ∀ x ∈ Ω, ∀ ξ : Fin d → ℝ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (a x *ᵥ ξ))
    (hc : ∀ x ∈ Ω, c x ≤ 0)
    (hbdd : ∃ K : ℝ, ∀ x ∈ Ω,
      (∀ i j, |a x i j| ≤ K) ∧ (∀ i, |b x i| ≤ K) ∧ |c x| ≤ K ∧ |f x| ≤ K) :
    PerronBarrier Ω a b c :=
  barrier_of_exterior (f := f) hΩo hΩb hext hlam hell hc hbdd

/-- **`existsUnique_linear_dirichlet` conditional on (P2) and (P2')**, in the form of the public
statement. -/
theorem existsUnique_linear_dirichlet_of_ballSolvable (d : ℕ) (hd : 0 < d) (α : ℝ≥0)
    (hα : α ∈ Ioo (0 : ℝ≥0) 1)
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
    (hφ : ContinuousOn φ (frontier Ω))
    (hP2 : PerronBallSolvable α Ω a b c f) (hP2' : PerronInteriorLipschitz α Ω a b c f) :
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
  existsUnique_linear_dirichlet_of_perron d hd α hα Ω a b c f φ lam hΩo hΩc hΩb hext hlam hell hc hbdd ha hb
    hcα hf hφ
    (perronComparison_of_hyp hd hΩb hlam hell hc
      (by obtain ⟨K, hK⟩ := hbdd; exact ⟨K, fun x hx => (hK x hx).2.1⟩))
    hP2 hP2' (perronBarrier_of_hyp hΩo hΩb hext hlam hell hc hbdd)

end MongeAmpere.LinearDirichlet.Perron

end
