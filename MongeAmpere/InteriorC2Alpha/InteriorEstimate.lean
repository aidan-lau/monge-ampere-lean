/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorW2p.DetHessianGEFun
public import MongeAmpere.Statements.InteriorW2p.DetHessianLEFun
public import MongeAmpere.Statements.InteriorW2p.HasC2AlphaBound
public import MongeAmpere.Statements.Classical.ExistsUniqueSmoothDirichlet
public import MongeAmpere.Statements.Classical.ExistsAbsMulNormHessianLe
public import MongeAmpere.Statements.Classical.ExistsHolderHessianOfConcaveElliptic
public import MongeAmpere.Statements.Classical.ExistsUniqueAlexandrovDirichlet
public import MongeAmpere.Statements.Classical.ExistsHasC2AlphaBoundOfNondivergence
import MongeAmpere.InteriorC2Alpha.Assembly

/-!
# Proof of `MongeAmpere.exists_hasC2AlphaBound_of_holder_density`

Proof of the public statement `MongeAmpere.exists_hasC2AlphaBound_of_holder_density` (stated in
`MongeAmpere/Statements/InteriorW2p/ExistsHasC2AlphaBoundOfHolderDensity.lean`), given here in namespace
`MongeAmpere`. The public module imports this one and re-exports the theorem.
-/

public section

namespace MongeAmpere


open Topology Set

theorem Proofs.exists_hasC2AlphaBound_of_holder_density {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1)
    {lam₁ lam₂ F ρ : ℝ} (hlam₁ : 0 < lam₁) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1 / 2) :
    ∃ C : ℝ, ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) (f u : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen Ω → Convex ℝ Ω → Metric.ball 0 1 ⊆ Ω → Ω ⊆ Metric.ball 0 n →
      ContinuousOn f (closure Ω) → (∀ x ∈ closure Ω, lam₁ ≤ f x ∧ f x ≤ lam₂) →
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |f x - f y| ≤ F * dist x y ^ α) →
      ContinuousOn u (closure Ω) → ConvexOn ℝ Ω u →
      DetHessianGEFun Ω u f → DetHessianLEFun Ω u f → (∀ x ∈ frontier Ω, u x = 0) →
      HasC2AlphaBound {x ∈ Ω | ρ < Metric.infDist x (frontier Ω)} u α C :=
  exists_hasC2AlphaBound_of_inputs
    MongeAmpere.existsUnique_smooth_dirichlet
    MongeAmpere.exists_abs_mul_norm_hessian_le
    MongeAmpere.exists_holder_hessian_of_concave_elliptic
    MongeAmpere.existsUnique_alexandrov_dirichlet
    MongeAmpere.exists_hasC2AlphaBound_of_nondivergence
    hn
    hα₀
    hα₁
    hlam₁
    hρ₀
    hρ₁

end MongeAmpere
