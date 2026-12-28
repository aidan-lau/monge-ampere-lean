/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Order.Filter.Basic
public import MongeAmpere.Statements.InteriorW2p.DetHessianGEFun
public import MongeAmpere.Statements.InteriorW2p.DetHessianLEFun
public import MongeAmpere.Statements.InteriorW2p.HasW2qBound
public import MongeAmpere.Statements.Classical.NullMeasurableSetImageAndVolumeImageLeOfLipschitzWith
public import MongeAmpere.Statements.Classical.ExistsUniqueSmoothDirichlet
public import MongeAmpere.Statements.Classical.ExistsAbsMulNormHessianLe
public import MongeAmpere.Statements.Classical.ExistsHolderHessianOfConcaveElliptic
public import MongeAmpere.Statements.Classical.ExistsUniqueAlexandrovDirichlet
public import MongeAmpere.Statements.Classical.ExistsHasC2AlphaBoundOfNondivergence
import MongeAmpere.W2p.ContinuousDensityAssembly

/-!
# Proof of `MongeAmpere.exists_hasW2qBound_of_continuous_density`

Proof of the public statement `MongeAmpere.exists_hasW2qBound_of_continuous_density` (stated in
`MongeAmpere/Statements/InteriorW2p/ExistsHasW2qBoundOfContinuousDensity.lean`), given here in namespace
`MongeAmpere`. The public module imports this one and re-exports the theorem.
-/

public section

namespace MongeAmpere


open Topology Set Filter

theorem Proofs.exists_hasW2qBound_of_continuous_density {n : ℕ} (hn : 2 ≤ n) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) {ω : ℝ → ℝ} (hω_mono : MonotoneOn ω (Ici 0))
    (hω_lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) {q ρ : ℝ} (hq : 1 < q) (hρ₀ : 0 < ρ)
    (hρ₁ : ρ ≤ 1 / 2) :
    ∃ C : ℝ, ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) (f u : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen Ω → Convex ℝ Ω → Metric.ball 0 1 ⊆ Ω → Ω ⊆ Metric.ball 0 n →
      ContinuousOn f (closure Ω) → (∀ x ∈ closure Ω, lam₁ ≤ f x ∧ f x ≤ lam₂) →
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |f x - f y| ≤ ω (dist x y)) →
      ContinuousOn u (closure Ω) → ConvexOn ℝ Ω u →
      DetHessianGEFun Ω u f → DetHessianLEFun Ω u f → (∀ x ∈ frontier Ω, u x = 0) →
      HasW2qBound {x ∈ Ω | ρ < Metric.infDist x (frontier Ω)} u q C :=
  exists_hasW2qBound_of_continuous_of_inputs
    MongeAmpere.nullMeasurableSet_image_and_volume_image_le_of_lipschitzWith
    MongeAmpere.existsUnique_smooth_dirichlet
    MongeAmpere.exists_abs_mul_norm_hessian_le
    MongeAmpere.exists_holder_hessian_of_concave_elliptic
    MongeAmpere.existsUnique_alexandrov_dirichlet
    MongeAmpere.exists_hasC2AlphaBound_of_nondivergence
    hn
    hlam₁
    hω_mono
    hω_lim
    hq
    hρ₀
    hρ₁

end MongeAmpere
