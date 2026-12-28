/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.StrictConvexity.DetHessianGE
public import MongeAmpere.Statements.StrictConvexity.DetHessianLE
public import MongeAmpere.Statements.InteriorW2p.HasW2qBound
public import MongeAmpere.Statements.Classical.NullMeasurableSetImageAndVolumeImageLeOfLipschitzWith
public import MongeAmpere.Statements.Classical.ExistsUniqueSmoothDirichlet
public import MongeAmpere.Statements.Classical.ExistsAbsMulNormHessianLe
public import MongeAmpere.Statements.Classical.ExistsHolderHessianOfConcaveElliptic
public import MongeAmpere.Statements.Classical.ExistsUniqueAlexandrovDirichlet
public import MongeAmpere.Statements.Classical.ExistsHasC2AlphaBoundOfNondivergence
import MongeAmpere.W2p.OpeningToSobolev

/-!
# Proof of `MongeAmpere.exists_hasW2qBound_of_detHessian_near_one`

Proof of the public statement `MongeAmpere.exists_hasW2qBound_of_detHessian_near_one` (stated in
`MongeAmpere/Statements/InteriorW2p/ExistsHasW2qBoundOfDetHessianNearOne.lean`), given here in namespace
`MongeAmpere`. The public module imports this one and re-exports the theorem.
-/

public section

namespace MongeAmpere


open Topology Set

theorem Proofs.exists_hasW2qBound_of_detHessian_near_one {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : 1 < q) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → ∃ C : ℝ,
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ),
        IsOpen Ω → Convex ℝ Ω → Metric.ball 0 1 ⊆ Ω → Ω ⊆ Metric.ball 0 n →
        ContinuousOn u (closure Ω) → ConvexOn ℝ Ω u → (∀ x ∈ frontier Ω, u x = 0) →
        ε ≤ ε₀ → DetHessianGE Ω u (1 - ε) → DetHessianLE Ω u (1 + ε) →
        HasW2qBound {x ∈ Ω | ρ < Metric.infDist x (frontier Ω)} u q C :=
  exists_hasW2qBound_of_detHessian_near_one_of_inputs
    MongeAmpere.nullMeasurableSet_image_and_volume_image_le_of_lipschitzWith
    MongeAmpere.existsUnique_smooth_dirichlet
    MongeAmpere.exists_abs_mul_norm_hessian_le
    MongeAmpere.exists_holder_hessian_of_concave_elliptic
    MongeAmpere.existsUnique_alexandrov_dirichlet
    MongeAmpere.exists_hasC2AlphaBound_of_nondivergence
    hn
    hq

end MongeAmpere
