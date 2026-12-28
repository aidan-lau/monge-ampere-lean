/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Smooth.Domain.HestenesExtension
public import MongeAmpere.Dirichlet.Smooth.Domain.BallDiffeomorphism

/-!
# `C^m` extension of functions that are `C^m` up to the boundary of `U`

The extension step of the regularity theory for (F7).
For a smooth uniformly convex domain `U`, the global diffeomorphisms `Ψ, Φ` of
`exists_diffeo_ball` (`Dirichlet/Smooth/Domain/BallDiffeomorphism.lean`,
`Ψ (closedBall 0 1) = closure U`) transport the ball extension
`exists_contDiffOn_extension_closedBall_ext` (`Dirichlet/Smooth/Domain/HestenesExtension.lean`):
extend `v ∘ Ψ` from the closed ball to `ball 0 2`, compose with `Φ`, `O = Φ ⁻¹' ball 0 2`.

## Main results

* `exists_contDiffOn_extension_of_contDiffOn_closure_ext`: `ContDiffOn ℝ m v (closure U)` ⇒
  `∃ O W, IsOpen O ∧ closure U ⊆ O ∧ ContDiffOn ℝ m W O ∧ EqOn W v (closure U)`.
* `exists_contDiffOn_extension_of_tendsto_iteratedFDeriv_ext`: the same from
  `ContinuousOn v (closure U)`, `ContDiffOn ℝ m v U` and limits within `U` of the iterated
  derivatives of orders `1, …, m` at every point of `closure U` (the form produced by the boundary
  regularity theory, `Dirichlet/Smooth/BoundaryRegularity/IteratedDerivativeLimit.lean`).
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped ContDiff

variable {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}

/-- **`C^m` extension.** A function that is `C^m` on `closure U` (Mathlib's `ContDiffOn` on the
closed set) agrees on `closure U` with a function that is `C^m` on an open neighbourhood of
`closure U`. -/
theorem exists_contDiffOn_extension_of_contDiffOn_closure_ext
    (hU : MongeAmpere.IsSmoothUniformlyConvexDomain U) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {m : ℕ} {v : EuclideanSpace ℝ (Fin n) → F}
    (hv : ContDiffOn ℝ m v (closure U)) :
    ∃ O W, IsOpen O ∧ closure U ⊆ O ∧ ContDiffOn ℝ m W O ∧ EqOn W v (closure U) := by
  obtain ⟨Ψ, Φ, hΨ, hΦ, hΦΨ, hΨΦ, -, hcl, -, -, -⟩ := exists_diffeo_ball hU
  have hle : ((m : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hu : ContDiffOn ℝ m (v ∘ Ψ) (closedBall 0 1) :=
    hv.comp (hΨ.of_le hle).contDiffOn fun y hy => (hcl y).2 (by simpa using hy)
  obtain ⟨W₀, hW₀, hW₀eq⟩ := exists_contDiffOn_extension_closedBall_ext m hu
  have hΦcl : ∀ x ∈ closure U, Φ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    fun x hx => by
      have := (hcl (Φ x)).1 (by rw [hΨΦ]; exact hx)
      simpa using this
  refine ⟨Φ ⁻¹' ball 0 2, W₀ ∘ Φ, isOpen_ball.preimage hΦ.continuous, fun x hx => ?_,
    hW₀.comp (hΦ.of_le hle).contDiffOn fun _ hx => hx, fun x hx => ?_⟩
  · have := hΦcl x hx
    simp only [mem_closedBall, dist_zero_right] at this
    simp only [mem_preimage, mem_ball, dist_zero_right]
    linarith
  · simp only [Function.comp_apply, hW₀eq (hΦcl x hx), hΨΦ]

/-- **`C^m` extension from boundary limits of derivatives.** If `v` is continuous on `closure U`,
`C^m` on `U`, and its iterated derivatives of orders `1, …, m` have limits within `U` at every point
of `closure U`, then `v` agrees on `closure U` with a `C^m` function on an open neighbourhood of
`closure U`. -/
theorem exists_contDiffOn_extension_of_tendsto_iteratedFDeriv_ext
    (hU : MongeAmpere.IsSmoothUniformlyConvexDomain U) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {m : ℕ} {v : EuclideanSpace ℝ (Fin n) → F}
    (hvc : ContinuousOn v (closure U)) (hv : ContDiffOn ℝ m v U)
    (hlim : ∀ k ≤ m, 0 < k → ∀ x ∈ closure U, ∃ L,
      Tendsto (iteratedFDeriv ℝ k v) (𝓝[U] x) (𝓝 L)) :
    ∃ O W, IsOpen O ∧ closure U ⊆ O ∧ ContDiffOn ℝ m W O ∧ EqOn W v (closure U) :=
  exists_contDiffOn_extension_of_contDiffOn_closure_ext hU
    (contDiffOn_closure_of_tendsto_iteratedFDeriv_ext hU.1 hU.2.2.2.1 m v hvc hv hlim)

end MongeAmpere
