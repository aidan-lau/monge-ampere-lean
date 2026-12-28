/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import MongeAmpere.Convex.JohnEllipsoid.ExistsJohnEllipsoid

/-!
# F. John's theorem in normalized form

Fact F7 (`F:john`): a compact convex set `K ⊆ ℝⁿ` with nonempty interior has an affine image
`T '' K`, `T x = A x + b` with `det A > 0`, such that `B₁ ⊆ T '' K ⊆ closedBall 0 n`.

This is `exists_john_ellipsoid_closure` for the interior of `K`: if the ellipsoid is `c + M B₁`, take
`T x = M⁻¹ (x - c)`.

## Main result

* `MongeAmpere.exists_john_normalization`: F. John's theorem (`F:john`).
-/

public section

namespace MongeAmpere

open Set Metric

/-- **F. John's theorem** (`F:john`): a compact convex set `K ⊆ ℝⁿ` with nonempty interior has
an affine image `T '' K`, `T x = A x + b` with `A` a linear equivalence of positive determinant,
such that `B₁ ⊆ T '' K ⊆ closedBall 0 n`. -/
theorem exists_john_normalization {n : ℕ} [NeZero n] {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hKc : Convex ℝ K) (hKi : (interior K).Nonempty) :
    ∃ (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
      (b : EuclideanSpace ℝ (Fin n)),
      0 < (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det ∧
        Metric.ball 0 1 ⊆ (fun x => A x + b) '' K ∧
        (fun x => A x + b) '' K ⊆ Metric.closedBall 0 (n : ℝ) := by
  have hcl : closure (interior K) = K := by
    rw [hKc.closure_interior_eq_closure_of_nonempty_interior hKi, hK.isClosed.closure_eq]
  obtain ⟨c, M, hM, hin, hout⟩ := exists_john_ellipsoid_closure
    (NeZero.pos n) isOpen_interior (hK.isBounded.subset interior_subset) hKc.interior hKi
  rw [hcl] at hin hout
  have hdet : (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M⁻¹).det = (M⁻¹).det := by
    change LinearMap.det (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M⁻¹ :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = (M⁻¹).det
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.det_toLin]
  have hNM : ∀ z, Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M⁻¹
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M z) = z :=
    toEuclideanCLM_inv_apply_apply hM.det_pos.ne'
  obtain ⟨N, hN⟩ : ∃ N, N = Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M⁻¹ := ⟨_, rfl⟩
  rw [← hN] at hdet
  simp only [← hN] at hNM
  have hNpos : 0 < N.det := by rw [hdet]; exact hM.inv.det_pos
  have hA : ∀ x, N.toContinuousLinearEquivOfDetNeZero hNpos.ne' x = N x := fun x =>
    ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero_apply N hNpos.ne' x
  have hinv : ∀ z, N (c + Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M z) + -(N c) = z := by
    intro z; rw [map_add, hNM]; abel
  refine ⟨N.toContinuousLinearEquivOfDetNeZero hNpos.ne', -(N c), ?_, ?_, ?_⟩
  · rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]; exact hNpos
  · intro y hy
    refine ⟨c + Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M y,
      hin ⟨y, ball_subset_closedBall hy, rfl⟩, ?_⟩
    beta_reduce; rw [hA, hinv]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hout hx
    beta_reduce; rw [hA, hinv]; exact hz

end MongeAmpere

end
