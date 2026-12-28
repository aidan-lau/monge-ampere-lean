/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix
import MongeAmpere.Convex.JohnNormalization

/-!
# Affine normalization of convex bodies

Fact F7 (`F:john`) is F. John's theorem: a compact convex set `K` with nonempty interior has an
affine image between `B₁` and the closed ball of radius `n`. It is proved in
`MongeAmpere.Convex.JohnNormalization` (`exists_john_normalization`); this file packages it with the
outer radius `normRadius n = n` and collects the companion lemmas on affine images.

## Main definitions and results

* `MongeAmpere.normRadius`: the dimensional outer radius `n` of John's theorem.
* `MongeAmpere.exists_affine_normalization`: the normalization
  `B₁ ⊆ T '' K ⊆ closedBall 0 (normRadius n)` for an affine bijection `T x = A x + b`.
* `MongeAmpere.affineImageHomeomorph`: the map `x ↦ A x + b` as a homeomorphism, with companions
  `isCompact_affine_image`, `convex_affine_image`, `nonempty_interior_affine_image`,
  `affine_image_interior`, `affine_image_frontier`.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Module

/-! ### The dimensional constant -/

/-- The outer radius of the affine normalization in F. John's theorem (`F:john`): the
dimension `n`. -/
def normRadius (n : ℕ) : ℝ := n

theorem normRadius_nonneg (n : ℕ) : 0 ≤ normRadius n :=
  Nat.cast_nonneg n

/-- In positive dimension the outer radius `normRadius n` is at least `1`. -/
theorem one_le_normRadius (n : ℕ) [NeZero n] : 1 ≤ normRadius n := by
  unfold normRadius
  exact_mod_cast NeZero.one_le

/-- In positive dimension the outer radius `normRadius n` is positive. -/
theorem normRadius_pos (n : ℕ) [NeZero n] : 0 < normRadius n :=
  lt_of_lt_of_le one_pos (one_le_normRadius n)

/-! ### Affine homeomorphisms `x ↦ A x + b` -/

section Affine

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The affine map `x ↦ A x + b`, for a continuous linear equivalence `A`, as a homeomorphism.
Its inverse is `y ↦ A.symm (y - b)`. -/
def affineImageHomeomorph (A : F ≃L[ℝ] F) (b : F) : F ≃ₜ F :=
  A.toHomeomorph.trans (Homeomorph.addRight b)

@[simp]
theorem affineImageHomeomorph_apply (A : F ≃L[ℝ] F) (b x : F) :
    affineImageHomeomorph A b x = A x + b := rfl

theorem coe_affineImageHomeomorph (A : F ≃L[ℝ] F) (b : F) :
    ⇑(affineImageHomeomorph A b) = fun x => A x + b := rfl

@[simp]
theorem affineImageHomeomorph_symm_apply (A : F ≃L[ℝ] F) (b y : F) :
    (affineImageHomeomorph A b).symm y = A.symm (y - b) := by
  rw [Homeomorph.symm_apply_eq, affineImageHomeomorph_apply, A.apply_symm_apply, sub_add_cancel]

theorem coe_affineImageHomeomorph_symm (A : F ≃L[ℝ] F) (b : F) :
    ⇑(affineImageHomeomorph A b).symm = fun y => A.symm (y - b) :=
  funext (affineImageHomeomorph_symm_apply A b)

/-- An affine image of a compact set is compact. -/
theorem isCompact_affine_image (A : F ≃L[ℝ] F) (b : F) {K : Set F} (hK : IsCompact K) :
    IsCompact ((fun x => A x + b) '' K) :=
  hK.image (affineImageHomeomorph A b).continuous

/-- An affine image of a convex set is convex. -/
theorem convex_image_equiv_add_const (A : F ≃L[ℝ] F) (b : F) {K : Set F} (hK : Convex ℝ K) :
    Convex ℝ ((fun x => A x + b) '' K) := by
  have h := (hK.linear_image (A : F →ₗ[ℝ] F)).translate b
  rw [image_image] at h
  simpa [add_comm] using h

/-- An affine bijection maps the interior onto the interior of the image. -/
theorem affine_image_interior (A : F ≃L[ℝ] F) (b : F) (K : Set F) :
    (fun x => A x + b) '' interior K = interior ((fun x => A x + b) '' K) :=
  (affineImageHomeomorph A b).image_interior K

/-- An affine bijection maps the frontier onto the frontier of the image. -/
theorem affine_image_frontier (A : F ≃L[ℝ] F) (b : F) (K : Set F) :
    (fun x => A x + b) '' frontier K = frontier ((fun x => A x + b) '' K) :=
  (affineImageHomeomorph A b).image_frontier K

/-- An affine bijection maps the closure onto the closure of the image. -/
theorem affine_image_closure (A : F ≃L[ℝ] F) (b : F) (K : Set F) :
    (fun x => A x + b) '' closure K = closure ((fun x => A x + b) '' K) :=
  (affineImageHomeomorph A b).image_closure K

/-- An affine image of a set with nonempty interior has nonempty interior. -/
theorem nonempty_interior_affine_image (A : F ≃L[ℝ] F) (b : F) {K : Set F}
    (hK : (interior K).Nonempty) : (interior ((fun x => A x + b) '' K)).Nonempty := by
  rw [← affine_image_interior]
  exact hK.image _

end Affine

/-! ### The normalization -/

/-- **Affine normalization** (F. John's theorem `F:john`): a compact convex set `K ⊆ ℝⁿ` with
nonempty interior has an affine image `T '' K`, `T x = A x + b` with `A` a linear equivalence,
such that `B₁ ⊆ T '' K ⊆ closedBall 0 (normRadius n)`, where `normRadius n = n`. See
`exists_john_normalization` for the version recording `det A > 0`. -/
theorem exists_affine_normalization {n : ℕ} [NeZero n] {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hKc : Convex ℝ K) (hKi : (interior K).Nonempty) :
    ∃ (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
      (b : EuclideanSpace ℝ (Fin n)),
      Metric.ball 0 1 ⊆ (fun x => A x + b) '' K ∧
        (fun x => A x + b) '' K ⊆ Metric.closedBall 0 (normRadius n) := by
  obtain ⟨A, b, -, hin, hout⟩ := exists_john_normalization hK hKc hKi
  exact ⟨A, b, hin, hout⟩

end MongeAmpere

end
