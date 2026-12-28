/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant

/-!
# Inverses of uniformly elliptic symmetric operators

Infrastructure for Lemma M, Step 5 (`w2p:lemM:step5`): for a symmetric operator `A` with
`θ |ξ|² ≤ ⟪A ξ, ξ⟫ ≤ θ⁻¹ |ξ|²` and inverse `B`, the inverse is symmetric with the same bounds and
`‖B‖ ≤ θ⁻¹`; and `B₁ - B₂ = B₁ (A₂ - A₁) B₂`, so that `‖B₁ - B₂‖ ≤ ‖B₁‖ ‖A₁ - A₂‖ ‖B₂‖`
(the source's `‖a(x) - a(x')‖ ≤ ‖a(x)‖ ‖D²w_j(x) - D²w_j(x')‖ ‖a(x')‖`). On
`EuclideanSpace ℝ (Fin n)`, sums over the entries `⟪T e_i, e_j⟫` in the standard basis are
expressed through inner products and traces, in the form used by (F9).

## Main results

* `exists_mul_eq_one_of_det_ne_zero`: an endomorphism with nonzero determinant is invertible.
* `inner_inv_symm`, `inner_inv_bounds`, `norm_inv_le`: symmetry, ellipticity and the norm bound
  of the inverse.
* `inv_sub_inv_eq`, `norm_inv_sub_inv_le`: the resolvent identity and its norm bound.
* `sum_inner_single_mul_mul`, `sum_inner_single_mul_inner_single`, `trace_mul_eq_sum_inner`.
-/

public section

namespace MongeAmpere

open scoped InnerProductSpace

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An endomorphism of a finite-dimensional space with nonzero determinant has a two-sided
inverse. -/
theorem exists_mul_eq_one_of_det_ne_zero [FiniteDimensional ℝ E] {A : E →L[ℝ] E}
    (h : A.det ≠ 0) : ∃ B : E →L[ℝ] E, B * A = 1 ∧ A * B = 1 := by
  have hu : IsUnit (A : E →ₗ[ℝ] E) :=
    (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
  obtain ⟨u, hu⟩ := hu
  refine ⟨LinearMap.toContinuousLinearMap (↑u⁻¹ : E →ₗ[ℝ] E), ?_, ?_⟩
  · ext v
    have h1 := LinearMap.congr_fun u.inv_mul v
    rw [hu] at h1
    exact h1
  · ext v
    have h1 := LinearMap.congr_fun u.mul_inv v
    rw [hu] at h1
    exact h1

/-- The inverse of a symmetric operator is symmetric. -/
theorem inner_inv_symm {A B : E →L[ℝ] E} (hA : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ)
    (hBA : B * A = 1) (hAB : A * B = 1) (u v : E) : ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ := by
  have _ := hBA
  have hv : A (B v) = v := by
    simpa using congrArg (fun T : E →L[ℝ] E => T v) hAB
  have hu : A (B u) = u := by
    simpa using congrArg (fun T : E →L[ℝ] E => T u) hAB
  conv_lhs => rw [← hv]
  rw [← hA, hu]

/-- If `A` is symmetric with `θ |v|² ≤ ⟪A v, v⟫ ≤ θ⁻¹ |v|²`, then `θ |A v|² ≤ ⟪A v, v⟫`. -/
private theorem norm_sq_apply_le {A : E →L[ℝ] E} {θ : ℝ} (hθ : 0 < θ)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ)
    (hell : ∀ v, θ * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ ∧ ⟪A v, v⟫_ℝ ≤ θ⁻¹ * ‖v‖ ^ 2) (v : E) :
    θ * ‖A v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ := by
  set w := A v - θ⁻¹ • v
  have h0 : 0 ≤ ⟪A w, w⟫_ℝ := le_trans (by positivity) (hell w).1
  have hexp : ⟪A w, w⟫_ℝ = ⟪A (A v), A v⟫_ℝ - 2 * θ⁻¹ * ‖A v‖ ^ 2 +
      θ⁻¹ * θ⁻¹ * ⟪A v, v⟫_ℝ := by
    have hs : ⟪A (A v), v⟫_ℝ = ‖A v‖ ^ 2 := by
      rw [hA, real_inner_self_eq_norm_sq]
    simp only [w, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, hs, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
    ring
  have h1 := (hell (A v)).2
  have h2 : 0 ≤ θ⁻¹ * (θ⁻¹ * ⟪A v, v⟫_ℝ - ‖A v‖ ^ 2) := by nlinarith
  have hθi : 0 < θ⁻¹ := inv_pos.2 hθ
  have h3 : ‖A v‖ ^ 2 ≤ θ⁻¹ * ⟪A v, v⟫_ℝ := by
    linarith [(mul_nonneg_iff_of_pos_left hθi).1 h2]
  have h4 : θ * ‖A v‖ ^ 2 ≤ θ * (θ⁻¹ * ⟪A v, v⟫_ℝ) := mul_le_mul_of_nonneg_left h3 hθ.le
  rwa [← mul_assoc, mul_inv_cancel₀ hθ.ne', one_mul] at h4

/-- **Ellipticity of the inverse.** If `A` is symmetric with
`θ |v|² ≤ ⟪A v, v⟫ ≤ θ⁻¹ |v|²` and `B` is its inverse, then `θ |ξ|² ≤ ⟪B ξ, ξ⟫ ≤ θ⁻¹ |ξ|²`. -/
theorem inner_inv_bounds {A B : E →L[ℝ] E} {θ : ℝ} (hθ : 0 < θ)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ)
    (hell : ∀ v, θ * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ ∧ ⟪A v, v⟫_ℝ ≤ θ⁻¹ * ‖v‖ ^ 2)
    (hBA : B * A = 1) (hAB : A * B = 1) (ξ : E) :
    θ * ‖ξ‖ ^ 2 ≤ ⟪B ξ, ξ⟫_ℝ ∧ ⟪B ξ, ξ⟫_ℝ ≤ θ⁻¹ * ‖ξ‖ ^ 2 := by
  have _ := hBA
  set v := B ξ
  have hv : A v = ξ := by simpa using congrArg (fun T : E →L[ℝ] E => T ξ) hAB
  have hq : ⟪v, ξ⟫_ℝ = ⟪A v, v⟫_ℝ := by rw [← hv, real_inner_comm, hv]
  have hlow' : θ * ‖ξ‖ ^ 2 ≤ ⟪A v, v⟫_ℝ := by
    have := norm_sq_apply_le hθ hA hell v
    rw [hv] at this
    rw [hv]
    exact this
  rw [hq]
  refine ⟨hlow', ?_⟩
  · have hcs : ⟪A v, v⟫_ℝ ≤ ‖ξ‖ * ‖v‖ := by
      rw [hv]; exact real_inner_le_norm _ _
    have hlow := (hell v).1
    have hθv : θ * ‖v‖ ≤ ‖ξ‖ := by
      rcases (norm_nonneg v).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero]; exact norm_nonneg _
      · nlinarith
    have : ‖ξ‖ * ‖v‖ ≤ θ⁻¹ * ‖ξ‖ ^ 2 := by
      have h5 : ‖v‖ ≤ θ⁻¹ * ‖ξ‖ := by
        rw [le_inv_mul_iff₀ hθ]; exact hθv
      calc ‖ξ‖ * ‖v‖ ≤ ‖ξ‖ * (θ⁻¹ * ‖ξ‖) := mul_le_mul_of_nonneg_left h5 (norm_nonneg _)
        _ = θ⁻¹ * ‖ξ‖ ^ 2 := by ring
    linarith

/-- **Norm of the inverse.** Under the hypotheses of `inner_inv_bounds`, `‖B‖ ≤ θ⁻¹`. -/
theorem norm_inv_le {A B : E →L[ℝ] E} {θ : ℝ} (hθ : 0 < θ)
    (hell : ∀ v, θ * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ ∧ ⟪A v, v⟫_ℝ ≤ θ⁻¹ * ‖v‖ ^ 2)
    (hAB : A * B = 1) : ‖B‖ ≤ θ⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hθ.le) fun ξ => ?_
  set v := B ξ
  have hv : A v = ξ := by simpa using congrArg (fun T : E →L[ℝ] E => T ξ) hAB
  have hlow := (hell v).1
  have hcs : ⟪A v, v⟫_ℝ ≤ ‖ξ‖ * ‖v‖ := by rw [hv]; exact real_inner_le_norm _ _
  have hθv : θ * ‖v‖ ≤ ‖ξ‖ := by
    rcases (norm_nonneg v).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact norm_nonneg _
    · nlinarith
  rw [le_inv_mul_iff₀ hθ]
  exact hθv

/-- The resolvent identity `B₁ - B₂ = B₁ (A₂ - A₁) B₂` for inverses `B₁` of `A₁`, `B₂` of
`A₂`. -/
theorem inv_sub_inv_eq {A₁ A₂ B₁ B₂ : E →L[ℝ] E} (hBA₁ : B₁ * A₁ = 1) (hAB₂ : A₂ * B₂ = 1) :
    B₁ - B₂ = B₁ * (A₂ - A₁) * B₂ := by
  rw [mul_sub, sub_mul, mul_assoc, hAB₂, mul_one, hBA₁, one_mul]

/-- `‖B₁ - B₂‖ ≤ ‖B₁‖ ‖A₁ - A₂‖ ‖B₂‖` for inverses `B₁` of `A₁`, `B₂` of `A₂`. -/
theorem norm_inv_sub_inv_le {A₁ A₂ B₁ B₂ : E →L[ℝ] E} (hBA₁ : B₁ * A₁ = 1)
    (hAB₂ : A₂ * B₂ = 1) : ‖B₁ - B₂‖ ≤ ‖B₁‖ * ‖A₁ - A₂‖ * ‖B₂‖ := by
  rw [inv_sub_inv_eq hBA₁ hAB₂, ← norm_neg (A₁ - A₂), neg_sub]
  exact (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

end General

section Euclidean

variable {n : ℕ}

local notation "e" => fun i : Fin n => EuclideanSpace.single i (1 : ℝ)

/-- Coordinates as inner products with the standard basis. -/
theorem inner_single_one_right (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪v, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = v i := by
  simp [EuclideanSpace.inner_single_right]

/-- `∑_{i,j} ⟪T e_i, e_j⟫ ξ_i ξ_j = ⟪T ξ, ξ⟫`. -/
theorem sum_inner_single_mul_mul (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ∑ i, ∑ j, ⟪T (e i), e j⟫_ℝ * ξ i * ξ j = ⟪T ξ, ξ⟫_ℝ := by
  have hξ : ξ = ∑ i, ξ i • e i := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr ξ]
    simp
  conv_rhs => rw [hξ]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `∑_{i,j} ⟪P e_i, e_j⟫ ⟪Q e_i, e_j⟫ = ∑_i ⟪P e_i, Q e_i⟫`. -/
theorem sum_inner_single_mul_inner_single
    (P Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∑ i, ∑ j, ⟪P (e i), e j⟫_ℝ * ⟪Q (e i), e j⟫_ℝ = ∑ i, ⟪P (e i), Q (e i)⟫_ℝ := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [inner_single_one_right]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_comm]

/-- The trace of `B M` in the standard basis, for symmetric `B`:
`tr (B M) = ∑_i ⟪B e_i, M e_i⟫`. -/
theorem trace_mul_eq_sum_inner
    {B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hB : ∀ u v, ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ)
    (M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    LinearMap.trace ℝ _ ((B * M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      ∑ i, ⟪B (e i), M (e i)⟫_ℝ := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [EuclideanSpace.basisFun_apply, ContinuousLinearMap.toLinearMap_mul,
    mul_apply_eq_comp, ContinuousLinearMap.coe_coe]
  rw [hB]

end Euclidean

end MongeAmpere

end
