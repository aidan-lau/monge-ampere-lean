/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Global.PointwiseEstimateStatements
public import MongeAmpere.Basic.AffineNormalization
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Savin's Theorem 7.1 with global lower separation, and its rotation invariance

`PointwiseC2Alpha d α` (`Boundary/Global/PointwiseEstimateStatements.lean`) asks the lower quadratic
separation `ρ |x|² ≤ u(x)` only on `∂Ω ∩ {x_n ≤ ρ}` ([S] (7.4)). The theorem
`BoundaryExpansion.exists_pointwise_c2Alpha_of_quadraticApproximation` works in `SavinSetting`,
which asks it on **all** of `∂Ω`. Deriving the missing part (`u ≥ c > 0` on `∂Ω ∩ {x_n > ρ}`) from
(7.1)–(7.4) is not routine: a convex `u ≥ 0` vanishing on a segment from `0` to a boundary point
with `x_n > ρ` is excluded only by the Monge–Ampère regularity theory (Caffarelli's theorem on the
degeneracy of solutions, or Savin's Theorem 7.1 itself). The only consumer
(`Boundary/Global/ExpansionAtBoundaryPoints.lean`, `H8`) supplies the lower bound on all of `∂Ω`, so
we state the theorem in that form:

* `PointwiseC2AlphaBoundAt d α ρ λ Λ M C e`: the conclusion of [S] Thm 7.1 for the fixed inner
  normal `e`, with hypotheses as in `PointwiseC2AlphaBound` except (7.4), which reads
  `ρ |x|² ≤ u(x)` on `∂Ω` and `u(x) ≤ ρ⁻¹ |x|²` on `∂Ω ∩ {x_n ≤ ρ}`;
* `PointwiseC2AlphaBoundSep`, `PointwiseC2AlphaSep`: the same, uniform in the unit vector `e` (the
  analogues of `PointwiseC2AlphaBound`, `PointwiseC2Alpha`).

Main result here: `thm71BoundAt_of_rotate`, the bound for one unit normal `e₀` gives it, with the
same constant, for every unit normal `e` (transport by the reflection exchanging `e₀` and `e`).
This removes the dependence of the constants on `e`.
-/

public section

open Set Metric
open scoped RealInnerProductSpace

namespace MongeAmpere.GlobalRegularity

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- [S] Thm 7.1 for a fixed inner normal `e`, with the lower separation on all of `∂Ω` (see the
module docstring); otherwise the hypotheses and conclusion of `PointwiseC2AlphaBound`. -/
@[expose] def PointwiseC2AlphaBoundAt (d : ℕ) (α ρ lam Λ M C : ℝ) (e : E d) : Prop :=
  ∀ (Ω : Set (E d)) (u f : (E d) → ℝ) (f₀ : ℝ) (q p : (E d) →L[ℝ] (E d) →L[ℝ] ℝ),
      IsOpen Ω → Convex ℝ Ω →
      ball (ρ • e) ρ ⊆ Ω → Ω ⊆ {x | 0 < ⟪x, e⟫} ∩ ball 0 ρ⁻¹ →
      ConvexOn ℝ (closure Ω) u → ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω →
      (∀ x ∈ Ω, (hessianMatrix u x).det = f x) → (∀ x ∈ Ω, lam ≤ f x ∧ f x ≤ Λ) →
      (∀ x ∈ closure Ω, 0 ≤ u x) → u 0 = 0 →
      (∀ ε : ℝ, 0 < ε → ∃ x ∈ closure Ω, u x < ε * ⟪x, e⟫) →
      (∀ x ∈ frontier Ω, ρ * ‖x‖ ^ 2 ≤ u x ∧ (⟪x, e⟫ ≤ ρ → u x ≤ ρ⁻¹ * ‖x‖ ^ 2)) →
      lam ≤ f₀ → f₀ ≤ Λ → (∀ x ∈ Ω ∩ ball 0 ρ, |f x - f₀| ≤ M * ‖x‖ ^ α) →
      ‖q‖ ≤ M → ‖p‖ ≤ M →
      (∀ x ∈ frontier Ω ∩ ball 0 ρ,
        |⟪x, e⟫ - q (tang e x) (tang e x) / 2| ≤ M * ‖x‖ ^ (2 + α)) →
      (∀ x ∈ frontier Ω ∩ ball 0 ρ, |u x - p (tang e x) (tang e x) / 2| ≤ M * ‖x‖ ^ (2 + α)) →
      ∃ (c : ℝ) (b : E d) (A : (E d) →L[ℝ] E d), (∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) ∧
        A.det = f₀ ∧ ‖A‖ ≤ C ∧
        ∀ x ∈ Ω ∩ ball 0 ρ, |u x - (c + ⟪b, x⟫ + ⟪A x, x⟫ / 2)| ≤ C * ‖x‖ ^ (2 + α)

/-- `PointwiseC2AlphaBoundAt` for every unit inner normal `e` (the analogue of
`PointwiseC2AlphaBound`). -/
@[expose] def PointwiseC2AlphaBoundSep (d : ℕ) (α ρ lam Λ M C : ℝ) : Prop :=
  ∀ e : E d, ‖e‖ = 1 → PointwiseC2AlphaBoundAt d α ρ lam Λ M C e

/-- **Savin's Theorem 7.1** with the lower separation on all of `∂Ω` (the analogue of
`PointwiseC2Alpha`; the constant does not depend on `e`). -/
@[expose] def PointwiseC2AlphaSep (d : ℕ) (α : ℝ) : Prop :=
  ∀ ρ lam Λ M : ℝ, 0 < ρ → 0 < lam → lam ≤ Λ → 0 ≤ M → ∃ C : ℝ,
      PointwiseC2AlphaBoundSep d α ρ lam Λ M C

/-! ### The Hessian determinant under an isometry -/

/-- `det D²(u ∘ R)(y) = det D²u(R y)` for a linear isometry `R` with `(det R)² = 1`. -/
theorem det_hessianMatrix_comp_isometry (R : (E d) ≃ₗᵢ[ℝ] E d)
    (hR : LinearMap.det (R.toLinearEquiv : (E d) →ₗ[ℝ] E d) ^ 2 = 1) (u : (E d) → ℝ)
    (y : E d) : (hessianMatrix (fun w => u (R w)) y).det = (hessianMatrix u (R y)).det := by
  set B : Matrix (Fin d) (Fin d) ℝ :=
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm
      ((R.toContinuousLinearEquiv : (E d) →L[ℝ] E d)) with hBdef
  have hB : ∀ w, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B w = R w := by
    intro w; simp [hBdef]
  have hdet : B.det = LinearMap.det (R.toLinearEquiv : (E d) →ₗ[ℝ] E d) := by
    rw [← LinearMap.det_toLin (EuclideanSpace.basisFun (Fin d) ℝ).toBasis B]
    congr 1
    refine LinearMap.ext fun w => ?_
    have := hB w
    exact this
  have hB0 : B.det ≠ 0 := by
    intro h0; rw [hdet] at h0; rw [h0] at hR; norm_num at hR
  have h := hessianMatrix_comp_add_toEuclideanCLM B hB0 u 0 y
  simp only [zero_add, hB] at h
  rw [h, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet]
  calc LinearMap.det (R.toLinearEquiv : (E d) →ₗ[ℝ] E d) * (hessianMatrix u (R y)).det *
        LinearMap.det (R.toLinearEquiv : (E d) →ₗ[ℝ] E d)
      = LinearMap.det (R.toLinearEquiv : (E d) →ₗ[ℝ] E d) ^ 2 * (hessianMatrix u (R y)).det := by
        ring
    _ = _ := by rw [hR, one_mul]

/-- The determinant of a reflection squares to `1`. -/
theorem det_reflection_sq (K : Submodule ℝ (E d)) [K.HasOrthogonalProjection] :
    LinearMap.det (K.reflection.toLinearEquiv : (E d) →ₗ[ℝ] E d) ^ 2 = 1 := by
  have := K.det_reflection
  rw [show (K.reflection.toLinearEquiv : (E d) →ₗ[ℝ] E d) = K.reflection.toLinearMap from rfl,
    this, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

/-! ### Transport by an isometry -/

section Transport

variable (R : (E d) ≃ₗᵢ[ℝ] E d)

theorem tang_map {e₀ e : E d} (hR : R e₀ = e) (y : E d) : R (tang e₀ y) = tang e (R y) := by
  simp only [tang, map_sub, map_smul, hR]
  rw [← hR, LinearIsometryEquiv.inner_map_map]

theorem inner_map_eq {e₀ e : E d} (hR : R e₀ = e) (y : E d) : ⟪R y, e⟫ = ⟪y, e₀⟫ := by
  rw [← hR, LinearIsometryEquiv.inner_map_map]

/-- The bilinear form `(v, w) ↦ q (R v) (R w)`. -/
@[expose] noncomputable def pullForm (q : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) :
    (E d) →L[ℝ] (E d) →L[ℝ] ℝ :=
  q.bilinearComp (R.toContinuousLinearEquiv : (E d) →L[ℝ] E d)
    (R.toContinuousLinearEquiv : (E d) →L[ℝ] E d)

theorem pullForm_apply (q : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) (v w : E d) :
    pullForm R q v w = q (R v) (R w) := rfl

theorem norm_pullForm_le (q : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) : ‖pullForm R q‖ ≤ ‖q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg q) fun v w => ?_
  rw [pullForm_apply]
  have := q.le_opNorm₂ (R v) (R w)
  rwa [R.norm_map, R.norm_map] at this

/-- The conjugate `R A R⁻¹`. -/
@[expose] noncomputable def conjOp (A : (E d) →L[ℝ] E d) : (E d) →L[ℝ] E d :=
  (R.toContinuousLinearEquiv : (E d) →L[ℝ] E d) ∘L A ∘L
    (R.symm.toContinuousLinearEquiv : (E d) →L[ℝ] E d)

theorem conjOp_apply (A : (E d) →L[ℝ] E d) (x : E d) : conjOp R A x = R (A (R.symm x)) := rfl

theorem conjOp_symm {A : (E d) →L[ℝ] E d} (hA : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) (v w : E d) :
    ⟪conjOp R A v, w⟫ = ⟪v, conjOp R A w⟫ := by
  rw [conjOp_apply, conjOp_apply]
  have h1 : ⟪R (A (R.symm v)), w⟫ = ⟪A (R.symm v), R.symm w⟫ := by
    conv_lhs => rw [← R.apply_symm_apply w]
    rw [LinearIsometryEquiv.inner_map_map]
  have h2 : ⟪v, R (A (R.symm w))⟫ = ⟪R.symm v, A (R.symm w)⟫ := by
    conv_lhs => rw [← R.apply_symm_apply v]
    rw [LinearIsometryEquiv.inner_map_map]
  rw [h1, h2, hA]

theorem det_conjOp (A : (E d) →L[ℝ] E d) : (conjOp R A).det = A.det := by
  have := LinearMap.det_conj (A : (E d) →ₗ[ℝ] E d) R.toLinearEquiv
  exact this

theorem norm_conjOp_le (A : (E d) →L[ℝ] E d) : ‖conjOp R A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => ?_
  rw [conjOp_apply, R.norm_map]
  have := A.le_opNorm (R.symm x)
  rwa [R.symm.norm_map] at this

end Transport

/-- **Rotation invariance**: [S] Thm 7.1 (global-separation form) for the inner normal `e₀`
gives it, with the same constant, for any `e` with `R e₀ = e`, `R` a linear isometry with
`(det R)² = 1`. -/
theorem pointwiseC2AlphaBoundAt_of_isometry {α ρ lam Λ M C : ℝ} {e₀ e : E d} (R : (E d) ≃ₗᵢ[ℝ] E d)
    (hR : R e₀ = e) (hRdet : LinearMap.det (R.toLinearEquiv : (E d) →ₗ[ℝ] E d) ^ 2 = 1)
    (H : PointwiseC2AlphaBoundAt d α ρ lam Λ M C e₀) :
    PointwiseC2AlphaBoundAt d α ρ lam Λ M C e := by
  intro Ω u f f₀ q p hΩo hΩc hball hsub hconv hcont hC2 hdet hfb hnn hu0 hslope hsep hf0l hf0u
    hfH hq hp hqe hpe
  have hcl : closure (R ⁻¹' Ω) = R ⁻¹' closure Ω := (R.toHomeomorph.preimage_closure Ω).symm
  have hfr : frontier (R ⁻¹' Ω) = R ⁻¹' frontier Ω := (R.toHomeomorph.preimage_frontier Ω).symm
  have hin := inner_map_eq R hR
  have hRρ : R (ρ • e₀) = ρ • e := by rw [map_smul, hR]
  have hRb : ∀ y, y ∈ ball (0 : E d) ρ → R y ∈ ball (0 : E d) ρ := fun y hy => by
    rw [mem_ball_zero_iff, R.norm_map]; exact mem_ball_zero_iff.1 hy
  obtain ⟨c, b, A, hAs, hAd, hAn, hAe⟩ := H (R ⁻¹' Ω) (fun y => u (R y)) (fun y => f (R y)) f₀
    (pullForm R q) (pullForm R p) (hΩo.preimage R.continuous)
    (hΩc.linear_preimage (R.toLinearEquiv : (E d) →ₗ[ℝ] E d))
    (fun y hy => by
      refine hball ?_
      rw [mem_ball, ← hRρ, R.dist_map]; exact hy)
    (fun y hy => by
      obtain ⟨h1, h2⟩ := hsub hy
      refine ⟨?_, ?_⟩
      · change 0 < ⟪y, e₀⟫
        rw [← hin]; exact h1
      · rw [mem_ball_zero_iff] at h2 ⊢; rwa [R.norm_map] at h2)
    (by rw [hcl]; exact hconv.comp_linearMap (R.toLinearEquiv : (E d) →ₗ[ℝ] E d))
    (by rw [hcl]; exact hcont.comp R.continuous.continuousOn fun _ hy => hy)
    (hC2.comp R.contDiff.contDiffOn fun _ hy => hy)
    (fun y hy => by rw [det_hessianMatrix_comp_isometry R hRdet u y]; exact hdet _ hy)
    (fun y hy => hfb _ hy)
    (fun y hy => by rw [hcl] at hy; exact hnn _ hy)
    (by simp only [map_zero]; exact hu0)
    (fun ε hε => by
      obtain ⟨x, hx, hux⟩ := hslope ε hε
      refine ⟨R.symm x, ?_, ?_⟩
      · rw [hcl]; change R (R.symm x) ∈ closure Ω; rw [R.apply_symm_apply]; exact hx
      · rw [R.apply_symm_apply, ← hin, R.apply_symm_apply]; exact hux)
    (fun y hy => by
      rw [hfr] at hy
      have := hsep _ hy
      rw [R.norm_map, hin] at this
      exact this)
    hf0l hf0u
    (fun y hy => by
      have := hfH (R y) ⟨hy.1, hRb y hy.2⟩
      rwa [R.norm_map] at this)
    ((norm_pullForm_le R q).trans hq) ((norm_pullForm_le R p).trans hp)
    (fun y hy => by
      rw [hfr] at hy
      have := hqe (R y) ⟨hy.1, hRb y hy.2⟩
      rw [R.norm_map, hin, ← tang_map R hR] at this
      rwa [pullForm_apply])
    (fun y hy => by
      rw [hfr] at hy
      have := hpe (R y) ⟨hy.1, hRb y hy.2⟩
      rw [R.norm_map, ← tang_map R hR] at this
      rwa [pullForm_apply])
  refine ⟨c, R b, conjOp R A, conjOp_symm R hAs, by rw [det_conjOp]; exact hAd,
    (norm_conjOp_le R A).trans hAn, fun x hx => ?_⟩
  have hy : R.symm x ∈ R ⁻¹' Ω ∩ ball 0 ρ := by
    refine ⟨?_, ?_⟩
    · change R (R.symm x) ∈ Ω; rw [R.apply_symm_apply]; exact hx.1
    · rw [mem_ball_zero_iff, R.symm.norm_map]; exact mem_ball_zero_iff.1 hx.2
  have := hAe _ hy
  simp only [R.apply_symm_apply, R.symm.norm_map] at this
  have hb : ⟪b, R.symm x⟫ = ⟪R b, x⟫ := by
    conv_rhs => rw [← R.apply_symm_apply x]
    rw [LinearIsometryEquiv.inner_map_map]
  have hA : ⟪A (R.symm x), R.symm x⟫ = ⟪conjOp R A x, x⟫ := by
    rw [conjOp_apply]
    conv_rhs => rw [← R.apply_symm_apply x]
    rw [LinearIsometryEquiv.inner_map_map, R.symm_apply_apply]
  rwa [hb, hA] at this

/-- **Uniformity in `e`**: the bound for one unit vector `e₀` gives it for all unit vectors. -/
theorem pointwiseC2AlphaBoundSep_of_at {α ρ lam Λ M C : ℝ} {e₀ : E d} (he₀ : ‖e₀‖ = 1)
    (H : PointwiseC2AlphaBoundAt d α ρ lam Λ M C e₀) :
    PointwiseC2AlphaBoundSep d α ρ lam Λ M C := by
  intro e he
  exact pointwiseC2AlphaBoundAt_of_isometry (ℝ ∙ (e₀ - e))ᗮ.reflection
    (Submodule.reflection_sub (he₀.trans he.symm)) (det_reflection_sq _) H

end MongeAmpere.GlobalRegularity

end
