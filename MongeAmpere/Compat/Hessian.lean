/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Defs.HessianMatrix
public import MongeAmpere.AlexandrovMeasure.MeasureOfContDiff
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Bridges B1 and B2 to the `MongeAmpere` library: Hessian conventions

The `MongeAmpere` library writes the Hessian determinant as
`(fderiv ℝ (gradient u) x).det` and its `C^{2,α}` norms with `fderiv ℝ (fderiv ℝ u)`; our public
statements use `hessianMatrix u x` and `iteratedFDeriv ℝ k u`. This file translates.

* B1: `fderiv_gradient_eq_hessianCLM`, `det_fderiv_gradient_eq_det_hessianMatrix`,
  `linearMapDet_fderiv_gradient_eq_det_hessianMatrix`, `norm_fderiv_gradient`,
  `inner_fderiv_gradient_apply`, `norm_gradient`.
* B2 (pointwise): `iteratedFDeriv_two_eq`, `norm_iteratedFDeriv_two`,
  `norm_iteratedFDeriv_two_sub`, `holderOnWith_iteratedFDeriv_two_iff`, and the orders `0`, `1`.
-/

public section

open Set Filter
open scoped Topology NNReal ENNReal InnerProductSpace Gradient

namespace MongeAmpere.Compat

variable {d : ℕ}

/-! ### B1: `det (fderiv (gradient u))` versus `det (hessianMatrix u)` -/

/-- B1: for `u` `C²` at `x`, the derivative of `∇u` at `x` is `hessianCLM u x`. -/
theorem fderiv_gradient_eq_hessianCLM {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) :
    fderiv ℝ (∇ u) x = hessianCLM u x :=
  (hasFDerivAt_gradient_of_contDiffAt hu).fderiv

/-- B1: `⟪D(∇u)(x) v, w⟫ = D²u(x)(v, w)` for `u` `C²` at `x`. -/
theorem inner_fderiv_gradient_apply {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) (v w : EuclideanSpace ℝ (Fin d)) :
    ⟪fderiv ℝ (∇ u) x v, w⟫_ℝ = fderiv ℝ (fderiv ℝ u) x v w := by
  rw [fderiv_gradient_eq_hessianCLM hu, inner_hessianCLM_apply]

/-- B1: the determinant convention of the `MongeAmpere` library agrees with ours for `C²`
functions on open sets: `det D(∇u)(x) = det (hessianMatrix u x)`. -/
theorem det_fderiv_gradient_eq_det_hessianMatrix {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    (fderiv ℝ (∇ u) x).det = (hessianMatrix u x).det := by
  rw [fderiv_gradient_eq_hessianCLM (hu.contDiffAt (hΩ.mem_nhds hx)),
    det_hessianCLM hΩ hu hx]

/-- B1, `LinearMap.det` form (used by `isAlexandrovMeasure_withDensity_det_fderiv_gradient`). -/
theorem linearMapDet_fderiv_gradient_eq_det_hessianMatrix {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    LinearMap.det (fderiv ℝ (∇ u) x).toLinearMap = (hessianMatrix u x).det :=
  det_fderiv_gradient_eq_det_hessianMatrix hΩ hu hx

/-- `hessianCLM u x` is the Riesz isometry composed with `D²u(x)`. -/
theorem hessianCLM_eq_comp (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hessianCLM u x =
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toLinearIsometry
        |>.toContinuousLinearMap).comp (fderiv ℝ (fderiv ℝ u) x) := by
  ext1 v
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_hessianCLM_apply]
  simp [InnerProductSpace.toDual_symm_apply]

/-- `‖hessianCLM u x‖ = ‖D²u(x)‖`. -/
theorem norm_hessianCLM (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖hessianCLM u x‖ = ‖fderiv ℝ (fderiv ℝ u) x‖ := by
  rw [hessianCLM_eq_comp, LinearIsometry.norm_toContinuousLinearMap_comp]

/-- B1: `‖D(∇u)(x)‖ = ‖D²u(x)‖` for `u` `C²` at `x`. -/
theorem norm_fderiv_gradient {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) :
    ‖fderiv ℝ (∇ u) x‖ = ‖fderiv ℝ (fderiv ℝ u) x‖ := by
  rw [fderiv_gradient_eq_hessianCLM hu, norm_hessianCLM]

/-- `‖∇u(x)‖ = ‖Du(x)‖`. -/
theorem norm_gradient (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖∇ u x‖ = ‖fderiv ℝ u x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

/-! ### B2: `iteratedFDeriv ℝ k u` versus `fderiv` -/

/-- The linear isometry identifying `E →L E →L F` with the bilinear maps `E [×2]→L F`,
`L ↦ (m ↦ L (m 0) (m 1))`. -/
noncomputable def secondDerivEquiv (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (E →L[ℝ] E →L[ℝ] F) ≃ₗᵢ[ℝ] (E [×2]→L[ℝ] F) :=
  (continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] F)).symm.trans
    (continuousMultilinearCurryRightEquiv' ℝ 1 E F).symm

section Iterated

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

theorem secondDerivEquiv_apply (L : E →L[ℝ] E →L[ℝ] F) (m : Fin 2 → E) :
    secondDerivEquiv E F L m = L (m 0) (m 1) := by
  simp only [secondDerivEquiv, LinearIsometryEquiv.trans_apply,
    continuousMultilinearCurryRightEquiv_symm_apply',
    continuousMultilinearCurryFin1_symm_apply]
  rfl

/-- B2: `D^2 u(x) = secondDerivEquiv (D(Du)(x))`, pointwise, with no regularity. -/
theorem iteratedFDeriv_two_eq (u : E → F) (x : E) :
    iteratedFDeriv ℝ 2 u x = secondDerivEquiv E F (fderiv ℝ (fderiv ℝ u) x) := by
  ext m
  rw [iteratedFDeriv_two_apply, secondDerivEquiv_apply]

theorem iteratedFDeriv_two_eq_comp (u : E → F) :
    iteratedFDeriv ℝ 2 u = secondDerivEquiv E F ∘ fderiv ℝ (fderiv ℝ u) :=
  funext (iteratedFDeriv_two_eq u)

/-- B2: `‖D^2u(x)‖ = ‖D(Du)(x)‖`. -/
theorem norm_iteratedFDeriv_two (u : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 2 u x‖ = ‖fderiv ℝ (fderiv ℝ u) x‖ := by
  rw [iteratedFDeriv_two_eq, LinearIsometryEquiv.norm_map]

/-- B2: `‖D^2u(x) - D^2u(y)‖ = ‖D(Du)(x) - D(Du)(y)‖`. -/
theorem norm_iteratedFDeriv_two_sub (u : E → F) (x y : E) :
    ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ =
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ := by
  rw [iteratedFDeriv_two_eq, iteratedFDeriv_two_eq, ← map_sub, LinearIsometryEquiv.norm_map]

/-- B2: Hölder continuity of `iteratedFDeriv ℝ 2 u` is Hölder continuity of `fderiv (fderiv u)`,
with the same constant and exponent. -/
theorem holderOnWith_iteratedFDeriv_two_iff {u : E → F} {C α : ℝ≥0} {s : Set E} :
    HolderOnWith C α (iteratedFDeriv ℝ 2 u) s ↔ HolderOnWith C α (fderiv ℝ (fderiv ℝ u)) s := by
  rw [iteratedFDeriv_two_eq_comp]
  simp only [HolderOnWith, Function.comp_apply, (secondDerivEquiv E F).isometry.edist_eq]

/-- B2, order `1`: `D^1u(x) = (curryFin1)⁻¹ (Du(x))`. -/
theorem iteratedFDeriv_one_eq (u : E → F) (x : E) :
    iteratedFDeriv ℝ 1 u x = (continuousMultilinearCurryFin1 ℝ E F).symm (fderiv ℝ u x) := by
  ext m
  rw [iteratedFDeriv_one_apply, continuousMultilinearCurryFin1_symm_apply]

theorem norm_iteratedFDeriv_one_sub (u : E → F) (x y : E) :
    ‖iteratedFDeriv ℝ 1 u x - iteratedFDeriv ℝ 1 u y‖ = ‖fderiv ℝ u x - fderiv ℝ u y‖ := by
  rw [iteratedFDeriv_one_eq, iteratedFDeriv_one_eq, ← map_sub, LinearIsometryEquiv.norm_map]

theorem holderOnWith_iteratedFDeriv_one_iff {u : E → F} {C α : ℝ≥0} {s : Set E} :
    HolderOnWith C α (iteratedFDeriv ℝ 1 u) s ↔ HolderOnWith C α (fderiv ℝ u) s := by
  have h : iteratedFDeriv ℝ 1 u = (continuousMultilinearCurryFin1 ℝ E F).symm ∘ fderiv ℝ u :=
    funext (iteratedFDeriv_one_eq u)
  rw [h]
  simp only [HolderOnWith, Function.comp_apply,
    (continuousMultilinearCurryFin1 ℝ E F).symm.isometry.edist_eq]

/-- B2, order `0`: `D^0u(x) = (curryFin0)⁻¹ (u x)`. -/
theorem iteratedFDeriv_zero_eq (u : E → F) (x : E) :
    iteratedFDeriv ℝ 0 u x = (continuousMultilinearCurryFin0 ℝ E F).symm (u x) := by
  ext m
  rw [iteratedFDeriv_zero_apply, continuousMultilinearCurryFin0_symm_apply_apply]

theorem norm_iteratedFDeriv_zero_sub (u : E → F) (x y : E) :
    ‖iteratedFDeriv ℝ 0 u x - iteratedFDeriv ℝ 0 u y‖ = ‖u x - u y‖ := by
  rw [iteratedFDeriv_zero_eq, iteratedFDeriv_zero_eq, ← map_sub, LinearIsometryEquiv.norm_map]

theorem holderOnWith_iteratedFDeriv_zero_iff {u : E → F} {C α : ℝ≥0} {s : Set E} :
    HolderOnWith C α (iteratedFDeriv ℝ 0 u) s ↔ HolderOnWith C α u s := by
  have h : iteratedFDeriv ℝ 0 u = (continuousMultilinearCurryFin0 ℝ E F).symm ∘ u :=
    funext (iteratedFDeriv_zero_eq u)
  rw [h]
  simp only [HolderOnWith, Function.comp_apply,
    (continuousMultilinearCurryFin0 ℝ E F).symm.isometry.edist_eq]

end Iterated

end MongeAmpere.Compat

end
