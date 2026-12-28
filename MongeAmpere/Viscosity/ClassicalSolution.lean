/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Viscosity.StrictComparison
public import MongeAmpere.Basic.Hessian
import MongeAmpere.Viscosity.ClassicalComparison
import MongeAmpere.Viscosity.Stability
import MongeAmpere.Basic.DetPositive
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Comparison with classical functions and classical solutions as viscosity solutions

Helpers for Lemma M (`w2p:lem:model`) (Sections 0–1). They are proved here because no equivalent
exists in the formalizations of the 1990 and 1991 papers:

* `le_of_detHessianLE_of_det_ge`, `le_of_detHessianGE_of_le_det`: Lemma 4A (`w2p:lem:4A`),
  comparison of a viscosity sub/supersolution with a classical convex function with the same
  right-hand side, from the strict comparison Lemma B of the 1990 restatement
  (`MongeAmpere.le_of_detHessianLE`, `MongeAmpere.le_of_detHessianGE`).
* `detHessianLE_of_classical`, `detHessianGE_of_classical`: Lemma A(c) (`w2p:lem:A`) with a
  constant right-hand side.
* `hessian_inner_nonneg_of_isLocalMin`: the second-order necessary condition at a local minimum.
-/

public section

namespace MongeAmpere

open Set Filter Topology
open scoped InnerProductSpace

variable {n : ℕ}

/-- The Hessian of `y ↦ a * q y + b`. -/
theorem hessian_const_mul_add {q : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hq : ContDiffAt ℝ 2 q x) (a b : ℝ) :
    hessian (fun y => a * q y + b) x = a • hessian q x := by
  have hev : gradient (fun y => a * q y + b) =ᶠ[𝓝 x] fun y => a • gradient q y := by
    filter_upwards [eventually_differentiableAt hq] with y hy
    have h1 : fderiv ℝ (fun y => a * q y + b) y = a • fderiv ℝ q y :=
      ((hy.hasFDerivAt.const_mul a).add_const b).fderiv
    simp only [gradient, h1, map_smul]
  rw [hessian_def, hev.fderiv_eq]
  exact ((differentiableAt_gradient hq).hasFDerivAt.const_smul a).fderiv

/-- The determinant of `a • A` on `ℝⁿ` is `a ^ n * det A`. -/
theorem det_smul_euclidean (a : ℝ) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (a • A).det = a ^ n * A.det := by
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
    finrank_euclideanSpace_fin]

/-- The Hessian of a difference of functions that are `C²` at `x`. -/
theorem hessian_sub {u φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) (hφ : ContDiffAt ℝ 2 φ x) :
    hessian (u - φ) x = hessian u x - hessian φ x := by
  have hev : gradient (u - φ) =ᶠ[𝓝 x] fun y => gradient u y - gradient φ y := by
    filter_upwards [eventually_differentiableAt hu, eventually_differentiableAt hφ] with y hy1 hy2
    have h1 : fderiv ℝ (u - φ) y = fderiv ℝ u y - fderiv ℝ φ y := fderiv_sub hy1 hy2
    simp only [gradient, h1, map_sub]
  rw [hessian_def, hev.fderiv_eq]
  exact ((differentiableAt_gradient hu).hasFDerivAt.sub
    (differentiableAt_gradient hφ).hasFDerivAt).fderiv

/-- **Second-order necessary condition.** At a local minimum of a function that is `C²` at
`x₀`, the Hessian is positive semidefinite. -/
theorem hessian_inner_nonneg_of_isLocalMin {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hψ : ContDiffAt ℝ 2 ψ x₀) (hmin : IsLocalMin ψ x₀)
    (v : EuclideanSpace ℝ (Fin n)) : 0 ≤ ⟪hessian ψ x₀ v, v⟫_ℝ := by
  set γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t => x₀ + t • v with hγdef
  have hγ : ∀ t, HasDerivAt γ v t := fun t => by
    have h := ((hasDerivAt_id t).smul_const v).const_add x₀
    simp only [id, one_smul] at h
    exact h
  have hγc : Continuous γ := by fun_prop
  have hγ0 : γ 0 = x₀ := by simp [hγdef]
  have hC : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 ψ (γ t) := by
    have := hγc.continuousAt (x := 0)
    rw [ContinuousAt, hγ0] at this
    exact this.eventually (hψ.eventually (by simp))
  have hd1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (ψ ∘ γ) (fderiv ℝ ψ (γ t) v) t :=
    hC.mono fun t ht => ((ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hγ t))
  have hev : deriv (ψ ∘ γ) =ᶠ[𝓝 0] fun t => fderiv ℝ ψ (γ t) v :=
    hd1.eventually_nhds.mono fun t ht => ht.self_of_nhds.deriv
  have hd2 : HasDerivAt (fun t => fderiv ℝ ψ (γ t) v) (fderiv ℝ (fderiv ℝ ψ) x₀ v v) 0 := by
    have h0 : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) (γ 0)) (γ 0) := by
      rw [hγ0]; exact (differentiableAt_fderiv hψ).hasFDerivAt
    have h1 := h0.comp_hasDerivAt (0 : ℝ) (hγ 0)
    have h2 := h1.clm_apply (hasDerivAt_const (0 : ℝ) v)
    simpa [hγ0] using h2
  have hdd : deriv (deriv (ψ ∘ γ)) 0 = ⟪hessian ψ x₀ v, v⟫_ℝ := by
    rw [hessian_inner]
    exact (hd2.congr_of_eventuallyEq hev).deriv
  have hd0 : deriv (ψ ∘ γ) 0 = 0 := by
    rw [hev.self_of_nhds]
    simp only [hγ0, hmin.fderiv_eq_zero, zero_apply]
  have hgmin : IsLocalMin (ψ ∘ γ) 0 := by
    have ht : Tendsto γ (𝓝 0) (𝓝 x₀) := by
      have := hγc.continuousAt (x := 0)
      rwa [ContinuousAt, hγ0] at this
    have h := ht.eventually hmin
    simpa [IsLocalMin, IsMinFilter, hγ0] using h
  by_contra hneg
  rw [not_le, ← hdd] at hneg
  have hgmax := isLocalMax_of_deriv_deriv_neg hneg hd0
    ((hψ.continuousAt.comp_of_eq hγc.continuousAt hγ0))
  have hconst : (ψ ∘ γ) =ᶠ[𝓝 0] fun _ => (ψ ∘ γ) 0 := by
    filter_upwards [hgmin, hgmax] with t h1 h2 using le_antisymm h2 h1
  have hdz : deriv (ψ ∘ γ) =ᶠ[𝓝 0] fun _ => 0 :=
    hconst.eventuallyEq_nhds.mono fun t ht => by rw [ht.deriv_eq]; simp
  rw [hdz.deriv_eq] at hneg
  simp at hneg

/-! ### Lemma A(c) -/

/-- **Lemma A(c)** (`w2p:lem:A`), upper bound with constant right-hand side: a `C²` function on
the open set `U` with `det D²u ≤ Lam` classically satisfies `det D²u ≤ Lam` in the viscosity
sense (V2). -/
theorem detHessianLE_of_classical {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {Lam : ℝ} (hUo : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hdet : ∀ x ∈ U, (hessian u x).det ≤ Lam) : DetHessianLE U u Lam := by
  intro x₀ hx₀ φ hφ hconv hmin
  have hu2 : ContDiffAt ℝ 2 u x₀ := hu.contDiffAt (hUo.mem_nhds hx₀)
  have hlm : IsLocalMin (u - φ) x₀ := hmin.isLocalMin (hUo.mem_nhds hx₀)
  have hφpos : (hessian φ x₀).IsPositive :=
    isPositive_of_inner (isSelfAdjoint_hessian hφ) (hessian_inner_nonneg_of_convexOn hφ hconv)
  have hdiff : (hessian u x₀ - hessian φ x₀).IsPositive := by
    rw [← hessian_sub hu2 hφ]
    exact isPositive_of_inner (isSelfAdjoint_hessian (hu2.sub hφ))
      (hessian_inner_nonneg_of_isLocalMin (hu2.sub hφ) hlm)
  exact (det_le_det_of_isPositive hφpos hdiff).trans (hdet x₀ hx₀)

/-- **Lemma A(c)** (`w2p:lem:A`), lower bound with constant right-hand side: a `C²` function,
convex on the open set `U`, with `det D²u ≥ lam` classically satisfies `det D²u ≥ lam` in the
viscosity sense (V1). -/
theorem detHessianGE_of_classical {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ} (hUo : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (huc : ConvexOn ℝ U u) (hdet : ∀ x ∈ U, lam ≤ (hessian u x).det) :
    DetHessianGE U u lam := by
  intro x₀ hx₀ φ hφ hmax
  have hu2 : ContDiffAt ℝ 2 u x₀ := hu.contDiffAt (hUo.mem_nhds hx₀)
  have hlm : IsLocalMin (φ - u) x₀ := by
    have := hmax.isLocalMax (hUo.mem_nhds hx₀)
    have h2 := this.neg
    convert h2 using 1
    funext y; simp
  have hupos : (hessian u x₀).IsPositive :=
    isPositive_of_inner (isSelfAdjoint_hessian hu2)
      (hessian_inner_nonneg_of_convexOn hu2 ⟨U, hUo.mem_nhds hx₀, huc⟩)
  have hdiff : (hessian φ x₀ - hessian u x₀).IsPositive := by
    rw [← hessian_sub hφ hu2]
    exact isPositive_of_inner (isSelfAdjoint_hessian (hφ.sub hu2))
      (hessian_inner_nonneg_of_isLocalMin (hφ.sub hu2) hlm)
  exact (hdet x₀ hx₀).trans (det_le_det_of_isPositive hupos hdiff)

/-! ### Lemma 4A -/

/-- **Lemma 4A (a)** (`w2p:lem:4A`). Let `U` be a bounded convex domain, `u ∈ C(closure U)`
with `det D²u ≤ Λ` in `U` in the viscosity sense, and `q ∈ C(closure U) ∩ C²(U)` convex on `U`
with `det D²q ≥ Λ` in `U`. If `q ≤ u` on `∂U` then `q ≤ u` in `U`. (Convexity of `u` and of `U`
is not used.) -/
theorem le_of_detHessianLE_of_det_ge [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    {u q : EuclideanSpace ℝ (Fin n) → ℝ} {Lam : ℝ} (hLam : 0 < Lam) (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hu : ContinuousOn u (closure U)) (hLE : DetHessianLE U u Lam)
    (hq : ContinuousOn q (closure U)) (hq2 : ContDiffOn ℝ 2 q U) (hqc : ConvexOn ℝ U q)
    (hdet : ∀ x ∈ U, Lam ≤ (hessian q x).det) (hbd : ∀ x ∈ frontier U, q x ≤ u x) :
    ∀ x ∈ U, q x ≤ u x :=
  le_of_detHessianLE_of_le_det hUo hUb hu hq hq2 hqc hLam hLE hdet hbd

/-- **Lemma 4A (b)** (`w2p:lem:4A`). Let `U` be a bounded convex domain, `u ∈ C(closure U)`
with `det D²u ≥ λ > 0` in `U` in the viscosity sense, and `q ∈ C(closure U) ∩ C²(U)` with
`det D²q ≤ λ` in `U`. If `q ≥ u` on `∂U` then `q ≥ u` in `U`. (Convexity is not used.) -/
theorem le_of_detHessianGE_of_le_det [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    {u q : EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ} (hlam : 0 < lam) (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hu : ContinuousOn u (closure U)) (hGE : DetHessianGE U u lam)
    (hq : ContinuousOn q (closure U)) (hq2 : ContDiffOn ℝ 2 q U)
    (hdet : ∀ x ∈ U, (hessian q x).det ≤ lam) (hbd : ∀ x ∈ frontier U, u x ≤ q x) :
    ∀ x ∈ U, u x ≤ q x :=
  le_of_detHessianGE_of_det_le hUo hUb hu hq hq2 hlam hGE hdet hbd

end MongeAmpere

end
