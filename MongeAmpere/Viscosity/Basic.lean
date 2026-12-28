/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.StrictConvexity.DetHessianGE
public import MongeAmpere.Statements.StrictConvexity.DetHessianLE
public import MongeAmpere.Basic.Hessian
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Basic lemmas on viscosity Monge–Ampère inequalities

Elementary properties of the predicates `MongeAmpere.DetHessianGE` and
`MongeAmpere.DetHessianLE` of Definition 0.1 (`def:viscosity`): monotonicity in the constant,
dependence only on the values of the function on the set, restriction to relatively open subsets
(`def:viscosity#restrict`), and the affine invariance of Lemma A (`lem:A`) with its corollaries.

None of the results needs the set `U` to be open or convex, nor the function to be convex.
-/

public section

namespace MongeAmpere

open Topology Set Filter
open scoped RealInnerProductSpace Pointwise

variable {n : ℕ} {U V : Set (EuclideanSpace ℝ (Fin n))} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam lam' Lam Lam' : ℝ}

/-! ### Monotonicity in the constant -/

/-- A viscosity lower bound `det D²u ≥ lam` implies every weaker lower bound. -/
theorem DetHessianGE.mono_const (h : DetHessianGE U u lam) (hl : lam' ≤ lam) :
    DetHessianGE U u lam' :=
  fun x hx φ hφ hmax => hl.trans (h x hx φ hφ hmax)

/-- A viscosity upper bound `det D²u ≤ Lam` implies every weaker upper bound. -/
theorem DetHessianLE.mono_const (h : DetHessianLE U u Lam) (hl : Lam ≤ Lam') :
    DetHessianLE U u Lam' :=
  fun x hx φ hφ hconv hmin => (h x hx φ hφ hconv hmin).trans hl

/-! ### Dependence only on the values on `U` -/

/-- The viscosity lower bound in `U` depends only on the values of the function on `U`. -/
theorem DetHessianGE.congr (h : DetHessianGE U u lam) (huv : EqOn u v U) :
    DetHessianGE U v lam := by
  intro x hx φ hφ hmax
  refine h x hx φ hφ ?_
  filter_upwards [hmax, self_mem_nhdsWithin] with y hy hyU
  simpa only [Pi.sub_apply, huv hyU, huv hx] using hy

/-- The viscosity upper bound in `U` depends only on the values of the function on `U`. -/
theorem DetHessianLE.congr (h : DetHessianLE U u Lam) (huv : EqOn u v U) :
    DetHessianLE U v Lam := by
  intro x hx φ hφ hconv hmin
  refine h x hx φ hφ hconv ?_
  filter_upwards [hmin, self_mem_nhdsWithin] with y hy hyU
  simpa only [Pi.sub_apply, huv hyU, huv hx] using hy

/-! ### Restriction -/

/-- Restriction of a viscosity lower bound to a relatively open subset
(`def:viscosity#restrict`). -/
theorem DetHessianGE.mono_of_mem_nhdsWithin (h : DetHessianGE U u lam) (hVU : V ⊆ U)
    (hV : ∀ x ∈ V, V ∈ 𝓝[U] x) : DetHessianGE V u lam :=
  fun x hx φ hφ hmax =>
    h x (hVU hx) φ hφ (IsMaxFilter.filter_mono hmax (nhdsWithin_le_iff.2 (hV x hx)))

/-- Restriction of a viscosity upper bound to a relatively open subset
(`def:viscosity#restrict`). -/
theorem DetHessianLE.mono_of_mem_nhdsWithin (h : DetHessianLE U u Lam) (hVU : V ⊆ U)
    (hV : ∀ x ∈ V, V ∈ 𝓝[U] x) : DetHessianLE V u Lam :=
  fun x hx φ hφ hconv hmin =>
    h x (hVU hx) φ hφ hconv (IsMinFilter.filter_mono hmin (nhdsWithin_le_iff.2 (hV x hx)))

/-- Restriction of a viscosity lower bound to an open subset (`def:viscosity#restrict`). -/
theorem DetHessianGE.mono (hV : IsOpen V) (hVU : V ⊆ U) (h : DetHessianGE U u lam) :
    DetHessianGE V u lam :=
  h.mono_of_mem_nhdsWithin hVU fun _ hx => mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hx)

/-- Restriction of a viscosity upper bound to an open subset (`def:viscosity#restrict`). -/
theorem DetHessianLE.mono (hV : IsOpen V) (hVU : V ⊆ U) (h : DetHessianLE U u Lam) :
    DetHessianLE V u Lam :=
  h.mono_of_mem_nhdsWithin hVU fun _ hx => mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hx)

/-! ### Lemma A: affine invariance -/

/-- The determinant of a continuous linear equivalence is nonzero. -/
theorem det_continuousLinearEquiv_ne_zero
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det ≠ 0 :=
  A.toLinearEquiv.isUnit_det'.ne_zero

private theorem sub_affine_comp_eq (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (b p : EuclideanSpace ℝ (Fin n)) (a : ℝ) {c : ℝ} (hc : c ≠ 0)
    (u φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (u - fun x => (φ (A x + b) - (⟪p, A x + b⟫ + a)) / c) x =
      (((fun X => c * u (A.symm (X - b)) + (⟪p, X⟫ + a)) - φ) (A x + b)) / c := by
  simp only [Pi.sub_apply, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
  field_simp
  ring

private theorem tendsto_affine_image (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) (U : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun x => A x + b) (𝓝[U] x) (𝓝[(fun x => A x + b) '' U] (A x + b)) :=
  ContinuousWithinAt.tendsto_nhdsWithin (f := fun x => A x + b)
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) => A x + b).continuousWithinAt
        (mapsTo_image _ _)

/-- **Lemma A** (`lem:A`), lower bound. If `det D²u ≥ lam` in `U` in the viscosity sense, then
`w X = c * u (T⁻¹ X) + ℓ X` satisfies `det D²w ≥ lam * c ^ n / (det A) ^ 2` in `T '' U`, where
`T x = A x + b` and `ℓ X = ⟪p, X⟫ + a`. -/
theorem DetHessianGE.affine_image (h : DetHessianGE U u lam)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (b p : EuclideanSpace ℝ (Fin n))
    (a : ℝ) {c : ℝ} (hc : 0 < c) :
    DetHessianGE ((fun x => A x + b) '' U) (fun X => c * u (A.symm (X - b)) + (⟪p, X⟫ + a))
      (lam * c ^ n / (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det ^ 2) := by
  rintro _ ⟨x₀, hx₀, rfl⟩ φ hφ hmax
  have key : lam ≤ (hessian (fun x => (φ (A x + b) - (⟪p, A x + b⟫ + a)) / c) x₀).det := by
    refine h x₀ hx₀ _ (contDiffAt_affine_comp A b p a c hφ) ?_
    filter_upwards [(tendsto_affine_image A b U x₀).eventually hmax] with x hx
    rw [sub_affine_comp_eq A b p a hc.ne', sub_affine_comp_eq A b p a hc.ne']
    exact div_le_div_of_nonneg_right hx hc.le
  rw [det_hessian_affine_comp A b p a c hφ, le_div_iff₀ (pow_pos hc n)] at key
  rw [div_le_iff₀ (by have := det_continuousLinearEquiv_ne_zero A; positivity)]
  exact key

/-- **Lemma A** (`lem:A`), upper bound. If `det D²u ≤ Lam` in `U` in the viscosity sense, then
`w X = c * u (T⁻¹ X) + ℓ X` satisfies `det D²w ≤ Lam * c ^ n / (det A) ^ 2` in `T '' U`, where
`T x = A x + b` and `ℓ X = ⟪p, X⟫ + a`. -/
theorem DetHessianLE.affine_image (h : DetHessianLE U u Lam)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (b p : EuclideanSpace ℝ (Fin n))
    (a : ℝ) {c : ℝ} (hc : 0 < c) :
    DetHessianLE ((fun x => A x + b) '' U) (fun X => c * u (A.symm (X - b)) + (⟪p, X⟫ + a))
      (Lam * c ^ n / (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det ^ 2) := by
  rintro _ ⟨x₀, hx₀, rfl⟩ φ hφ ⟨s, hs, hconv⟩ hmin
  have hT : ∀ (x y : EuclideanSpace ℝ (Fin n)) (α β : ℝ), α + β = 1 →
      A (α • x + β • y) + b = α • (A x + b) + β • (A y + b) := fun x y α β hαβ => by
    have hα : α = 1 - β := by linarith
    simp only [map_add, map_smul, hα]
    module
  have key : (hessian (fun x => (φ (A x + b) - (⟪p, A x + b⟫ + a)) / c) x₀).det ≤ Lam := by
    refine h x₀ hx₀ _ (contDiffAt_affine_comp A b p a c hφ)
      ⟨(fun x => A x + b) ⁻¹' s, ?_, ?_, ?_⟩ ?_
    · have hc' : Continuous fun x : EuclideanSpace ℝ (Fin n) => A x + b := by fun_prop
      exact hc'.continuousAt.preimage_mem_nhds hs
    · intro x hx y hy α β hα hβ hαβ
      rw [mem_preimage, hT x y α β hαβ]
      exact hconv.1 hx hy hα hβ hαβ
    · intro x hx y hy α β hα hβ hαβ
      have h1 := hconv.2 hx hy hα hβ hαβ
      simp only [smul_eq_mul] at h1 ⊢
      rw [hT x y α β hαβ, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have hα' : α = 1 - β := by linarith
      rw [show α * ((φ (A x + b) - (⟪p, A x + b⟫ + a)) / c) +
          β * ((φ (A y + b) - (⟪p, A y + b⟫ + a)) / c) =
          (α * φ (A x + b) + β * φ (A y + b) -
            (α * ⟪p, A x + b⟫ + β * ⟪p, A y + b⟫ + a)) / c by rw [hα']; ring]
      exact div_le_div_of_nonneg_right (by linarith) hc.le
    · filter_upwards [(tendsto_affine_image A b U x₀).eventually hmin] with x hx
      rw [sub_affine_comp_eq A b p a hc.ne', sub_affine_comp_eq A b p a hc.ne']
      exact div_le_div_of_nonneg_right hx hc.le
  rw [det_hessian_affine_comp A b p a c hφ, div_le_iff₀ (pow_pos hc n)] at key
  rw [le_div_iff₀ (by have := det_continuousLinearEquiv_ne_zero A; positivity)]
  exact key

/-- **Lemma A** (`lem:A`), convexity (`lem:A#convexity`). If `u` is convex on `U`, then
`w X = c * u (T⁻¹ X) + ℓ X` is convex on `T '' U`. -/
theorem convexOn_affine_image (h : ConvexOn ℝ U u)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (b p : EuclideanSpace ℝ (Fin n))
    (a : ℝ) {c : ℝ} (hc : 0 < c) :
    ConvexOn ℝ ((fun x => A x + b) '' U) (fun X => c * u (A.symm (X - b)) + (⟪p, X⟫ + a)) := by
  have hT : ∀ (x y : EuclideanSpace ℝ (Fin n)) (α β : ℝ), α + β = 1 →
      α • (A x + b) + β • (A y + b) = A (α • x + β • y) + b := fun x y α β hαβ => by
    have hα : α = 1 - β := by linarith
    simp only [map_add, map_smul, hα]
    module
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ α β hα hβ hαβ
    exact ⟨α • x + β • y, h.1 hx hy hα hβ hαβ, (hT x y α β hαβ).symm⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ α β hα hβ hαβ
    have h1 := h.2 hx hy hα hβ hαβ
    simp only [smul_eq_mul] at h1 ⊢
    have h2 : ⟪p, A (α • x + β • y) + b⟫ = α * ⟪p, A x + b⟫ + β * ⟪p, A y + b⟫ := by
      rw [← hT x y α β hαβ, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [hT x y α β hαβ]
    simp only [add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply, h2]
    have h3 := mul_le_mul_of_nonneg_left h1 hc.le
    have hα' : α = 1 - β := by linarith
    subst hα'
    linarith

/-! ### Corollaries of Lemma A -/

private theorem det_id_eq_one :
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).det = 1 :=
  LinearMap.det_id

/-- Adding an affine function preserves a viscosity lower bound (`lem:A` with `T = id`,
`c = 1`). -/
theorem DetHessianGE.add_affine (h : DetHessianGE U u lam) (p : EuclideanSpace ℝ (Fin n)) (a : ℝ) :
    DetHessianGE U (fun x => u x + (⟪p, x⟫ + a)) lam := by
  have key := h.affine_image (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) 0 p a one_pos
  simpa [det_id_eq_one] using key

/-- Adding an affine function preserves a viscosity upper bound (`lem:A` with `T = id`,
`c = 1`). -/
theorem DetHessianLE.add_affine (h : DetHessianLE U u Lam) (p : EuclideanSpace ℝ (Fin n)) (a : ℝ) :
    DetHessianLE U (fun x => u x + (⟪p, x⟫ + a)) Lam := by
  have key := h.affine_image (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) 0 p a one_pos
  simpa [det_id_eq_one] using key

/-- Subtracting an affine function preserves a viscosity lower bound (`lem:A` with `T = id`,
`c = 1`). -/
theorem DetHessianGE.sub_affine (h : DetHessianGE U u lam) (p : EuclideanSpace ℝ (Fin n)) (a : ℝ) :
    DetHessianGE U (fun x => u x - (⟪p, x⟫ + a)) lam := by
  have key := h.add_affine (-p) (-a)
  have e : (fun x => u x + (⟪-p, x⟫ + -a)) = fun x => u x - (⟪p, x⟫ + a) := by
    funext x
    rw [inner_neg_left]
    ring
  rwa [e] at key

/-- Subtracting an affine function preserves a viscosity upper bound (`lem:A` with `T = id`,
`c = 1`). -/
theorem DetHessianLE.sub_affine (h : DetHessianLE U u Lam) (p : EuclideanSpace ℝ (Fin n)) (a : ℝ) :
    DetHessianLE U (fun x => u x - (⟪p, x⟫ + a)) Lam := by
  have key := h.add_affine (-p) (-a)
  have e : (fun x => u x + (⟪-p, x⟫ + -a)) = fun x => u x - (⟪p, x⟫ + a) := by
    funext x
    rw [inner_neg_left]
    ring
  rwa [e] at key

/-- Multiplying the function by `c > 0` multiplies a viscosity lower bound by `c ^ n`
(`lem:A` with `T = id`, `ℓ = 0`). -/
theorem DetHessianGE.const_mul (h : DetHessianGE U u lam) {c : ℝ} (hc : 0 < c) :
    DetHessianGE U (fun x => c * u x) (lam * c ^ n) := by
  have key := h.affine_image (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) 0 0 0 hc
  simpa [det_id_eq_one] using key

/-- Multiplying the function by `c > 0` multiplies a viscosity upper bound by `c ^ n`
(`lem:A` with `T = id`, `ℓ = 0`). -/
theorem DetHessianLE.const_mul (h : DetHessianLE U u Lam) {c : ℝ} (hc : 0 < c) :
    DetHessianLE U (fun x => c * u x) (Lam * c ^ n) := by
  have key := h.affine_image (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) 0 0 0 hc
  simpa [det_id_eq_one] using key

private theorem exists_dilationEquiv {R : ℝ} (hR : R ≠ 0) :
    ∃ A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n), (∀ x, A x = R⁻¹ • x) ∧
        (∀ x, A.symm x = R • x) ∧
      (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det = (R⁻¹) ^ n := by
  refine ⟨ContinuousLinearEquiv.equivOfInverse (R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ
      (Fin n)))
    (R • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) (fun x => by simp [smul_smul, hR])
    (fun x => by simp [smul_smul, hR]), fun x => rfl, fun x => rfl, ?_⟩
  change (R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).det = _
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
    finrank_euclideanSpace_fin]
  simp

private theorem dilation_image {R : ℝ}
    {A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)} (hA : ∀ x, A x = R⁻¹ • x)
    (U : Set (EuclideanSpace ℝ (Fin n))) : (fun x => A x + 0) '' U = R⁻¹ • U := by
  ext x
  simp [hA, mem_smul_set]

private theorem dilation_fun {R : ℝ} {A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA : ∀ x, A.symm x = R • x) (c : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    (fun X => c * u (A.symm (X - 0)) + (⟪(0 : EuclideanSpace ℝ (Fin n)), X⟫ + 0)) = fun x => c * u
        (R • x) := by
  funext x
  simp [hA]

/-- Dilation: if `det D²u ≥ lam` in `U`, then `x ↦ c * u (R • x)` satisfies
`det D²(·) ≥ lam * (c ^ n * R ^ (2 * n))` in `R⁻¹ • U` (`lem:A` with `T x = R⁻¹ • x`). -/
theorem DetHessianGE.dilation (h : DetHessianGE U u lam) {R c : ℝ} (hR : 0 < R) (hc : 0 < c) :
    DetHessianGE (R⁻¹ • U) (fun x => c * u (R • x)) (lam * (c ^ n * R ^ (2 * n))) := by
  obtain ⟨A, hA, hAs, hdet⟩ := exists_dilationEquiv (n := n) hR.ne'
  have key := h.affine_image A 0 0 0 hc
  rw [dilation_image hA, dilation_fun hAs, hdet] at key
  have e : lam * c ^ n / (R⁻¹ ^ n) ^ 2 = lam * (c ^ n * R ^ (2 * n)) := by
    rw [inv_pow, inv_pow, div_inv_eq_mul, ← pow_mul, mul_comm n 2, mul_assoc]
  rwa [e] at key

/-- Dilation: if `det D²u ≤ Lam` in `U`, then `x ↦ c * u (R • x)` satisfies
`det D²(·) ≤ Lam * (c ^ n * R ^ (2 * n))` in `R⁻¹ • U` (`lem:A` with `T x = R⁻¹ • x`). -/
theorem DetHessianLE.dilation (h : DetHessianLE U u Lam) {R c : ℝ} (hR : 0 < R) (hc : 0 < c) :
    DetHessianLE (R⁻¹ • U) (fun x => c * u (R • x)) (Lam * (c ^ n * R ^ (2 * n))) := by
  obtain ⟨A, hA, hAs, hdet⟩ := exists_dilationEquiv (n := n) hR.ne'
  have key := h.affine_image A 0 0 0 hc
  rw [dilation_image hA, dilation_fun hAs, hdet] at key
  have e : Lam * c ^ n / (R⁻¹ ^ n) ^ 2 = Lam * (c ^ n * R ^ (2 * n)) := by
    rw [inv_pow, inv_pow, div_inv_eq_mul, ← pow_mul, mul_comm n 2, mul_assoc]
  rwa [e] at key

/-- Dilation preserves convexity: if `u` is convex on `U`, then `x ↦ c * u (R • x)` is convex
on `R⁻¹ • U`. -/
theorem convexOn_dilation (h : ConvexOn ℝ U u) {R c : ℝ} (hR : 0 < R) (hc : 0 < c) :
    ConvexOn ℝ (R⁻¹ • U) (fun x => c * u (R • x)) := by
  obtain ⟨A, hA, hAs, -⟩ := exists_dilationEquiv (n := n) hR.ne'
  have key := convexOn_affine_image h A 0 0 0 hc
  rwa [dilation_image hA, dilation_fun hAs] at key

private theorem normalized_const (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hn : n ≠ 0) (lam : ℝ) :
    lam * (|(A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det| ^ (2 / n : ℝ)) ^ n /
        (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det ^ 2 = lam := by
  have hd := det_continuousLinearEquiv_ne_zero A
  rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
    div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hn), Real.rpow_two, sq_abs, mul_div_assoc,
    div_self (pow_ne_zero 2 hd), mul_one]

/-- **Lemma A** (`lem:A`), normalized form: with `c = |det A| ^ (2 / n)` and `n ≠ 0`, the
viscosity lower bound is unchanged. -/
theorem DetHessianGE.affine_image_normalized (h : DetHessianGE U u lam) (hn : n ≠ 0)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (b p : EuclideanSpace ℝ (Fin n))
        (a : ℝ) :
    DetHessianGE ((fun x => A x + b) '' U)
      (fun X => |(A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det| ^ (2 / n : ℝ) *
          u (A.symm (X - b)) + (⟪p, X⟫ + a))
      lam := by
  have key := h.affine_image A b p a
    (Real.rpow_pos_of_pos (abs_pos.2 (det_continuousLinearEquiv_ne_zero A)) (2 / n : ℝ))
  rwa [normalized_const A hn] at key

/-- **Lemma A** (`lem:A`), normalized form: with `c = |det A| ^ (2 / n)` and `n ≠ 0`, the
viscosity upper bound is unchanged. -/
theorem DetHessianLE.affine_image_normalized (h : DetHessianLE U u Lam) (hn : n ≠ 0)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (b p : EuclideanSpace ℝ (Fin n))
        (a : ℝ) :
    DetHessianLE ((fun x => A x + b) '' U)
      (fun X => |(A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det| ^ (2 / n : ℝ) *
          u (A.symm (X - b)) + (⟪p, X⟫ + a))
      Lam := by
  have key := h.affine_image A b p a
    (Real.rpow_pos_of_pos (abs_pos.2 (det_continuousLinearEquiv_ne_zero A)) (2 / n : ℝ))
  rwa [normalized_const A hn] at key

end MongeAmpere

end
