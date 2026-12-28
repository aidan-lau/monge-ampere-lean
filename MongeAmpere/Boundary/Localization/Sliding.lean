/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.ConeImprovementInfiniteWeights
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Slidings along the `y` direction (Savin, Definition 5.3)

Source: O. Savin, JAMS 2013 (arXiv 1101.5436), §5, Definition 5.3, p. 18.

Write `x = (y, z, x_n)`, where `y` collects the tangential coordinates with finite weight
(`a i ≠ ⊤`) and `z` those with infinite weight (`a i = ⊤`). Savin's sliding along `y` is
`T x = x + ν₁ z₁ + … + ν_{n-k-1} z_{n-k-1} + ν_{n-k} x_n` with `νⱼ ∈ span{e₁, …, e_k}`: we encode
`T = id + ℓ` with `ℓ` continuous linear, `ℓ x` a `y`-vector (`IsY`) and `ℓ = 0` on `y`-vectors
(`IsSliding`); this is exactly Savin's family. Then `det T = 1` (`det_sliding`, block
triangular), `T` preserves `x_n` and inner products with vectors without `y`-components
(`IsZN`). `zPart a x` is the `z`-component of `x`.
-/

public section

open Set Filter Topology Metric MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace

namespace MongeAmpere.LocalizationClass

open MongeAmpere.BoundaryViscosity

variable {m : ℕ}

/-- Index `i` is a `y`-coordinate (finite weight). -/
@[expose] def IsYIdx (a : Fin m → EReal) (i : Fin (m + 1)) : Prop :=
  ∃ j, a j ≠ ⊤ ∧ i = Fin.castSucc j

/-- `v` has only `y`-components. -/
@[expose] def IsY (a : Fin m → EReal) (v : Ep m) : Prop := xn v = 0 ∧ Flat a v

/-- `w` has no `y`-components. -/
@[expose] def IsZN (a : Fin m → EReal) (w : Ep m) : Prop :=
  ∀ j, a j ≠ ⊤ → w (Fin.castSucc j) = 0

/-- **Savin, Definition 5.3**: `T = id + ℓ` is a sliding along the `y` direction. -/
@[expose] def IsSliding (a : Fin m → EReal) (ℓ : Ep m →L[ℝ] Ep m) : Prop :=
  (∀ x, IsY a (ℓ x)) ∧ ∀ x, IsY a x → ℓ x = 0

open Classical in
/-- The `z`-component of `x` (coordinates with infinite weight). -/
@[expose] noncomputable def zPart (a : Fin m → EReal) (x : Ep m) : Ep m :=
  WithLp.toLp 2 (fun i => if ∃ j, a j = ⊤ ∧ i = Fin.castSucc j then x i else 0)

/-! ### Coordinates -/

theorem apply_eq_zero_of_isY {a : Fin m → EReal} {v : Ep m} (hv : IsY a v) {i : Fin (m + 1)}
    (hi : ¬IsYIdx a i) : v i = 0 := by
  induction i using Fin.lastCases with
  | last => exact hv.1
  | cast j =>
    by_cases hj : a j = ⊤
    · exact hv.2 j hj
    · exact absurd ⟨j, hj, rfl⟩ hi

theorem isY_single {a : Fin m → EReal} {i : Fin (m + 1)} (hi : IsYIdx a i) :
    IsY a (EuclideanSpace.single i 1) := by
  obtain ⟨j, hj, rfl⟩ := hi
  refine ⟨by simp [xn, Fin.castSucc_ne_last], fun j' hj' => ?_⟩
  have : j' ≠ j := fun h => hj (h ▸ hj')
  simp [this]

theorem inner_eq_zero_of_isY {a : Fin m → EReal} {v w : Ep m} (hv : IsY a v) (hw : IsZN a w) :
    ⟪v, w⟫ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : IsYIdx a i
  · obtain ⟨j, hj, rfl⟩ := hi
    simp [hw j hj]
  · simp [apply_eq_zero_of_isY hv hi]

theorem isY_zero (a : Fin m → EReal) : IsY a 0 := ⟨rfl, fun _ _ => rfl⟩

/-! ### Slidings -/

namespace IsSliding

variable {a : Fin m → EReal} {ℓ : Ep m →L[ℝ] Ep m}

theorem apply_apply (hℓ : IsSliding a ℓ) (x : Ep m) : ℓ (ℓ x) = 0 := hℓ.2 _ (hℓ.1 x)

theorem xn_add (hℓ : IsSliding a ℓ) (x : Ep m) : xn (x + ℓ x) = xn x := by
  rw [LocalizationClass.xn_add, (hℓ.1 x).1, add_zero]

theorem inner_add {w : Ep m} (hℓ : IsSliding a ℓ) (hw : IsZN a w) (x : Ep m) :
    ⟪w, x + ℓ x⟫ = ⟪w, x⟫ := by
  rw [inner_add_right, real_inner_comm (ℓ x) w, inner_eq_zero_of_isY (hℓ.1 x) hw, add_zero]

/-- The sliding as a continuous linear equivalence, with inverse `id - ℓ`. -/
@[expose] noncomputable def equiv (hℓ : IsSliding a ℓ) : Ep m ≃L[ℝ] Ep m :=
  ContinuousLinearEquiv.ofContinuousLinearMap (ContinuousLinearMap.id ℝ (Ep m) + ℓ)
    (ContinuousLinearMap.id ℝ (Ep m) - ℓ)
    (by ext1 x; simp [hℓ.apply_apply]) (by ext1 x; simp [hℓ.apply_apply])

theorem equiv_apply (hℓ : IsSliding a ℓ) (x : Ep m) : hℓ.equiv x = x + ℓ x := rfl

/-- **Savin p. 18**: `det T = 1`. -/
theorem det (hℓ : IsSliding a ℓ) : (ContinuousLinearMap.id ℝ (Ep m) + ℓ).det = 1 := by
  classical
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis]
  set M := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis
    ((ContinuousLinearMap.id ℝ (Ep m) + ℓ : Ep m →L[ℝ] Ep m) : Ep m →ₗ[ℝ] Ep m) with hM
  let b : Fin (m + 1) → ℕ := fun i => if IsYIdx a i then 0 else 1
  have hentry : ∀ i j, M i j = (if i = j then 1 else 0) + ℓ (EuclideanSpace.single j 1) i := by
    intro i j
    rw [hM, LinearMap.toMatrix_apply]
    simp [PiLp.single_apply]
  have hzero : ∀ i j, (IsYIdx a j ∨ ¬IsYIdx a i) → ℓ (EuclideanSpace.single j 1) i = 0 := by
    intro i j h
    rcases h with h | h
    · rw [hℓ.2 _ (isY_single h)]; rfl
    · exact apply_eq_zero_of_isY (hℓ.1 _) h
  have hbt : M.BlockTriangular b := by
    intro i j hij
    simp only [b] at hij
    by_cases hjY : IsYIdx a j
    · by_cases hiY : IsYIdx a i
      · simp [hiY, hjY] at hij
      · rw [hentry, hzero i j (Or.inl hjY)]
        have : i ≠ j := fun h => hiY (h ▸ hjY)
        simp [this]
    · simp only [hjY, ite_false] at hij
      split_ifs at hij <;> omega
  rw [hbt.det]
  refine Finset.prod_eq_one fun k _ => ?_
  have : M.toSquareBlock b k = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rw [Matrix.toSquareBlock_def, Matrix.toBlock_apply, hentry]
    have h0 : ℓ (EuclideanSpace.single j 1) i = 0 := by
      apply hzero
      by_cases hjY : IsYIdx a j
      · exact Or.inl hjY
      · right
        intro hiY
        have h1 : b i = 0 := by simp [b, hiY]
        have h2 : b j = 1 := by simp [b, hjY]
        have hi' : b i = k := hi
        have hj' : b j = k := hj
        omega
    rw [h0, add_zero, Matrix.one_apply]
    simp [Subtype.ext_iff]
  rw [this, Matrix.det_one]

theorem det_equiv (hℓ : IsSliding a ℓ) :
    ((hℓ.equiv : Ep m ≃L[ℝ] Ep m) : Ep m →L[ℝ] Ep m).det = 1 := hℓ.det

/-- `T` preserves Lebesgue measure. -/
theorem volume_preimage (hℓ : IsSliding a ℓ) (s : Set (Ep m)) :
    volume ((fun x => x + ℓ x) ⁻¹' s) = volume s := by
  have h := Measure.addHaar_preimage_continuousLinearMap (μ := volume)
    (f := ContinuousLinearMap.id ℝ (Ep m) + ℓ) (by rw [← ContinuousLinearMap.det, hℓ.det]; simp) s
  rw [← ContinuousLinearMap.det, hℓ.det] at h
  convert h using 2
  · rfl
  · simp

end IsSliding

/-! ### The `z`-component -/

theorem zPart_apply (a : Fin m → EReal) (x : Ep m) (i : Fin (m + 1)) :
    zPart a x i = if ∃ j, a j = ⊤ ∧ i = Fin.castSucc j then x i else 0 := by
  classical
  simp [zPart]

theorem isZN_zPart (a : Fin m → EReal) (x : Ep m) : IsZN a (zPart a x) := by
  intro j hj
  rw [zPart_apply]
  refine ite_eq_right_iff.2 fun h => absurd h ?_
  rintro ⟨j', hj', hjj⟩
  exact hj (Fin.castSucc_injective _ hjj ▸ hj')

theorem xn_zPart (a : Fin m → EReal) (x : Ep m) : xn (zPart a x) = 0 := by
  rw [xn, zPart_apply]
  refine ite_eq_right_iff.2 fun h => absurd h ?_
  rintro ⟨j, -, hj⟩
  exact Fin.castSucc_ne_last j hj.symm

/-- For `e` without `y`- and `x_n`-components, `⟪e, x⟫ = ⟪e, z⟫`. -/
theorem inner_zPart {a : Fin m → EReal} {e : Ep m} (he : IsZN a e) (hen : xn e = 0) (x : Ep m) :
    ⟪e, x⟫ = ⟪e, zPart a x⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zPart_apply]
  split_ifs with h
  · rfl
  · have : e i = 0 := by
      induction i using Fin.lastCases with
      | last => exact hen
      | cast j =>
        by_cases hj : a j = ⊤
        · exact absurd ⟨j, hj, rfl⟩ h
        · exact he j hj
    simp [this]

theorem norm_zPart_le (a : Fin m → EReal) (x : Ep m) : ‖zPart a x‖ ≤ ‖x‖ := by
  have h : ‖zPart a x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [zPart_apply]
    split_ifs
    · exact le_rfl
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
  by_contra hc
  push Not at hc
  nlinarith [mul_self_lt_mul_self (norm_nonneg x) hc]

theorem continuous_zPart (a : Fin m → EReal) : Continuous (zPart a) := by
  classical
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  split_ifs
  · exact PiLp.continuous_apply 2 _ i
  · exact continuous_const

/-- A unit vector `e` in the `z`-subspace with `⟪e, x⟫ = |z|` (needs a coordinate of infinite
weight). -/
theorem exists_unit_z {a : Fin m → EReal} (htop : ∃ j, a j = ⊤) (x : Ep m) :
    ∃ e : Ep m, ‖e‖ = 1 ∧ xn e = 0 ∧ IsZN a e ∧ ⟪e, x⟫ = ‖zPart a x‖ := by
  by_cases hx : zPart a x = 0
  · obtain ⟨j₀, hj₀⟩ := htop
    have hzn : IsZN a (EuclideanSpace.single (Fin.castSucc j₀) (1 : ℝ)) := by
      intro j hj
      have : j ≠ j₀ := fun h => hj (h ▸ hj₀)
      simp [this]
    have hxn : xn (EuclideanSpace.single (Fin.castSucc j₀) (1 : ℝ) : Ep m) = 0 := by
      simp [xn, Fin.castSucc_ne_last]
    refine ⟨EuclideanSpace.single (Fin.castSucc j₀) 1, by simp, hxn, hzn, ?_⟩
    rw [inner_zPart hzn hxn, hx, norm_zero, inner_zero_right]
  · have hpos : 0 < ‖zPart a x‖ := norm_pos_iff.2 hx
    have hzn : IsZN a (‖zPart a x‖⁻¹ • zPart a x) := fun j hj => by
      simp [isZN_zPart a x j hj]
    have hxn : xn (‖zPart a x‖⁻¹ • zPart a x) = 0 := by rw [xn_smul, xn_zPart, mul_zero]
    refine ⟨‖zPart a x‖⁻¹ • zPart a x, ?_, hxn, hzn, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    · rw [inner_zPart hzn hxn, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp

end MongeAmpere.LocalizationClass

end
