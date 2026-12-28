/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.ClassD
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Principal axes of an aligned linear map

For a linear map `D` of `ℝⁿ = ℝ^{m+1}` with `D e = m₀ e` and `D(e^⊥) ⊆ e^⊥`, an orthonormal frame
`Q` with `Q e_n = e` diagonalizes `|D x'|²` on `e^⊥`: `|D Q x'|² = ∑ λᵢ xᵢ²` (singular value
decomposition of `D|_{e^⊥}`, through the spectral theorem for `D* D` restricted to `e^⊥`). This
puts the boundary data of Savin's rescaling `v` (p. 15, (4.7)) in the diagonal form
`∑ aᵢ² xᵢ²` of the classes `D_μ(a₁, …, a_{n-1})`.
-/

public section

open Set Module
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryLocalization

open MongeAmpere.LocalizationClass

variable {m : ℕ}

local notation "F" => EuclideanSpace ℝ (Fin (m + 1))

/-- `(det A)² = det (⟪A eⱼ, A eₖ⟫)ⱼₖ` (Gram matrix in the standard basis). -/
theorem det_sq_eq_det_gram (A : F →L[ℝ] F) :
    (A : F →L[ℝ] F).det ^ 2 =
      (Matrix.of fun j k : Fin (m + 1) =>
        ⟪A (EuclideanSpace.single j 1), A (EuclideanSpace.single k 1)⟫).det := by
  classical
  set b := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis
  set M := LinearMap.toMatrix b b (A : F →ₗ[ℝ] F)
  have hdet : (A : F →L[ℝ] F).det = M.det := (LinearMap.det_toMatrix b _).symm
  have hG : (Matrix.of fun j k : Fin (m + 1) =>
      ⟪A (EuclideanSpace.single j 1), A (EuclideanSpace.single k 1)⟫) = M.transpose * M := by
    ext j k
    simp [M, b, Matrix.mul_apply, LinearMap.toMatrix_apply, PiLp.inner_apply, mul_comm]
  rw [hG, Matrix.det_mul, Matrix.det_transpose, hdet, sq]

/-- If `|A y|² = ∑ dⱼ yⱼ²` then `(det A)² = ∏ dⱼ`. -/
theorem det_sq_of_norm_sq (A : F →L[ℝ] F) (d : Fin (m + 1) → ℝ)
    (hA : ∀ y : F, ‖A y‖ ^ 2 = ∑ j, d j * y j ^ 2) : (A : F →L[ℝ] F).det ^ 2 = ∏ j, d j := by
  classical
  have hpol : ∀ y z : F, ⟪A y, A z⟫ = ∑ j, d j * (y j * z j) := fun y z => by
    have h1 := norm_add_sq_real (A y) (A z)
    rw [← map_add, hA, hA, hA] at h1
    have : ∑ j, d j * (y + z) j ^ 2 = ∑ j, d j * y j ^ 2 + 2 * ∑ j, d j * (y j * z j) +
        ∑ j, d j * z j ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [PiLp.add_apply]; ring
    linarith
  rw [det_sq_eq_det_gram]
  have : (Matrix.of fun j k : Fin (m + 1) =>
      ⟪A (EuclideanSpace.single j 1), A (EuclideanSpace.single k 1)⟫) = Matrix.diagonal d := by
    ext j k
    rw [Matrix.of_apply, hpol, Matrix.diagonal_apply]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  rw [this, Matrix.det_diagonal]

/-- **Principal axes.** For `D` with `D e = m₀ e`, `D(e^⊥) ⊆ e^⊥` there are an orthonormal
frame `Q` with `Q e_n = e` and `λ : Fin m → ℝ` with `|D Q x'|² = ∑ λᵢ xᵢ²` for the tangential
part `x' = x - x_n e_n`. -/
theorem exists_principal_axes {e : F} (he : ‖e‖ = 1) (D : F →L[ℝ] F) {m₀ : ℝ}
    (hDe : D e = m₀ • e) (hperp : ∀ y, ⟪y, e⟫ = 0 → ⟪D y, e⟫ = 0) :
    ∃ (Q : F ≃ₗᵢ[ℝ] F) (lam : Fin m → ℝ), Q (en m) = e ∧
      (∀ y : F, ‖D (Q (tanPart y))‖ ^ 2 = ∑ i, lam i * y (Fin.castSucc i) ^ 2) ∧
      (∏ i, lam i) * m₀ ^ 2 = (D : F →L[ℝ] F).det ^ 2 := by
  classical
  set K : Submodule ℝ F := (ℝ ∙ e)ᗮ with hK_def
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have : Fact (finrank ℝ F = m + 1) := ⟨by simp⟩
  have hfin : finrank ℝ K = m := Submodule.finrank_orthogonal_span_singleton he0
  have memK : ∀ w : F, w ∈ K ↔ ⟪w, e⟫ = 0 := fun w => by
    rw [hK_def, Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
  set B : F →ₗ[ℝ] F := (((ContinuousLinearMap.adjoint D).comp D : F →L[ℝ] F) : F →ₗ[ℝ] F)
    with hB_def
  have hBin : ∀ x y : F, ⟪B x, y⟫ = ⟪D x, D y⟫ := fun x y => by
    simp [hB_def, ContinuousLinearMap.adjoint_inner_left]
  have hBsym : B.IsSymmetric := fun x y => by
    rw [hBin, real_inner_comm (B y) x, hBin, real_inner_comm]
  have hBK : ∀ w ∈ K, B w ∈ K := fun w hw => by
    rw [memK] at hw ⊢
    rw [hBin, hDe, inner_smul_right, hperp w hw, mul_zero]
  have hT := hBsym.restrict_invariant hBK
  set T := B.restrict hBK
  set ob := hT.eigenvectorBasis hfin
  set lam := hT.eigenvalues hfin
  -- the frame
  set v : Fin (m + 1) → F := Fin.lastCases e (fun i => (ob i : F)) with hv_def
  have hv_last : v (Fin.last m) = e := by simp [hv_def]
  have hv_cs : ∀ i, v (Fin.castSucc i) = (ob i : F) := fun i => by simp [hv_def]
  have hobe : ∀ i, ⟪(ob i : F), e⟫ = 0 := fun i => (memK _).1 (ob i).property
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro j k
    refine Fin.lastCases ?_ (fun i => ?_) j <;> refine Fin.lastCases ?_ (fun l => ?_) k
    · rw [hv_last, real_inner_self_eq_norm_sq, he]; simp
    · rw [hv_last, hv_cs, real_inner_comm, hobe]
      simp [(Fin.castSucc_lt_last l).ne']
    · rw [hv_last, hv_cs, hobe]
      simp [(Fin.castSucc_lt_last i).ne]
    · rw [hv_cs, hv_cs]
      have := (orthonormal_iff_ite.1 ob.orthonormal) i l
      rw [Submodule.coe_inner] at this
      rw [this]
      simp [Fin.castSucc_inj]
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) :=
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  set obE := OrthonormalBasis.mk hon hsp
  set Q := obE.repr.symm with hQ_def
  have hQe : Q (en m) = e := by
    rw [hQ_def, en, OrthonormalBasis.repr_symm_single, OrthonormalBasis.coe_mk, hv_last]
  have hform : ∀ y : F, ‖D (Q (tanPart y))‖ ^ 2 = ∑ i, lam i * y (Fin.castSucc i) ^ 2 := by
    intro y
    -- `Q x' = ∑ xᵢ obᵢ ∈ K`
    set w : K := ob.repr.symm (WithLp.toLp 2 fun i => y (Fin.castSucc i)) with hw_def
    have hrepr : ∀ i, ob.repr w i = y (Fin.castSucc i) := fun i => by simp [hw_def]
    have hQ : obE.repr.symm (tanPart y) = (w : F) := by
      rw [← OrthonormalBasis.sum_repr_symm, Fin.sum_univ_castSucc, hw_def,
        ← OrthonormalBasis.sum_repr_symm, Submodule.coe_sum]
      have : (tanPart y).ofLp (Fin.last m) = 0 := xn_tanPart y
      rw [this, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [OrthonormalBasis.coe_mk, hv_cs, Submodule.coe_smul]
      congr 1
      exact tanPart_castSucc y i
    rw [hQ, ← real_inner_self_eq_norm_sq, ← hBin]
    have h1 : ⟪B (w : F), (w : F)⟫ = ⟪T w, w⟫ := by
      rw [Submodule.coe_inner]; rfl
    rw [h1, ← ob.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hT.eigenvectorBasis_apply_self_apply hfin, hrepr]
    simp only [lam, RCLike.ofReal_real_eq_id, id]; ring
  have hxnQ : ∀ y : F, ⟪Q y, e⟫ = xn y := fun y => by
    rw [← hQe, LinearIsometryEquiv.inner_map_map]
    simp [en, xn, EuclideanSpace.inner_single_right]
  have hfull : ∀ y : F, ‖D (Q y)‖ ^ 2 =
      ∑ j, (Fin.lastCases (m₀ ^ 2) lam j : ℝ) * y j ^ 2 := by
    intro y
    have hy : Q y = Q (tanPart y) + xn y • e := by
      rw [← hQe, ← map_smul, ← map_add, tanPart_add]
    have hperp' : ⟪D (Q (tanPart y)), e⟫ = 0 := hperp _ (by rw [hxnQ, xn_tanPart])
    rw [hy, map_add, map_smul, hDe, smul_smul, norm_add_sq_real, inner_smul_right, hperp',
      norm_smul, he, hform, Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Real.norm_eq_abs, mul_one, mul_zero,
      add_zero, sq_abs, xn]
    ring
  have hQdet : (Q.toContinuousLinearEquiv : F →L[ℝ] F).det ^ 2 = 1 := by
    rw [det_sq_of_norm_sq _ (fun _ => 1) fun y => ?_]
    · simp
    · simp only [one_mul]
      rw [show (Q.toContinuousLinearEquiv : F →L[ℝ] F) y = Q y from rfl,
        LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
  refine ⟨Q, lam, hQe, hform, ?_⟩
  have h1 := det_sq_of_norm_sq (D.comp (Q.toContinuousLinearEquiv : F →L[ℝ] F))
    (Fin.lastCases (m₀ ^ 2) lam) fun y => by simpa using hfull y
  have h2 : (D.comp (Q.toContinuousLinearEquiv : F →L[ℝ] F)).det =
      (D : F →L[ℝ] F).det * (Q.toContinuousLinearEquiv : F →L[ℝ] F).det :=
    LinearMap.det_comp _ _
  rw [h2, mul_pow, hQdet, mul_one, Fin.prod_univ_castSucc] at h1
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last] at h1
  exact h1.symm

end MongeAmpere.BoundaryLocalization

end
