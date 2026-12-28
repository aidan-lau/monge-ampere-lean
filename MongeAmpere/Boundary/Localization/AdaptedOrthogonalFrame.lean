/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.ClassDLinearTransport
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The frame of Savin (5.20)

Savin (p. 21): "For any ellipsoid `E_h` … we can find `T_h`, a sliding along the `y` direction, such
that `T_h E_h = |E_h|^{1/n} A B₁`, with a matrix `A` that leaves the `(y, 0, 0)` and `(0, z, x_n)`
subspaces invariant … By choosing an appropriate system of coordinates in the `y` and `z` variables
we may assume … `A₁ = diag(β₁, …, β_k)`."

For an invertible `A` (the John map of a section) we build an orthogonal frame `O` such that
`P = A⁻¹ O` keeps the `y`-subspace, has `x_n(P v) = θ₀ x_n(v)` with `θ₀ > 0`, and is diagonal
on `y`-vectors: `|P v|² = Σ lvᵢ² vᵢ²` (`exists_frame`). The frame is made of an eigenbasis of
`(A⁻¹)* A⁻¹` compressed to `V₁ = A(y-subspace)` (spectral theorem), an orthonormal basis of
`V₁^⊥ ∩ V₂` with `V₂ = A{x_n = 0}`, and the unit normal of `V₂`. Unlike Savin we do not
separate `P` into a sliding and a block matrix: the sliding is extracted later, from `P`.
-/

public section

open Set Module
open scoped RealInnerProductSpace

namespace MongeAmpere.LocalizationClass

variable {m : ℕ}

/-- The `y`-coordinates (finite weights). -/
abbrev YIdx (a : Fin m → EReal) := {i : Fin m // a i ≠ ⊤}

/-- The embedding of `ℝ^{y}` into `ℝⁿ`. -/
@[expose] noncomputable def yEmb (a : Fin m → EReal) : EuclideanSpace ℝ (YIdx a) →ₗ[ℝ] Ep m where
  toFun c := WithLp.toLp 2 (fun j => Fin.lastCases (0 : ℝ)
    (fun i => if h : a i ≠ ⊤ then c ⟨i, h⟩ else 0) j)
  map_add' c d := by
    ext j
    induction j using Fin.lastCases with
    | last => simp
    | cast i => by_cases h : a i = ⊤ <;> simp [h]
  map_smul' t c := by
    ext j
    induction j using Fin.lastCases with
    | last => simp
    | cast i => by_cases h : a i = ⊤ <;> simp [h]

theorem yEmb_castSucc (a : Fin m → EReal) (c : EuclideanSpace ℝ (YIdx a)) (i : Fin m) :
    yEmb a c (Fin.castSucc i) = if h : a i ≠ ⊤ then c ⟨i, h⟩ else 0 := by
  simp [yEmb]

theorem yEmb_last (a : Fin m → EReal) (c : EuclideanSpace ℝ (YIdx a)) :
    yEmb a c (Fin.last m) = 0 := by
  simp [yEmb]

theorem isY_yEmb (a : Fin m → EReal) (c : EuclideanSpace ℝ (YIdx a)) : IsY a (yEmb a c) :=
  ⟨yEmb_last a c, fun i hi => by rw [yEmb_castSucc]; simp [hi]⟩

theorem yEmb_coords {a : Fin m → EReal} {v : Ep m} (hv : IsY a v) :
    yEmb a (WithLp.toLp 2 fun i : YIdx a => v (Fin.castSucc i.val)) = v := by
  ext j
  induction j using Fin.lastCases with
  | last => rw [yEmb_last]; exact hv.1.symm
  | cast i =>
    rw [yEmb_castSucc]
    by_cases h : a i ≠ ⊤
    · simp [h]
    · simp only [h, dite_false]; exact (hv.2 i (not_not.1 h)).symm

theorem yEmb_injective (a : Fin m → EReal) : Function.Injective (yEmb a) := by
  intro c d hcd
  ext i
  have := congrArg (fun v : Ep m => v (Fin.castSucc i.val)) hcd
  simpa [yEmb_castSucc, i.property] using this

theorem sum_ite_top {M : Type*} [AddCommMonoid M] (a : Fin m → EReal) (g : Fin m → M) :
    ∑ i, (if a i = ⊤ then 0 else g i) = ∑ i : YIdx a, g i.val := by
  classical
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
  exact Finset.sum_subtype _ (fun i => by simp) g

/-- **The frame of (5.20).** -/
theorem exists_frame (a : Fin m → EReal) (A : Ep m ≃L[ℝ] Ep m) :
    ∃ (O : Ep m ≃ₗᵢ[ℝ] Ep m) (lv : Fin m → ℝ) (θ₀ : ℝ), 0 < θ₀ ∧ (∀ i, 0 ≤ lv i) ∧
      (∀ v, IsY a v → IsY a (A.symm (O v))) ∧ (∀ v, IsY a v → IsY a (O.symm (A v))) ∧
      (∀ v, xn (A.symm (O v)) = θ₀ * xn v) ∧
      (∀ v, IsY a v → ‖A.symm (O v)‖ ^ 2 = finSq (wtE a lv) v) := by
  classical
  -- the subspaces
  set V₁ : Submodule ℝ (Ep m) := LinearMap.range ((A : Ep m →ₗ[ℝ] Ep m) ∘ₗ yEmb a) with hV₁
  have hinj : Function.Injective ((A : Ep m →ₗ[ℝ] Ep m) ∘ₗ yEmb a) :=
    A.injective.comp (yEmb_injective a)
  have hr₁ : finrank ℝ V₁ = Fintype.card (YIdx a) := by
    rw [hV₁, LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace]
  have hAV₁ : ∀ v, IsY a v → A v ∈ V₁ := fun v hv =>
    ⟨WithLp.toLp 2 fun i : YIdx a => v (Fin.castSucc i.val), by
      simp only [LinearMap.coe_comp, Function.comp_apply, yEmb_coords hv]; rfl⟩
  have hV₁Y : ∀ x ∈ V₁, IsY a (A.symm x) := by
    rintro _ ⟨c, rfl⟩
    simpa using isY_yEmb a c
  set ν : Ep m := ContinuousLinearMap.adjoint (A.symm : Ep m →L[ℝ] Ep m) (en m) with hνdef
  have hν : ∀ x, ⟪ν, x⟫ = xn (A.symm x) := fun x => by
    rw [hνdef, ContinuousLinearMap.adjoint_inner_left, inner_en]; rfl
  have hν0 : ν ≠ 0 := fun h => by
    have := hν (A (en m))
    rw [h, inner_zero_left, A.symm_apply_apply, xn_en] at this
    exact zero_ne_one this
  set V₂ : Submodule ℝ (Ep m) := (ℝ ∙ ν)ᗮ with hV₂
  have memV₂ : ∀ x, x ∈ V₂ ↔ xn (A.symm x) = 0 := fun x => by
    rw [hV₂, Submodule.mem_orthogonal_singleton_iff_inner_right, hν]
  have hV₁₂ : V₁ ≤ V₂ := fun x hx => (memV₂ x).2 (hV₁Y x hx).1
  have : Fact (finrank ℝ (Ep m) = m + 1) := ⟨by simp⟩
  have hr₂ : finrank ℝ V₂ = m := Submodule.finrank_orthogonal_span_singleton hν0
  set W : Submodule ℝ (Ep m) := V₁ᗮ ⊓ V₂ with hW
  have hrW : finrank ℝ W = Fintype.card {i : Fin m // ¬ a i ≠ ⊤} := by
    have h1 : finrank ℝ V₁ + finrank ℝ W = finrank ℝ V₂ :=
      Submodule.finrank_add_inf_finrank_orthogonal hV₁₂
    rw [hr₁, hr₂] at h1
    have h2 : Fintype.card {i : Fin m // ¬ a i ≠ ⊤} = m - Fintype.card (YIdx a) := by
      have := Fintype.card_subtype_compl (fun i : Fin m => a i ≠ ⊤)
      rw [Fintype.card_fin] at this
      exact this
    rw [h2]; omega
  -- the eigenbasis on `V₁`
  set B : V₁ →ₗ[ℝ] Ep m := (A.symm : Ep m →ₗ[ℝ] Ep m) ∘ₗ V₁.subtype with hB
  set T : V₁ →ₗ[ℝ] V₁ := LinearMap.adjoint B ∘ₗ B with hTdef
  have hTin : ∀ x y : V₁, ⟪T x, y⟫ = ⟪B x, B y⟫ := fun x y => by
    rw [hTdef, LinearMap.comp_apply, LinearMap.adjoint_inner_left]
  have hT : T.IsSymmetric := fun x y => by
    rw [hTin, real_inner_comm (T y) x, hTin, real_inner_comm]
  set ob := hT.eigenvectorBasis hr₁ with hob
  set ev := hT.eigenvalues hr₁ with hev
  set eF := Fintype.equivFin (YIdx a) with heF
  have hev0 : ∀ j, 0 ≤ ev j := fun j => by
    have h1 := hT.apply_eigenvectorBasis hr₁ j
    have h2 : ⟪T (ob j), ob j⟫ = ev j := by
      rw [h1, real_inner_smul_left, real_inner_self_eq_norm_sq, ob.orthonormal.1 j]
      simp [hev]
    rw [← h2, hTin]
    exact real_inner_self_nonneg
  -- the other two blocks
  set wb : OrthonormalBasis {i : Fin m // ¬ a i ≠ ⊤} ℝ W :=
    (stdOrthonormalBasis ℝ W).reindex (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hrW]))
  set νh : Ep m := ‖ν‖⁻¹ • ν with hνh
  have hνn : 0 < ‖ν‖ := norm_pos_iff.2 hν0
  have hνh1 : ‖νh‖ = 1 := by
    rw [hνh, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hνn.ne']
  have hνhV₂ : ∀ x ∈ V₂, ⟪νh, x⟫ = 0 := fun x hx => by
    rw [hνh, real_inner_smul_left, hν, (memV₂ x).1 hx, mul_zero]
  -- the frame
  set f : Fin (m + 1) → Ep m := Fin.lastCases νh (fun i => if h : a i ≠ ⊤ then
    ((ob (eF ⟨i, h⟩) : V₁) : Ep m) else ((wb ⟨i, h⟩ : W) : Ep m)) with hf
  have hf_last : f (Fin.last m) = νh := by simp only [hf, Fin.lastCases_last]
  have hf_y : ∀ i (h : a i ≠ ⊤), f (Fin.castSucc i) = ((ob (eF ⟨i, h⟩) : V₁) : Ep m) :=
    fun i h => by simp only [hf, Fin.lastCases_castSucc]; simp [h]
  have hf_z : ∀ i (h : ¬ a i ≠ ⊤), f (Fin.castSucc i) = ((wb ⟨i, h⟩ : W) : Ep m) :=
    fun i h => by simp only [hf, Fin.lastCases_castSucc]; simp [h]
  have hfV₂ : ∀ i, f (Fin.castSucc i) ∈ V₂ := fun i => by
    by_cases h : a i ≠ ⊤
    · rw [hf_y i h]; exact hV₁₂ (ob _).property
    · rw [hf_z i h]; exact (wb _).property.2
  have hon : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro j k
    induction j using Fin.lastCases with
    | last =>
      induction k using Fin.lastCases with
      | last => rw [hf_last, real_inner_self_eq_norm_sq, hνh1]; simp
      | cast l =>
        rw [hf_last, hνhV₂ _ (hfV₂ l)]
        simp [(Fin.castSucc_lt_last l).ne']
    | cast i =>
      induction k using Fin.lastCases with
      | last =>
        rw [hf_last, real_inner_comm, hνhV₂ _ (hfV₂ i)]
        simp [(Fin.castSucc_lt_last i).ne]
      | cast l =>
        simp only [Fin.castSucc_inj]
        by_cases hi : a i ≠ ⊤ <;> by_cases hl : a l ≠ ⊤
        · rw [hf_y i hi, hf_y l hl, ← Submodule.coe_inner,
            orthonormal_iff_ite.1 ob.orthonormal]
          simp [eF.apply_eq_iff_eq]
        · rw [hf_y i hi, hf_z l hl,
            Submodule.inner_right_of_mem_orthogonal (ob _).property (wb _).property.1]
          have hne : i ≠ l := by rintro rfl; exact hl hi
          simp [hne]
        · rw [hf_z i hi, hf_y l hl,
            Submodule.inner_left_of_mem_orthogonal (ob _).property (wb _).property.1]
          have hne : i ≠ l := by rintro rfl; exact hi hl
          simp [hne]
        · rw [hf_z i hi, hf_z l hl, ← Submodule.coe_inner,
            orthonormal_iff_ite.1 wb.orthonormal]
          simp
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range f) :=
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  set obE := OrthonormalBasis.mk hon hsp
  set O : Ep m ≃ₗᵢ[ℝ] Ep m := obE.repr.symm with hOdef
  have hO : ∀ v : Ep m, O v = ∑ j, v j • f j := fun v => by
    rw [hOdef, ← obE.sum_repr_symm]
    simp [obE, OrthonormalBasis.coe_mk]
  have hOs : ∀ (y : Ep m) j, O.symm y j = ⟪f j, y⟫ := fun y j => by
    rw [hOdef, LinearIsometryEquiv.symm_symm, obE.repr_apply_apply, OrthonormalBasis.coe_mk]
  -- the properties
  set lv : Fin m → ℝ := fun i => if h : a i ≠ ⊤ then Real.sqrt (ev (eF ⟨i, h⟩)) else 0 with hlv
  refine ⟨O, lv, ‖ν‖, hνn, fun i => ?_, fun v hv => ?_, fun v hv => ?_, fun v => ?_,
    fun v hv => ?_⟩
  · simp only [hlv]; split_ifs <;> simp [Real.sqrt_nonneg]
  · apply hV₁Y
    rw [hO]
    refine Submodule.sum_mem _ fun j _ => ?_
    induction j using Fin.lastCases with
    | last => rw [show v (Fin.last m) = 0 from hv.1, zero_smul]; exact V₁.zero_mem
    | cast i =>
      by_cases h : a i ≠ ⊤
      · rw [hf_y i h]; exact V₁.smul_mem _ (ob _).property
      · rw [hv.2 i (not_not.1 h), zero_smul]; exact V₁.zero_mem
  · have hAv := hAV₁ v hv
    refine ⟨?_, fun i hi => ?_⟩
    · change O.symm (A v) (Fin.last m) = 0
      rw [hOs, hf_last, hνhV₂ _ (hV₁₂ hAv)]
    · rw [hOs, hf_z i (not_not.2 hi),
        Submodule.inner_left_of_mem_orthogonal hAv (wb _).property.1]
  · rw [← hν, hO, inner_sum, Fin.sum_univ_castSucc]
    have h1 : ∀ i : Fin m, ⟪ν, v (Fin.castSucc i) • f (Fin.castSucc i)⟫ = 0 := fun i => by
      rw [inner_smul_right, (Submodule.mem_orthogonal_singleton_iff_inner_right).1 (hfV₂ i),
        mul_zero]
    simp only [h1, Finset.sum_const_zero, zero_add, inner_smul_right, hf_last, hνh,
      real_inner_self_eq_norm_sq]
    rw [xn]
    field_simp
  · -- `O v` is the vector of `V₁` with coordinates `vᵢ` in the eigenbasis
    set c : EuclideanSpace ℝ (Fin (Fintype.card (YIdx a))) :=
      WithLp.toLp 2 (fun j => v (Fin.castSucc (eF.symm j).val)) with hc
    set w : V₁ := ob.repr.symm c with hw
    have hOv : O v = (w : Ep m) := by
      rw [hO, Fin.sum_univ_castSucc, show v (Fin.last m) = 0 from hv.1, zero_smul, add_zero]
      have h1 : ∀ i : Fin m, v (Fin.castSucc i) • f (Fin.castSucc i) =
          if a i = ⊤ then 0 else v (Fin.castSucc i) • f (Fin.castSucc i) := fun i => by
        split_ifs with h
        · rw [hv.2 i h, zero_smul]
        · rfl
      rw [Finset.sum_congr rfl fun i _ => h1 i, sum_ite_top, hw, ← ob.sum_repr_symm,
        Submodule.coe_sum, ← eF.sum_comp]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hf_y x.val x.property, Submodule.coe_smul, hc]
      simp
    have hrepr : ob.repr w = c := by rw [hw, LinearIsometryEquiv.apply_symm_apply]
    rw [hOv, ← real_inner_self_eq_norm_sq]
    have h2 : ⟪A.symm (w : Ep m), A.symm (w : Ep m)⟫ = ⟪T w, w⟫ := by rw [hTin]; rfl
    rw [h2, ← ob.repr.inner_map_map, PiLp.inner_apply, finSq_wtE]
    have h3 : ∀ i : Fin m, (if a i = ⊤ then 0 else lv i ^ 2 * v (Fin.castSucc i) ^ 2) =
        if a i = ⊤ then 0 else (if h : a i ≠ ⊤ then ev (eF ⟨i, h⟩) else 0) *
          v (Fin.castSucc i) ^ 2 := fun i => by
      by_cases h : a i = ⊤
      · simp [h]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
          ite_eq_right_of_eq_false _ _ (eq_false h), hlv]
        change (if h : a i ≠ ⊤ then Real.sqrt (ev (eF ⟨i, h⟩)) else 0) ^ 2 * _ = _
        rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h),
          Real.sq_sqrt (hev0 _)]
    rw [Finset.sum_congr rfl fun i _ => h3 i, sum_ite_top, ← eF.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hT.eigenvectorBasis_apply_self_apply hr₁, hrepr]
    simp [hc, x.property, hev]
    ring

end MongeAmpere.LocalizationClass

end
