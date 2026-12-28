/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.EllipsoidalBarriers
public import MongeAmpere.Convex.JohnNormalization
public import MongeAmpere.Section.NearUnitDensity.JohnNormalization
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# John ellipsoid of Savin's sections, aligned with `{x_n = 0}`

Source: O. Savin, JAMS 26 (2013), arXiv 1101.5436, proof of Proposition 4.1 (p. 10–12): "from
(4.1) and John's lemma", (4.3) `D_h B₁ ⊆ S̃_h - x̃*_h ⊆ C(n) D_h B₁` with `D_h` diagonal.

**Deviation (John centre instead of centre of mass).** Savin slides `S_h` so that its centre of
mass lies on the `x_n`-axis, and then asserts (4.3) with a *diagonal* `D_h` "after relabeling the
`x'` coordinates", which for a general convex body needs a further sliding. We use instead the
John ellipsoid `E = c + M B₁` (`MongeAmpere.exists_john_normalization`, `B₁ ⊆ T(S̄_h) ⊆ B̄ₙ`) and
choose the sliding `ν` so that the slid ellipsoid is **aligned**: `S_ν E = S_ν c + D B₁` with
`D(e^⊥) ⊆ e^⊥`, `D e = m e` (`D = S_ν ∘ M ∘ R`, `R` a rotation with `R e = M* e / |M* e|`). This
is the form consumed by Savin's normalization `v(x) = h⁻¹ ũ(h^{1/2} A x)` (p. 15), which needs
`A` to preserve `{x_n = 0}`; the centre of mass is not used. The two facts Savin takes from the
centre of mass are proved for the John centre `c`: `sup_{S_h} x_n ≤ (n + 1) c_n`
(`JohnFrame.inner_le`) and `m ≥ c_n / n` (`JohnFrame.inner_le_mul_width`).

## Main results

* `JohnFrame`: the John ellipsoid `c + M B₁` of `S̄_h`.
* `SavinSetting.exists_johnFrame`.
* `JohnFrame.width`, `JohnFrame.dir`, `JohnFrame.slope`, `JohnFrame.alignedMap`: `m = |M* e|`,
  `g = M* e / m`, `ν = M g / m - e`, `D = S_ν ∘ M ∘ R`.
* Geometry: `width_le_inner_center`, `inner_le`, `inner_le_mul_width`, `inner_slope`,
  `alignedMap_e`, `inner_alignedMap`, `alignedMap_in`, `alignedMap_out`, `norm_alignedMap_symm`,
  `abs_det_alignedMap`, `volume_le`.
-/

public section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryLocalization

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The John ellipsoid `c + M B₁` of a convex body `K` with interior `S`:
`c + M B̄₁ ⊆ K`, `c + M B₁ ⊆ S`, `K ⊆ c + M B̄ₙ`. -/
structure JohnFrame (K S : Set E) (M : E ≃L[ℝ] E) (c : E) : Prop where
  closed_in : ∀ y : E, ‖y‖ ≤ 1 → c + M y ∈ K
  open_in : ∀ y : E, ‖y‖ < 1 → c + M y ∈ S
  out : ∀ x ∈ K, ∃ y : E, ‖y‖ ≤ n ∧ x = c + M y

variable {ρ μ lam Lam : ℝ} {e : EuclideanSpace ℝ (Fin n)}
  {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}

theorem SavinSetting.zero_mem_closure_secOpen (hS : SavinSetting ρ μ lam Lam e Ω u) {h : ℝ}
    (hh : 0 < h) : (0 : E) ∈ closure (secOpen Ω u h) :=
  hS.sec_subset_closure ⟨hS.zero_mem_closure, by rw [hS.zero]; exact hh⟩

/-- **John's lemma for `S̄_h`** (`MongeAmpere.exists_john_normalization`). -/
theorem SavinSetting.exists_johnFrame [NeZero n] (hS : SavinSetting ρ μ lam Lam e Ω u) {h : ℝ}
    (hh : 0 < h) : ∃ (M : E ≃L[ℝ] E) (c : E),
      JohnFrame (closure (secOpen Ω u h)) (secOpen Ω u h) M c := by
  set S := secOpen Ω u h
  have hSo := hS.isOpen_secOpen h
  have hSc := hS.convex_secOpen h
  have hne := hS.secOpen_nonempty hh
  have hK : IsCompact (closure S) := (hS.isBounded_secOpen h).isCompact_closure
  have hint : interior (closure S) = S := by
    rw [hSc.interior_closure_eq_interior_of_nonempty_interior (by rw [hSo.interior_eq]; exact hne),
      hSo.interior_eq]
  obtain ⟨A, b, -, hB1, hBn⟩ :=
    MongeAmpere.exists_john_normalization hK hSc.closure (by rw [hint]; exact hne)
  refine ⟨A.symm, A.symm (-b), ?_, ?_, ?_⟩
  · -- closed ball
    have hcl : IsClosed {y : E | A.symm (-b) + A.symm y ∈ closure S} :=
      isClosed_closure.preimage (by fun_prop)
    have hsub : ball (0 : E) 1 ⊆ {y : E | A.symm (-b) + A.symm y ∈ closure S} := by
      intro y hy
      obtain ⟨x, hx, hxy⟩ := hB1 hy
      simp only [mem_ofPred_eq, ← hxy, ← map_add]
      simpa using hx
    intro y hy
    have := closure_minimal hsub hcl
    rw [closure_ball _ one_ne_zero] at this
    exact this (mem_closedBall_zero_iff.2 hy)
  · -- open ball
    set V : Set E := {x | ‖A (x - A.symm (-b))‖ < 1}
    have hVo : IsOpen V := isOpen_lt (by fun_prop) continuous_const
    have hVK : V ⊆ closure S := by
      intro x hx
      obtain ⟨x', hx', hxy⟩ := hB1 (mem_ball_zero_iff.2 hx)
      have : x' = x := by
        apply A.injective
        rw [map_sub, ContinuousLinearEquiv.apply_symm_apply, sub_neg_eq_add] at hxy
        exact add_right_cancel hxy
      rwa [← this]
    intro y hy
    have hV : A.symm (-b) + A.symm y ∈ V := by
      simp only [V, mem_ofPred_eq, add_sub_cancel_left, ContinuousLinearEquiv.apply_symm_apply]
      exact hy
    have := interior_maximal hVK hVo hV
    rwa [hint] at this
  · intro x hx
    refine ⟨A x + b, mem_closedBall_zero_iff.1 (hBn ⟨x, hx, rfl⟩), ?_⟩
    simp

namespace JohnFrame

variable {K S : Set (EuclideanSpace ℝ (Fin n))}
  {M : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)} {c : EuclideanSpace ℝ (Fin n)}

/-- The half-width `m = |M* e|` of the ellipsoid in the direction `e`. -/
@[expose] noncomputable def width (M : E ≃L[ℝ] E) (e : E) : ℝ :=
  ‖(M : E →L[ℝ] E).adjoint e‖

/-- The unit vector `g = M* e / m`. -/
@[expose] noncomputable def dir (M : E ≃L[ℝ] E) (e : E) : E :=
  (width M e)⁻¹ • (M : E →L[ℝ] E).adjoint e

/-- The sliding `ν = M g / m - e` that aligns the ellipsoid. -/
@[expose] noncomputable def slope (M : E ≃L[ℝ] E) (e : E) : E :=
  (width M e)⁻¹ • M (dir M e) - e

theorem inner_map (M : E ≃L[ℝ] E) (e y : E) :
    ⟪M y, e⟫ = ⟪y, (M : E →L[ℝ] E).adjoint e⟫ :=
  ((M : E →L[ℝ] E).adjoint_inner_right y e).symm

theorem width_pos (M : E ≃L[ℝ] E) {e : E} (he : ‖e‖ = 1) : 0 < width M e := by
  unfold width
  refine norm_pos_iff.2 fun h0 => ?_
  have := inner_map M e (M.symm e)
  rw [h0, inner_zero_right, ContinuousLinearEquiv.apply_symm_apply, real_inner_self_eq_norm_sq,
    he] at this
  norm_num at this

theorem norm_dir (M : E ≃L[ℝ] E) {e : E} (he : ‖e‖ = 1) : ‖dir M e‖ = 1 := by
  have hw := width_pos M he
  rw [dir, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hw.le)]
  exact inv_mul_cancel₀ hw.ne'

theorem inner_map_dir (M : E ≃L[ℝ] E) {e : E} (he : ‖e‖ = 1) :
    ⟪M (dir M e), e⟫ = width M e := by
  have hw := width_pos M he
  rw [inner_map, dir, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  change (width M e)⁻¹ * width M e ^ 2 = width M e
  field_simp

theorem inner_le_width_mul (M : E ≃L[ℝ] E) (e y : E) :
    ⟪M y, e⟫ ≤ ‖y‖ * width M e := by
  rw [inner_map]; exact real_inner_le_norm _ _

theorem inner_slope (M : E ≃L[ℝ] E) {e : E} (he : ‖e‖ = 1) : ⟪e, slope M e⟫ = 0 := by
  have hw := width_pos M he
  rw [slope, inner_sub_right, inner_smul_right, real_inner_comm, inner_map_dir M he,
    real_inner_self_eq_norm_sq, he, inv_mul_cancel₀ hw.ne']
  norm_num

/-- The rotation `R` with `R e = g`. -/
theorem exists_rot (M : E ≃L[ℝ] E) {e : E} (he : ‖e‖ = 1) :
    ∃ R : E ≃ₗᵢ[ℝ] E, R e = dir M e := by
  have h : ‖e‖ = ‖dir M e‖ := by rw [he, norm_dir M he]
  exact ⟨Submodule.reflection (ℝ ∙ (e - dir M e))ᗮ, Submodule.reflection_sub h⟩

/-- The aligned map `D = S_ν ∘ M ∘ R`. -/
@[expose] noncomputable def alignedMap (M : E ≃L[ℝ] E) {e : E} (he : ‖e‖ = 1)
    (R : E ≃ₗᵢ[ℝ] E) : E ≃L[ℝ] E :=
  R.toContinuousLinearEquiv.trans (M.trans (slideEquiv e (slope M e) (inner_slope M he)))

theorem alignedMap_apply (M : E ≃L[ℝ] E) {e : E} (he : ‖e‖ = 1) (R : E ≃ₗᵢ[ℝ] E) (y : E) :
    alignedMap M he R y = slide e (slope M e) (M (R y)) := rfl

theorem alignedMap_symm_slide (M : E ≃L[ℝ] E) {e : E} (he : ‖e‖ = 1) (R : E ≃ₗᵢ[ℝ] E)
    (x : E) : (alignedMap M he R).symm (slide e (slope M e) x) = R.symm (M.symm x) := by
  apply (alignedMap M he R).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, alignedMap_apply]
  simp

/-- `|D⁻¹ S_ν x| = |M⁻¹ x|`. -/
theorem norm_alignedMap_symm (M : E ≃L[ℝ] E) {e : E} (he : ‖e‖ = 1) (R : E ≃ₗᵢ[ℝ] E)
    (x : E) : ‖(alignedMap M he R).symm (slide e (slope M e) x)‖ = ‖M.symm x‖ := by
  rw [alignedMap_symm_slide, LinearIsometryEquiv.norm_map]

/-- `D e = m e`. -/
theorem alignedMap_e (M : E ≃L[ℝ] E) {e : E} (he : ‖e‖ = 1) {R : E ≃ₗᵢ[ℝ] E}
    (hR : R e = dir M e) : alignedMap M he R e = width M e • e := by
  have hw := width_pos M he
  rw [alignedMap_apply, hR, slide_apply, real_inner_comm, inner_map_dir M he, slope, smul_sub,
    smul_smul, mul_inv_cancel₀ hw.ne', one_smul]
  abel

/-- `D(e^⊥) ⊆ e^⊥`. -/
theorem inner_alignedMap (M : E ≃L[ℝ] E) {e : E} (he : ‖e‖ = 1) {R : E ≃ₗᵢ[ℝ] E}
    (hR : R e = dir M e) {y : E} (hy : ⟪y, e⟫ = 0) : ⟪alignedMap M he R y, e⟫ = 0 := by
  have hw := width_pos M he
  rw [alignedMap_apply, inner_slide (inner_slope M he), inner_map]
  have hg : (M : E →L[ℝ] E).adjoint e = width M e • dir M e := by
    rw [dir, smul_smul, mul_inv_cancel₀ hw.ne', one_smul]
  rw [hg, inner_smul_right, ← hR, LinearIsometryEquiv.inner_map_map, hy, mul_zero]

/-- `|det D| = |det M|`. -/
theorem abs_det_alignedMap [NeZero n] (M : E ≃L[ℝ] E) {e : E} (he : ‖e‖ = 1)
    (R : E ≃ₗᵢ[ℝ] E) :
    |((alignedMap M he R : E ≃L[ℝ] E) : E →L[ℝ] E).det| = |(M : E →L[ℝ] E).det| := by
  have hR : |(R.toContinuousLinearEquiv : E →L[ℝ] E).det| = 1 := by
    have h1 := (volume : Measure E).addHaar_image_continuousLinearEquiv R.toContinuousLinearEquiv
      (ball 0 1)
    have h2 : (R.toContinuousLinearEquiv : E → E) '' ball 0 1 = ball 0 1 := by
      change R '' ball 0 1 = ball 0 1
      rw [LinearIsometryEquiv.image_ball, map_zero]
    rw [h2] at h1
    have hpos : volume (ball (0 : E) 1) ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
    have hfin : volume (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
    have h3 : ENNReal.ofReal |(R.toContinuousLinearEquiv : E →L[ℝ] E).det| = 1 := by
      have := h1.symm
      rwa [ENNReal.mul_eq_right hpos hfin] at this
    have := congrArg ENNReal.toReal h3
    rwa [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_one] at this
  have hcomp : ((alignedMap M he R : E ≃L[ℝ] E) : E →L[ℝ] E) =
      (slide e (slope M e)).comp ((M : E →L[ℝ] E).comp (R.toContinuousLinearEquiv : E →L[ℝ] E)) :=
    rfl
  have hs := det_slide (inner_slope M he)
  have e1 : (((slide e (slope M e)).comp ((M : E →L[ℝ] E).comp
      (R.toContinuousLinearEquiv : E →L[ℝ] E)) : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      (slide e (slope M e) : E →ₗ[ℝ] E) ∘ₗ (((M : E →L[ℝ] E) : E →ₗ[ℝ] E) ∘ₗ
        ((R.toContinuousLinearEquiv : E →L[ℝ] E) : E →ₗ[ℝ] E)) := rfl
  simp only [ContinuousLinearMap.det] at hs hR ⊢
  rw [hcomp, e1, LinearMap.det_comp, LinearMap.det_comp, hs, one_mul, abs_mul, hR, mul_one]

/-! ### Heights -/

variable (hJ : JohnFrame K S M c)
include hJ

/-- The lowest point `c - M g` lies in `K ⊆ {x_n ≥ 0}`: `m ≤ c_n`. -/
theorem width_le_inner_center {e : E} (he : ‖e‖ = 1) (hK : ∀ x ∈ K, 0 ≤ ⟪x, e⟫) :
    width M e ≤ ⟪c, e⟫ := by
  have := hK _ (hJ.closed_in (-dir M e) (by rw [norm_neg, norm_dir M he]))
  rw [map_neg, inner_add_left, inner_neg_left, inner_map_dir M he] at this
  linarith

/-- `x_n ≤ c_n + n m` on `K`. -/
theorem inner_le {e : E} {x : E} (hx : x ∈ K) : ⟪x, e⟫ ≤ ⟪c, e⟫ + n * width M e := by
  obtain ⟨y, hy, rfl⟩ := hJ.out x hx
  rw [inner_add_left]
  have := inner_le_width_mul M e y
  have hw : 0 ≤ width M e := norm_nonneg _
  nlinarith

/-- `0 ∈ K` gives `c_n ≤ n m`. -/
theorem inner_le_mul_width {e : E} (h0 : (0 : E) ∈ K) : ⟪c, e⟫ ≤ n * width M e := by
  obtain ⟨y, hy, hy0⟩ := hJ.out 0 h0
  have h1 : ⟪c, e⟫ + ⟪M y, e⟫ = 0 := by rw [← inner_add_left, ← hy0, inner_zero_left]
  have := inner_le_width_mul M e (-y)
  rw [map_neg, inner_neg_left, norm_neg] at this
  have hw : 0 ≤ width M e := norm_nonneg _
  nlinarith

/-- The inner inclusion `S_ν c + D B₁ ⊆ S_ν S`. -/
theorem alignedMap_in {e : E} (he : ‖e‖ = 1) (R : E ≃ₗᵢ[ℝ] E) {y : E} (hy : ‖y‖ < 1) :
    ∃ x ∈ S, slide e (slope M e) x = slide e (slope M e) c + alignedMap M he R y :=
  ⟨c + M (R y), hJ.open_in (R y) (by rwa [LinearIsometryEquiv.norm_map]), by
    rw [alignedMap_apply, map_add]⟩

/-- The outer inclusion `S_ν K ⊆ S_ν c + D B̄ₙ`. -/
theorem alignedMap_out {e : E} (he : ‖e‖ = 1) (R : E ≃ₗᵢ[ℝ] E) {x : E} (hx : x ∈ K) :
    ∃ y : E, ‖y‖ ≤ n ∧
      slide e (slope M e) x = slide e (slope M e) c + alignedMap M he R y := by
  obtain ⟨y, hy, rfl⟩ := hJ.out x hx
  refine ⟨R.symm y, by rwa [LinearIsometryEquiv.norm_map], ?_⟩
  rw [alignedMap_apply, LinearIsometryEquiv.apply_symm_apply, map_add]

/-- `|D⁻¹ S_ν x| ≤ 2n` on `K` when `0 ∈ K` (`|M⁻¹ x| ≤ |M⁻¹(x - c)| + |M⁻¹(0 - c)|`). -/
theorem norm_symm_le (h0 : (0 : E) ∈ K) {x : E} (hx : x ∈ K) : ‖M.symm x‖ ≤ 2 * n := by
  obtain ⟨y, hy, rfl⟩ := hJ.out x hx
  obtain ⟨y₀, hy₀, hy0⟩ := hJ.out 0 h0
  have hc : M.symm c = -y₀ := by
    have := congrArg M.symm hy0
    rw [map_zero, map_add, ContinuousLinearEquiv.symm_apply_apply] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  rw [map_add, ContinuousLinearEquiv.symm_apply_apply, hc]
  calc ‖-y₀ + y‖ ≤ ‖-y₀‖ + ‖y‖ := norm_add_le _ _
    _ ≤ 2 * n := by rw [norm_neg]; linarith

/-- The volume of the John ellipsoid: `|det M| |B₁| ≤ |S|`. -/
theorem volume_le : ENNReal.ofReal |(M : E →L[ℝ] E).det| * volume (ball (0 : E) 1) ≤
    volume S := by
  rw [← MongeAmpere.volume_affine_image M c]
  refine measure_mono ?_
  rintro _ ⟨y, hy, rfl⟩
  show M y + c ∈ S
  rw [add_comm]
  exact hJ.open_in y (mem_ball_zero_iff.1 hy)

end JohnFrame

end MongeAmpere.BoundaryLocalization

end
