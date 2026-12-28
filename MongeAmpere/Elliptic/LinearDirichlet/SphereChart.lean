/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.LinearDirichlet.HalfBallConstantCoefficients
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Charts of the unit sphere and rotations

Step L6b of the linear Schauder theory used in the continuity method for (F7).
For a unit vector `e` the boundary point `e ∈ ∂B` is flattened by the polynomial map
`bdryF e x = x - ⟪x, e⟫ e + ((1 - ‖x‖²) / 2) e` (`⟪bdryF e x, e⟫ = (1 - ‖x‖²) / 2`, so `B` goes to
`{t > 0}` and `∂B` to `{t = 0}`, `bdryF e e = 0`), with inverse
`bdryG e y = y + (√((1 - ⟪y, e⟫)² - ‖y‖²) - ⟪y, e⟫) e` (`‖bdryG e y‖² = 1 - 2 ⟪y, e⟫`).
The charts are rotation invariant: `bdryG (R e₀) = R ∘ bdryG e₀ ∘ R⁻¹` for a linear isometry `R`,
so their `C³` bounds are uniform in `e` (compactness for `e₀`, `norm_iteratedFDeriv_comp_left`/
`_right` for the rotation). The same rotation makes the constants of the half-ball estimate L6a
independent of the normal.

## Main results

* `bdryF`, `bdryG`, `bdryQ`; `inner_bdryF`, `inner_bdryG`, `norm_sq_bdryG`, `bdryF_bdryG`,
  `bdryG_bdryF`, `bdryG_zero`, `norm_bdryF_le` (`‖bdryF e x‖ ≤ 3 ‖x - e‖` on `B̄`).
* `hasFDerivAt_bdryF` (`D bdryF e x v = v - ⟪e + x, v⟫ e`), `fderiv_fderiv_bdryF_apply`
  (`D² bdryF e x v w = -⟪v, w⟫ e`), `norm_bdryDF_le`, `norm_fderiv_fderiv_bdryF_le`.
* `exists_rot`, `bdryG_rot`, `exists_bdryG_bounds`: uniform `C³` bounds of `bdryG e` on `B_{1/4}`.
* `exists_hasC2AlphaBound_halfBall_unif`: L6a with constants independent of `e`.
-/

@[expose] public section

open Set Metric Filter Topology

namespace MongeAmpere

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- The flattening map at the boundary point `e` of the unit ball. -/
noncomputable def bdryF (e x : E n) : E n :=
  x - inner ℝ x e • e + ((1 - ‖x‖ ^ 2) / 2) • e

/-- The radicand of the inverse chart. -/
noncomputable def bdryQ (e y : E n) : ℝ := (1 - inner ℝ y e) ^ 2 - ‖y‖ ^ 2

/-- The inverse chart: `bdryF e (bdryG e y) = y` where `bdryQ e y ≥ 0`. -/
noncomputable def bdryG (e y : E n) : E n :=
  y + (Real.sqrt (bdryQ e y) - inner ℝ y e) • e

section Identities

variable {e : E n}

theorem real_inner_self_eq_one_of_norm_one (he : ‖e‖ = 1) : inner ℝ e e = (1 : ℝ) := by
  rw [real_inner_self_eq_norm_sq, he]; norm_num

theorem inner_bdryF (he : ‖e‖ = 1) (x : E n) : inner ℝ (bdryF e x) e = (1 - ‖x‖ ^ 2) / 2 := by
  simp only [bdryF, inner_add_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_one_of_norm_one he]
  ring

theorem inner_bdryG (he : ‖e‖ = 1) (y : E n) :
    inner ℝ (bdryG e y) e = Real.sqrt (bdryQ e y) := by
  simp only [bdryG, inner_add_left, real_inner_smul_left, real_inner_self_eq_one_of_norm_one he]
  ring

theorem norm_sq_bdryG (he : ‖e‖ = 1) {y : E n} (hq : 0 ≤ bdryQ e y) :
    ‖bdryG e y‖ ^ 2 = 1 - 2 * inner ℝ y e := by
  have hs := Real.sq_sqrt hq
  rw [bdryG, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  simp only [real_inner_self_eq_one_of_norm_one he, real_inner_comm e y]
  rw [real_inner_self_eq_norm_sq]
  rw [bdryQ] at hs ⊢
  simp only [real_inner_comm y e] at *
  nlinarith [hs]

theorem bdryF_bdryG (he : ‖e‖ = 1) {y : E n} (hq : 0 ≤ bdryQ e y) :
    bdryF e (bdryG e y) = y := by
  rw [bdryF, norm_sq_bdryG he hq, inner_bdryG he, bdryG]
  rw [show ((1 - (1 - 2 * inner ℝ y e)) / 2) = inner ℝ y e by ring]
  rw [add_sub_assoc, add_assoc, ← sub_smul, ← add_smul]
  rw [show Real.sqrt (bdryQ e y) - inner ℝ y e - Real.sqrt (bdryQ e y) + inner ℝ y e = 0 by
    ring, zero_smul, add_zero]

theorem bdryQ_bdryF (he : ‖e‖ = 1) (x : E n) : bdryQ e (bdryF e x) = inner ℝ x e ^ 2 := by
  rw [bdryQ, inner_bdryF he, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [bdryF, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  simp only [real_inner_self_eq_one_of_norm_one he, real_inner_comm e x]
  rw [real_inner_self_eq_norm_sq]
  ring

theorem bdryG_bdryF (he : ‖e‖ = 1) {x : E n} (hx : 0 ≤ inner ℝ x e) :
    bdryG e (bdryF e x) = x := by
  rw [bdryG, bdryQ_bdryF he, Real.sqrt_sq hx, inner_bdryF he, bdryF]
  rw [add_assoc, ← add_smul]
  rw [show ((1 - ‖x‖ ^ 2) / 2) + (inner ℝ x e - (1 - ‖x‖ ^ 2) / 2) = inner ℝ x e by ring,
    sub_add_cancel]

theorem bdryG_zero : bdryG e 0 = e := by
  simp [bdryG, bdryQ]

theorem bdryQ_pos (he : ‖e‖ = 1) {y : E n} (hy : ‖y‖ < 1 / 3) : 0 < bdryQ e y := by
  have h1 : |inner ℝ y e| ≤ ‖y‖ := by
    have := abs_real_inner_le_norm y e; rwa [he, mul_one] at this
  have h0 := norm_nonneg y
  rw [bdryQ]
  have h2 : 2 / 3 < 1 - inner ℝ y e := by linarith [(abs_le.1 h1).2]
  nlinarith

theorem bdryF_eq (he : ‖e‖ = 1) (x : E n) :
    bdryF e x = (x - e) - inner ℝ (x - e) e • e + (- inner ℝ (x - e) (x + e) / 2) • e := by
  have h1 : inner ℝ (x - e) (x + e) = ‖x‖ ^ 2 - 1 := by
    simp only [inner_sub_left, inner_add_right, real_inner_self_eq_norm_sq, he,
      real_inner_comm e x]
    ring
  rw [h1, bdryF, inner_sub_left, real_inner_self_eq_one_of_norm_one he, sub_smul, one_smul]
  rw [show -(‖x‖ ^ 2 - 1) / 2 = (1 - ‖x‖ ^ 2) / 2 by ring]
  abel

theorem norm_bdryF_le (he : ‖e‖ = 1) {x : E n} (hx : ‖x‖ ≤ 1) : ‖bdryF e x‖ ≤ 3 * ‖x - e‖ := by
  rw [bdryF_eq he]
  have h1 : ‖inner ℝ (x - e) e • e‖ ≤ ‖x - e‖ := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs]
    have := abs_real_inner_le_norm (x - e) e; rwa [he, mul_one] at this
  have hxe : ‖x + e‖ ≤ 2 := (norm_add_le _ _).trans (by rw [he]; linarith)
  have h2 : ‖(-inner ℝ (x - e) (x + e) / 2) • e‖ ≤ ‖x - e‖ := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, neg_div, abs_neg, abs_div, abs_two]
    have := abs_real_inner_le_norm (x - e) (x + e)
    have h0 := norm_nonneg (x - e)
    nlinarith
  calc _ ≤ ‖(x - e) - inner ℝ (x - e) e • e‖ + ‖(-inner ℝ (x - e) (x + e) / 2) • e‖ :=
        norm_add_le _ _
    _ ≤ (‖x - e‖ + ‖inner ℝ (x - e) e • e‖) + ‖(-inner ℝ (x - e) (x + e) / 2) • e‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ 3 * ‖x - e‖ := by linarith

end Identities

section DerivF

variable {e : E n}

/-- `x ↦ (w ↦ ⟪x, w⟫ e)`. -/
noncomputable def bdryLam (e : E n) : (E n) →L[ℝ] (E n) →L[ℝ] (E n) :=
  ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E n) (E n)).flip e).comp (innerSL ℝ)

theorem bdryLam_apply (e x w : E n) : bdryLam e x w = inner ℝ x w • e := by
  simp [bdryLam]

/-- The derivative of `bdryF e` at `x`: `v ↦ v - ⟪e + x, v⟫ e`. -/
noncomputable def bdryDF (e x : E n) : (E n) →L[ℝ] (E n) :=
  ContinuousLinearMap.id ℝ (E n) - bdryLam e (e + x)

theorem bdryDF_apply (e x v : E n) : bdryDF e x v = v - inner ℝ (e + x) v • e := by
  simp [bdryDF, bdryLam_apply, inner_add_left, add_smul]

theorem hasFDerivAt_bdryF (x : E n) : HasFDerivAt (bdryF e) (bdryDF e x) x := by
  have h1 : HasFDerivAt (fun x : E n => inner ℝ x e) (innerSL ℝ e) x := by
    have := (innerSL ℝ e).hasFDerivAt (x := x)
    convert this using 1
    ext z; simp [real_inner_comm]
  have h2 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h := ((hasFDerivAt_id x).sub (h1.smul_const e)).add
    (((h2.const_sub 1).const_mul (2⁻¹ : ℝ)).smul_const e)
  have hfun : bdryF e = fun y : E n => id y - inner ℝ y e • e + (2⁻¹ * (1 - ‖y‖ ^ 2)) • e :=
    funext fun y => by rw [bdryF, div_eq_inv_mul]; rfl
  rw [hfun]
  convert h using 1
  refine ContinuousLinearMap.ext fun v => ?_
  rw [bdryDF_apply]
  simp only [add_apply, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_apply, neg_apply,
    inner_add_left, add_smul]
  module

theorem fderiv_bdryF : fderiv ℝ (bdryF e) = bdryDF e :=
  funext fun x => (hasFDerivAt_bdryF x).fderiv

theorem contDiff_bdryF : ContDiff ℝ ⊤ (bdryF e) := by
  unfold bdryF
  exact (contDiff_id.sub ((contDiff_id.inner ℝ contDiff_const).smul contDiff_const)).add
    (((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const 2).smul contDiff_const)

theorem hasFDerivAt_bdryDF (x : E n) : HasFDerivAt (bdryDF e) (-bdryLam e) x := by
  have h := (hasFDerivAt_const (ContinuousLinearMap.id ℝ (E n)) x).sub
    ((bdryLam e).hasFDerivAt.comp x ((hasFDerivAt_id x).const_add e))
  have hfun : bdryDF e = fun x => ContinuousLinearMap.id ℝ (E n) - bdryLam e (e + x) := rfl
  rw [hfun]
  refine (h.congr_fderiv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  simp

theorem fderiv_fderiv_bdryF_apply (x v w : E n) :
    fderiv ℝ (fderiv ℝ (bdryF e)) x v w = -(inner ℝ v w • e) := by
  rw [fderiv_bdryF, (hasFDerivAt_bdryDF x).fderiv]
  simp [bdryLam_apply]

theorem norm_bdryDF_le (he : ‖e‖ = 1) (x : E n) : ‖bdryDF e x‖ ≤ 2 + ‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [bdryDF_apply]
  have h1 : ‖inner ℝ (e + x) v • e‖ ≤ (1 + ‖x‖) * ‖v‖ := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    gcongr
    exact (norm_add_le _ _).trans (by rw [he])
  calc ‖v - inner ℝ (e + x) v • e‖ ≤ ‖v‖ + ‖inner ℝ (e + x) v • e‖ := norm_sub_le _ _
    _ ≤ (2 + ‖x‖) * ‖v‖ := by nlinarith [norm_nonneg v]

theorem norm_fderiv_fderiv_bdryF_le (he : ‖e‖ = 1) (x : E n) :
    ‖fderiv ℝ (fderiv ℝ (bdryF e)) x‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun v w => ?_
  rw [fderiv_fderiv_bdryF_apply, norm_neg, norm_smul, he, mul_one, Real.norm_eq_abs, one_mul]
  exact abs_real_inner_le_norm v w

theorem fderiv_fderiv_bdryF_sub (x y : E n) :
    fderiv ℝ (fderiv ℝ (bdryF e)) x - fderiv ℝ (fderiv ℝ (bdryF e)) y = 0 := by
  ext v w
  simp [fderiv_fderiv_bdryF_apply]

end DerivF

section DerivG

theorem contDiff_bdryQ (e : E n) : ContDiff ℝ ⊤ (bdryQ e) := by
  unfold bdryQ
  exact ((contDiff_const.sub (contDiff_id.inner ℝ contDiff_const)).pow 2).sub
    (contDiff_norm_sq ℝ)

theorem contDiffAt_bdryG {e : E n} (he : ‖e‖ = 1) {y : E n} (hy : ‖y‖ < 1 / 3) :
    ContDiffAt ℝ 3 (bdryG e) y := by
  unfold bdryG
  exact contDiffAt_id.add ((((contDiff_bdryQ e).contDiffAt.of_le le_top).sqrt
    (bdryQ_pos he hy).ne').sub (contDiff_id.inner ℝ contDiff_const).contDiffAt |>.smul
    contDiffAt_const)

theorem contDiffOn_bdryG {e : E n} (he : ‖e‖ = 1) :
    ContDiffOn ℝ 3 (bdryG e) (ball (0 : E n) (1 / 3)) := fun y hy =>
  (contDiffAt_bdryG he (by simpa using hy)).contDiffWithinAt

theorem exists_linearIsometryEquiv_map_unit {e₀ e : E n} (he₀ : ‖e₀‖ = 1) (he : ‖e‖ = 1) :
    ∃ R : (E n) ≃ₗᵢ[ℝ] (E n), R e₀ = e :=
  ⟨(ℝ ∙ (e₀ - e))ᗮ.reflection, Submodule.reflection_sub (by rw [he₀, he])⟩

theorem bdryG_rot (R : (E n) ≃ₗᵢ[ℝ] (E n)) (e₀ y : E n) :
    bdryG (R e₀) y = R (bdryG e₀ (R.symm y)) := by
  have h1 : inner ℝ (R.symm y) e₀ = inner ℝ y (R e₀) := by
    rw [LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm]
  have h2 : bdryQ e₀ (R.symm y) = bdryQ (R e₀) y := by
    rw [bdryQ, bdryQ, h1, LinearIsometryEquiv.norm_map]
  rw [bdryG, bdryG, h2, h1, map_add, map_smul, LinearIsometryEquiv.apply_symm_apply]

theorem norm_fderiv_eq_iter (f : (E n) → E n) (y : E n) :
    ‖fderiv ℝ f y‖ = ‖iteratedFDeriv ℝ 1 f y‖ := (norm_iteratedFDeriv_one f).symm

theorem norm_fderiv2_eq_iter (f : (E n) → E n) (y : E n) :
    ‖fderiv ℝ (fderiv ℝ f) y‖ = ‖iteratedFDeriv ℝ 2 f y‖ := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]

theorem norm_fderiv2_sub_le_of_iter {G : (E n) → E n} {s : Set (E n)} (hs : Convex ℝ s) {L : ℝ}
    (hG : ∀ y ∈ s, ContDiffAt ℝ 3 G y) (hL : ∀ y ∈ s, ‖iteratedFDeriv ℝ 3 G y‖ ≤ L) {y z : E n}
    (hy : y ∈ s) (hz : z ∈ s) :
    ‖fderiv ℝ (fderiv ℝ G) y - fderiv ℝ (fderiv ℝ G) z‖ ≤ L * ‖y - z‖ := by
  have hd : ∀ x ∈ s, DifferentiableAt ℝ (iteratedFDeriv ℝ 2 G) x := fun x hx =>
    ((hG x hx).iteratedFDeriv_right (m := 1) (i := 2) (by norm_num)).differentiableAt
      one_ne_zero
  have hmvt : ‖iteratedFDeriv ℝ 2 G y - iteratedFDeriv ℝ 2 G z‖ ≤ L * ‖y - z‖ :=
    hs.norm_image_sub_le_of_norm_fderiv_le hd (fun x hx => by
      rw [norm_fderiv_iteratedFDeriv]; exact hL x hx) hz hy
  refine le_trans ?_ hmvt
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg _) fun v w => ?_
  have e1 : (fderiv ℝ (fderiv ℝ G) y - fderiv ℝ (fderiv ℝ G) z) v w =
      (iteratedFDeriv ℝ 2 G y - iteratedFDeriv ℝ 2 G z) ![v, w] := by
    simp [iteratedFDeriv_two_apply]
  rw [e1]
  refine ((iteratedFDeriv ℝ 2 G y - iteratedFDeriv ℝ 2 G z).le_opNorm _).trans ?_
  simp [Fin.prod_univ_two, mul_assoc]

/-- Uniform bounds for the first three derivatives of the charts `bdryG e` on `B̄_{1/4}`. -/
theorem exists_bdryG_iter_bound [NeZero n] :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ e : E n, ‖e‖ = 1 → ∀ y ∈ closedBall (0 : E n) (1 / 4),
      ‖iteratedFDeriv ℝ 1 (bdryG e) y‖ ≤ L ∧ ‖iteratedFDeriv ℝ 2 (bdryG e) y‖ ≤ L ∧
        ‖iteratedFDeriv ℝ 3 (bdryG e) y‖ ≤ L := by
  set e₀ : E n := stdE 0 with he₀def
  have he₀ : ‖e₀‖ = 1 := norm_stdE 0
  have hsub : closedBall (0 : E n) (1 / 4) ⊆ ball 0 (1 / 3) :=
    closedBall_subset_ball (by norm_num)
  have hb : ∀ k : ℕ, k ≤ 3 → ∃ M, ∀ y ∈ closedBall (0 : E n) (1 / 4),
      ‖iteratedFDeriv ℝ k (bdryG e₀) y‖ ≤ M := fun k hk =>
    (isCompact_closedBall _ _).exists_bound_of_continuousOn
      ((ContinuousOn.continuousOn_iteratedFDeriv (contDiffOn_bdryG he₀) isOpen_ball
        (by exact_mod_cast hk)).mono hsub)
  obtain ⟨M1, hM1⟩ := hb 1 (by norm_num)
  obtain ⟨M2, hM2⟩ := hb 2 (by norm_num)
  obtain ⟨M3, hM3⟩ := hb 3 le_rfl
  refine ⟨max 1 (max M1 (max M2 M3)), le_max_left _ _, fun e he y hy => ?_⟩
  obtain ⟨R, hR⟩ := exists_linearIsometryEquiv_map_unit he₀ he
  have hfun : bdryG e = R ∘ (bdryG e₀ ∘ R.symm) := by
    rw [← hR]; exact funext fun z => bdryG_rot R e₀ z
  have hy' : R.symm y ∈ closedBall (0 : E n) (1 / 4) := by
    simpa [LinearIsometryEquiv.norm_map] using hy
  have key : ∀ k, ‖iteratedFDeriv ℝ k (bdryG e) y‖ =
      ‖iteratedFDeriv ℝ k (bdryG e₀) (R.symm y)‖ := fun k => by
    rw [hfun, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,
      LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
  rw [key, key, key]
  refine ⟨(hM1 _ hy').trans ?_, (hM2 _ hy').trans ?_, (hM3 _ hy').trans ?_⟩ <;>
    simp only [le_max_iff, le_refl, true_or, or_true]

/-- **Uniform `C³` bounds of the boundary charts (L6b)**: on `B_{1/4}`, for every unit `e`,
`bdryG e` is `C³` with `‖D bdryG‖, ‖D² bdryG‖ ≤ L`, `D² bdryG` is `L`-Lipschitz and `bdryG` is
`L`-Lipschitz. -/
theorem exists_bdryG_bounds [NeZero n] :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ e : E n, ‖e‖ = 1 →
      ContDiffOn ℝ 3 (bdryG e) (ball (0 : E n) (1 / 4)) ∧
      ∀ y ∈ ball (0 : E n) (1 / 4), ‖fderiv ℝ (bdryG e) y‖ ≤ L ∧
        ‖fderiv ℝ (fderiv ℝ (bdryG e)) y‖ ≤ L ∧
        ∀ z ∈ ball (0 : E n) (1 / 4), ‖bdryG e y - bdryG e z‖ ≤ L * ‖y - z‖ ∧
          ‖fderiv ℝ (fderiv ℝ (bdryG e)) y - fderiv ℝ (fderiv ℝ (bdryG e)) z‖ ≤
            L * ‖y - z‖ := by
  obtain ⟨L, hL1, hL⟩ := exists_bdryG_iter_bound (n := n)
  refine ⟨L, hL1, fun e he => ?_⟩
  have hsub : ball (0 : E n) (1 / 4) ⊆ ball 0 (1 / 3) := ball_subset_ball (by norm_num)
  have hca : ∀ y ∈ ball (0 : E n) (1 / 4), ContDiffAt ℝ 3 (bdryG e) y := fun y hy =>
    contDiffAt_bdryG he (by have := hsub hy; simpa using this)
  have hcl : ∀ y ∈ ball (0 : E n) (1 / 4), y ∈ closedBall (0 : E n) (1 / 4) :=
    fun y hy => ball_subset_closedBall hy
  refine ⟨(contDiffOn_bdryG he).mono hsub, fun y hy => ⟨?_, ?_, fun z hz => ⟨?_, ?_⟩⟩⟩
  · rw [norm_fderiv_eq_iter]; exact (hL e he y (hcl y hy)).1
  · rw [norm_fderiv2_eq_iter]; exact (hL e he y (hcl y hy)).2.1
  · refine (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (hca x hx).differentiableAt (by norm_num)) (fun x hx => ?_) hz hy
    rw [norm_fderiv_eq_iter]; exact (hL e he x (hcl x hx)).1
  · exact norm_fderiv2_sub_le_of_iter (convex_ball _ _) hca
      (fun x hx => (hL e he x (hcl x hx)).2.2) hy hz

end DerivG

theorem convex_ball_zero_inter_upperH (e : E n) (r : ℝ) : Convex ℝ
    (ball (0 : E n) r ∩ upperH e) := by
  have hlin : IsLinearMap ℝ (fun z : E n => inner ℝ z e) :=
    ⟨fun a b => inner_add_left a b e, fun c a => real_inner_smul_left a e c⟩
  exact (convex_ball 0 r).inter (convex_halfSpace_gt hlin 0)

theorem dist_le_two_of_mem_ball {r : ℝ} (hr : r ≤ 1) {y z : E n} (hy : y ∈ ball (0 : E n) r)
    (hz : z ∈ ball (0 : E n) r) : dist y z ≤ 2 := by
  rw [mem_ball, dist_zero_right] at hy hz
  calc dist y z ≤ ‖y‖ + ‖z‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
    _ ≤ 2 := by linarith

/-- **L6a with constants independent of the normal**: `exists_hasC2AlphaBound_halfBall_general`
for `e₀ = stdE 0`, transported to any unit normal `e` by a linear isometry `R` with
`R e₀ = e`. -/
theorem exists_hasC2AlphaBound_halfBall_unif [NeZero n] {α θ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hθ : 0 < θ) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ∀ e : E n, ‖e‖ = 1 →
      ∀ (A : Matrix (Fin n) (Fin n) ℝ) (u f : (E n) → ℝ) (M K : ℝ),
      A.IsSymm →
      (∀ ξ : E n, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j ∧
        ∑ i, ∑ j, A i j * ξ i * ξ j ≤ θ⁻¹ * ‖ξ‖ ^ 2) →
      (∀ i j, |A i j| ≤ θ⁻¹) →
      (∃ C' : ℝ, MongeAmpere.HasC2AlphaBound (unitHalfBall e) u α C') →
      ContinuousOn u (ball (0 : E n) 1 ∩ {x | 0 ≤ inner ℝ x e}) →
      (∀ x ∈ ball (0 : E n) 1, inner ℝ x e = 0 → u x = 0) →
      (∀ x ∈ unitHalfBall e, ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ u) x (stdE i) (stdE j) = f x) →
      CAlphaBound (unitHalfBall e) f α K →
      (∀ x ∈ unitHalfBall e, |u x| ≤ M) →
      MongeAmpere.HasC2AlphaBound (ball (0 : E n) ρ ∩ upperH e) u α (C * (M + K)) := by
  set e₀ : E n := stdE 0 with he₀def
  have he₀ : ‖e₀‖ = 1 := norm_stdE 0
  set κ := θ⁻¹ with hκ
  have hκ0 : 0 < κ := inv_pos.2 hθ
  set θ' := θ / (n * n + 1) with hθ'
  have hθ'0 : 0 < θ' := by positivity
  have hθ'inv : θ'⁻¹ = (n * n + 1) * κ := by rw [hθ', hκ]; field_simp
  have hθ'le : θ' ≤ θ := div_le_self hθ.le (by have := mul_self_nonneg (n : ℝ); linarith)
  obtain ⟨C6, ρ, hC6, hρ, hL6⟩ := exists_hasC2AlphaBound_halfBall_general (n := n) he₀ hα₀ hα₁
    hθ'0
  refine ⟨(2 * max 1 1 ^ 3 + 3 * max 1 1 ^ 2 * 2 ^ (1 - α)) * C6, min ρ 1, by positivity,
    lt_min hρ one_pos, ?_⟩
  intro e he A u f M K hsym hell hbd ⟨C', hu⟩ huc hu0 heq hf hM
  obtain ⟨R, hR⟩ := exists_linearIsometryEquiv_map_unit he₀ he
  set P : (E n) →L[ℝ] (E n) := R.toContinuousLinearEquiv.toContinuousLinearMap with hP
  set Q : (E n) →L[ℝ] (E n) := R.symm.toContinuousLinearEquiv.toContinuousLinearMap with hQ
  have hPapp : ∀ x, P x = R x := fun x => rfl
  have hQapp : ∀ x, Q x = R.symm x := fun x => rfl
  have hPQ : ∀ x, P (Q x) = x := fun x => by simp [hPapp, hQapp]
  have hPe : ∀ y, inner ℝ (P y) e = inner ℝ y e₀ := fun y => by
    rw [hPapp, ← hR, LinearIsometryEquiv.inner_map_map]
  have hQe : ∀ y, inner ℝ (Q y) e₀ = inner ℝ y e := fun y => by
    rw [← hPe, hPQ]
  have hPn : ‖P‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [hPapp, LinearIsometryEquiv.norm_map, one_mul]
  have hQn : ‖Q‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [hQapp, LinearIsometryEquiv.norm_map, one_mul]
  have hPball : ∀ {y : E n}, y ∈ ball (0 : E n) 1 → P y ∈ ball (0 : E n) 1 := fun hy => by
    rwa [mem_ball, dist_zero_right, hPapp, LinearIsometryEquiv.norm_map, ← dist_zero_right]
  have hPhalf : MapsTo P (unitHalfBall e₀) (unitHalfBall e) := fun y hy =>
    ⟨hPball hy.1, by change 0 < inner ℝ (P y) e; rw [hPe]; exact hy.2⟩
  set w : (E n) → ℝ := fun y => u (P y) with hw
  set a' : Fin n → Fin n → ℝ := fun i j => ∑ k, ∑ l, A k l * Q (stdE k) i * Q (stdE l) j
    with ha'
  have hwreg := hasC2AlphaBound_comp_clm (D := 2) hα₀ hα₁.le (isOpen_unitHalfBall e₀)
    (convex_unitHalfBall e₀) (fun y hy z hz => dist_le_two_of_mem_ball le_rfl hy.1 hz.1) hu P hPhalf
    zero_le_one hPn
  have hweq : ∀ y ∈ unitHalfBall e₀,
      ∑ i, ∑ j, a' i j * fderiv ℝ (fderiv ℝ w) y (stdE i) (stdE j) = f (P y) := by
    intro y hy
    have hD : ∀ i j, fderiv ℝ (fderiv ℝ w) y (stdE i) (stdE j) =
        fderiv ℝ (fderiv ℝ u) (P y) (P (stdE i)) (P (stdE j)) := fun i j =>
      fderiv_fderiv_comp_clm (isOpen_unitHalfBall e) hu.2.1 P (hPhalf hy) _ _
    simp only [hD]
    rw [sum_conj_apply A P Q hPQ, heq _ (hPhalf hy)]
  have hηdef : ∀ ξ : E n, ∑ i, ∑ j, a' i j * ξ i * ξ j =
      ∑ k, ∑ l, A k l * inner ℝ (Q (stdE k)) ξ * inner ℝ (Q (stdE l)) ξ := by
    intro ξ
    simp only [ha', inner_eq_sum_mul, Finset.sum_mul, Finset.mul_sum]
    rw [sum_four_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hQk : ∀ (k : Fin n) (ξ : E n), inner ℝ (Q (stdE k)) ξ = (R ξ) k := fun k ξ => by
    rw [hQapp, LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm,
      inner_stdE]
  have hη : ∀ ξ : E n, θ' * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a' i j * ξ i * ξ j ∧
      ∑ i, ∑ j, a' i j * ξ i * ξ j ≤ θ'⁻¹ * ‖ξ‖ ^ 2 := by
    intro ξ
    rw [hηdef]
    simp only [hQk]
    obtain ⟨l1, l2⟩ := hell (R ξ)
    rw [LinearIsometryEquiv.norm_map] at l1 l2
    refine ⟨(mul_le_mul_of_nonneg_right hθ'le (by positivity)).trans l1, l2.trans ?_⟩
    rw [hθ'inv]
    have hn : (1 : ℝ) ≤ n * n + 1 := by have := mul_self_nonneg (n : ℝ); linarith
    calc θ⁻¹ * ‖ξ‖ ^ 2 = 1 * (κ * ‖ξ‖ ^ 2) := by ring
      _ ≤ (n * n + 1) * (κ * ‖ξ‖ ^ 2) := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = (n * n + 1) * κ * ‖ξ‖ ^ 2 := by ring
  have hbd' : ∀ i j, |a' i j| ≤ θ'⁻¹ := by
    intro i j
    have hQ1 : ∀ k i, |Q (stdE k) i| ≤ 1 := fun k i => (abs_apply_le_norm_shear _ i).trans
      (by rw [hQapp, LinearIsometryEquiv.norm_map, norm_stdE])
    have hX : ∀ k l, |Q (stdE k) i * Q (stdE l) j| ≤ 1 * 1 := fun k l => by
      rw [abs_mul]; exact mul_le_mul (hQ1 k i) (hQ1 l j) (abs_nonneg _) zero_le_one
    have := abs_sum_sum_mul_le (a := fun k l => A k l)
      (X := fun k l => Q (stdE k) i * Q (stdE l) j) hbd hX
    have he' : a' i j = ∑ k, ∑ l, A k l * (Q (stdE k) i * Q (stdE l) j) :=
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [he']
    refine this.trans ?_
    rw [hθ'inv]
    have hn : (n : ℝ) * n ≤ n * n + 1 := by linarith
    calc (n : ℝ) * n * (κ * (1 * 1)) = (n * n) * κ := by ring
      _ ≤ (n * n + 1) * κ := mul_le_mul_of_nonneg_right hn hκ0.le
  have hA : ∀ i j, A i j = A j i := fun i j => hsym.apply j i
  have hsym' : (Matrix.of a').IsSymm := Matrix.IsSymm.ext fun i j => by
    simp only [Matrix.of_apply, ha']
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hA]; ring
  have hwc : ContinuousOn w (ball (0 : E n) 1 ∩ {x | 0 ≤ inner ℝ x e₀}) :=
    huc.comp P.continuous.continuousOn fun y hy =>
      ⟨hPball hy.1, by change 0 ≤ inner ℝ (P y) e; rw [hPe]; exact hy.2⟩
  have hw0 : ∀ x ∈ ball (0 : E n) 1, inner ℝ x e₀ = 0 → w x = 0 := fun x hx hx0 =>
    hu0 (P x) (hPball hx) (by rw [hPe, hx0])
  have hf' : CAlphaBound (unitHalfBall e₀) (fun y => f (P y)) α K := by
    have := hf.comp_lipschitz (L := 1) hα₀.le zero_le_one hPhalf fun y _ z _ => by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, one_mul, hPapp, LinearIsometryEquiv.norm_map]
    rwa [Real.one_rpow, max_self, mul_one] at this
  have hW := hL6 (Matrix.of a') w (fun y => f (P y)) M K hsym' hη hbd'
    ⟨_, hwreg⟩ hwc hw0 hweq hf' (fun y hy => hM _ (hPhalf hy))
  have hQV : MapsTo Q (ball (0 : E n) (min ρ 1) ∩ upperH e) (ball (0 : E n) ρ ∩ upperH e₀) :=
    fun x hx => by
      refine ⟨?_, ?_⟩
      · have h1 := hx.1
        rw [mem_ball, dist_zero_right] at h1 ⊢
        rw [hQapp, LinearIsometryEquiv.norm_map]
        exact h1.trans_le (min_le_left _ _)
      · change 0 < inner ℝ (Q x) e₀
        rw [hQe]; exact hx.2
  have hres := hasC2AlphaBound_comp_clm (D := 2) hα₀ hα₁.le
    (isOpen_ball.inter (isOpen_upperH e)) (convex_ball_zero_inter_upperH e _)
    (fun y hy z hz => dist_le_two_of_mem_ball (min_le_right _ _) hy.1 hz.1) hW Q hQV
    zero_le_one hQn
  have hres' := hasC2AlphaBound_congr hres (w := u) fun x _ => by simp only [w, hPQ]
  refine hasC2AlphaBound_mono_const hres' (le_of_eq ?_)
  ring

end MongeAmpere

end
