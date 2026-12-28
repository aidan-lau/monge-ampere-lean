/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorC1Alpha.IsAlexandrovMeasure
import MongeAmpere.Basic.Hessian
import MongeAmpere.AlexandrovMeasure.SubgradientImage
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.Module

/-!
# Gradients of smooth convex functions and Alexandrov density
-/

public section

namespace MongeAmpere

open Filter MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace

variable {n : ℕ} {D : Set (Space n)} {u : Space n → ℝ}

private theorem gradient_support (hu : ConvexOn ℝ D u) {x y : Space n}
    (hx : x ∈ D) (hy : y ∈ D) (hd : DifferentiableAt ℝ u x) :
    u x + ⟪gradient u x, y - x⟫_ℝ ≤ u y := by
  let L := AffineMap.lineMap (k := ℝ) x y
  have hpre : Icc (0 : ℝ) 1 ⊆ L ⁻¹' D :=
    fun _ ht ↦ hu.1.segment_subset hx hy (lineMap_mem_segment ℝ x y ht)
  have hconvex : ConvexOn ℝ (Icc (0 : ℝ) 1) (u ∘ L) :=
    (hu.comp_affineMap L).subset hpre (convex_Icc _ _)
  have hL : HasDerivAt L (y - x) 0 := AffineMap.hasDerivAt_lineMap
  have hderiv : HasDerivAt (u ∘ L) ⟪gradient u x, y - x⟫_ℝ 0 := by
    rw [inner_gradient_left]
    exact hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hL (by simp [L])
  have hs := hconvex.le_slope_of_hasDerivAt
    (x := 0) (y := 1) (by norm_num) (by norm_num) zero_lt_one hderiv
  simp [Function.comp_apply, slope_def_field, L] at hs
  rw [inner_gradient_left, map_sub]
  linarith

private theorem subgradientImage_eq_gradient_image (hD : IsOpen D) (hu : ConvexOn ℝ D u)
    (hd : ∀ x ∈ D, DifferentiableAt ℝ u x) (E : Set (Space n)) :
    subgradientImage D u E = gradient u '' (E ∩ D) := by
  ext p
  constructor
  · rintro ⟨x, hx, hp⟩
    exact ⟨x, hx, (eq_gradient_of_support hD hx.2 (hd x hx.2) hp).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, fun z hz ↦ gradient_support hu hx.2 hz (hd x hx.2)⟩

private theorem hessian_inner_nonneg (hD : IsOpen D) (hu : ConvexOn ℝ D u)
    (hC₂ : ContDiffOn ℝ 2 u D) {x : Space n} (hx : x ∈ D) (v : Space n) :
    0 ≤ ⟪MongeAmpere.hessian u x v, v⟫_ℝ := by
  let L (t : ℝ) := x + t • v
  let I := L ⁻¹' D
  have hL : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
  have hIo : IsOpen I := hD.preimage hL
  have hz : (0 : ℝ) ∈ I := by simpa [I, L] using hx
  let g (t : ℝ) := ⟪v, gradient u (L t)⟫_ℝ
  have hmono : MonotoneOn g I := by
    intro a ha b hb hab
    rcases eq_or_lt_of_le hab with rfl | hab
    · rfl
    have hda := (hC₂.contDiffAt (hD.mem_nhds ha)).differentiableAt (by norm_num)
    have hdb := (hC₂.contDiffAt (hD.mem_nhds hb)).differentiableAt (by norm_num)
    have hs₁ := gradient_support hu ha hb hda
    have hs₂ := gradient_support hu hb ha hdb
    have hba : L b - L a = (b - a) • v := by dsimp [L]; module
    have hab' : L a - L b = (a - b) • v := by dsimp [L]; module
    rw [hba, inner_smul_right, real_inner_comm v (gradient u (L a))] at hs₁
    rw [hab', inner_smul_right, real_inner_comm v (gradient u (L b))] at hs₂
    change ⟪v, gradient u (L a)⟫_ℝ ≤ ⟪v, gradient u (L b)⟫_ℝ
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr hab)).mp
    linarith
  have hderivL : HasDerivAt L v 0 := by
    simpa [L] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hgd := MongeAmpere.differentiableAt_gradient (hC₂.contDiffAt (hD.mem_nhds hx))
  have hderiv : HasDerivAt g ⟪v, MongeAmpere.hessian u x v⟫_ℝ 0 := by
    have hd := hgd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hderivL (by simp [L])
    exact (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt 0 hd
  have heq : derivWithin g I 0 = ⟪v, MongeAmpere.hessian u x v⟫_ℝ :=
    hderiv.hasDerivWithinAt.derivWithin (hIo.uniqueDiffWithinAt hz)
  rw [real_inner_comm, ← heq]
  exact hmono.derivWithin_nonneg

private theorem hessian_det_nonneg (hD : IsOpen D) (hu : ConvexOn ℝ D u)
    (hC₂ : ContDiffOn ℝ 2 u D) {x : Space n} (hx : x ∈ D) :
    0 ≤ (MongeAmpere.hessian u x).det := by
  have hpos : (MongeAmpere.hessian u x).IsPositive :=
    (ContinuousLinearMap.isPositive_iff _).mpr
      ⟨MongeAmpere.hessian_inner_symm (hC₂.contDiffAt (hD.mem_nhds hx)),
        hessian_inner_nonneg hD hu hC₂ hx⟩
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis]
  exact ((LinearMap.posSemidef_toMatrix_iff b).mpr hpos).det_nonneg

private theorem gradient_eq_on_segment_of_eq (hu : ConvexOn ℝ D u) (hD : IsOpen D)
    (hd : ∀ x ∈ D, DifferentiableAt ℝ u x) {x y : Space n} (hx : x ∈ D) (hy : y ∈ D)
    (hxy : gradient u x = gradient u y) {t : ℝ} (ht : t ∈ Icc 0 1) :
    gradient u (AffineMap.lineMap x y t) = gradient u x := by
  let p := gradient u x
  let z := AffineMap.lineMap x y t
  have hzd : z ∈ D := hu.1.segment_subset hx hy (lineMap_mem_segment ℝ x y ht)
  have hsx (w : Space n) (hw : w ∈ D) := gradient_support hu hx hw (hd x hx)
  have hsy := gradient_support hu hy hx (hd y hy)
  rw [← hxy, inner_sub_right] at hsy
  have hscore : u y - ⟪p, y⟫_ℝ = u x - ⟪p, x⟫_ℝ := by
    have hs := hsx y hy
    rw [inner_sub_right] at hs
    dsimp [p]
    linarith
  have hcoeff : 1 - t + t = 1 := by ring
  have huconv := hu.2 hx hy (sub_nonneg.mpr ht.2) ht.1 hcoeff
  rw [show (1 - t) • x + t • y = z by simp [z, AffineMap.lineMap_apply_module]] at huconv
  have hlin : ⟪p, z⟫_ℝ = (1 - t) * ⟪p, x⟫_ℝ + t * ⟪p, y⟫_ℝ := by
    simp [z, AffineMap.lineMap_apply_module, inner_add_right, inner_smul_right]
  have hscorez : u z - ⟪p, z⟫_ℝ ≤ u x - ⟪p, x⟫_ℝ := by
    simp only [smul_eq_mul] at huconv
    rw [hlin]
    have hscaled := congrArg (fun r : ℝ ↦ t * r) hscore
    linarith
  symm
  apply eq_gradient_of_support hD hzd (hd z hzd)
  intro w hw
  have hs := hsx w hw
  rw [inner_sub_right] at hs ⊢
  dsimp only [p] at hscorez ⊢
  linarith

private theorem gradient_injOn_nonzero_det (hD : IsOpen D) (hu : ConvexOn ℝ D u)
    (hC₂ : ContDiffOn ℝ 2 u D) :
    InjOn (gradient u) {x ∈ D | (MongeAmpere.hessian u x).det ≠ 0} := by
  intro x hx y hy hxy
  by_contra hne
  let L := AffineMap.lineMap (k := ℝ) x y
  have hC₂x := hC₂.contDiffAt (hD.mem_nhds hx.1)
  have hd (v : Space n) (hv : v ∈ D) : DifferentiableAt ℝ u v :=
    (hC₂.contDiffAt (hD.mem_nhds hv)).differentiableAt (by norm_num)
  have hconst (t : ℝ) (ht : t ∈ Icc 0 1) : gradient u (L t) = gradient u x :=
    gradient_eq_on_segment_of_eq hu hD hd hx.1 hy.1 hxy ht
  have hL : HasDerivAt L (y - x) 0 := AffineMap.hasDerivAt_lineMap
  have hderiv : HasDerivAt (gradient u ∘ L) (MongeAmpere.hessian u x (y - x)) 0 :=
    (MongeAmpere.differentiableAt_gradient hC₂x).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hL (by simp [L])
  have h0 : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have hud := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) 0 h0
  have hzero : HasDerivWithinAt (gradient u ∘ L) 0 (Icc 0 1) 0 :=
    (hasDerivWithinAt_const 0 (Icc 0 1) (gradient u x)).congr_of_mem hconst h0
  have hker : MongeAmpere.hessian u x (y - x) = 0 :=
    (hderiv.hasDerivWithinAt.derivWithin hud).symm.trans (hzero.derivWithin hud)
  have hk : LinearMap.ker (MongeAmpere.hessian u x).toLinearMap ≠ ⊥ := by
    intro hbot
    have hh : y - x ∈ LinearMap.ker (MongeAmpere.hessian u x).toLinearMap :=
      LinearMap.mem_ker.mpr hker
    rw [hbot, Submodule.mem_bot] at hh
    exact hne (sub_eq_zero.mp hh).symm
  exact hx.2 (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hk)

/-- On an open convex domain, the Alexandrov measure of a smooth convex function
has the determinant of its Hessian as its density. -/
theorem Proofs.isAlexandrovMeasure_withDensity_det_fderiv_gradient {n : ℕ} [NeZero n]
    {D : Set (Space n)} {u : Space n → ℝ}
    (hD : IsOpen D) (_hDne : D.Nonempty) (hu : ConvexOn ℝ D u)
    (hC₂ : ContDiffOn ℝ 2 u D) :
    IsAlexandrovMeasure D u ((volume.restrict D).withDensity
      (fun x ↦ ENNReal.ofReal (LinearMap.det (fderiv ℝ (gradient u) x).toLinearMap))) := by
  intro E hE
  let F := E ∩ D
  let J (x : Space n) := (MongeAmpere.hessian u x).det
  let P := F ∩ {x | J x ≠ 0}
  let Z := F ∩ {x | J x = 0}
  have hsplit : P ∪ Z = F := by
    ext x
    by_cases hx : J x = 0 <;> simp [P, Z, hx]
  have hPZ : Disjoint P Z := by
    refine Set.disjoint_left.mpr fun x hp hz ↦ ?_
    exact hp.2 hz.2
  have hJ : Measurable J :=
    ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ (gradient u))
  have hF : MeasurableSet F := hE.inter hD.measurableSet
  have hP : MeasurableSet P := hF.inter (hJ (measurableSet_singleton 0)).compl
  have hZ : MeasurableSet Z := hF.inter (hJ (measurableSet_singleton 0))
  have hFderiv (x : Space n) (hx : x ∈ D) :
      HasFDerivAt (gradient u) (MongeAmpere.hessian u x) x :=
    (MongeAmpere.differentiableAt_gradient (hC₂.contDiffAt (hD.mem_nhds hx))).hasFDerivAt
  have hPsub : P ⊆ {x ∈ D | (MongeAmpere.hessian u x).det ≠ 0} :=
    fun _ hx ↦ ⟨hx.1.2, hx.2⟩
  have hPinj : InjOn (gradient u) P := (gradient_injOn_nonzero_det hD hu hC₂).mono hPsub
  have harea := lintegral_abs_det_fderiv_eq_addHaar_image (volume : Measure (Space n)) hP
    (fun x hx ↦ (hFderiv x hx.1.2).hasFDerivWithinAt) hPinj
  have hnull : volume (gradient u '' Z) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x hx ↦ (hFderiv x hx.1.2).hasFDerivWithinAt) (fun _ hx ↦ hx.2)
  have hImage : volume (gradient u '' F) = volume (gradient u '' P) := by
    rw [← hsplit, image_union]
    apply le_antisymm
    · exact (measure_union_le _ _).trans (by rw [hnull, add_zero])
    · exact measure_mono subset_union_left
  have hsign : (∫⁻ x in P, ENNReal.ofReal |J x|) =
      ∫⁻ x in P, ENNReal.ofReal (J x) :=
    setLIntegral_congr_fun hP fun x hx ↦ by
      rw [abs_of_nonneg (hessian_det_nonneg hD hu hC₂ hx.1.2)]
  have hzero : (∫⁻ x in Z, ENNReal.ofReal (J x)) = 0 := by
    rw [← lintegral_zero]
    exact setLIntegral_congr_fun hZ fun _ hx ↦ by simp [show J _ = 0 from hx.2]
  have hdiff (x : Space n) (hx : x ∈ D) : DifferentiableAt ℝ u x :=
    (hC₂.contDiffAt (hD.mem_nhds hx)).differentiableAt (by norm_num)
  rw [subgradientImage_eq_gradient_image hD hu hdiff, withDensity_apply _ hE,
    Measure.restrict_restrict hE]
  change (∫⁻ x in F, ENNReal.ofReal (J x)) = volume (gradient u '' F)
  rw [hImage, ← harea]
  change (∫⁻ x in F, ENNReal.ofReal (J x)) = ∫⁻ x in P, ENNReal.ofReal |J x|
  rw [hsign, ← hsplit, lintegral_union hZ hPZ, hzero, add_zero]

end MongeAmpere
