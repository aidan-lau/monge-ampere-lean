/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Defs.HolderNormLE
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.MeanValue

/-! # Within-domain derivatives on the closure of a convex open set -/

public section

open Filter Set
open scoped Topology NNReal ENNReal

namespace MongeAmpere

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [CompleteSpace F]

private theorem exists_continuous_closure_limits {s : Set E} {f : E → F}
    (hf : UniformContinuousOn f s) :
    ∃ g : closure s → F, Continuous g ∧
      ∀ x : closure s, Tendsto f (𝓝[s] (x : E)) (𝓝 (g x)) := by
  let ι : s → closure s := Set.inclusion subset_closure
  have hι : IsUniformInducing ι := (isUniformEmbedding_set_inclusion _).isUniformInducing
  have hd : DenseRange ι := (denseRange_inclusion_iff subset_closure).2 subset_rfl
  have hf' : UniformContinuous fun x : s => f x := uniformContinuousOn_iff_restrict.1 hf
  let g := (hι.isDenseInducing hd).extend fun x : s => f x
  refine ⟨g, (uniformContinuous_uniformly_extend hι hd hf').continuous, fun x => ?_⟩
  have hl := uniformly_extend_spec hι hd hf' x
  have heq : comap ι (𝓝 x) = comap (Subtype.val : s → E) (𝓝[s] (x : E)) := by
    rw [nhds_subtype_eq_comap, Filter.comap_comap, nhdsWithin, Filter.comap_inf]
    simp [ι, Filter.comap_principal]
  rw [heq] at hl
  exact (tendsto_comap'_iff (by simpa using (self_mem_nhdsWithin : s ∈ 𝓝[s] (x : E)))).1 hl

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- A uniformly continuous derivative on the interior extends as the within-domain derivative
on the closure. The values of the function outside the closure play no role. -/
theorem differentiableOn_closure_and_continuousOn_fderivWithin {s : Set E} {f : E → F}
    (hs : IsOpen s) (hsc : Convex ℝ s) (hne : s.Nonempty) (hcont : ContinuousOn f (closure s))
    (hd : DifferentiableOn ℝ f s) (hf : UniformContinuousOn (fderiv ℝ f) s) :
    DifferentiableOn ℝ f (closure s) ∧ ContinuousOn (fderivWithin ℝ f (closure s)) (closure s) := by
  have huniq : UniqueDiffOn ℝ (closure s) := uniqueDiffOn_convex hsc.closure
    (hne.mono (interior_maximal subset_closure hs))
  obtain ⟨g, hg, hg_lim⟩ := exists_continuous_closure_limits hf
  have H (x : closure s) : HasFDerivWithinAt f (g x) (closure s) x :=
    hasFDerivWithinAt_closure_of_tendsto_fderiv hd hsc hs
      (fun y hy => (hcont y hy).mono subset_closure) (hg_lim x)
  refine ⟨fun x hx => (H ⟨x, hx⟩).differentiableWithinAt, ?_⟩
  rw [continuousOn_iff_continuous_domRestrict]
  have hderiv : (closure s).domRestrict (fderivWithin ℝ f (closure s)) = g :=
    funext fun x => (H x).fderivWithin (huniq x x.property)
  rwa [hderiv]

/-- An interior `HolderNormLE 2` estimate at a positive exponent gives one-sided `C²`
regularity on the closure, for a continuous function on a convex domain. -/
theorem HolderNormLE.contDiffOn_closure_two {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hc : Convex ℝ Ω) (hne : Ω.Nonempty)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hcont : ContinuousOn u (closure Ω))
    {α K : ℝ≥0} (hα : 0 < α) (hu : HolderNormLE 2 α Ω u K) : ContDiffOn ℝ 2 u (closure Ω) := by
  let E := EuclideanSpace ℝ (Fin d)
  have ho : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu.1.fderiv_of_isOpen hΩ (by norm_num)
  have hdiff (x : E) (hx : x ∈ Ω) : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (ho.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
  have hlip : LipschitzOnWith K (fderiv ℝ u) Ω := by
    apply hc.lipschitzOnWith_of_nnNorm_fderiv_le hdiff
    intro x hx
    rw [← NNReal.coe_le_coe, coe_nnNorm, ← norm_iteratedFDeriv_one,
      norm_iteratedFDeriv_fderiv]
    exact hu.2.1 2 le_rfl x hx
  obtain ⟨hd, hD⟩ := differentiableOn_closure_and_continuousOn_fderivWithin hΩ hc hne hcont
    (hu.1.differentiableOn two_ne_zero) hlip.uniformContinuousOn
  let V := fderivWithin ℝ u (closure Ω)
  have hV (x : E) (hx : x ∈ Ω) : V =ᶠ[𝓝 x] fderiv ℝ u :=
    Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) fun y hy =>
      fderivWithin_of_mem_nhds (mem_of_superset (hΩ.mem_nhds hy) subset_closure)
  let uncurry := (continuousMultilinearCurryRightEquiv' ℝ 1 E ℝ).trans
    (continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] ℝ))
  have hsecond (x : E) : fderiv ℝ (fderiv ℝ u) x = uncurry (iteratedFDeriv ℝ 2 u x) := by
    simp only [iteratedFDeriv_succ_eq_comp_right (n := 1), uncurry,
      LinearIsometryEquiv.trans_apply, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
    apply ContinuousLinearMap.ext
    intro y
    rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
    rfl
  have hUv : UniformContinuousOn (fderiv ℝ V) Ω := by
    have hU := uncurry.isometry.uniformContinuous.comp_uniformContinuousOn
      (hu.2.2.uniformContinuousOn hα)
    refine hU.congr fun x hx => ?_
    exact ((hV x hx).fderiv_eq.trans (hsecond x)).symm
  have hvdiff : DifferentiableOn ℝ V Ω := fun x hx =>
    ((hdiff x hx).congr_of_eventuallyEq (hV x hx)).differentiableWithinAt
  obtain ⟨hVd, hVcont⟩ :=
    differentiableOn_closure_and_continuousOn_fderivWithin hΩ hc hne hD hvdiff hUv
  have huniq : UniqueDiffOn ℝ (closure Ω) := uniqueDiffOn_convex hc.closure
    (hne.mono (interior_maximal subset_closure hΩ))
  have hv₁ : ContDiffOn ℝ 1 V (closure Ω) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_fderivWithin huniq]
    exact ⟨hVd, by simp, contDiffOn_zero.2 hVcont⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderivWithin huniq]
  exact ⟨hd, by simp, hv₁⟩

/-- The interior derivative bounds hold with the same constants for within-domain
derivatives on the closure. -/
theorem HolderNormLE.iteratedFDerivWithin_closure_two {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hc : Convex ℝ Ω) (hne : Ω.Nonempty)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hcont : ContinuousOn u (closure Ω))
    {α K : ℝ≥0} (hα : 0 < α) (hu : HolderNormLE 2 α Ω u K) :
    (∀ j ≤ 2, ∀ x ∈ closure Ω, ‖iteratedFDerivWithin ℝ j u (closure Ω) x‖ ≤ K) ∧
      HolderOnWith K α (iteratedFDerivWithin ℝ 2 u (closure Ω)) (closure Ω) := by
  have hd := hu.contDiffOn_closure_two hΩ hc hne hcont hα
  have huniq : UniqueDiffOn ℝ (closure Ω) := uniqueDiffOn_convex hc.closure
    (hne.mono (interior_maximal subset_closure hΩ))
  have hD (j : ℕ) (hj : j ≤ 2) :
      ContinuousOn (iteratedFDerivWithin ℝ j u (closure Ω)) (closure Ω) :=
    hd.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) huniq
  have heq (j : ℕ) (hj : j ≤ 2) (x) (hx : x ∈ Ω) :
      iteratedFDerivWithin ℝ j u (closure Ω) x = iteratedFDeriv ℝ j u x :=
    iteratedFDerivWithin_eq_iteratedFDeriv huniq
      ((hu.1.contDiffAt (hΩ.mem_nhds hx)).of_le (by exact_mod_cast hj)) (subset_closure hx)
  refine ⟨fun j hj x hx => ?_, fun x hx y hy => ?_⟩
  · exact ContinuousWithinAt.closure_le hx
      (((hD j hj).norm x hx).mono subset_closure) continuousWithinAt_const
      (fun z hz => by rw [heq j hj z hz]; exact hu.2.1 j hj z hz)
  · let D := iteratedFDerivWithin ℝ 2 u (closure Ω)
    have hxy : (x, y) ∈ closure (Ω ×ˢ Ω) := by
      rw [closure_prod_eq]
      exact ⟨hx, hy⟩
    have hfst : ContinuousOn (fun z => D z.1) (closure (Ω ×ˢ Ω)) := by
      rw [closure_prod_eq]
      exact (hD 2 le_rfl).comp continuous_fst.continuousOn fun _ hz => hz.1
    have hsnd : ContinuousOn (fun z => D z.2) (closure (Ω ×ˢ Ω)) := by
      rw [closure_prod_eq]
      exact (hD 2 le_rfl).comp continuous_snd.continuousOn fun _ hz => hz.2
    have hright : Continuous fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        (K : ℝ≥0∞) * edist z.1 z.2 ^ (α : ℝ) :=
      (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
        (ENNReal.continuous_rpow_const.comp (continuous_fst.edist continuous_snd))
    have hleft : ContinuousWithinAt (fun z => edist (D z.1) (D z.2))
        (closure (Ω ×ˢ Ω)) (x, y) :=
      (hfst (x, y) hxy).edist (hsnd (x, y) hxy)
    change edist (D x) (D y) ≤ (K : ℝ≥0∞) * edist x y ^ (α : ℝ)
    exact ContinuousWithinAt.closure_le hxy
      (hleft.mono subset_closure)
      hright.continuousAt.continuousWithinAt (fun z hz => by
        simpa only [D, heq 2 le_rfl z.1 hz.1, heq 2 le_rfl z.2 hz.2] using
          hu.2.2.edist_le hz.1 hz.2)

end MongeAmpere

end
