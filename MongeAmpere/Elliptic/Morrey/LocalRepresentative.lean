/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorW2p.HasW2qBound
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.OpenPos
import MongeAmpere.Elliptic.Morrey.HolderRepresentative

/-!
# Morrey's embedding for `W^{2,p}` functions on an open set

Bookkeeping that turns the `W^{2,p}(V)` bounds of the external input (F11) (`w2p:F:morrey`) into the
hypotheses of Morrey's embedding `exists_holder_of_weakGrad`, and the uniqueness of continuous weak
derivatives used to glue the local representatives.

## Main results

* `setIntegral_mul_fderiv_eq_of_hasWeakDerivOn`: the weak derivative `∂_j` of `D_i v` is
  `D_{ij} v`.
* `exists_local_holder_rep`: if `v ∈ W^{2,p}(V)` with `p > m` and `V` has finite measure, each
  weak derivative `∂_i v` has a representative that is `(1 - m/p)`-Hölder on compact subsets of
  `V`.
* `eqOn_of_hasWeakDerivOn`: continuous weak derivatives agree on the overlap of their domains.
-/

public section

open Set Metric Filter Topology MeasureTheory
open scoped ENNReal ContDiff

namespace MongeAmpere

variable {m : ℕ}

/-- If `g` is continuous on an open `U` and `ψ` is continuous with compact support in `U`, then
`g * ψ` is integrable. -/
private theorem integrable_mul_of_continuousOn_aux {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsOpen U) {g ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hg : ContinuousOn g U)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) :
    Integrable (fun x => g x * ψ x) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ (hψc.mul_left (f := g))
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ U
  · exact (hg.continuousAt (hU.mem_nhds hx)).mul hψ.continuousAt
  · have h0 : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hψU h)
    have h1 : (fun x => g x * ψ x) =ᶠ[𝓝 x] fun _ => 0 :=
      h0.mono fun y hy => by simp [hy]
    exact continuousAt_const.congr h1.symm

/-- The weak derivative `∂_j` of the weak derivative `w = D_i v` on `V` is `g = D_{ij} v`. -/
theorem setIntegral_mul_fderiv_eq_of_hasWeakDerivOn {V : Set (EuclideanSpace ℝ (Fin m))}
    {v w g : EuclideanSpace ℝ (Fin m) → ℝ} {i j : Fin m}
    (hw : MongeAmpere.HasWeakDerivOn V v ![i] w)
    (hg : MongeAmpere.HasWeakDerivOn V v ![i, j] g)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ V) :
    ∫ x in V, w x * fderiv ℝ φ x (EuclideanSpace.single j 1) = -∫ x in V, g x * φ x := by
  set ψ : EuclideanSpace ℝ (Fin m) → ℝ := fun x => fderiv ℝ φ x (EuclideanSpace.single j 1)
    with hψdef
  have hψ : ContDiff ℝ ∞ ψ := (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have hψc : HasCompactSupport ψ := hc.fderiv_apply ℝ _
  have hψs : tsupport ψ ⊆ V := (tsupport_fderiv_apply_subset ℝ _).trans hs
  have h1 := hw.2.2 ψ hψ hψc hψs
  have h2 := hg.2.2 φ hφ hc hs
  have hD : ∀ x, iteratedFDeriv ℝ 1 ψ x (fun l => EuclideanSpace.single (![i] l) (1 : ℝ)) =
      iteratedFDeriv ℝ 2 φ x (fun l => EuclideanSpace.single (![i, j] l) (1 : ℝ)) := by
    intro x
    rw [iteratedFDeriv_one_apply, iteratedFDeriv_two_apply]
    have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      (hφ.fderiv_right (m := 1) (by simp)).differentiable (by simp) x
    rw [hψdef, fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  simp_rw [hD] at h1
  rw [h2] at h1
  simp only [pow_one, neg_mul, one_mul] at h1
  linarith

/-- Continuous weak derivatives `∂_i v` on open sets `V₁`, `V₂` agree on `V₁ ∩ V₂`. -/
theorem eqOn_of_hasWeakDerivOn {V₁ V₂ : Set (EuclideanSpace ℝ (Fin m))} (h₁ : IsOpen V₁)
    (h₂ : IsOpen V₂) {v W₁ W₂ : EuclideanSpace ℝ (Fin m) → ℝ} {i : Fin m}
    (hW₁ : MongeAmpere.HasWeakDerivOn V₁ v ![i] W₁)
    (hW₂ : MongeAmpere.HasWeakDerivOn V₂ v ![i] W₂)
    (hc₁ : ContinuousOn W₁ V₁) (hc₂ : ContinuousOn W₂ V₂) : EqOn W₁ W₂ (V₁ ∩ V₂) := by
  have hO : IsOpen (V₁ ∩ V₂) := h₁.inter h₂
  have key : ∀ φ : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ V₁ ∩ V₂ → ∫ x, φ x • (W₁ x - W₂ x) = 0 := by
    intro φ hφ hc hs
    have hs1 : tsupport φ ⊆ V₁ := hs.trans inter_subset_left
    have hs2 : tsupport φ ⊆ V₂ := hs.trans inter_subset_right
    have e1 := hW₁.2.2 φ hφ hc hs1
    have e2 := hW₂.2.2 φ hφ hc hs2
    have hz : ∀ x ∉ tsupport φ,
        v x * iteratedFDeriv ℝ 1 φ x (fun l => EuclideanSpace.single (![i] l) (1 : ℝ)) = 0 := by
      intro x hx
      rw [iteratedFDeriv_one_apply, fderiv_of_notMem_tsupport ℝ hx]
      simp
    have hz' : ∀ (F : EuclideanSpace ℝ (Fin m) → ℝ), ∀ x ∉ tsupport φ, F x * φ x = 0 :=
      fun F x hx => by rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
    have r : ∀ S, tsupport φ ⊆ S → ∀ F : EuclideanSpace ℝ (Fin m) → ℝ,
        (∀ x ∉ tsupport φ, F x = 0) → ∫ x in S, F x = ∫ x, F x := fun S hS F hF =>
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hF x fun h => hx (hS h)
    rw [r _ hs1 _ hz, r _ hs1 _ (hz' W₁)] at e1
    rw [r _ hs2 _ hz, r _ hs2 _ (hz' W₂)] at e2
    have i1 := integrable_mul_of_continuousOn_aux h₁ hc₁ hφ.continuous hc hs1
    have i2 := integrable_mul_of_continuousOn_aux h₂ hc₂ hφ.continuous hc hs2
    have heq : ∫ x, W₁ x * φ x = ∫ x, W₂ x * φ x := by
      have := e1.symm.trans e2
      simpa using this
    calc ∫ x, φ x • (W₁ x - W₂ x) = ∫ x, (W₁ x * φ x - W₂ x * φ x) := by
          congr 1; ext x; simp only [smul_eq_mul]; ring
      _ = (∫ x, W₁ x * φ x) - ∫ x, W₂ x * φ x := integral_sub i1 i2
      _ = 0 := by rw [heq, sub_self]
  have hloc : LocallyIntegrableOn (fun x => W₁ x - W₂ x) (V₁ ∩ V₂) :=
    ((hc₁.mono inter_subset_left).sub (hc₂.mono inter_subset_right)).locallyIntegrableOn
      hO.measurableSet
  have hae := hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc key
  have hae' : W₁ =ᵐ[volume.restrict (V₁ ∩ V₂)] W₂ :=
    (ae_restrict_iff' hO.measurableSet).2 (hae.mono fun x hx hxO => sub_eq_zero.1 (hx hxO))
  exact Measure.eqOn_open_of_ae_eq hae' hO (hc₁.mono inter_subset_left)
    (hc₂.mono inter_subset_right)

/-- Morrey's embedding on `V` for `v ∈ W^{2,p}(V)`, `p > m`, `V` open of finite measure: the weak
derivative `∂_i v` has a continuous representative that is `(1 - m/p)`-Hölder on compact
subsets of `V`. -/
theorem exists_local_holder_rep [NeZero m] {V : Set (EuclideanSpace ℝ (Fin m))} (hV : IsOpen V)
    (hVfin : volume V ≠ ⊤) {v : EuclideanSpace ℝ (Fin m) → ℝ} {p : ℝ} (hp : (m : ℝ) < p)
    {C : ℝ} (hb : MongeAmpere.HasW2qBound V v p C) (i : Fin m) :
    ∃ W : EuclideanSpace ℝ (Fin m) → ℝ, ContinuousOn W V ∧
      MongeAmpere.HasWeakDerivOn V v ![i] W ∧
      ∀ K ⊆ V, IsCompact K → ∃ C' : ℝ, ∀ x ∈ K, ∀ y ∈ K,
        |W x - W y| ≤ C' * dist x y ^ (1 - (m : ℝ) / p) := by
  obtain ⟨D, hD⟩ := hb
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  have hfin : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 hVfin
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hw0 : MongeAmpere.HasWeakDerivOn V v ![i] (D 1 ![i]) := (hD 1 ![i]).1
  have hw0p : MemLp (D 1 ![i]) (ENNReal.ofReal p) (volume.restrict V) := (hD 1 ![i]).2.1
  have hg0 : ∀ j, MongeAmpere.HasWeakDerivOn V v ![i, j] (D 2 ![i, j]) := fun j =>
    (hD 2 ![i, j]).1
  have hg0p : ∀ j, MemLp (D 2 ![i, j]) (ENNReal.ofReal p) (volume.restrict V) := fun j =>
    (hD 2 ![i, j]).2.1
  set w1 := hw0p.aestronglyMeasurable.mk (D 1 ![i]) with hw1def
  have hw1e : D 1 ![i] =ᵐ[volume.restrict V] w1 := hw0p.aestronglyMeasurable.ae_eq_mk
  set g1 : Fin m → EuclideanSpace ℝ (Fin m) → ℝ :=
    fun j => (hg0p j).aestronglyMeasurable.mk (D 2 ![i, j]) with hg1def
  have hg1e : ∀ j, D 2 ![i, j] =ᵐ[volume.restrict V] g1 j := fun j =>
    (hg0p j).aestronglyMeasurable.ae_eq_mk
  have hg1m : ∀ j, Measurable (g1 j) := fun j =>
    (hg0p j).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  set w : EuclideanSpace ℝ (Fin m) → ℝ := V.indicator w1 with hwdef
  set g : Fin m → EuclideanSpace ℝ (Fin m) → ℝ := fun j => V.indicator (g1 j) with hgdef
  have hwi : Integrable w :=
    (integrable_indicator_iff hV.measurableSet).2 ((hw0p.ae_eq hw1e).integrable hp1)
  have hgm : ∀ j, Measurable (g j) := fun j => (hg1m j).indicator hV.measurableSet
  have hgp : ∀ j, MemLp (g j) (ENNReal.ofReal p) volume := fun j =>
    (memLp_indicator_iff_restrict hV.measurableSet.nullMeasurableSet).2
      ((hg0p j).ae_eq (hg1e j))
  have hind : ∀ (F : EuclideanSpace ℝ (Fin m) → ℝ) (a : EuclideanSpace ℝ (Fin m) → ℝ),
      ∫ x, V.indicator F x * a x = ∫ x in V, F x * a x := fun F a => by
    simp_rw [← Set.indicator_mul_left]
    exact integral_indicator hV.measurableSet
  have hwg : ∀ j, ∀ ψ : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ V →
        ∫ x, w x * fderiv ℝ ψ x (EuclideanSpace.single j 1) = -∫ x, g j x * ψ x := by
    intro j ψ hψ hc hs
    rw [hwdef, hind, hgdef, hind]
    have e1 : ∫ x in V, w1 x * fderiv ℝ ψ x (EuclideanSpace.single j 1) =
        ∫ x in V, D 1 ![i] x * fderiv ℝ ψ x (EuclideanSpace.single j 1) :=
      integral_congr_ae (hw1e.mono fun x hx => by simp only [hx])
    have e2 : ∫ x in V, g1 j x * ψ x = ∫ x in V, D 2 ![i, j] x * ψ x :=
      integral_congr_ae ((hg1e j).mono fun x hx => by simp only [hx])
    rw [e1, e2]
    exact setIntegral_mul_fderiv_eq_of_hasWeakDerivOn hw0 (hg0 j) hψ hc hs
  obtain ⟨W, hWc, hWae, hWh⟩ := exists_holder_of_weakGrad hV hp hwi hgm hgp hwg
  refine ⟨W, hWc, ⟨hw0.1, hWc.locallyIntegrableOn hV.measurableSet, fun φ hφ hc hs => ?_⟩, hWh⟩
  rw [hw0.2.2 φ hφ hc hs]
  congr 1
  refine integral_congr_ae ?_
  have h1 : W =ᵐ[volume.restrict V] w1 := by
    refine (ae_restrict_iff' hV.measurableSet).2 (hWae.mono fun x hx hxV => ?_)
    rw [hx hxV, hwdef, indicator_of_mem hxV]
  filter_upwards [h1, hw1e] with x hx1 hx2
  rw [hx1, hx2]

end MongeAmpere

end
