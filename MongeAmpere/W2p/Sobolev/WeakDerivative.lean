/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorW2p.HasW2qBound
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import MongeAmpere.W2p.Sobolev.ClassicalDerivative
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Weak derivatives for Theorem L

Bookkeeping for the `W^{2,q}` part of Theorem L (`w2p:thm:L`, parts `w2p:thm:L#n1` and
`w2p:thm:L#part-a`).

* `HasW2q V u q`: `u ∈ W^{2,q}(V)` with some bound; `exists_hasW2qBound_iff` identifies it with
  `∃ C, HasW2qBound V u q C` (the public predicate).
* `integrableOn_mul_testDeriv`: a locally integrable function times a test function (or a
  derivative of one) is integrable.
* `HasWeakDerivOn.add`, `HasWeakDerivOn.const_mul`, `HasWeakDerivOn.congr`: linearity and
  locality of weak derivatives.
* `hasWeakDerivOn_classicalDeriv`: a `C²` function on an open set has its classical derivatives
  of order `≤ 2` as weak derivatives (integration by parts).
* `hasW2q_of_contDiffOn`: a function that is `C²` on a neighbourhood of the compact closure of
  `V` lies in `W^{2,q}(V)`.
* `HasW2q.mono_exponent`: on a set of finite measure, `W^{2,q}` embeds into `W^{2,q'}`
  for `q' ≤ q` (the case `q = 1` of Theorem L from `q = 2`).
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff

variable {n : ℕ}

/-- `u ∈ W^{2,q}(V)` with some bound: every weak derivative `D^α u` of order `≤ 2` exists on `V`
and lies in `L^q(V)`. -/
def HasW2q (V : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) (q : ℝ) :
    Prop :=
  ∃ D : (k : Fin 3) → (Fin k → Fin n) → EuclideanSpace ℝ (Fin n) → ℝ,
    ∀ (k : Fin 3) (α : Fin k → Fin n),
      MongeAmpere.HasWeakDerivOn V u α (D k α) ∧ MemLp (D k α) (ENNReal.ofReal q)
          (volume.restrict V)

/-- `HasW2q V u q` is the public `W^{2,q}(V)` bound for some constant. -/
theorem exists_hasW2qBound_iff {V : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {q : ℝ} :
    (∃ C, MongeAmpere.HasW2qBound V u q C) ↔ HasW2q V u q := by
  constructor
  · rintro ⟨C, D, hD⟩
    exact ⟨D, fun k α => ⟨(hD k α).1, (hD k α).2.1⟩⟩
  · rintro ⟨D, hD⟩
    refine ⟨∑ k : Fin 3, ∑ α : Fin k → Fin n,
      (eLpNorm (D k α) (ENNReal.ofReal q) (volume.restrict V)).toReal, D, fun k α => ?_⟩
    refine ⟨(hD k α).1, (hD k α).2, ?_⟩
    rw [← ENNReal.ofReal_toReal (hD k α).2.eLpNorm_ne_top]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (eLpNorm (D k α) (ENNReal.ofReal q) (volume.restrict V)).toReal ≤
        ∑ β : Fin k → Fin n, (eLpNorm (D k β) (ENNReal.ofReal q) (volume.restrict V)).toReal :=
      Finset.single_le_sum (f := fun β => (eLpNorm (D k β) (ENNReal.ofReal q)
        (volume.restrict V)).toReal) (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ α)
    refine h1.trans ?_
    exact Finset.single_le_sum (f := fun k : Fin 3 => ∑ β : Fin k → Fin n,
      (eLpNorm (D k β) (ENNReal.ofReal q) (volume.restrict V)).toReal)
      (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ k)

/-- The test derivative `∂^α φ = ∂_{α 0} ⋯ ∂_{α (k-1)} φ` of the weak-derivative identity. -/
noncomputable abbrev testDeriv {k : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (α : Fin k → Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  iteratedFDeriv ℝ k φ x (fun l => EuclideanSpace.single (α l) (1 : ℝ))

theorem continuous_testDeriv {k : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (α : Fin k → Fin n) : Continuous (testDeriv φ α) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin n)) ℝ
    (fun l => EuclideanSpace.single (α l) (1 : ℝ))).continuous.comp
    (hφ.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top))

theorem testDeriv_eq_zero {k : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ} (α : Fin k → Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ tsupport φ) : testDeriv φ α x = 0 := by
  have : iteratedFDeriv ℝ k φ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_iteratedFDeriv_subset k h)
  simp [testDeriv, this]

/-- A function vanishing off the compact set `tsupport φ ⊆ V` and integrable there. -/
theorem integrableOn_mul_of_tsupport {V : Set (EuclideanSpace ℝ (Fin n))}
    {u ψ φ : EuclideanSpace ℝ (Fin n) → ℝ} (hu : LocallyIntegrableOn u V volume)
    (hψ : Continuous ψ) (hφc : HasCompactSupport φ) (hφV : tsupport φ ⊆ V)
    (hψ0 : ∀ x ∉ tsupport φ, ψ x = 0) : Integrable (fun x => u x * ψ x) := by
  have hK : IsCompact (tsupport φ) := hφc
  have hI : IntegrableOn (fun x => u x * ψ x) (tsupport φ) :=
    (hu.integrableOn_compact_subset hφV hK).mul_continuousOn hψ.continuousOn hK
  rwa [← integrableOn_univ, ← union_compl_self (tsupport φ), integrableOn_union,
    and_iff_left]
  exact integrableOn_zero.congr_fun (fun x hx => by simp [hψ0 x hx])
    (isClosed_tsupport φ).isOpen_compl.measurableSet

/-- A locally integrable function times a test derivative is integrable. -/
theorem integrable_mul_testDeriv {V : Set (EuclideanSpace ℝ (Fin n))}
    {u φ : EuclideanSpace ℝ (Fin n) → ℝ} (hu : LocallyIntegrableOn u V volume)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφV : tsupport φ ⊆ V) {k : ℕ}
    (α : Fin k → Fin n) : Integrable (fun x => u x * testDeriv φ α x) :=
  integrableOn_mul_of_tsupport hu (continuous_testDeriv hφ α) hφc hφV
    fun _ hx => testDeriv_eq_zero α hx

/-- A locally integrable function times a test function is integrable. -/
theorem integrable_mul_test {V : Set (EuclideanSpace ℝ (Fin n))}
    {u φ : EuclideanSpace ℝ (Fin n) → ℝ} (hu : LocallyIntegrableOn u V volume)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφV : tsupport φ ⊆ V) :
    Integrable (fun x => u x * φ x) :=
  integrableOn_mul_of_tsupport hu hφ.continuous hφc hφV
    fun _ hx => image_eq_zero_of_notMem_tsupport hx

/-! ### Linearity and locality -/

/-- Weak derivatives add. -/
theorem HasWeakDerivOn.add {k : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    {u v g h : EuclideanSpace ℝ (Fin n) → ℝ} {α : Fin k → Fin n}
    (hu : MongeAmpere.HasWeakDerivOn V u α g) (hv : MongeAmpere.HasWeakDerivOn V v α h) :
    MongeAmpere.HasWeakDerivOn V (u + v) α (g + h) := by
  refine ⟨hu.1.add hv.1, hu.2.1.add hv.2.1, fun φ hφ hc hs => ?_⟩
  have e1 := hu.2.2 φ hφ hc hs
  have e2 := hv.2.2 φ hφ hc hs
  simp only [Pi.add_apply, add_mul]
  rw [integral_add (integrable_mul_testDeriv hu.1 hφ hc hs α).integrableOn
      (integrable_mul_testDeriv hv.1 hφ hc hs α).integrableOn,
    integral_add (integrable_mul_test hu.2.1 hφ hc hs).integrableOn
      (integrable_mul_test hv.2.1 hφ hc hs).integrableOn, e1, e2, mul_add]

/-- Weak derivatives scale. -/
theorem HasWeakDerivOn.const_mul {k : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    {u g : EuclideanSpace ℝ (Fin n) → ℝ} {α : Fin k → Fin n}
    (hu : MongeAmpere.HasWeakDerivOn V u α g) (c : ℝ) :
    MongeAmpere.HasWeakDerivOn V (fun x => c * u x) α (fun x => c * g x) := by
  refine ⟨hu.1.smul c, hu.2.1.smul c, fun φ hφ hc hs => ?_⟩
  have e1 := hu.2.2 φ hφ hc hs
  simp only [mul_assoc]
  rw [integral_const_mul, integral_const_mul, e1]
  ring

/-- Weak derivatives only see the values on `V`. -/
theorem HasWeakDerivOn.congr {k : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))} (hV : MeasurableSet V)
    {u v g h : EuclideanSpace ℝ (Fin n) → ℝ} {α : Fin k → Fin n}
    (hu : MongeAmpere.HasWeakDerivOn V u α g) (huv : EqOn u v V) (hgh : g =ᵐ[volume.restrict V] h) :
    MongeAmpere.HasWeakDerivOn V v α h := by
  have huv' : u =ᵐ[volume.restrict V] v := (ae_restrict_mem hV).mono fun x hx => huv hx
  refine ⟨hu.1.congr huv', hu.2.1.congr hgh, fun φ hφ hc hs => ?_⟩
  have e1 := hu.2.2 φ hφ hc hs
  have a1 : ∫ x in V, v x * testDeriv φ α x = ∫ x in V, u x * testDeriv φ α x :=
    integral_congr_ae (huv'.mono fun x hx => by simp only [hx])
  have a2 : ∫ x in V, g x * φ x = ∫ x in V, h x * φ x :=
    integral_congr_ae (hgh.mono fun x hx => by simp only [hx])
  rw [a1, e1, a2]

/-! ### `HasW2q` -/

/-- `W^{2,q}(V)` is a vector space. -/
theorem HasW2q.add {V : Set (EuclideanSpace ℝ (Fin n))} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : ℝ} (hu : HasW2q V u q) (hv : HasW2q V v q) : HasW2q V (u + v) q := by
  obtain ⟨D, hD⟩ := hu
  obtain ⟨E, hE⟩ := hv
  exact ⟨fun k α => D k α + E k α, fun k α =>
    ⟨HasWeakDerivOn.add (hD k α).1 (hE k α).1, (hD k α).2.add (hE k α).2⟩⟩

/-- `W^{2,q}(V)` is a vector space. -/
theorem HasW2q.const_mul {V : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : ℝ} (hu : HasW2q V u q) (c : ℝ) : HasW2q V (fun x => c * u x) q := by
  obtain ⟨D, hD⟩ := hu
  exact ⟨fun k α x => c * D k α x, fun k α =>
    ⟨HasWeakDerivOn.const_mul (hD k α).1 c, (hD k α).2.const_mul c⟩⟩

/-- `W^{2,q}(V)` only sees the values on `V`. -/
theorem HasW2q.congr {V : Set (EuclideanSpace ℝ (Fin n))} (hV : MeasurableSet V)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} {q : ℝ} (hu : HasW2q V u q) (huv : EqOn u v V) :
    HasW2q V v q := by
  obtain ⟨D, hD⟩ := hu
  exact ⟨D, fun k α => ⟨HasWeakDerivOn.congr hV (hD k α).1 huv (ae_eq_refl _), (hD k α).2⟩⟩

/-- On a set of finite measure, `W^{2,q}` embeds into `W^{2,q'}` for `q' ≤ q`. -/
theorem HasW2q.mono_exponent {V : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {q q' : ℝ} (hu : HasW2q V u q) (hq : q' ≤ q)
    (hV : volume V ≠ ⊤) : HasW2q V u q' := by
  obtain ⟨D, hD⟩ := hu
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 hV
  exact ⟨D, fun k α => ⟨(hD k α).1, (hD k α).2.mono_exponent (ENNReal.ofReal_le_ofReal hq)⟩⟩

/-! ### Classical derivatives are weak derivatives -/

/-- Integration by parts against a test function supported in the open set `V`, for a `C¹`
function on `V`. -/
theorem integral_mul_fderiv_eq_neg_of_contDiffOn {V : Set (EuclideanSpace ℝ (Fin n))}
    (hV : IsOpen V) {g φ : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiffOn ℝ 1 g V)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ V)
    (w : EuclideanSpace ℝ (Fin n)) :
    ∫ x in V, g x * fderiv ℝ φ x w = -∫ x in V, fderiv ℝ g x w * φ x := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hdφ : Continuous fun x => fderiv ℝ φ x w :=
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdφs : ∀ x ∉ tsupport φ, fderiv ℝ φ x w = 0 := fun x hx => by
    rw [fderiv_of_notMem_tsupport ℝ hx]; rfl
  have hDc : ContinuousOn (fun x => fderiv ℝ g x w) V :=
    (hg.continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply continuousOn_const
  have hgd : ∀ x ∈ V, DifferentiableAt ℝ g x := fun x hx =>
    ((hg.differentiableOn one_ne_zero) x hx).differentiableAt (hV.mem_nhds hx)
  have hgl : LocallyIntegrableOn g V volume :=
    hg.continuousOn.locallyIntegrableOn hV.measurableSet
  have hI := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := w)
    (integrable_mul_test (hDc.locallyIntegrableOn hV.measurableSet) hφ hc hs)
    (integrableOn_mul_of_tsupport hgl hdφ hc hs hdφs)
    (integrable_mul_test hgl hφ hc hs)
    (fun x hx => hgd x (hs hx)) (fun x _ => hφ.differentiable (by simp) x)
  have e1 : ∫ x in V, g x * fderiv ℝ φ x w = ∫ x, g x * fderiv ℝ φ x w :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hdφs x fun h => hx (hs h), mul_zero]
  have e2 : ∫ x in V, fderiv ℝ g x w * φ x = ∫ x, fderiv ℝ g x w * φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hs h), mul_zero]
  rw [e1, e2, hI]

/-- The classical derivatives `∂^α g` of order `≤ 2` (`α` a list of coordinate directions). -/
noncomputable def classicalDeriv (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    (k : Fin 3) → (Fin k → Fin n) → EuclideanSpace ℝ (Fin n) → ℝ
  | ⟨0, _⟩, _ => g
  | ⟨1, _⟩, α => fun x => fderiv ℝ g x (EuclideanSpace.single (α 0) 1)
  | ⟨2, _⟩, α => fun x => fderiv ℝ (fun y => fderiv ℝ g y (EuclideanSpace.single (α 0) 1)) x
      (EuclideanSpace.single (α 1) 1)

private theorem contDiffOn_fderiv_apply {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiffOn ℝ 2 g O) (w : EuclideanSpace ℝ (Fin n)) :
    ContDiffOn ℝ 1 (fun y => fderiv ℝ g y w) O :=
  (hg.fderiv_of_isOpen hO (by norm_num)).clm_apply contDiffOn_const

/-- The classical derivatives of a `C²` function on an open set are continuous there. -/
theorem continuousOn_classicalDeriv {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiffOn ℝ 2 g O) (k : Fin 3)
    (α : Fin k → Fin n) : ContinuousOn (classicalDeriv g k α) O := by
  rcases k with ⟨_ | _ | _ | k, hk⟩
  · exact hg.continuousOn
  · exact (contDiffOn_fderiv_apply hO hg _).continuousOn
  · exact ((contDiffOn_fderiv_apply hO hg _).continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply
      continuousOn_const
  · omega

/-- A `C²` function on an open set `V` has its classical derivatives of order `≤ 2` as weak
derivatives on `V` (integration by parts). -/
theorem hasWeakDerivOn_classicalDeriv {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiffOn ℝ 2 g V) (k : Fin 3)
    (α : Fin k → Fin n) : MongeAmpere.HasWeakDerivOn V g α (classicalDeriv g k α) := by
  refine ⟨hg.continuousOn.locallyIntegrableOn hV.measurableSet,
    (continuousOn_classicalDeriv hV hg k α).locallyIntegrableOn hV.measurableSet,
    fun φ hφ hc hs => ?_⟩
  have hg1 : ContDiffOn ℝ 1 g V := hg.of_le (by norm_num)
  rcases k with ⟨_ | _ | _ | k, hk⟩
  · simp [classicalDeriv]
  · change ∫ x in V, g x * iteratedFDeriv ℝ 1 φ x _ =
      (-1) ^ 1 * ∫ x in V, fderiv ℝ g x (EuclideanSpace.single (α 0) 1) * φ x
    simp only [iteratedFDeriv_one_apply, pow_one, neg_one_mul]
    exact integral_mul_fderiv_eq_neg_of_contDiffOn hV hg1 hφ hc hs _
  · set m : Fin 2 → EuclideanSpace ℝ (Fin n) := fun l => EuclideanSpace.single (α l) (1 : ℝ)
    set ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => fderiv ℝ φ y (m 1)
    have hψ : ContDiff ℝ ∞ ψ :=
      (hφ.fderiv_right (m := ∞) (by exact_mod_cast le_top)).clm_apply contDiff_const
    have hψs : tsupport ψ ⊆ tsupport φ := by
      refine closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)
      by_contra h
      exact hx (by simp only [ψ]; rw [fderiv_of_notMem_tsupport ℝ h]; rfl)
    have hψc : HasCompactSupport ψ := hc.of_isClosed_subset (isClosed_tsupport ψ) hψs
    have h2 : ∀ x, iteratedFDeriv ℝ 2 φ x m = fderiv ℝ ψ x (m 0) := fun x => by
      rw [DifferentiableAt.iteratedFDeriv_succ_apply_left'
        ((hφ.contDiffAt.iteratedFDeriv_right (m := 1) (by simp)).differentiableAt
          (by simp))]
      simp only [iteratedFDeriv_one_apply, Fin.tail, ψ]
      rfl
    have hg' := contDiffOn_fderiv_apply hV hg (m 0)
    simp only [classicalDeriv]
    change ∫ x in V, g x * iteratedFDeriv ℝ 2 φ x m = _
    simp only [h2]
    rw [integral_mul_fderiv_eq_neg_of_contDiffOn hV hg1 hψ hψc (hψs.trans hs),
      integral_mul_fderiv_eq_neg_of_contDiffOn hV hg' hφ hc hs]
    simp [m]
  · omega

/-- A function that is `C²` on an open neighbourhood of the compact closure of the open set `V`
lies in `W^{2,q}(V)`. -/
theorem hasW2q_of_contDiffOn {V O : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    (hK : IsCompact (closure V)) (hO : IsOpen O) (hVO : closure V ⊆ O)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiffOn ℝ 2 g O) (q : ℝ) : HasW2q V g q := by
  have hVO' : V ⊆ O := subset_closure.trans hVO
  have : IsFiniteMeasure (volume.restrict V) :=
    isFiniteMeasure_restrict.2 ((measure_mono subset_closure).trans_lt hK.measure_lt_top).ne
  refine ⟨classicalDeriv g, fun k α => ⟨hasWeakDerivOn_classicalDeriv hV (hg.mono hVO') k α, ?_⟩⟩
  have hc := continuousOn_classicalDeriv hO hg k α
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono hVO)
  exact MemLp.of_bound ((hc.mono hVO').aestronglyMeasurable hV.measurableSet) C
    ((ae_restrict_iff' hV.measurableSet).2 (ae_of_all _ fun x hx => hC x (subset_closure hx)))

end MongeAmpere

end
