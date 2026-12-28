/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorW2p.HasW2qBound
public import MongeAmpere.Statements.InteriorW2p.HasC2AlphaBound
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Sobolev and Hölder bookkeeping for Theorem 4

Facts used in Steps 3 and 4 of the proof of Theorem 4 (`w2p:thm4:step3`, `w2p:thm4:step4`).

## Main results

* `hasW2qBound_neg`, `hasC2AlphaBound_neg`: the bounds pass from `v_e` to `ψ_e = -v_e`.
* `eqOn_fderiv_of_hasWeakDerivOn`: a continuous weak derivative of a `C¹` function on an open
  set is its classical partial derivative. This identifies the Hölder representative of the
  weak gradient given by (F11) (`w2p:F:morrey`) with the classical gradient of `v_e` in Step 4.
* `continuousOn_of_forall_isCompact_holder`: a function that is `γ`-Hölder on every compact
  subset of an open set is continuous there.
* `norm_gradient_sub_le_of_fderiv`: Hölder bounds on the partial derivatives give a Hölder
  bound on the gradient.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped InnerProductSpace ContDiff

variable {m : ℕ}

/-! ### Negation -/

/-- The weak derivative of `-u` is `-g`. -/
theorem hasWeakDerivOn_neg {k : ℕ} {V : Set (EuclideanSpace ℝ (Fin m))}
    {u g : EuclideanSpace ℝ (Fin m) → ℝ} {α : Fin k → Fin m}
    (h : MongeAmpere.HasWeakDerivOn V u α g) :
    MongeAmpere.HasWeakDerivOn V (-u) α (-g) := by
  refine ⟨h.1.neg, h.2.1.neg, fun φ hφ hc hs => ?_⟩
  simp only [Pi.neg_apply, neg_mul, integral_neg, h.2.2 φ hφ hc hs, mul_neg]

/-- `‖-u‖_{W^{2,q}(V)} = ‖u‖_{W^{2,q}(V)}`. -/
theorem hasW2qBound_neg {V : Set (EuclideanSpace ℝ (Fin m))} {u : EuclideanSpace ℝ (Fin m) → ℝ}
    {q C : ℝ} (h : MongeAmpere.HasW2qBound V u q C) : MongeAmpere.HasW2qBound V (-u) q C := by
  obtain ⟨D, hD⟩ := h
  refine ⟨fun k α => -D k α, fun k α => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hD k α
  exact ⟨hasWeakDerivOn_neg h1, h2.neg, by rwa [eLpNorm_neg]⟩

/-- `‖-u‖_{C^{2,α}(V)} = ‖u‖_{C^{2,α}(V)}`. -/
theorem hasC2AlphaBound_neg {V : Set (EuclideanSpace ℝ (Fin m))}
    {u : EuclideanSpace ℝ (Fin m) → ℝ} {α C : ℝ} (h : MongeAmpere.HasC2AlphaBound V u α C) :
    MongeAmpere.HasC2AlphaBound V (-u) α C := by
  obtain ⟨hV, hu, hb⟩ := h
  have h1 : fderiv ℝ (-u) = -fderiv ℝ u := funext fun x => fderiv_neg
  have h2 : fderiv ℝ (fderiv ℝ (-u)) = -fderiv ℝ (fderiv ℝ u) := by
    rw [h1]; exact funext fun x => fderiv_neg
  refine ⟨hV, hu.neg, fun x hx y hy => ?_⟩
  obtain ⟨b1, b2, b3, b4⟩ := hb x hx y hy
  refine ⟨by simpa using b1, by simpa [h1] using b2, ?_, ?_⟩
  · rw [h2, Pi.neg_apply]
    exact (norm_neg (fderiv ℝ (fderiv ℝ u) x)).le.trans b3
  rw [h2, Pi.neg_apply, Pi.neg_apply, neg_sub_neg]
  exact (norm_sub_rev (fderiv ℝ (fderiv ℝ u) y) (fderiv ℝ (fderiv ℝ u) x)).le.trans
    b4

/-! ### Continuous weak derivatives are classical -/

/-- If `g` is continuous on an open `U` and `ψ` is continuous with compact support in `U`, then
`g * ψ` is integrable. -/
theorem integrable_mul_of_continuousOn {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    {g ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hg : ContinuousOn g U) (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) : Integrable (fun x => g x * ψ x) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ (hψc.mul_left (f := g))
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ U
  · exact (hg.continuousAt (hU.mem_nhds hx)).mul hψ.continuousAt
  · have h0 : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hψU h)
    have h1 : (fun x => g x * ψ x) =ᶠ[𝓝 x] fun _ => 0 :=
      h0.mono fun y hy => by simp [hy]
    exact continuousAt_const.congr h1.symm

/-- A continuous weak first derivative `∂_i v` of a `C¹` function `v` on an open set `U` equals
the classical partial derivative on `U`. -/
theorem eqOn_fderiv_of_hasWeakDerivOn {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    {v G : EuclideanSpace ℝ (Fin m) → ℝ} (hv : ContDiffOn ℝ 1 v U) {i : Fin m}
    (hG : MongeAmpere.HasWeakDerivOn U v ![i] G) (hGc : ContinuousOn G U) :
    EqOn G (fun x => fderiv ℝ v x (EuclideanSpace.single i 1)) U := by
  set w : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i 1
  set D : EuclideanSpace ℝ (Fin m) → ℝ := fun x => fderiv ℝ v x w with hD
  have hDc : ContinuousOn D U :=
    (hv.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hvc : ContinuousOn v U := hv.continuousOn
  have hvd : ∀ x ∈ U, DifferentiableAt ℝ v x := fun x hx =>
    ((hv.differentiableOn one_ne_zero) x hx).differentiableAt (hU.mem_nhds hx)
  -- integration by parts against a test function
  have hibp : ∀ φ : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U → ∫ x in U, G x * φ x = ∫ x in U, D x * φ x := by
    intro φ hφ hc hs
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
    have hdφ : Continuous fun x => fderiv ℝ φ x w :=
      (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hdφs : ∀ x ∉ tsupport φ, fderiv ℝ φ x w = 0 := fun x hx => by
      rw [fderiv_of_notMem_tsupport ℝ hx]; rfl
    have hdφc : HasCompactSupport fun x => fderiv ℝ φ x w :=
      HasCompactSupport.intro hc.isCompact hdφs
    have hdφU : tsupport (fun x => fderiv ℝ φ x w) ⊆ U := by
      refine (closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)).trans hs
      by_contra h
      exact hx (hdφs x h)
    have hI := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := w)
      (integrable_mul_of_continuousOn hU hDc hφ.continuous hc hs)
      (integrable_mul_of_continuousOn hU hvc hdφ hdφc hdφU)
      (integrable_mul_of_continuousOn hU hvc hφ.continuous hc hs)
      (fun x hx => hvd x (hs hx)) (fun x _ => hφ.differentiable (by simp) x)
    have hw := hG.2.2 φ hφ hc hs
    simp only [iteratedFDeriv_one_apply, Matrix.cons_val_fin_one] at hw
    have e1 : ∫ x in U, v x * fderiv ℝ φ x w = ∫ x, v x * fderiv ℝ φ x w :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hdφs x fun h => hx (hs h), mul_zero]
    have e2 : ∫ x in U, D x * φ x = ∫ x, D x * φ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hx (hs h), mul_zero]
    rw [e1, hI] at hw
    rw [e2]
    linarith
  -- the difference vanishes almost everywhere on `U`
  have hloc : LocallyIntegrableOn (fun x => G x - D x) U volume :=
    hG.2.1.sub (hDc.locallyIntegrableOn hU.measurableSet)
  have hzero : ∀ φ : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U → ∫ x, φ x • (G x - D x) = 0 := by
    intro φ hφ hc hs
    set K := tsupport φ
    have hK : IsCompact K := hc.isCompact
    have hGK : IntegrableOn (fun x => φ x * G x) K :=
      IntegrableOn.continuousOn_mul hφ.continuous.continuousOn
        ((hG.2.1.mono_set hs).integrableOn_isCompact hK) hK
    have hDK : IntegrableOn (fun x => φ x * D x) K :=
      IntegrableOn.continuousOn_mul hφ.continuous.continuousOn
        ((hDc.mono hs).integrableOn_compact hK) hK
    have hzK : ∀ (F : EuclideanSpace ℝ (Fin m) → ℝ), ∀ x ∉ K, φ x * F x = 0 := fun F x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    have eU : ∀ F : EuclideanSpace ℝ (Fin m) → ℝ,
        ∫ x in U, F x * φ x = ∫ x in K, φ x * F x := fun F => by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          rw [mul_comm]; exact hzK F x fun h => hx (hs h)),
        setIntegral_eq_integral_of_forall_compl_eq_zero (hzK F)]
      simp only [mul_comm]
    have h1 := hibp φ hφ hc hs
    rw [eU G, eU D] at h1
    simp only [smul_eq_mul, mul_sub]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun x hx => by
      rw [← mul_sub]; exact hzK (fun x => G x - D x) x hx), integral_sub hGK hDK, h1, sub_self]
  have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc hzero
  have hae' : G =ᵐ[volume.restrict U] D :=
    (ae_restrict_iff' hU.measurableSet).2 (hae.mono fun x hx hxU => sub_eq_zero.1 (hx hxU))
  exact Measure.eqOn_open_of_ae_eq hae' hU hGc hDc

/-- A function that is `γ`-Hölder (`γ > 0`) on every compact subset of an open set `U` is
continuous on `U`. -/
theorem continuousOn_of_forall_isCompact_holder {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsOpen U) {g : EuclideanSpace ℝ (Fin m) → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (h : ∀ K ⊆ U, IsCompact K → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K, |g x - g y| ≤ C * dist x y ^ γ) :
    ContinuousOn g U := by
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  obtain ⟨C, hC⟩ := h _ hball (isCompact_closedBall x r)
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun y => C * dist y x ^ γ) (𝓝 x) (𝓝 0) := by
    have h1 : Tendsto (fun y => dist y x) (𝓝 x) (𝓝 0) := by
      simpa using (continuous_id.dist (continuous_const (y := x))).tendsto x
    have h2 := ((Real.continuousAt_rpow_const 0 γ (Or.inr hγ.le)).tendsto.comp h1).const_mul C
    simpa [Real.zero_rpow hγ.ne'] using h2
  refine squeeze_zero' (Eventually.of_forall fun y => dist_nonneg) ?_ hlim
  filter_upwards [closedBall_mem_nhds x hr] with y hy
  rw [Real.dist_eq]
  exact hC y hy x (mem_closedBall_self hr.le)

/-- The `i`-th coordinate of `∇v(x)` is `Dv(x) eᵢ`. -/
theorem gradient_apply (v : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m))
    (i : Fin m) : gradient v x i = fderiv ℝ v x (EuclideanSpace.single i 1) := by
  rw [← InnerProductSpace.toDual_symm_apply (x := EuclideanSpace.single i 1), gradient,
    real_inner_comm, EuclideanSpace.inner_single_left]
  simp

/-- Hölder bounds on the partial derivatives give a Hölder bound on the gradient. -/
theorem norm_gradient_sub_le_of_fderiv {v : EuclideanSpace ℝ (Fin m) → ℝ}
    {x y : EuclideanSpace ℝ (Fin m)} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, |fderiv ℝ v x (EuclideanSpace.single i 1) -
      fderiv ℝ v y (EuclideanSpace.single i 1)| ≤ b) :
    ‖gradient v x - gradient v y‖ ≤ Real.sqrt m * b := by
  rw [EuclideanSpace.norm_eq]
  calc Real.sqrt (∑ i, ‖(gradient v x - gradient v y) i‖ ^ 2)
      ≤ Real.sqrt (∑ _i : Fin m, b ^ 2) := by
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
        rw [PiLp.sub_apply, gradient_apply, gradient_apply, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = Real.sqrt m * b := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hb]

end MongeAmpere

end
