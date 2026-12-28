/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Smooth.BoundaryRegularity.FirstTangentialDerivative

/-!
# The differentiated `log det` equation and determinant algebra

Part of step S5 of the outline in `MongeAmpere/Dirichlet/Smooth/BoundaryRegularity/HolderClassAt.lean`.

## Main results

* `sum_inverse_mul_fderiv_breg`: if `log det Q = L` near `y` with `Q` uniformly elliptic and
  differentiable entries, then `∑ᵢⱼ ⟪Q(y)⁻¹ eᵢ, eⱼ⟫ ∂_τ ⟪Q eᵢ, eⱼ⟫ (y) = ∂_τ L (y)` (limit of
  `regCoeff_sum_mul_eq` along `y + σ τ`, `σ → 0`).
* `lin_alg_breg`, `det_expand_breg` (`det M = det M' + M_pp adj(M)_pp`).
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology InnerProductSpace
open scoped ContDiff RealInnerProductSpace

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

theorem sum_inverse_mul_fderiv_breg {Q : (E n) → (E n) →L[ℝ] (E n)} {L : (E n) → ℝ}
    {y : E n} (τ : E n) {μ : ℝ} (hμ : 0 < μ) (hell : ∀ᶠ z in 𝓝 y, IsEllipticOp μ (Q z))
    (hdet : ∀ᶠ z in 𝓝 y, Real.log (Q z).det = L z)
    (hQd : ∀ i j, DifferentiableAt ℝ (fun z => ⟪Q z (stdE i), stdE j⟫) y)
    (hL : DifferentiableAt ℝ L y) :
    ∑ i, ∑ j, ⟪Ring.inverse (Q y) (stdE i), stdE j⟫ *
      fderiv ℝ (fun z => ⟪Q z (stdE i), stdE j⟫) y τ = fderiv ℝ L y τ := by
  set σ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hσdef
  have hσ : Tendsto σ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hσ0 : ∀ k, σ k ≠ 0 := fun k => by positivity
  have hpt : Tendsto (fun k => y + σ k • τ) atTop (𝓝 y) := by
    simpa using (hσ.smul_const τ).const_add y
  have hev := hpt.eventually (hell.and hdet)
  have hy := hell.self_of_nhds
  have hdy := hdet.self_of_nhds
  have heqk : ∀ᶠ k in atTop, ∑ i, ∑ j, regCoeff (Q y) (Q (y + σ k • τ)) i j *
      dq (fun z => ⟪Q z (stdE i), stdE j⟫) τ (σ k) y = dq L τ (σ k) y := by
    filter_upwards [hev] with k hk
    have key := regCoeff_sum_mul_eq hy hk.1 hμ
    rw [hk.2, hdy] at key
    simp only [dq]
    rw [← key, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.sub_apply, inner_sub_left]
    simp only [stdE]
    ring
  have hQc : Tendsto (fun k => ‖Q (y + σ k • τ) - Q y‖) atTop (𝓝 0) := by
    have hent : Tendsto (fun k => ∑ i, ∑ j,
        |⟪(Q (y + σ k • τ) - Q y) (stdE i), stdE j⟫|) atTop (𝓝 0) := by
      have : (0 : ℝ) = ∑ i : Fin n, ∑ j : Fin n, |(0 : ℝ)| := by simp
      rw [this]
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
      refine Tendsto.abs ?_
      have h1 := ((hQd i j).continuousAt.tendsto.comp hpt).sub_const
        (⟪Q y (stdE i), stdE j⟫)
      rw [sub_self] at h1
      refine h1.congr fun k => ?_
      simp [inner_sub_left]
    exact squeeze_zero (fun k => norm_nonneg _) (fun k => norm_clm_le_entries_breg _) hent
  have hrc : ∀ i j, Tendsto (fun k => regCoeff (Q y) (Q (y + σ k • τ)) i j) atTop
      (𝓝 ⟪Ring.inverse (Q y) (stdE i), stdE j⟫) := by
    intro i j
    have hs := regCoeff_self (Q y) i j
    simp only [stdE] at hs ⊢
    rw [← hs, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) ?_
      (by simpa using hQc.const_mul (μ⁻¹ * μ⁻¹))
    filter_upwards [hev] with k hk
    have := abs_regCoeff_sub_le hy hk.1 hy hy hμ i j
    rw [sub_self, norm_zero, zero_add] at this
    rwa [Real.norm_eq_abs]
  have hlhs : Tendsto (fun k => ∑ i, ∑ j, regCoeff (Q y) (Q (y + σ k • τ)) i j *
      dq (fun z => ⟪Q z (stdE i), stdE j⟫) τ (σ k) y) atTop
      (𝓝 (∑ i, ∑ j, ⟪Ring.inverse (Q y) (stdE i), stdE j⟫ *
        fderiv ℝ (fun z => ⟪Q z (stdE i), stdE j⟫) y τ)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (hrc i j).mul (tendsto_dq (hQd i j) hσ hσ0)
  exact tendsto_nhds_unique (hlhs.congr' heqk) (tendsto_dq hL hσ hσ0)

theorem lin_alg_breg (a D P' : Fin n → Fin n → ℝ) (Γ dΓ : Fin n → Fin n → Fin n → ℝ)
    (g dg : Fin n → ℝ) (Lτ : ℝ)
    (hJ : ∑ i, ∑ j, a i j * (D i j - ∑ k, (dg k * Γ k i j + g k * dΓ k i j) + P' i j) = Lτ) :
    ∑ i, ∑ j, a i j * D i j + ∑ k, (-∑ i, ∑ j, a i j * Γ k i j) * dg k =
      Lτ + ∑ i, ∑ j, a i j * (∑ k, g k * dΓ k i j - P' i j) := by
  rw [← hJ]
  have h2 : ∑ k, (-∑ i, ∑ j, a i j * Γ k i j) * dg k =
      ∑ i, ∑ j, a i j * -∑ k, dg k * Γ k i j := by
    simp only [neg_mul, Finset.sum_neg_distrib, mul_neg, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.sum_add_distrib]
  ring

theorem det_expand_breg (M : Matrix (Fin n) (Fin n) ℝ) (p : Fin n) :
    M.det = (M.updateRow p (Function.update (M p) p 0)).det + M p p * M.adjugate p p := by
  have hrow : M p = Function.update (M p) p 0 + M p p • Pi.single p 1 := by
    funext j; by_cases hj : j = p
    · subst hj; simp
    · simp [hj]
  conv_lhs => rw [← Matrix.updateRow_eq_self M p, hrow]
  rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.adjugate_apply]

end MongeAmpere

end
