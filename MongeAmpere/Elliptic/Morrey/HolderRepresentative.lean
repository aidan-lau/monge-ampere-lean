/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Topology.MetricSpace.Thickening
import MongeAmpere.Elliptic.Morrey.C1Estimate
import MongeAmpere.Elliptic.Morrey.Mollification

/-!
# Morrey's embedding on an open set

The core of the external input (F11) (`w2p:F:morrey`): a function `w` with weak gradient in `L^p`,
`p > m`, on an open set `V ⊆ ℝᵐ` has a representative that is `(1 - m/p)`-Hölder on every compact
subset of `V`.

The proof mollifies `w` with the bumps `bumpSeq`, applies the `C¹` Morrey estimate
`enorm_sub_le_morrey` with the uniform `L^p` bound `lintegral_moll_rpow_le` on the gradients,
shows that the mollifications converge at every point of `V` (they converge almost everywhere
and are equicontinuous), and passes to the limit.

## Main results

* `enorm_le_sum_enorm_single`: `‖L‖ ≤ ∑ⱼ |L eⱼ|` for a linear form `L` on `ℝᵐ`.
* `exists_holder_of_weakGrad`: Morrey's embedding on `V`.
-/

public section

open Set Metric Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal Convolution ContDiff

namespace MongeAmpere

variable {m : ℕ}

/-- `‖L‖ ≤ ∑ⱼ |L eⱼ|` for a linear form `L` on `ℝᵐ`. -/
theorem enorm_le_sum_enorm_single (L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :
    ‖L‖ₑ ≤ ∑ j, ‖L (EuclideanSpace.single j 1)‖ₑ := by
  have h : ‖L‖ ≤ ∑ j, |L (EuclideanSpace.single j 1)| := by
    refine L.opNorm_le_bound (Finset.sum_nonneg fun j _ => abs_nonneg _) fun u => ?_
    have hu : u = ∑ j, u.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr u]
      simp [EuclideanSpace.basisFun_apply]
    calc ‖L u‖ = ‖∑ j, u.ofLp j * L (EuclideanSpace.single j 1)‖ := by
          conv_lhs => rw [hu]
          simp [map_sum, map_smul]
      _ ≤ ∑ j, ‖u.ofLp j * L (EuclideanSpace.single j 1)‖ := norm_sum_le _ _
      _ ≤ ∑ j, ‖u‖ * |L (EuclideanSpace.single j 1)| := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul, Real.norm_eq_abs (L _)]
          gcongr
          exact PiLp.norm_apply_le u j
      _ = (∑ j, |L (EuclideanSpace.single j 1)|) * ‖u‖ := by
          rw [Finset.sum_mul]; simp_rw [mul_comm]
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal h).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ => abs_nonneg _]
  simp_rw [Real.eNorm_eq_ofReal_abs]

/-- Morrey's embedding on an open set `V`, for a globally integrable `w` whose weak gradient on
`V` is given by `g ∈ L^p(ℝᵐ)`, `p > m`. -/
theorem exists_holder_of_weakGrad [NeZero m] {V : Set (EuclideanSpace ℝ (Fin m))} (hV : IsOpen V)
    {p : ℝ} (hp : (m : ℝ) < p) {w : EuclideanSpace ℝ (Fin m) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin m) → ℝ} (hwi : Integrable w)
    (hgm : ∀ j, Measurable (g j)) (hgp : ∀ j, MemLp (g j) (ENNReal.ofReal p) volume)
    (hwg : ∀ j, ∀ ψ : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ V →
        ∫ x, w x * fderiv ℝ ψ x (EuclideanSpace.single j 1) = -∫ x, g j x * ψ x) :
    ∃ W : EuclideanSpace ℝ (Fin m) → ℝ, ContinuousOn W V ∧ (∀ᵐ x, x ∈ V → W x = w x) ∧
      ∀ K ⊆ V, IsCompact K → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K,
        |W x - W y| ≤ C * dist x y ^ (1 - (m : ℝ) / p) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  set γ : ℝ := 1 - (m : ℝ) / p with hγ
  have hγ0 : 0 < γ := by rw [hγ, sub_pos, div_lt_one hp0]; exact hp
  have hofp : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hgL : ∀ j, LocallyIntegrable (g j) volume := fun j =>
    (hgp j).locallyIntegrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le)
  have hgfin : ∀ j, ∫⁻ x, ‖g j x‖ₑ ^ p < ⊤ := fun j => by
    have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by simpa using hp0)
      ENNReal.ofReal_ne_top (hgp j).eLpNorm_lt_top
    rwa [hofp] at this
  set f : ℕ → EuclideanSpace ℝ (Fin m) → ℝ :=
    fun n => (bumpSeq m n).normed volume ⋆[lsmul ℝ ℝ, volume] w with hf
  have hwl : LocallyIntegrable w volume := hwi.locallyIntegrable
  have hfC : ∀ n, ContDiff ℝ 1 (f n) := fun n =>
    (bumpSeq m n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (bumpSeq m n).contDiff_normed hwl
  set Λ : ℝ≥0∞ := (m : ℝ≥0∞) ^ (p - 1) * ∑ j, ∫⁻ x, ‖g j x‖ₑ ^ p with hΛdef
  have hΛ : Λ ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top m))
    (ENNReal.sum_ne_top.2 fun j _ => (hgfin j).ne)
  -- the `L^p` bound on the gradients of the mollifications
  have hgrad : ∀ n x r, (∀ z ∈ ball x r, closedBall z (bumpSeq m n).rOut ⊆ V) →
      ∫⁻ z in ball x r, ‖fderiv ℝ (f n) z‖ₑ ^ p ≤ Λ := by
    intro n x r hball
    set a : Fin m → EuclideanSpace ℝ (Fin m) → ℝ≥0∞ :=
      fun j z => ‖((bumpSeq m n).normed volume ⋆[lsmul ℝ ℝ, volume] g j) z‖ₑ with ha
    have ham : ∀ j, Measurable fun z => a j z ^ p := fun j =>
      (((bumpSeq m n).hasCompactSupport_normed.continuous_convolution_left (lsmul ℝ ℝ)
        (bumpSeq m n).continuous_normed (hgL j)).measurable.eNorm).pow_const p
    calc ∫⁻ z in ball x r, ‖fderiv ℝ (f n) z‖ₑ ^ p
        ≤ ∫⁻ z in ball x r, (m : ℝ≥0∞) ^ (p - 1) * ∑ j, a j z ^ p := by
          refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
          have h1 : ‖fderiv ℝ (f n) z‖ₑ ≤ ∑ j, a j z := by
            refine (enorm_le_sum_enorm_single _).trans
              (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
            rw [fderiv_moll_apply (bumpSeq m n) hwl (hwg j) (hball z hz)]
          refine (ENNReal.rpow_le_rpow h1 (by linarith)).trans ?_
          have := ENNReal.rpow_sum_le_const_mul_sum_rpow Finset.univ (fun j => a j z) hp1.le
          simpa [Finset.card_univ, Fintype.card_fin] using this
      _ ≤ ∫⁻ z, (m : ℝ≥0∞) ^ (p - 1) * ∑ j, a j z ^ p := setLIntegral_le_lintegral _ _
      _ = (m : ℝ≥0∞) ^ (p - 1) * ∑ j, ∫⁻ z, a j z ^ p := by
          rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => ham j),
            lintegral_finsetSum _ fun j _ => ham j]
      _ ≤ Λ := by
          rw [hΛdef]
          exact mul_le_mul_right (Finset.sum_le_sum fun j _ =>
            lintegral_moll_rpow_le (bumpSeq m n) (hgm j) hp1) _
  -- the uniform Hölder estimate for the mollifications at small scales
  set A : ℝ := (morreyConst m p * Λ ^ (1 / p)).toReal with hAdef
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  have hAeq : morreyConst m p * Λ ^ (1 / p) = ENNReal.ofReal A :=
    (ENNReal.ofReal_toReal (ENNReal.mul_ne_top (morreyConst_ne_top hp)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hΛ))).symm
  have near : ∀ K ⊆ V, IsCompact K → ∃ δ > 0, ∀ᶠ n in atTop, ∀ x ∈ K, ∀ y ∈ K,
      dist x y ≤ δ → |f n x - f n y| ≤ A * dist x y ^ γ := by
    intro K hKV hK
    obtain ⟨δ, hδ, hδV⟩ := hK.exists_cthickening_subset_open hV hKV
    refine ⟨δ / 2, by positivity, ?_⟩
    filter_upwards [(tendsto_order.1 tendsto_bumpSeq_rOut).2 (δ / 2) (by positivity)] with
      n hn x hx y hy hxy
    have hn' : (bumpSeq m n).rOut < δ / 2 := hn
    have hball : ∀ x' ∈ K, ∀ z ∈ ball x' (dist x y),
        closedBall z (bumpSeq m n).rOut ⊆ V := by
      intro x' hx' z hz u hu
      apply hδV
      apply mem_cthickening_of_dist_le u x' δ K hx'
      rw [mem_ball] at hz
      rw [mem_closedBall] at hu
      linarith [dist_triangle u z x']
    have h := enorm_sub_le_morrey (hfC n) hp (hgrad n x _ (hball x hx))
      (hgrad n y _ (hball y hy))
    rw [mul_right_comm, hAeq, ← ENNReal.ofReal_mul (by positivity), Real.eNorm_eq_ofReal_abs,
      ← hγ] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  -- convergence of the mollifications everywhere on `V`
  have hae := ae_tendsto_moll (m := m) hwl
  have hcauchy : ∀ x ∈ V, CauchySeq fun n => f n x := by
    intro x hx
    obtain ⟨η, hη, hηV⟩ := Metric.isOpen_iff.1 hV x hx
    have hKV : closedBall x (η / 2) ⊆ V := (closedBall_subset_ball (by linarith)).trans hηV
    obtain ⟨δ, hδ, hev⟩ := near _ hKV (isCompact_closedBall x _)
    obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set c := ε / (4 * (A + 1)) with hcdef
    have hc : 0 < c := by positivity
    set s := min (min δ (η / 2)) (c ^ (1 / γ)) with hsdef
    have hs : 0 < s := lt_min (lt_min hδ (by positivity)) (Real.rpow_pos_of_pos hc _)
    have : (ae (volume.restrict (ball x s))).NeBot :=
      ae_restrict_neBot.2 (measure_ball_pos volume x hs).ne'
    have hev2 : ∀ᵐ e ∂(volume.restrict (ball x s)),
        e ∈ ball x s ∧ Tendsto (fun n => f n e) atTop (𝓝 (w e)) :=
      (ae_restrict_mem measurableSet_ball).and (ae_restrict_of_ae hae)
    obtain ⟨e, he, hconv⟩ := hev2.exists
    obtain ⟨N1, hN1⟩ := Metric.cauchySeq_iff.1 hconv.cauchySeq (ε / 2) (by positivity)
    refine ⟨max N0 N1, fun a ha b hb => ?_⟩
    have hdist : dist e x < s := he
    have heK : e ∈ closedBall x (η / 2) :=
      mem_closedBall.2 (hdist.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hxK : x ∈ closedBall x (η / 2) := mem_closedBall_self (by positivity)
    have hdδ : dist x e ≤ δ := by
      rw [dist_comm]; exact hdist.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hpow : dist x e ^ γ ≤ c := by
      have hxe : dist x e ≤ c ^ (1 / γ) := by
        rw [dist_comm]; exact hdist.le.trans (min_le_right _ _)
      calc dist x e ^ γ ≤ (c ^ (1 / γ)) ^ γ := Real.rpow_le_rpow dist_nonneg hxe hγ0.le
        _ = c := by rw [← Real.rpow_mul hc.le, one_div_mul_cancel hγ0.ne', Real.rpow_one]
    have h1 := hN0 a (le_of_max_le_left ha) x hxK e heK hdδ
    have h2 := hN0 b (le_of_max_le_left hb) x hxK e heK hdδ
    have h3 := hN1 a (le_of_max_le_right ha) b (le_of_max_le_right hb)
    rw [Real.dist_eq] at h3 ⊢
    have hAc : A * dist x e ^ γ ≤ ε / 4 := by
      calc A * dist x e ^ γ ≤ (A + 1) * c := by
            gcongr
            linarith
        _ = ε / 4 := by rw [hcdef]; field_simp
    have t1 := abs_sub_le (f a x) (f a e) (f b x)
    have t2 := abs_sub_le (f a e) (f b e) (f b x)
    rw [abs_sub_comm (f b e) (f b x)] at t2
    linarith
  set W : EuclideanSpace ℝ (Fin m) → ℝ := fun x => limUnder atTop fun n => f n x with hWdef
  have htend : ∀ x ∈ V, Tendsto (fun n => f n x) atTop (𝓝 (W x)) := fun x hx =>
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcauchy x hx))
  have hWae : ∀ᵐ x, x ∈ V → W x = w x := by
    filter_upwards [hae] with x hx hxV
    exact tendsto_nhds_unique (htend x hxV) hx
  have nearW : ∀ K ⊆ V, IsCompact K → ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ δ →
      |W x - W y| ≤ A * dist x y ^ γ := by
    intro K hKV hK
    obtain ⟨δ, hδ, hev⟩ := near K hKV hK
    refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
    exact le_of_tendsto (((htend x (hKV hx)).sub (htend y (hKV hy))).abs)
      (hev.mono fun n hn => hn x hx y hy hxy)
  have hWc : ContinuousOn W V := by
    intro x hx
    obtain ⟨η, hη, hηV⟩ := Metric.isOpen_iff.1 hV x hx
    have hKV : closedBall x (η / 2) ⊆ V := (closedBall_subset_ball (by linarith)).trans hηV
    obtain ⟨δ, hδ, hW⟩ := nearW _ hKV (isCompact_closedBall _ _)
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have hlim : Tendsto (fun y => A * dist y x ^ γ) (𝓝 x) (𝓝 0) := by
      have h1 : Tendsto (fun y => dist y x) (𝓝 x) (𝓝 0) := by
        simpa using (continuous_id.dist (continuous_const (y := x))).tendsto x
      have h2 := ((Real.continuousAt_rpow_const 0 γ (Or.inr hγ0.le)).tendsto.comp h1).const_mul A
      simpa [Real.zero_rpow hγ0.ne'] using h2
    refine squeeze_zero' (Eventually.of_forall fun y => dist_nonneg) ?_ hlim
    have hr : 0 < min δ (η / 2) := lt_min hδ (by positivity)
    filter_upwards [closedBall_mem_nhds x hr] with y hy
    rw [Real.dist_eq]
    rw [mem_closedBall] at hy
    exact hW y (mem_closedBall.2 (hy.trans (min_le_right _ _))) x
      (mem_closedBall_self (by positivity)) (hy.trans (min_le_left _ _))
  refine ⟨W, hWc, hWae, fun K hKV hK => ?_⟩
  obtain ⟨δ, hδ, hW⟩ := nearW K hKV hK
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hWc.mono hKV)
  set B' := max B 0
  have hB' : ∀ x ∈ K, |W x| ≤ B' := fun x hx =>
    ((Real.norm_eq_abs _).symm.le.trans (hB x hx)).trans (le_max_left _ _)
  have hB0 : 0 ≤ B' := le_max_right _ _
  refine ⟨A + 2 * B' / δ ^ γ, fun x hx y hy => ?_⟩
  have hdγ : 0 ≤ dist x y ^ γ := Real.rpow_nonneg dist_nonneg _
  have hδγ : 0 < δ ^ γ := Real.rpow_pos_of_pos hδ _
  have hq : 0 ≤ 2 * B' / δ ^ γ := by positivity
  rcases le_or_gt (dist x y) δ with h | h
  · calc |W x - W y| ≤ A * dist x y ^ γ := hW x hx y hy h
      _ ≤ (A + 2 * B' / δ ^ γ) * dist x y ^ γ := by
          gcongr
          linarith
  · have h1 : |W x - W y| ≤ 2 * B' := by
      have := abs_sub (W x) (W y)
      linarith [hB' x hx, hB' y hy]
    have h2 : δ ^ γ ≤ dist x y ^ γ := Real.rpow_le_rpow hδ.le h.le hγ0.le
    calc |W x - W y| ≤ 2 * B' := h1
      _ = 2 * B' / δ ^ γ * δ ^ γ := by field_simp
      _ ≤ 2 * B' / δ ^ γ * dist x y ^ γ := by gcongr
      _ ≤ (A + 2 * B' / δ ^ γ) * dist x y ^ γ := by
          gcongr
          linarith

end MongeAmpere

end
