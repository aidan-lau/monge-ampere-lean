/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.EvansKrylov.DistributionDecay
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Evans–Krylov: the `L^ε` estimate (weak Harnack)

The `L^ε` estimate ([CC, Lemma 4.6 and Thm 4.8 (1)], ball
version): there are `ε > 0` and `C < ∞`, depending only on `n`, `lam`, `Lam`, such that every
nonnegative classical supersolution `u` of `M⁻(D²u) ≤ 0` in `B₉` with `u ≤ 1` somewhere in `B̄₁`
has `∫_{B₁} u^ε ≤ C`; scaled, `∫_{B_ρ(z)} u^ε ≤ C ρⁿ m^ε` if `u` is a nonnegative supersolution in
`B_{9ρ}(z)` with `u ≤ m` somewhere in `B̄_ρ(z)`.

Proof: from the decay `(1 + c)ᵏ |{u > Mᵏ} ∩ B₁| ≤ |B₁|` (`volume_superlevel_decay`) with
`M^ε = 1 + min(c, 1)/2`, by the pointwise bound `u^ε ≤ 1 + Σₖ M^{(k+1)ε} 1_{u > Mᵏ}` and a geometric
series.

## Main results

* `lintegral_rpow_le_of_super`: the normalized `L^ε` estimate.
* `setLIntegral_ball_eq_smul`: change of variables `x = z + ρ y` on balls.
* `lintegral_rpow_le_of_super_scaled`: the scaled, homogeneous form.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped ENNReal

variable {n : ℕ}

/-- **`L^ε` estimate** ([CC, Lemma 4.6]): `∫_{B₁} u^ε ≤ C`. -/
theorem lintegral_rpow_le_of_super [NeZero n] {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ ε : ℝ, ∃ C : ℝ≥0∞, 0 < ε ∧ C ≠ ∞ ∧ ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 2 u (ball 0 9) → ContinuousOn u (closedBall 0 9) →
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 9, 0 ≤ u x) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 9, PucciSuper lam Lam (hessian u x) 0) →
      (∃ x₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, u x₀ ≤ 1) →
      ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ENNReal.ofReal (u x ^ ε) ≤ C := by
  obtain ⟨M, c, hM, hc, hdec⟩ := volume_superlevel_decay (n := n) (Lam := Lam) hlam
  set c' : ℝ≥0∞ := min c 1 with hc'
  have hc'top : c' ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  set c₀ : ℝ := c'.toReal with hc₀
  have hc₀pos : 0 < c₀ := ENNReal.toReal_pos (lt_min hc one_pos).ne' hc'top
  have hM0 : 0 < M := by linarith
  have hlogM : 0 < Real.log M := Real.log_pos hM
  set ε : ℝ := Real.log (1 + c₀ / 2) / Real.log M with hε
  have hε0 : 0 < ε := div_pos (Real.log_pos (by linarith)) hlogM
  have hMε : M ^ ε = 1 + c₀ / 2 := by
    rw [Real.rpow_def_of_pos hM0, hε, mul_div_cancel₀ _ hlogM.ne', Real.exp_log (by linarith)]
  set q : ℝ≥0∞ := ENNReal.ofReal (M ^ ε) with hq
  have hqtop : q ≠ ∞ := ENNReal.ofReal_ne_top
  have h1c : (1 : ℝ≥0∞) + c' ≠ 0 := by simp
  have h1ctop : (1 : ℝ≥0∞) + c' ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hc'top⟩
  set r : ℝ≥0∞ := q / (1 + c') with hr
  have hqlt : q < 1 + c' := by
    have : (1 : ℝ≥0∞) + c' = ENNReal.ofReal (1 + c₀) := by
      rw [ENNReal.ofReal_add zero_le_one hc₀pos.le, ENNReal.ofReal_one, hc₀,
        ENNReal.ofReal_toReal hc'top]
    rw [this, hq, hMε]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have hr1 : r < 1 := by
    rw [hr, ENNReal.div_lt_iff (Or.inl h1c) (Or.inl h1ctop), one_mul]
    exact hqlt
  have hrq : r * (1 + c') = q := ENNReal.div_mul_cancel h1c h1ctop
  set V := volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) with hV
  have hVtop : V ≠ ∞ := measure_ball_lt_top.ne
  refine ⟨ε, V + q * (1 - r)⁻¹ * V, hε0, ?_, fun u hu hucont hu0 hsuper hx₀ => ?_⟩
  · exact ENNReal.add_ne_top.2 ⟨hVtop, ENNReal.mul_ne_top (ENNReal.mul_ne_top hqtop
      (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hr1).ne')) hVtop⟩
  have hdec' := hdec u hu hucont hu0 hsuper hx₀
  set S : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k => {x | x ∈ ball 0 1 ∧ M ^ k < u x}
    with hS
  have hcont1 : ContinuousOn u (ball 0 1) :=
    hucont.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
  have hSmeas : ∀ k, MeasurableSet (S k) := fun k => measurableSet_superlevel_ball hcont1 _
  set g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun x => 1 + ∑' k, (S k).indicator (fun _ => q ^ (k + 1)) x with hg
  -- pointwise bound
  have hpt : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ENNReal.ofReal (u x ^ ε) ≤ g x := by
    intro x hx
    have hux0 : 0 ≤ u x := hu0 x (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by norm_num)) hx)
    by_cases h1 : u x ≤ 1
    · calc ENNReal.ofReal (u x ^ ε) ≤ 1 := by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one hux0 h1 hε0.le)
        _ ≤ g x := le_self_add
    push Not at h1
    have hex : ∃ k, u x ≤ M ^ (k + 1) := by
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (u x) hM
      exact ⟨k, hk.le.trans (pow_le_pow_right₀ hM.le (Nat.le_succ k))⟩
    classical
    set k := Nat.find hex with hkdef
    have hk : u x ≤ M ^ (k + 1) := Nat.find_spec hex
    have hkS : x ∈ S k := by
      refine ⟨hx, ?_⟩
      rcases Nat.eq_zero_or_eq_succ_pred k with h0 | hj
      · rw [h0, pow_zero]; exact h1
      · have := Nat.find_min hex (show k.pred < k by omega)
        rw [hj]
        exact lt_of_not_ge (by simpa [Nat.succ_eq_add_one] using this)
    calc ENNReal.ofReal (u x ^ ε) ≤ ENNReal.ofReal ((M ^ (k + 1)) ^ ε) :=
          ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hux0 hk hε0.le)
      _ = q ^ (k + 1) := by
          rw [← Real.rpow_pow_comm hM0.le, ENNReal.ofReal_pow (by positivity)]
      _ = (S k).indicator (fun _ => q ^ (k + 1)) x :=
          (indicator_of_mem hkS (fun _ => q ^ (k + 1))).symm
      _ ≤ ∑' j, (S j).indicator (fun _ => q ^ (j + 1)) x :=
          le_tsum (fun j => (S j).indicator (fun _ => q ^ (j + 1)) x) k
      _ ≤ g x := le_add_self
  have hterm : ∀ k, q ^ (k + 1) * volume (S k) ≤ q * r ^ k * V := by
    intro k
    calc q ^ (k + 1) * volume (S k) = q * r ^ k * ((1 + c') ^ k * volume (S k)) := by
          rw [← hrq, mul_pow, pow_succ]; ring
      _ ≤ q * r ^ k * ((1 + c) ^ k * volume (S k)) := by
          gcongr; exact min_le_left _ _
      _ ≤ q * r ^ k * V := by gcongr; exact hdec' k
  calc ∫⁻ x in ball 0 1, ENNReal.ofReal (u x ^ ε)
      ≤ ∫⁻ x in ball 0 1, g x := setLIntegral_mono' measurableSet_ball hpt
    _ = V + ∑' k, q ^ (k + 1) * volume (S k) := by
        rw [hg, lintegral_add_left measurable_const, setLIntegral_const, one_mul,
          lintegral_tsum fun k => (measurable_const.indicator (hSmeas k)).aemeasurable]
        congr 1
        refine tsum_congr fun k => ?_
        rw [lintegral_indicator_const (hSmeas k), Measure.restrict_apply (hSmeas k),
          inter_eq_left.2 fun x (hx : x ∈ S k) => hx.1]
    _ ≤ V + ∑' k, q * r ^ k * V := add_le_add_right (tsum_le_tsum hterm) V
    _ = V + q * (1 - r)⁻¹ * V := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

/-- Change of variables `x = z + ρ y` for a lower integral over a ball. -/
theorem setLIntegral_ball_eq_smul (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (z : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ x in ball z ρ, f x =
      ENNReal.ofReal (ρ ^ n) * ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, f (z + ρ • y) := by
  set e : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
    ((Homeomorph.smulOfNeZero ρ hρ.ne').trans (Homeomorph.addLeft z)).toMeasurableEquiv with he
  have he_apply : ∀ y, e y = z + ρ • y := fun y => rfl
  have hmap : Measure.map e volume = ENNReal.ofReal ((ρ ^ n)⁻¹) • volume := by
    have : (e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
        (fun x => z + x) ∘ (fun y => ρ • y) := by funext y; rfl
    rw [this, ← Measure.map_map (measurable_const_add z) (measurable_const_smul ρ),
      Measure.map_addHaar_smul volume hρ.ne', Measure.map_smul,
      Measure.IsAddLeftInvariant.map_add_left_eq_self, finrank_euclideanSpace_fin,
      abs_of_pos (inv_pos.2 (pow_pos hρ n))]
    exact (measurable_const_add z).aemeasurable
  have hpre : ∀ y, (e y ∈ ball z ρ ↔ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1) := fun y => by
    rw [he_apply, mem_ball, mem_ball_zero_iff, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hρ]
    constructor
    · intro h; nlinarith [norm_nonneg y]
    · intro h; nlinarith
  have h1 : ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, f (z + ρ • y) =
      ENNReal.ofReal ((ρ ^ n)⁻¹) * ∫⁻ x in ball z ρ, f x := by
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
      ← smul_eq_mul, ← lintegral_smul_measure, ← hmap, lintegral_map_equiv]
    congr 1
    funext y
    by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1
    · rw [indicator_of_mem hy, indicator_of_mem ((hpre y).2 hy), he_apply]
    · rw [indicator_of_notMem hy, indicator_of_notMem (fun h => hy ((hpre y).1 h))]
  rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (pow_pos hρ n).ne', ENNReal.ofReal_one, one_mul]

/-- **`L^ε` estimate** (scaled and homogeneous form): for a nonnegative
supersolution in `B_{9ρ}(z)` with `u ≤ m` somewhere in `B̄_ρ(z)`,
`∫_{B_ρ(z)} u^ε ≤ C ρⁿ m^ε`. -/
theorem lintegral_rpow_le_of_super_scaled [NeZero n] {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ ε : ℝ, ∃ C : ℝ≥0∞, 0 < ε ∧ C ≠ ∞ ∧ ∀ (z : EuclideanSpace ℝ (Fin n)) (ρ : ℝ), 0 < ρ →
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 2 u (ball z (9 * ρ)) → ContinuousOn u (closedBall z (9 * ρ)) →
      (∀ x ∈ closedBall z (9 * ρ), 0 ≤ u x) →
      (∀ x ∈ ball z (9 * ρ), PucciSuper lam Lam (hessian u x) 0) →
      ∀ m : ℝ, 0 < m → (∃ x₀ ∈ closedBall z ρ, u x₀ ≤ m) →
      ∫⁻ x in ball z ρ, ENNReal.ofReal (u x ^ ε) ≤ C * ENNReal.ofReal (ρ ^ n * m ^ ε) := by
  obtain ⟨ε, C, hε, hC, hmain⟩ := lintegral_rpow_le_of_super (n := n) (Lam := Lam) hlam
  refine ⟨ε, C, hε, hC, fun z ρ hρ u hu hucont hu0 hsuper m hm hx₀ => ?_⟩
  set T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y => z + ρ • y with hTdef
  have hTc : ContDiff ℝ 2 T := contDiff_const.add (contDiff_id.const_smul ρ)
  have hTdist : ∀ y, dist (T y) z = ρ * ‖y‖ := fun y => by
    simp [hTdef, dist_eq_norm, norm_smul, abs_of_pos hρ]
  have hTball : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 9, T y ∈ ball z (9 * ρ) := fun y hy => by
    rw [mem_ball, hTdist]; rw [mem_ball_zero_iff] at hy; nlinarith
  have hTcball : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 9,
      T y ∈ closedBall z (9 * ρ) := fun y hy => by
    rw [mem_closedBall, hTdist]; rw [mem_closedBall_zero_iff] at hy; nlinarith
  set ũ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => m⁻¹ * u (T y) with hũ
  have h1 : ContDiffOn ℝ 2 ũ (ball 0 9) := contDiffOn_const.mul (hu.comp hTc.contDiffOn hTball)
  have h2 : ContinuousOn ũ (closedBall 0 9) :=
    continuousOn_const.mul (hucont.comp hTc.continuous.continuousOn hTcball)
  have h3 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 9, 0 ≤ ũ y := fun y hy =>
    mul_nonneg (inv_nonneg.2 hm.le) (hu0 _ (hTcball y hy))
  have h4 : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 9, PucciSuper lam Lam (hessian ũ y) 0 := by
    intro y hy
    obtain ⟨a, ha, htr⟩ := hsuper _ (hTball y hy)
    refine ⟨a, ha, ?_⟩
    have hux : ContDiffAt ℝ 2 u (z + ρ • y) :=
      hu.contDiffAt (isOpen_ball.mem_nhds (hTball y hy))
    have hcomp : ContDiffAt ℝ 2 (fun y => u (z + ρ • y)) y := ContDiffAt.comp y hux hTc.contDiffAt
    rw [hũ, hessian_const_mul hcomp, hessian_comp_affine_smul z ρ hux, traceComp_smul_right,
      traceComp_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hm.le)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) htr)
  have h5 : ∃ y₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ũ y₀ ≤ 1 := by
    obtain ⟨x₀, hx₀, hux₀⟩ := hx₀
    refine ⟨ρ⁻¹ • (x₀ - z), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ,
        ← dist_eq_norm]
      rw [mem_closedBall] at hx₀
      rw [inv_mul_le_iff₀ hρ]; linarith
    · simp only [hũ, hTdef, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, add_sub_cancel]
      rw [inv_mul_le_iff₀ hm, mul_one]
      exact hux₀
  have hS := hmain ũ h1 h2 h3 h4 h5
  have hpt : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ENNReal.ofReal (u (T y) ^ ε) =
      ENNReal.ofReal (m ^ ε) * ENNReal.ofReal (ũ y ^ ε) := fun y hy => by
    have hy0 : 0 ≤ u (T y) := hu0 _ (hTcball y (closedBall_subset_closedBall (by norm_num)
      (ball_subset_closedBall hy)))
    rw [← ENNReal.ofReal_mul (by positivity), hũ,
      Real.mul_rpow (inv_nonneg.2 hm.le) hy0, ← mul_assoc,
      Real.inv_rpow hm.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hm ε).ne', one_mul]
  rw [setLIntegral_ball_eq_smul _ z hρ]
  calc ENNReal.ofReal (ρ ^ n) * ∫⁻ y in ball 0 1, ENNReal.ofReal (u (z + ρ • y) ^ ε)
      = ENNReal.ofReal (ρ ^ n) * ∫⁻ y in ball 0 1,
          ENNReal.ofReal (m ^ ε) * ENNReal.ofReal (ũ y ^ ε) := by
        congr 1
        exact setLIntegral_congr_fun measurableSet_ball hpt
    _ = ENNReal.ofReal (ρ ^ n) * (ENNReal.ofReal (m ^ ε) *
          ∫⁻ y in ball 0 1, ENNReal.ofReal (ũ y ^ ε)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (ρ ^ n) * (ENNReal.ofReal (m ^ ε) * C) := by gcongr
    _ = C * ENNReal.ofReal (ρ ^ n * m ^ ε) := by
        rw [ENNReal.ofReal_mul (by positivity)]; ring

end MongeAmpere

end
