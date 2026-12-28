/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.EvansKrylov.NoncontactDecay
public import MongeAmpere.Elliptic.EvansKrylov.WeakHarnack
import MongeAmpere.Viscosity.VariableDensity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Evans–Krylov: the one-sided `W^{2,ε}` estimate

The one-sided `W^{2,ε}` estimate ([CC, Prop. 7.4], one side): at a point
where `u` is touched from below by a concave paraboloid of opening `t`, `D²u ≥ -t`
(`neg_le_inner_hessian_of_mem_paraTouch`); with the decay of the non-contact set
(`volume_noncontact_decay`) and a layer-cake argument (`lintegral_rpow_le_of_decay`) this gives
`∫_{B₁} ((-D_ee u)⁺)^ε ≤ C` for every classical `u` with `|u| ≤ 1`, `M⁻(D²u) ≤ η` in `B₉`
(`lintegral_rpow_neg_hessian_le`).

## Main results

* `neg_le_inner_hessian_of_mem_paraTouch`: the pointwise lower bound at contact points.
* `lintegral_rpow_le_of_decay`: the layer-cake bound from geometric decay of level sets.
* `lintegral_rpow_neg_hessian_le`: the one-sided `W^{2,ε}` estimate.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace ENNReal

variable {n : ℕ}

/-- **Lower bound at contact points**: if `u ∈ C²` near `x` is touched from below at `x` on the
open set `Ω` by a concave paraboloid of opening `t`, then `⟪D²u(x) e, e⟫ ≥ -t |e|²`. -/
theorem neg_le_inner_hessian_of_mem_paraTouch {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hΩ : IsOpen Ω)
    (hx : x ∈ paraTouch Ω u t) (hu : ContDiffAt ℝ 2 u x) (e : EuclideanSpace ℝ (Fin n)) :
    -t * ‖e‖ ^ 2 ≤ ⟪hessian u x e, e⟫ := by
  obtain ⟨hxΩ, p, hp⟩ := hx
  set φ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y => (-t) / 2 * ‖y - x‖ ^ 2 + ⟪p, y⟫ + (u x - ⟪p, x⟫) with hφ
  have hφc : ContDiffAt ℝ 2 φ x := by
    have h1 : ContDiff ℝ 2 fun y : EuclideanSpace ℝ (Fin n) => ‖y - x‖ ^ 2 :=
      (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
    have h2 : ContDiff ℝ 2 fun y : EuclideanSpace ℝ (Fin n) => ⟪p, y⟫ :=
      contDiff_const.inner ℝ contDiff_id
    exact ((contDiff_const.mul h1).add h2 |>.add contDiff_const).contDiffAt
  have hmax : IsLocalMax (φ - u) x := by
    filter_upwards [hΩ.mem_nhds hxΩ] with y hy
    have h := hp y hy
    rw [inner_sub_right] at h
    simp only [Pi.sub_apply, hφ, sub_self, norm_zero]
    nlinarith
  have key := inner_hessian_le_of_isLocalMax hφc hu hmax e
  have hH : hessian φ x = (-t) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) :=
    hessian_quadratic (-t) (u x - ⟪p, x⟫) p x x
  rw [hH] at key
  simpa [real_inner_smul_left, real_inner_self_eq_norm_sq] using key

/-- **Layer cake**: if the level sets `{f > Mᵏ} ∩ B₁` lie in sets `S k` with
`(1 + c)ᵏ |S k| ≤ |B₁|`, then `∫_{B₁} f^ε ≤ C` for some `ε > 0`, `C < ∞` depending only on
`M`, `c`, `n`. -/
theorem lintegral_rpow_le_of_decay {M : ℝ} {c : ℝ≥0∞} (hM : 1 < M) (hc : 0 < c) :
    ∃ ε : ℝ, ∃ C : ℝ≥0∞, 0 < ε ∧ C ≠ ∞ ∧ ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (S : ℕ → Set (EuclideanSpace ℝ (Fin n))), (∀ k, MeasurableSet (S k)) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, 0 ≤ f x) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ k : ℕ, M ^ k < f x → x ∈ S k) →
      (∀ k : ℕ, (1 + c) ^ k * volume (S k) ≤ volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) →
      ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ENNReal.ofReal (f x ^ ε) ≤ C := by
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
  refine ⟨ε, V + q * (1 - r)⁻¹ * V, hε0, ?_, fun f S hSmeas hf0 hfS hdec => ?_⟩
  · exact ENNReal.add_ne_top.2 ⟨hVtop, ENNReal.mul_ne_top (ENNReal.mul_ne_top hqtop
      (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hr1).ne')) hVtop⟩
  set g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun x => 1 + ∑' k, (S k).indicator (fun _ => q ^ (k + 1)) x with hg
  have hpt : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ENNReal.ofReal (f x ^ ε) ≤ g x := by
    intro x hx
    have hux0 : 0 ≤ f x := hf0 x hx
    by_cases h1 : f x ≤ 1
    · calc ENNReal.ofReal (f x ^ ε) ≤ 1 := by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one hux0 h1 hε0.le)
        _ ≤ g x := le_self_add
    push Not at h1
    have hex : ∃ k, f x ≤ M ^ (k + 1) := by
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (f x) hM
      exact ⟨k, hk.le.trans (pow_le_pow_right₀ hM.le (Nat.le_succ k))⟩
    classical
    set k := Nat.find hex with hkdef
    have hk : f x ≤ M ^ (k + 1) := Nat.find_spec hex
    have hkS : x ∈ S k := by
      refine hfS x hx k ?_
      rcases Nat.eq_zero_or_eq_succ_pred k with h0 | hj
      · rw [h0, pow_zero]; exact h1
      · have := Nat.find_min hex (show k.pred < k by omega)
        rw [hj]
        exact lt_of_not_ge (by simpa [Nat.succ_eq_add_one] using this)
    calc ENNReal.ofReal (f x ^ ε) ≤ ENNReal.ofReal ((M ^ (k + 1)) ^ ε) :=
          ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hux0 hk hε0.le)
      _ = q ^ (k + 1) := by
          rw [← Real.rpow_pow_comm hM0.le, ENNReal.ofReal_pow (by positivity)]
      _ = (S k).indicator (fun _ => q ^ (k + 1)) x :=
          (indicator_of_mem hkS (fun _ => q ^ (k + 1))).symm
      _ ≤ ∑' j, (S j).indicator (fun _ => q ^ (j + 1)) x :=
          le_tsum (fun j => (S j).indicator (fun _ => q ^ (j + 1)) x) k
      _ ≤ g x := le_add_self
  have hterm : ∀ k, q ^ (k + 1) * volume (S k ∩ ball 0 1) ≤ q * r ^ k * V := by
    intro k
    calc q ^ (k + 1) * volume (S k ∩ ball 0 1)
        ≤ q ^ (k + 1) * volume (S k) := by gcongr; exact inter_subset_left
      _ = q * r ^ k * ((1 + c') ^ k * volume (S k)) := by
          rw [← hrq, mul_pow, pow_succ]; ring
      _ ≤ q * r ^ k * ((1 + c) ^ k * volume (S k)) := by
          gcongr; exact min_le_left _ _
      _ ≤ q * r ^ k * V := by gcongr; exact hdec k
  calc ∫⁻ x in ball 0 1, ENNReal.ofReal (f x ^ ε)
      ≤ ∫⁻ x in ball 0 1, g x := setLIntegral_mono' measurableSet_ball hpt
    _ = V + ∑' k, q ^ (k + 1) * volume (S k ∩ ball 0 1) := by
        rw [hg, lintegral_add_left measurable_const, setLIntegral_const, one_mul,
          lintegral_tsum fun k => (measurable_const.indicator (hSmeas k)).aemeasurable]
        congr 1
        refine tsum_congr fun k => ?_
        rw [lintegral_indicator_const (hSmeas k), Measure.restrict_apply (hSmeas k)]
    _ ≤ V + ∑' k, q * r ^ k * V := add_le_add_right (tsum_le_tsum hterm) V
    _ = V + q * (1 - r)⁻¹ * V := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

/-- **One-sided `W^{2,ε}` estimate** ([CC, Prop. 7.4]): there are `ε > 0`,
`C < ∞`, `η > 0` such that every `u ∈ C²(B₉)` with `|u| ≤ 1` and `M⁻(D²u) ≤ η` in `B₉` has
`∫_{B₁} ((-D_ee u)⁺)^ε ≤ C` for every unit vector `e`. -/
theorem lintegral_rpow_neg_hessian_le [NeZero n] {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ (ε : ℝ) (C : ℝ≥0∞) (η : ℝ), 0 < ε ∧ C ≠ ∞ ∧ 0 < η ∧ ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 2 u (ball 0 9) → (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 9, |u x| ≤ 1) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 9, PucciSuper lam Lam (hessian u x) η) →
      ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 →
        ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          ENNReal.ofReal (max (-⟪hessian u x e, e⟫) 0 ^ ε) ≤ C := by
  obtain ⟨M, c, η, hM, hc, hη, hdec⟩ := volume_noncontact_decay (n := n) (Lam := Lam) hlam
  obtain ⟨ε, C, hε, hC, hLC⟩ := lintegral_rpow_le_of_decay (n := n) hM hc
  refine ⟨ε, C, η, hε, hC, hη, fun u hu hu1 hsuper e he => ?_⟩
  refine hLC (fun x => max (-⟪hessian u x e, e⟫) 0)
    (fun k => ball 0 1 \ paraTouch (ball 0 9) u (M ^ k))
    (fun k => measurableSet_ball.diff (measurableSet_paraTouch isOpen_ball hu _))
    (fun x _ => le_max_right _ _) (fun x hx k hk => ⟨hx, fun hG => ?_⟩) (hdec u hu hu1 hsuper)
  have hx9 : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 9 :=
    ball_subset_ball (by norm_num) hx
  have h := neg_le_inner_hessian_of_mem_paraTouch isOpen_ball hG
    (hu.contDiffAt (isOpen_ball.mem_nhds hx9)) e
  rw [he, one_pow, mul_one] at h
  have hMk : 0 ≤ M ^ k := pow_nonneg (by linarith) k
  exact absurd hk (not_lt.2 (max_le (by linarith) hMk))

end MongeAmpere

end
