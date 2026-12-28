/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Second difference quotients

Infrastructure for Lemma W (`w2p:lem:W`): the symmetric second difference quotient
`Δ_s φ (x) = s⁻² (φ (x + s v) + φ (x - s v) - 2 φ x)` of the proof, and, for `φ ∈ C²`, its mean
value form, a uniform bound, and its convergence to `D²φ (x) (v, v)` as `s → 0⁺`.

## Main results

* `secondDiff`: the second difference quotient.
* `exists_secondDiff_eq`: `Δ_s φ (x) = (D²φ (x + ξ v) (v, v) + D²φ (x - ξ v) (v, v)) / 2` for some
  `ξ ∈ (0, s)`.
* `abs_secondDiff_le`, `tendsto_secondDiff`: bound and limit.
-/

@[expose] public section

open Filter Topology Set

namespace MongeAmpere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The symmetric second difference quotient `Δ_s φ (x) = s⁻² (φ (x + s v) + φ (x - s v) - 2 φ x)`
in direction `v`. -/
noncomputable def secondDiff (φ : E → ℝ) (v : E) (s : ℝ) (x : E) : ℝ :=
  (φ (x + s • v) + φ (x - s • v) - 2 * φ x) / s ^ 2

/-- Mean value form of the second difference quotient of a `C²` function. -/
theorem exists_secondDiff_eq {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (x v : E) {s : ℝ} (hs : 0 < s) :
    ∃ ξ ∈ Ioo 0 s, secondDiff φ v s x =
      (fderiv ℝ (fderiv ℝ φ) (x + ξ • v) v v + fderiv ℝ (fderiv ℝ φ) (x - ξ • v) v v) / 2 := by
  have hd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hd' : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hlp : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hlm : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x - t • v) (-v) t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_sub x
  -- first derivatives along the line
  have hD1 : ∀ y : E, ∀ w : E, HasFDerivAt (fun y => fderiv ℝ φ y w)
      ((fderiv ℝ (fderiv ℝ φ) y).flip w) y := fun y w => by
    have := (hd' y).hasFDerivAt.clm_apply (hasFDerivAt_const w y)
    simpa using this
  set k : ℝ → ℝ := fun t => φ (x + t • v) + φ (x - t • v) - 2 * φ x with hk
  set k' : ℝ → ℝ := fun t => fderiv ℝ φ (x + t • v) v - fderiv ℝ φ (x - t • v) v with hk'
  set k'' : ℝ → ℝ := fun t =>
    fderiv ℝ (fderiv ℝ φ) (x + t • v) v v + fderiv ℝ (fderiv ℝ φ) (x - t • v) v v with hk''
  have hkd : ∀ t, HasDerivAt k (k' t) t := fun t => by
    have h1 := (hd _).hasFDerivAt.comp_hasDerivAt t (hlp t)
    have h2 := (hd _).hasFDerivAt.comp_hasDerivAt t (hlm t)
    have := (h1.add h2).sub_const (2 * φ x)
    convert this using 1
    · funext τ; simp [hk, sub_eq_add_neg]
    · simp [hk', sub_eq_add_neg]
  have hk'd : ∀ t, HasDerivAt k' (k'' t) t := fun t => by
    have h1 := (hD1 _ v).comp_hasDerivAt t (hlp t)
    have h2 := (hD1 _ v).comp_hasDerivAt t (hlm t)
    have := h1.sub h2
    convert this using 1
    · funext τ; simp [hk', sub_eq_add_neg]
    · simp [hk'', sub_eq_add_neg]
  obtain ⟨c, hc, hceq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope k k' hs
    (fun t _ => (hkd t).continuousAt.continuousWithinAt) (fun t _ => hkd t)
    (fun t => t ^ 2) (fun t => 2 * t)
    (fun t _ => (continuous_pow 2).continuousAt.continuousWithinAt)
    (fun t _ => by simpa using hasDerivAt_pow 2 t)
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope k' k'' hc.1
    (fun t _ => (hk'd t).continuousAt.continuousWithinAt) (fun t _ => hk'd t)
  refine ⟨ξ, ⟨hξ.1, hξ.2.trans hc.2⟩, ?_⟩
  have hk0 : k 0 = 0 := by simp [hk]; ring
  have hk'0 : k' 0 = 0 := by simp [hk']
  rw [hk'0, sub_zero, sub_zero] at hξeq
  rw [hk0, sub_zero] at hceq
  have hc0 : c ≠ 0 := hc.1.ne'
  have hs0 : s ≠ 0 := hs.ne'
  change k s / s ^ 2 = k'' ξ / 2
  rw [hξeq, div_div, div_eq_div_iff (by positivity) (by positivity)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hceq
  linear_combination (-1 : ℝ) * hceq

/-- A uniform bound on `D²φ (v, v)` bounds the second difference quotients. -/
theorem abs_secondDiff_le {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) {v : E} {C : ℝ}
    (hC : ∀ y, |fderiv ℝ (fderiv ℝ φ) y v v| ≤ C) (x : E) {s : ℝ} (hs : 0 < s) :
    |secondDiff φ v s x| ≤ C := by
  obtain ⟨ξ, -, h⟩ := exists_secondDiff_eq hφ x v hs
  rw [h]
  obtain ⟨h1, h2⟩ := abs_le.1 (hC (x + ξ • v))
  obtain ⟨h3, h4⟩ := abs_le.1 (hC (x - ξ • v))
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The second difference quotients of a `C²` function converge to `D²φ (v, v)`. -/
theorem tendsto_secondDiff {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (x v : E) :
    Tendsto (fun s => secondDiff φ v s x) (𝓝[>] 0) (𝓝 (fderiv ℝ (fderiv ℝ φ) x v v)) := by
  have hc : Continuous fun y => fderiv ℝ (fderiv ℝ φ) y v v :=
    (((hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).clm_apply
      continuous_const).clm_apply continuous_const
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨η, hη, hηc⟩ := Metric.continuous_iff.1 hc x ε hε
  refine ⟨η / (‖v‖ + 1), by positivity, fun s hs hsd => ?_⟩
  have hs0 : 0 < s := hs
  obtain ⟨ξ, hξ, h⟩ := exists_secondDiff_eq hφ x v hs0
  rw [h]
  rw [Real.dist_eq, sub_zero, abs_of_pos hs0, lt_div_iff₀ (by positivity)] at hsd
  have hξv : ‖ξ • v‖ < η := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hξ.1]
    nlinarith [norm_nonneg v, hξ.2]
  have h1 := hηc (x + ξ • v) (by rwa [dist_eq_norm, add_sub_cancel_left])
  have h2 := hηc (x - ξ • v) (by rwa [dist_eq_norm, sub_sub_cancel_left, norm_neg])
  rw [Real.dist_eq] at h1 h2 ⊢
  obtain ⟨h1a, h1b⟩ := abs_lt.1 h1
  obtain ⟨h2a, h2b⟩ := abs_lt.1 h2
  exact abs_lt.2 ⟨by linarith, by linarith⟩
end MongeAmpere

end
