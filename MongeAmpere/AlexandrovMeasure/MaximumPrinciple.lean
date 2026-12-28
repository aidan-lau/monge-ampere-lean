/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Defs.SubdifferentialImage
public import MongeAmpere.Compat.Measure
public import MongeAmpere.AlexandrovMeasure.BoundarySlopeEstimate
public import MongeAmpere.Dirichlet.Alexandrov.Uniqueness
public import MongeAmpere.Convex.ConvexGeometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Aleksandrov's maximum principle (Figalli, Theorem 2.8) from the `MongeAmpere` library

Adapter for `exists_abs_pow_le_volume_subdifferentialImage`. The library's
`stretched_slope_ball_volume_le` gives, for `u x < 0` and `D₀ = diam Ω`,
`(D₀ / dist(x, ∂Ω)) |B(0, |u x| / (8 D₀))| ≤ |∂u(Ω)|`; expanding the volume of the ball gives the
estimate with `C = 8^d / |B₁|`. If `u x ≥ 0` then `u x = 0` (`nonpos_of_frontier_eq_zero`), and the
left side vanishes.

* `diam_pos_of_isOpen`: a nonempty bounded open subset of `ℝ^d` (`d ≥ 1`) has positive diameter;
* `exists_abs_pow_le_infDist_mul_volume`: the statement of
  `exists_abs_pow_le_volume_subdifferentialImage`.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace MongeAmpere.AlexandrovMaximumPrinciple

variable {d : ℕ}

/-- A nonempty bounded open subset of `ℝ^d`, `d ≥ 1`, has positive diameter. -/
theorem diam_pos_of_isOpen (hd : 1 ≤ d) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) : 0 < diam Ω := by
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
  set v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1 with hvdef
  have hv : ‖v‖ = 1 := by simp [v]
  have hε2 : 0 < ε / 2 := half_pos hε
  have hn : ‖(ε / 2) • v‖ = ε / 2 := by
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos hε2]
  have hy : x + (ε / 2) • v ∈ Ω := hεΩ (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hn]
    linarith)
  have h := dist_le_diam_of_mem hb hx hy
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, hn] at h
  linarith

/-- Figalli, Theorem 2.8 (Aleksandrov's maximum principle), the statement of
`exists_abs_pow_le_volume_subdifferentialImage`. -/
theorem exists_abs_pow_le_infDist_mul_volume (hd : 1 ≤ d) :
    ∃ C : ℝ, ∀ (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ),
      IsOpen Ω → Bornology.IsBounded Ω → Convex ℝ Ω →
      ConvexOn ℝ Ω u → ContinuousOn u (closure Ω) → (∀ x ∈ frontier Ω, u x = 0) →
      ∀ x ∈ Ω, ENNReal.ofReal (|u x| ^ d) ≤
        ENNReal.ofReal (C * Metric.diam Ω ^ (d - 1) * Metric.infDist x (frontier Ω)) *
          volume (subdifferentialImage Ω u Ω) := by
  have : NeZero d := ⟨by omega⟩
  set ω : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) with hωdef
  have hω0 : ω ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have hωt : ω ≠ ⊤ := measure_ball_lt_top.ne
  have hωpos : 0 < ω.toReal := ENNReal.toReal_pos hω0 hωt
  refine ⟨8 ^ d / ω.toReal, fun Ω u hΩ hb hc hu hcont hfr x hx => ?_⟩
  have hnp : u x ≤ 0 :=
    MongeAmpere.nonpos_of_frontier_eq_zero hb hcont hu hfr x (subset_closure hx)
  rcases hnp.lt_or_eq with hneg | hzero
  swap
  · rw [hzero, abs_zero, zero_pow (by omega), ENNReal.ofReal_zero]
    exact bot_le
  set D := diam Ω with hDdef
  have hD : 0 < D := diam_pos_of_isOpen hd hΩ hb hx
  set δ := infDist x (frontier Ω) with hδdef
  have hδ : 0 < δ :=
    MongeAmpere.infDist_frontier_pos hΩ (MongeAmpere.ne_univ_of_isBounded hb) hx
  have key := MongeAmpere.stretched_slope_ball_volume_le hΩ hc hb.isCompact_closure
    hcont (fun z hz => hfr z hz) hD (fun a ha b hb' => dist_le_diam_of_mem hb ha hb') hx hneg
  rw [← Compat.subdifferentialImage_eq_subgradientImage u subset_rfl] at key
  set r := -u x / (8 * D) with hrdef
  have hr : 0 < r := div_pos (by linarith) (by positivity)
  rw [Measure.addHaar_ball _ _ hr.le, finrank_euclideanSpace_fin] at key
  have hux : |u x| = 8 * D * r := by
    rw [abs_of_neg hneg, hrdef]
    field_simp
  calc ENNReal.ofReal (|u x| ^ d)
      = ENNReal.ofReal (8 ^ d / ω.toReal * D ^ (d - 1) * δ) *
          (ENNReal.ofReal (D / δ) * (ENNReal.ofReal (r ^ d) * ENNReal.ofReal ω.toReal)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hux]
        obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        field_simp
        ring_nf
    _ ≤ _ := by
        rw [ENNReal.ofReal_toReal hωt]
        gcongr

end MongeAmpere.AlexandrovMaximumPrinciple

end
