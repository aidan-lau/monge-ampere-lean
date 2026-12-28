/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.StrictConvexity.DetHessianGE
public import MongeAmpere.Statements.StrictConvexity.DetHessianLE
public import MongeAmpere.Statements.StrictConvexity.StrictConvexAt
public import MongeAmpere.Statements.StrictConvexity.HasC1AlphaBoundary
public import MongeAmpere.Statements.StrictConvexity.IsC1Alpha
import MongeAmpere.StrictConvexity.C1AlphaBoundary
import MongeAmpere.Viscosity.StrictComparison
import MongeAmpere.StrictConvexity.BarrierHessian
import MongeAmpere.Convex.ConvexGeometry
import MongeAmpere.Convex.SupportingPlane
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Corollary 4: the contradiction argument, conditional on Lemma M

The proof of Corollary 4 (`cor:4`), Steps 1–4 (`cor4:step1`–`cor4:step4`), with the conclusion of
Lemma M (`lem:M`, the chord of contact) as an explicit hypothesis.

## Main results

* `false_of_chord_of_c1Alpha_boundary_data`: under the hypotheses of Corollary 4 there is no
  chord of contact: no affine `L ≤ u` on the closure of `Ω` with `u = L` on a chord `[X₁, X₂]`
  of `Ω` (`cor4:step1`–`cor4:step4`).
* `strictConvexAt_of_c1Alpha_boundary_data_of_chord`: Corollary 4 (strict convexity), with the
  conclusion of Lemma M as a hypothesis.

## Coordinates

The source chooses orthonormal coordinates `x = (x', x_n)` with the midpoint of the chord at
`0` and `X₂ - X₁` along `e_n`. Here `m` is the midpoint, `e` the unit vector along the chord,
`x_n = ⟪e, x - m⟫` and `x' = perp m e x = x - m - ⟪e, x - m⟫ • e`.

## Deviations from the source's proof

* `cor4:step1`–`cor4:step2`: the source represents `∂Ω` near `X₁`, `X₂` as graphs of functions
  `g₁`, `g₂`, proves them differentiable with Hölder gradient, and integrates
  `∇(F ∘ graph)`. Here the bound `f ≤ C₀ |x'| ^ (1 + α)` on the boundary points over
  `|x'| < r` is obtained without differentiating the graphs: a boundary point `y` over `x'` on
  the side of `X₂` and the boundary point `ỹ` over `-x'` on the same side satisfy
  `|y - X₂|, |ỹ - X₂| ≤ C |x'|` (the cone over `B_r(m)` with vertex `X₂` lies in `Ω`, and `Ω`
  lies below the supporting hyperplane at `X₂`), `(y - X₂) + (ỹ - X₂)` is a multiple of `e` of
  size `≤ C |x'| ^ (1 + α)` by the `C^{1,α}` height bound, and the first-order Taylor bound for
  `F - L` at `X₂` gives `f(y) + f(ỹ) ≤ C |x'| ^ (1 + α)`, with `f(ỹ) ≥ 0`.
* `cor4:step3`: the source quotes Lemma L and convexity of `Γ(f)`. Only convexity of `u` on the
  closure of `Ω` is needed: `u(x) ≤ max (u y₁) (u y₂) = max (f y₁) (f y₂)`.
* The hypotheses `α ≤ 1`, `lam₂`, and the upper viscosity bound are not used; `n ≥ 2` is used
  only to get `0 < α` from `1 - 2 / n < α`; `1 - 2 / n < α` is used exactly as
  `0 < n α - n + 2` in `cor4:step4`.
-/

public section

namespace MongeAmpere

open Set Metric Topology
open scoped RealInnerProductSpace

/-! ### Coordinates along a chord -/

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The component of `x - m` orthogonal to `e` (the source's `x'`). -/
private noncomputable def perp (m e x : E) : E := x - m - ⟪e, x - m⟫ • e

private theorem inner_self_of_norm {e : E} (he : ‖e‖ = 1) : ⟪e, e⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, he, one_pow]

private theorem inner_add_smul_sub {e : E} (he : ‖e‖ = 1) (m x : E) (t : ℝ) :
    ⟪e, x + t • e - m⟫ = ⟪e, x - m⟫ + t := by
  rw [add_sub_right_comm, inner_add_right, real_inner_smul_right, inner_self_of_norm he, mul_one]

private theorem perp_add_smul {e : E} (he : ‖e‖ = 1) (m x : E) (t : ℝ) :
    perp m e (x + t • e) = perp m e x := by
  simp only [perp]
  rw [inner_add_smul_sub he]
  module

private theorem perp_neg (m e x : E) : perp m (-e) x = perp m e x := by
  simp [perp]

private theorem inner_perp {e : E} (he : ‖e‖ = 1) (m x : E) : ⟪e, perp m e x⟫ = 0 := by
  simp only [perp]
  rw [inner_sub_right, real_inner_smul_right, inner_self_of_norm he, mul_one, sub_self]

private theorem add_perp_add_smul (m e x : E) : m + perp m e x + ⟪e, x - m⟫ • e = x := by
  simp only [perp]
  module

private theorem sub_add_smul_eq (m e x : E) (l : ℝ) :
    x - (m + l • e) = perp m e x + (⟪e, x - m⟫ - l) • e := by
  simp only [perp]
  module

private theorem norm_sub_sq_eq {e : E} (he : ‖e‖ = 1) (m x : E) :
    ‖x - m‖ ^ 2 = ‖perp m e x‖ ^ 2 + ⟪e, x - m⟫ ^ 2 := by
  simp only [perp]
  rw [norm_sub_sq_real (x - m) (⟪e, x - m⟫ • e), real_inner_smul_right, norm_smul, he, mul_one,
    Real.norm_eq_abs, sq_abs,
    ← real_inner_comm (x - m) e]
  ring

private theorem perp_add_of_inner_eq_zero {e : E} (m : E) {q : E} (hq : ⟪e, q⟫ = 0) :
    perp m e (m + q) = q := by
  simp only [perp]
  rw [add_sub_cancel_left, hq, zero_smul, sub_zero]

private theorem perp_self (m e : E) : perp m e m = 0 := by
  simp [perp]

private theorem continuous_perp (m e : E) : Continuous (perp m e) := by
  unfold perp
  fun_prop

/-- The open cone with vertex `m + v` over the ball `B_r(m)` lies in `Ω` (`F:body`). -/
private theorem mem_of_norm_lt_mul {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) {m v p : E}
    {r θ : ℝ} (hr : 0 < r) (hball : ball m r ⊆ Ω) (hX : m + v ∈ closure Ω) (hθ : 0 ≤ θ)
    (hp : ‖p‖ < r * (1 - θ)) : m + p + θ • v ∈ Ω := by
  have hθ1 : 0 < 1 - θ := by
    by_contra h
    have : r * (1 - θ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr.le (not_lt.1 h)
    linarith [norm_nonneg p]
  have hz : m + (1 - θ)⁻¹ • p ∈ interior Ω := by
    rw [hΩo.interior_eq]
    apply hball
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv,
      Real.norm_of_nonneg hθ1.le, inv_mul_lt_iff₀ hθ1]
    linarith
  have key := hΩc.combo_closure_interior_mem_interior hX hz hθ hθ1 (by ring)
  rw [hΩo.interior_eq] at key
  have e : θ • (m + v) + (1 - θ) • (m + (1 - θ)⁻¹ • p) = m + p + θ • v := by
    rw [smul_add (1 - θ), smul_smul, mul_inv_cancel₀ hθ1.ne', one_smul]
    module
  rwa [e] at key

/-- `cor4:step1`: a point outside `Ω` on the side of `X₂ = m + l e` has height at least
`l (1 - |x'| / r)`. -/
private theorem le_inner_of_notMem {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    {m e y : E} {r l : ℝ} (hr : 0 < r) (hl : 0 < l) (hball : ball m r ⊆ Ω)
    (hX : m + l • e ∈ closure Ω) (hy : y ∉ Ω) (hs : 0 ≤ ⟪e, y - m⟫) :
    l * (1 - ‖perp m e y‖ / r) ≤ ⟪e, y - m⟫ := by
  by_contra hcon
  rw [not_le] at hcon
  apply hy
  have h1 : ⟪e, y - m⟫ / l < 1 - ‖perp m e y‖ / r := by
    rw [div_lt_iff₀ hl, mul_comm]
    exact hcon
  have h2 : ‖perp m e y‖ / r < 1 - ⟪e, y - m⟫ / l := by linarith
  have h3 : ‖perp m e y‖ < r * (1 - ⟪e, y - m⟫ / l) :=
    calc ‖perp m e y‖ = ‖perp m e y‖ / r * r := (div_mul_cancel₀ _ hr.ne').symm
      _ < (1 - ⟪e, y - m⟫ / l) * r := mul_lt_mul_of_pos_right h2 hr
      _ = r * (1 - ⟪e, y - m⟫ / l) := mul_comm _ _
  have key := mem_of_norm_lt_mul hΩo hΩc hr hball hX (div_nonneg hs hl.le) h3
  rwa [smul_smul, div_mul_cancel₀ _ hl.ne', add_perp_add_smul] at key

/-- `cor4:step1`: a point outside `Ω` has `|x_n| ≥ l (1 - |x'| / r)`. -/
private theorem le_abs_inner_of_notMem {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    {m e y : E} {r l : ℝ} (hr : 0 < r) (hl : 0 < l) (hball : ball m r ⊆ Ω)
    (hX₂ : m + l • e ∈ closure Ω) (hX₁ : m + l • (-e) ∈ closure Ω) (hy : y ∉ Ω) :
    l * (1 - ‖perp m e y‖ / r) ≤ |⟪e, y - m⟫| := by
  rcases le_total 0 ⟪e, y - m⟫ with hs | hs
  · exact (le_inner_of_notMem hΩo hΩc hr hl hball hX₂ hy hs).trans (le_abs_self _)
  · have key := le_inner_of_notMem (e := -e) hΩo hΩc hr hl hball hX₁ hy
      (by rw [inner_neg_left]; linarith)
    rw [perp_neg, inner_neg_left] at key
    exact key.trans (neg_le_abs _)

/-- `cor4:step1`–`cor4:step2` at one endpoint `X = m + l e` of the chord: the boundary values
`G ≥ 0`, with a first-order Taylor bound at `X`, are `≤ C |x'| ^ (1 + α)` at the boundary
points over `|x'| < r` on the side of `X`. -/
private theorem data_le_of_upper [FiniteDimensional ℝ E] {Ω : Set E} (hΩo : IsOpen Ω)
    (hΩc : Convex ℝ Ω) (hΩb : Bornology.IsBounded Ω) {m e N X : E} {r l α C_H C_T : ℝ}
    {G : E → ℝ} {d : E →L[ℝ] ℝ} (hα : 0 ≤ α) (hr : 0 < r) (hl : 0 < l) (he : ‖e‖ = 1)
    (hball : ball m r ⊆ Ω) (hXe : m + l • e = X) (hX : X ∈ closure Ω) (hN : ‖N‖ = 1)
    (hsupp : ∀ y ∈ closure Ω, ⟪N, y - X⟫ ≤ 0) (hCH : 0 ≤ C_H)
    (hht : ∀ y ∈ frontier Ω, -(C_H * dist X y ^ (1 + α)) ≤ ⟪N, y - X⟫)
    (hG0 : ∀ y ∈ frontier Ω, 0 ≤ G y) (hCT : 0 ≤ C_T)
    (hT : ∀ y ∈ frontier Ω, G y ≤ d (y - X) + C_T * dist X y ^ (1 + α)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ frontier Ω, ‖perp m e y‖ < r → 0 ≤ ⟪e, y - m⟫ →
      G y ≤ C * ‖perp m e y‖ ^ (1 + α) := by
  subst hXe
  set c := ⟪N, e⟫ with hc
  have hcpos : 0 < c := by
    have hmem : m + (r / 2) • N ∈ closure Ω := subset_closure (hball (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hN, mul_one,
        Real.norm_of_nonneg (by positivity)]
      linarith))
    have h1 := hsupp _ hmem
    have h2 : ⟪N, m + (r / 2) • N - (m + l • e)⟫ = r / 2 - l * c := by
      rw [add_sub_add_left_eq_sub, inner_sub_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hN]
      ring
    rw [h2] at h1
    by_contra hcon
    have := mul_nonpos_of_nonneg_of_nonpos hl.le (not_lt.1 hcon)
    linarith
  set K := 1 / c + l / r with hK
  have hKpos : 0 < K := by positivity
  have hdist : ∀ y ∈ frontier Ω, ‖perp m e y‖ < r → 0 ≤ ⟪e, y - m⟫ →
      dist (m + l • e) y ≤ (1 + K) * ‖perp m e y‖ := by
    intro y hy hρ hs
    have hyn : y ∉ Ω := by
      rw [hΩo.frontier_eq] at hy
      exact hy.2
    have hlow := le_inner_of_notMem hΩo hΩc hr hl hball hX hyn hs
    have hlow' : l * (1 - ‖perp m e y‖ / r) = l - l / r * ‖perp m e y‖ := by ring
    have h1 := hsupp y (frontier_subset_closure hy)
    rw [sub_add_smul_eq, inner_add_right, real_inner_smul_right] at h1
    have h2 : -‖perp m e y‖ ≤ ⟪N, perp m e y⟫ := by
      have := (abs_le.1 (abs_real_inner_le_norm N (perp m e y))).1
      rwa [hN, one_mul] at this
    have hup : ⟪e, y - m⟫ - l ≤ 1 / c * ‖perp m e y‖ := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hcpos]
      linarith
    have hKe : K * ‖perp m e y‖ = 1 / c * ‖perp m e y‖ + l / r * ‖perp m e y‖ := by
      rw [hK]
      ring
    have h3 : 0 ≤ 1 / c * ‖perp m e y‖ := by positivity
    have h4 : 0 ≤ l / r * ‖perp m e y‖ := by positivity
    have habs : |⟪e, y - m⟫ - l| ≤ K * ‖perp m e y‖ := by
      rw [abs_le]
      constructor <;> linarith
    rw [dist_eq_norm', sub_add_smul_eq]
    calc ‖perp m e y + (⟪e, y - m⟫ - l) • e‖
        ≤ ‖perp m e y‖ + ‖(⟪e, y - m⟫ - l) • e‖ := norm_add_le _ _
      _ = ‖perp m e y‖ + |⟪e, y - m⟫ - l| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
      _ ≤ (1 + K) * ‖perp m e y‖ := by linarith
  refine ⟨(2 * C_H * |d e| / c + 2 * C_T) * (1 + K) ^ (1 + α), by positivity, ?_⟩
  intro y hy hρ hs
  have hd1 := hdist y hy hρ hs
  have hcomp : IsCompact (closure Ω) := hΩb.isCompact_closure
  have hz₀ : m + -perp m e y ∈ closure Ω := subset_closure (hball (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_neg]
    exact hρ))
  have he0 : e ≠ 0 := by
    rintro rfl
    simp at he
  obtain ⟨t, ht, hyt⟩ := exists_nonneg_add_smul_mem_frontier hcomp hz₀ he0
  have hyt' : m + -perp m e y + t • e ∈ frontier Ω := frontier_closure_subset hyt
  have hep : ⟪e, -perp m e y⟫ = 0 := by rw [inner_neg_right, inner_perp he, neg_zero]
  have hp' : perp m e (m + -perp m e y + t • e) = -perp m e y := by
    rw [perp_add_smul he, perp_add_of_inner_eq_zero m hep]
  have hs' : ⟪e, m + -perp m e y + t • e - m⟫ = t := by
    rw [inner_add_smul_sub he, add_sub_cancel_left, hep, zero_add]
  have hd2 := hdist _ hyt' (by rw [hp', norm_neg]; exact hρ) (by rw [hs']; exact ht)
  rw [hp', norm_neg] at hd2
  have hsum : (y - (m + l • e)) + (m + -perp m e y + t • e - (m + l • e)) =
      (⟪e, y - m⟫ + t - 2 * l) • e := by
    rw [sub_add_smul_eq m e y l, sub_add_smul_eq m e (m + -perp m e y + t • e) l, hp', hs']
    module
  set D := ((1 + K) * ‖perp m e y‖) ^ (1 + α) with hD
  have hD0 : 0 ≤ D := Real.rpow_nonneg (by positivity) _
  have hDy : dist (m + l • e) y ^ (1 + α) ≤ D :=
    Real.rpow_le_rpow dist_nonneg hd1 (by linarith)
  have hDt : dist (m + l • e) (m + -perp m e y + t • e) ^ (1 + α) ≤ D :=
    Real.rpow_le_rpow dist_nonneg hd2 (by linarith)
  have g1 := hht y hy
  have g2 := hht _ hyt'
  have g1' := hsupp y (frontier_subset_closure hy)
  have g2' := hsupp _ (frontier_subset_closure hyt')
  have hin : ⟪N, y - (m + l • e)⟫ + ⟪N, m + -perp m e y + t • e - (m + l • e)⟫ =
      (⟪e, y - m⟫ + t - 2 * l) * c := by
    rw [← inner_add_right, hsum, real_inner_smul_right]
  have k1 := mul_le_mul_of_nonneg_left hDy hCH
  have k2 := mul_le_mul_of_nonneg_left hDt hCH
  have habs : |⟪e, y - m⟫ + t - 2 * l| ≤ 2 * C_H * D / c := by
    have e1 : |⟪e, y - m⟫ + t - 2 * l| * c = |(⟪e, y - m⟫ + t - 2 * l) * c| := by
      rw [abs_mul, abs_of_pos hcpos]
    rw [le_div_iff₀ hcpos, e1, abs_le]
    constructor <;> linarith
  have t1 := hT y hy
  have t2 := hT _ hyt'
  have k3 := mul_le_mul_of_nonneg_left hDy hCT
  have k4 := mul_le_mul_of_nonneg_left hDt hCT
  have hdsum : d (y - (m + l • e)) + d (m + -perp m e y + t • e - (m + l • e)) =
      (⟪e, y - m⟫ + t - 2 * l) * d e := by
    rw [← map_add, hsum, map_smul, smul_eq_mul]
  have hprod : (⟪e, y - m⟫ + t - 2 * l) * d e ≤ 2 * C_H * D / c * |d e| :=
    calc (⟪e, y - m⟫ + t - 2 * l) * d e ≤ |(⟪e, y - m⟫ + t - 2 * l) * d e| := le_abs_self _
      _ = |⟪e, y - m⟫ + t - 2 * l| * |d e| := abs_mul _ _
      _ ≤ 2 * C_H * D / c * |d e| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
  have hG := hG0 _ hyt'
  have hDe : D = (1 + K) ^ (1 + α) * ‖perp m e y‖ ^ (1 + α) :=
    Real.mul_rpow (by positivity) (norm_nonneg _)
  have hfin : (2 * C_H * |d e| / c + 2 * C_T) * (1 + K) ^ (1 + α) * ‖perp m e y‖ ^ (1 + α) =
      2 * C_H * D / c * |d e| + 2 * (C_T * D) := by
    rw [hDe]
    ring
  rw [hfin]
  linarith

end Coordinates

/-! ### The barrier of Step 4 -/

variable {n : ℕ}

/-- The gradient of the Step-4 barrier `b |x - m|² + (a - b) ⟪e, x - m⟫² - c₀`. -/
private theorem gradient_chordBarrier (a b c₀ : ℝ) (m e : EuclideanSpace ℝ (Fin n)) :
    gradient (fun x : EuclideanSpace ℝ (Fin n) =>
        b * ‖x - m‖ ^ 2 + (a - b) * ⟪e, x - m⟫ ^ 2 - c₀) =
      fun x => (2 * b) • (x - m) + (2 * (a - b) * ⟪e, x - m⟫) • e := by
  funext y
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => ⟪e, x - m⟫) (innerSL ℝ e) y := by
    have := ((innerSL ℝ e).hasFDerivAt (x := y)).sub_const ⟪e, m⟫
    simpa [inner_sub_right] using this
  have h1 := ((((hasFDerivAt_id y).sub_const m).norm_sq.const_mul b).add
    ((h0.pow 2).const_mul (a - b))).sub_const c₀
  refine ext_inner_right ℝ fun w => ?_
  have h2 : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) =>
      b * ‖x - m‖ ^ 2 + (a - b) * ⟪e, x - m⟫ ^ 2 - c₀) y = _ := h1.fderiv
  rw [inner_gradient_left, h2]
  simp [inner_add_left, inner_sub_left, real_inner_smul_left]
  ring

/-- `cor4:step4`: the Hessian determinant of the barrier
`b |x - m|² + (a - b) ⟪e, x - m⟫²- c₀`, i.e. `a x_n² + b |x'|² - c₀`, is
`(2 b) ^ (n - 1) (2 a)`. -/
private theorem det_hessian_chordBarrier (a c₀ : ℝ) {b : ℝ} (hb : b ≠ 0)
    (m : EuclideanSpace ℝ (Fin n)) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    (hessian (fun x : EuclideanSpace ℝ (Fin n) =>
        b * ‖x - m‖ ^ 2 + (a - b) * ⟪e, x - m⟫ ^ 2 - c₀) x).det =
      (2 * b) ^ n * (2 * a / (2 * b)) := by
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => ⟪e, x - m⟫) (innerSL ℝ e) x := by
    have := ((innerSL ℝ e).hasFDerivAt (x := x)).sub_const ⟪e, m⟫
    simpa [inner_sub_right] using this
  have h1 := (((hasFDerivAt_id x).sub_const m).const_smul (2 * b)).add
    ((h0.const_mul (2 * (a - b))).smul_const e)
  have hL : ∀ v, hessian (fun x : EuclideanSpace ℝ (Fin n) =>
      b * ‖x - m‖ ^ 2 + (a - b) * ⟪e, x - m⟫ ^ 2 - c₀) x v =
      (2 * b) • v + ⟪e, v⟫ • ((2 * a - 2 * b) • e + (0 : ℝ) • (0 : EuclideanSpace ℝ (Fin n))) +
        ((0 : ℝ) * ⟪(0 : EuclideanSpace ℝ (Fin n)), v⟫) • e := by
    intro v
    have h2 : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) =>
        (2 * b) • (x - m) + (2 * (a - b) * ⟪e, x - m⟫) • e) x = _ := h1.fderiv
    rw [hessian_def, gradient_chordBarrier, h2]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_id', id_eq,
      innerSL_apply_apply, smul_eq_mul]
    module
  have key := det_rankTwo (α := 2 * b) (b := 0) (c := 2 * a) (ν := e)
    (ξ := (0 : EuclideanSpace ℝ (Fin n))) (mul_ne_zero two_ne_zero hb) he
    (inner_zero_right _) _ hL
  rw [key]
  simp

/-- `cor4:step4`: the barrier argument. If `0 ≤ w m`, `w ≤ C₀ |x'| ^ (1 + α)` over
`|x'| < r` (`cor4:step3`), and the points of `∂Ω` over `|x'| < r` have
`|x_n| ≥ l (1 - |x'| / r)` (`cor4:step1`), then `det D²w ≥ lam > 0` in the viscosity sense is
impossible when `n α - n + 2 > 0`. -/
private theorem false_of_barrier {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} {m e : EuclideanSpace ℝ (Fin n)} {r l α C₀ lam : ℝ}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hw : ContinuousOn w (closure Ω))
    (hGE : DetHessianGE Ω w lam) (hlam : 0 < lam) (hr : 0 < r) (hl : 0 < l) (he : ‖e‖ = 1)
    (hC₀ : 0 < C₀) (hα : 0 ≤ 1 + α) (hκ : 0 < n * α - n + 2) (hm : m ∈ Ω) (hwm : 0 ≤ w m)
    (h3 : ∀ x ∈ closure Ω, ‖perp m e x‖ < r → w x ≤ C₀ * ‖perp m e x‖ ^ (1 + α))
    (hfr : ∀ z ∈ closure Ω, z ∉ Ω → ‖perp m e z‖ < r →
      l * (1 - ‖perp m e z‖ / r) ≤ |⟪e, z - m⟫|) : False := by
  set κ : ℝ := n * α - n + 2 with hκdef
  set δ : ℝ := lam * l ^ 2 / (2 * (8 * C₀) ^ n) with hδ
  have hδpos : 0 < δ := by positivity
  set ε : ℝ := min (r / 4) (δ ^ (1 / κ)) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (Real.rpow_pos_of_pos hδpos _)
  have hε4 : ε ≤ r / 4 := min_le_left _ _
  have hεκ : ε ^ κ ≤ δ := by
    calc ε ^ κ ≤ (δ ^ (1 / κ)) ^ κ := Real.rpow_le_rpow hε.le (min_le_right _ _) hκ.le
      _ = δ := by rw [← Real.rpow_mul hδpos.le, one_div_mul_cancel hκ.ne', Real.rpow_one]
  set A : ℝ := ε ^ (α - 1) with hA
  set B : ℝ := ε ^ (1 + α) with hB
  have hApos : 0 < A := Real.rpow_pos_of_pos hε _
  have hBpos : 0 < B := Real.rpow_pos_of_pos hε _
  have hAB2 : A * ε ^ 2 = B := by
    rw [hA, hB, ← Real.rpow_two, ← Real.rpow_add hε]
    congr 1
    ring
  have hABκ : A ^ n * B / A = ε ^ κ := by
    rw [hA, hB, ← Real.rpow_mul_natCast hε.le, ← Real.rpow_add hε, ← Real.rpow_sub hε]
    congr 1
    rw [hκdef]
    ring
  set a : ℝ := 4 * C₀ * B / l ^ 2 with ha
  set b : ℝ := 4 * C₀ * A with hb
  set c₀ : ℝ := C₀ * B with hc₀
  have hapos : 0 < a := by positivity
  have hbpos : 0 < b := by positivity
  have hc₀pos : 0 < c₀ := by positivity
  set h : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => b * ‖x - m‖ ^ 2 + (a - b) * ⟪e, x - m⟫ ^ 2 - c₀ with hh
  have hval : ∀ x, h x = a * ⟪e, x - m⟫ ^ 2 + b * ‖perp m e x‖ ^ 2 - c₀ := by
    intro x
    simp only [hh]
    rw [norm_sub_sq_eq he]
    ring
  have hcont : ContDiff ℝ 2 h :=
    ((contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).add
      (contDiff_const.mul ((contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)).pow 2))).sub
      contDiff_const
  set U : Set (EuclideanSpace ℝ (Fin n)) := Ω ∩ {x | ‖perp m e x‖ < ε} with hU
  have hUo : IsOpen U := hΩo.inter (isOpen_lt (continuous_perp m e).norm continuous_const)
  have hUb : Bornology.IsBounded U := hΩb.subset inter_subset_left
  have hdet : ∀ x ∈ U, (hessian h x).det < lam := by
    intro x _
    rw [hh, det_hessian_chordBarrier a c₀ hbpos.ne' m he x]
    have e1 : (2 * b) ^ n * (2 * a / (2 * b)) = (8 * C₀) ^ n / l ^ 2 * (A ^ n * B / A) := by
      rw [ha, hb, show 2 * (4 * C₀ * A) = 8 * C₀ * A by ring, mul_pow]
      field_simp
      ring
    rw [e1, hABκ]
    calc (8 * C₀) ^ n / l ^ 2 * ε ^ κ ≤ (8 * C₀) ^ n / l ^ 2 * δ :=
          mul_le_mul_of_nonneg_left hεκ (by positivity)
      _ = lam / 2 := by
          rw [hδ]
          field_simp
      _ < lam := by linarith
  have hbd : ∀ z ∈ frontier U, w z ≤ h z := by
    intro z hz
    have hzcl : z ∈ closure U := frontier_subset_closure hz
    have hzΩ : z ∈ closure Ω := closure_mono inter_subset_left hzcl
    have hρle : ‖perp m e z‖ ≤ ε :=
      closure_minimal (s := U) (t := {x | ‖perp m e x‖ ≤ ε})
        (fun x hx => (le_of_lt hx.2 : ‖perp m e x‖ ≤ ε))
        (isClosed_le (continuous_perp m e).norm continuous_const) hzcl
    have hznot : z ∉ U := by
      rw [hUo.frontier_eq] at hz
      exact hz.2
    have hρr : ‖perp m e z‖ < r := by linarith
    have hw3 : w z ≤ c₀ :=
      (h3 z hzΩ hρr).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hρle hα) hC₀.le)
    rw [hval]
    by_cases hρ : ‖perp m e z‖ < ε
    · have hzn : z ∉ Ω := fun hzin => hznot ⟨hzin, hρ⟩
      have hs := hfr z hzΩ hzn hρr
      have hq : ‖perp m e z‖ / r ≤ 1 / 4 := by
        rw [div_le_iff₀ hr]
        linarith
      have hs1 : 3 / 4 * l ≤ |⟪e, z - m⟫| := by
        have : l * (3 / 4) ≤ l * (1 - ‖perp m e z‖ / r) :=
          mul_le_mul_of_nonneg_left (by linarith) hl.le
        linarith
      have hs2 : 9 / 16 * l ^ 2 ≤ ⟪e, z - m⟫ ^ 2 := by
        rw [← sq_abs ⟪e, z - m⟫]
        nlinarith
      have hs3 : 9 / 4 * c₀ ≤ a * ⟪e, z - m⟫ ^ 2 := by
        calc 9 / 4 * c₀ = a * (9 / 16 * l ^ 2) := by
              rw [ha, hc₀]
              field_simp
              ring
          _ ≤ a * ⟪e, z - m⟫ ^ 2 := mul_le_mul_of_nonneg_left hs2 hapos.le
      have hb0 : 0 ≤ b * ‖perp m e z‖ ^ 2 := by positivity
      linarith
    · have hρeq : ‖perp m e z‖ = ε := le_antisymm hρle (not_lt.1 hρ)
      have hb4 : b * ‖perp m e z‖ ^ 2 = 4 * c₀ := by
        rw [hρeq, hb, hc₀, ← hAB2]
        ring
      have ha0 : 0 ≤ a * ⟪e, z - m⟫ ^ 2 := by positivity
      linarith
  have hmU : m ∈ U := ⟨hm, by
    change ‖perp m e m‖ < ε
    rw [perp_self, norm_zero]
    exact hε⟩
  have key := le_of_detHessianGE hUo hUb (hw.mono (closure_mono inter_subset_left))
    hcont.continuous.continuousOn hcont.contDiffOn (hGE.mono hUo inter_subset_left) hdet hbd
    m hmU
  have hhm : h m = -c₀ := by simp [hh]
  rw [hhm] at key
  linarith

/-! ### Corollary 4 -/

/-- Corollary 4 (`cor:4`), Steps 1–4 (`cor4:step1`–`cor4:step4`): under the hypotheses of
Corollary 4 there is no chord of contact. If `Ω` is a bounded convex domain with `C^{1,α}`
boundary, `1 - 2 / n < α`, `F` is `C^{1,α}`, and `u`, continuous on the closure of `Ω`, is
convex with `det D²u ≥ lam₁ > 0` in `Ω` in the viscosity sense and `u = F` on `∂Ω`, then there
are no affine `L = ⟪p, ·⟫ + c ≤ u` on the closure of `Ω` and points `X₁ ≠ X₂` of `∂Ω` with
`(X₁, X₂) ⊆ Ω` and `u = L` on `[X₁, X₂]`. -/
theorem false_of_chord_of_c1Alpha_boundary_data {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : 1 - 2 / (n : ℝ) < α)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {F u : EuclideanSpace ℝ (Fin n) → ℝ} {lam₁ : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_bdry : HasC1AlphaBoundary Ω α) (hF : IsC1Alpha F α)
    (hu_cont : ContinuousOn u (closure Ω)) (hu_conv : ConvexOn ℝ Ω u) (hlam₁ : 0 < lam₁)
    (hu_ge : DetHessianGE Ω u lam₁) (hu_bd : ∀ x ∈ frontier Ω, u x = F x)
    {p : EuclideanSpace ℝ (Fin n)} {c : ℝ} (hL : ∀ x ∈ closure Ω, ⟪p, x⟫ + c ≤ u x)
    {X₁ X₂ : EuclideanSpace ℝ (Fin n)} (hX₁ : X₁ ∈ frontier Ω) (hX₂ : X₂ ∈ frontier Ω)
    (hne : X₁ ≠ X₂) (hseg : openSegment ℝ X₁ X₂ ⊆ Ω)
    (heq : ∀ x ∈ segment ℝ X₁ X₂, u x = ⟪p, x⟫ + c) : False := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hα0 : 0 < α := by
    have : 2 / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn0]
      exact_mod_cast hn
    linarith
  have hκ : 0 < n * α - n + 2 := by
    have h1 := mul_lt_mul_of_pos_left hα hn0
    have h2 : (n : ℝ) * (1 - 2 / n) = n - 2 := by field_simp
    linarith
  -- coordinates
  set l : ℝ := ‖X₂ - X₁‖ / 2 with hldef
  have hnorm : 0 < ‖X₂ - X₁‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
  have hl : 0 < l := by positivity
  set m : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • (X₁ + X₂) with hmdef
  set e : EuclideanSpace ℝ (Fin n) := (1 / (2 * l)) • (X₂ - X₁) with hedef
  have he : ‖e‖ = 1 := by
    rw [hedef, norm_smul, Real.norm_of_nonneg (by positivity), hldef]
    field_simp
  have hle : l • e = (1 / 2 : ℝ) • (X₂ - X₁) := by
    rw [hedef, smul_smul]
    congr 1
    field_simp
  have hX₂e : m + l • e = X₂ := by
    rw [hle, hmdef]
    module
  have hX₁e : m + l • (-e) = X₁ := by
    rw [smul_neg, hle, hmdef]
    module
  have hmseg : m ∈ openSegment ℝ X₁ X₂ :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [hmdef, smul_add]⟩
  have hmΩ : m ∈ Ω := hseg hmseg
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ_open m hmΩ
  have fsc : frontier Ω ⊆ closure Ω := frontier_subset_closure
  -- subtract the affine function
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun x => u x - (⟪p, x⟫ + c) with hwdef
  set G : EuclideanSpace ℝ (Fin n) → ℝ := fun x => F x - (⟪p, x⟫ + c) with hGdef
  have hw_cont : ContinuousOn w (closure Ω) :=
    hu_cont.sub (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) =>
      ⟪p, x⟫ + c).continuousOn
  have hw_conv : ConvexOn ℝ (closure Ω) w :=
    convexOn_closure_of_continuousOn (convexOn_sub_inner_add_const hu_conv p c) hw_cont
  have hw_nonneg : ∀ x ∈ closure Ω, 0 ≤ w x := fun x hx => sub_nonneg.2 (hL x hx)
  have hw_seg : ∀ x ∈ segment ℝ X₁ X₂, w x = 0 := fun x hx => sub_eq_zero.2 (heq x hx)
  have hGE : DetHessianGE Ω w lam₁ := hu_ge.sub_affine p c
  have hGw : ∀ y ∈ frontier Ω, G y = w y := fun y hy => by
    simp only [hGdef, hwdef, hu_bd y hy]
  have hG0 : ∀ y ∈ frontier Ω, 0 ≤ G y := fun y hy => by
    rw [hGw y hy]
    exact hw_nonneg y (fsc hy)
  -- the normal field and the Taylor bound
  obtain ⟨ν, C_H, hCH, hν1, hνs, -, -, hνh⟩ := hΩ_bdry.exists_normal hα0.le
  obtain ⟨R, hR⟩ := hΩ_bdd.closure.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  obtain ⟨C_T, hCT, hT⟩ := hF.exists_taylor_bound hα0.le R
  have hTX : ∀ X ∈ frontier Ω, w X = 0 → ∀ y ∈ frontier Ω,
      G y ≤ (fderiv ℝ F X - innerSL ℝ p) (y - X) + C_T * dist X y ^ (1 + α) := by
    intro X hX hwX y hy
    have h1 := hT X (hR (fsc hX)) y (hR (fsc hy))
    have h2 : F X = ⟪p, X⟫ + c := by
      have := hu_bd X hX
      simp only [hwdef] at hwX
      linarith
    have h3 := le_abs_self (F y - F X - fderiv ℝ F X (y - X))
    simp only [hGdef, sub_apply, innerSL_apply_apply,
      inner_sub_right]
    linarith
  -- Steps 1-2 at the two endpoints
  obtain ⟨C₂, hC₂, hb₂⟩ := data_le_of_upper hΩ_open hΩ_conv hΩ_bdd hα0.le hr hl he hball hX₂e
    (fsc hX₂) (hν1 X₂ hX₂) (hνs X₂ hX₂) hCH (hνh X₂ hX₂) hG0 hCT
    (hTX X₂ hX₂ (hw_seg X₂ (right_mem_segment ℝ X₁ X₂)))
  obtain ⟨C₁, hC₁, hb₁⟩ := data_le_of_upper hΩ_open hΩ_conv hΩ_bdd hα0.le hr hl
    (by rw [norm_neg]; exact he) hball hX₁e
    (fsc hX₁) (hν1 X₁ hX₁) (hνs X₁ hX₁) hCH (hνh X₁ hX₁) hG0 hCT
    (hTX X₁ hX₁ (hw_seg X₁ (left_mem_segment ℝ X₁ X₂)))
  set C₀ : ℝ := max (max C₂ C₁) 1 with hC₀def
  have hC₀ : 0 < C₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hfrG : ∀ y ∈ frontier Ω, ‖perp m e y‖ < r →
      w y ≤ C₀ * ‖perp m e y‖ ^ (1 + α) := by
    intro y hy hρ
    have hpow : 0 ≤ ‖perp m e y‖ ^ (1 + α) := Real.rpow_nonneg (norm_nonneg _) _
    rw [← hGw y hy]
    rcases le_total 0 ⟪e, y - m⟫ with hs | hs
    · exact (hb₂ y hy hρ hs).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_left _ _)) hpow)
    · have key := hb₁ y hy (by rwa [perp_neg]) (by rw [inner_neg_left]; linarith)
      rw [perp_neg] at key
      exact key.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_left _ _)) hpow)
  -- Step 3
  have hcomp : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have he0 : e ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at he
    exact zero_ne_one he
  have h3 : ∀ x ∈ closure Ω, ‖perp m e x‖ < r → w x ≤ C₀ * ‖perp m e x‖ ^ (1 + α) := by
    intro x hx hρ
    obtain ⟨t₂, ht₂, hy₂⟩ := exists_nonneg_add_smul_mem_frontier hcomp hx he0
    obtain ⟨t₁, ht₁, hy₁⟩ := exists_nonneg_add_smul_mem_frontier hcomp hx (neg_ne_zero.2 he0)
    have hy₂' : x + t₂ • e ∈ frontier Ω := frontier_closure_subset hy₂
    have hy₁' : x + t₁ • (-e) ∈ frontier Ω := frontier_closure_subset hy₁
    have b₂ := hfrG _ hy₂' (by rw [perp_add_smul he]; exact hρ)
    rw [perp_add_smul he] at b₂
    have e₁ : x + t₁ • (-e) = x + (-t₁) • e := by rw [smul_neg, neg_smul]
    have b₁ := hfrG _ hy₁' (by rw [e₁, perp_add_smul he]; exact hρ)
    rw [e₁, perp_add_smul he, ← e₁] at b₁
    rcases eq_or_lt_of_le ht₂ with h | hpos
    · rwa [← h, zero_smul, add_zero] at b₂
    have hsum : 0 < t₁ + t₂ := by linarith
    have hab : t₂ / (t₁ + t₂) + t₁ / (t₁ + t₂) = 1 := by field_simp; ring
    have hmix : t₁ / (t₁ + t₂) * t₂ - t₂ / (t₁ + t₂) * t₁ = 0 := by ring
    have hcomb : (t₂ / (t₁ + t₂)) • (x + t₁ • (-e)) + (t₁ / (t₁ + t₂)) • (x + t₂ • e) = x := by
      linear_combination (norm := module) hab • x + hmix • e
    have hconv := hw_conv.2 (fsc hy₁') (fsc hy₂') (div_nonneg ht₂ hsum.le)
      (div_nonneg ht₁ hsum.le) hab
    rw [hcomb] at hconv
    simp only [smul_eq_mul] at hconv
    have k₁ := mul_le_mul_of_nonneg_left b₁ (div_nonneg ht₂ hsum.le)
    have k₂ := mul_le_mul_of_nonneg_left b₂ (div_nonneg ht₁ hsum.le)
    have k₃ : t₂ / (t₁ + t₂) * (C₀ * ‖perp m e x‖ ^ (1 + α)) +
        t₁ / (t₁ + t₂) * (C₀ * ‖perp m e x‖ ^ (1 + α)) = C₀ * ‖perp m e x‖ ^ (1 + α) := by
      rw [← add_mul, hab, one_mul]
    linarith
  -- Step 4
  have hwm : 0 ≤ w m := hw_nonneg m (subset_closure hmΩ)
  exact false_of_barrier hΩ_open hΩ_bdd hw_cont hGE hlam₁ hr hl he hC₀ (by linarith) hκ hmΩ hwm
    h3 (fun z _ hzn _ => le_abs_inner_of_notMem hΩ_open hΩ_conv hr hl hball
      (hX₂e ▸ fsc hX₂) (hX₁e ▸ fsc hX₁) hzn)

/-- **Corollary 4** (`cor:4`), strict convexity, conditional on the conclusion of Lemma M
(`lem:M`). All hypotheses are those of the public statement
`MongeAmpere.strictConvexAt_of_c1Alpha_boundary_data`, plus `hchord`, the conclusion of Lemma M for
`(Ω, F, u)`: at every point of `Ω` where `u` is not strictly convex there are an affine
`L = ⟪p, ·⟫ + c ≤ u` on the closure of `Ω` and points `X₁ ≠ X₂` of `∂Ω` with `(X₁, X₂) ⊆ Ω` and
`u = L` on `[X₁, X₂]`. -/
theorem strictConvexAt_of_c1Alpha_boundary_data_of_chord {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : 1 - 2 / (n : ℝ) < α) (_hα1 : α ≤ 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {F u : EuclideanSpace ℝ (Fin n) → ℝ} {lam₁ lam₂ : ℝ}
    (hΩ_open : IsOpen Ω) (_hΩ_ne : Ω.Nonempty) (hΩ_conv : Convex ℝ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_bdry : HasC1AlphaBoundary Ω α) (hF : IsC1Alpha F α)
    (hu_cont : ContinuousOn u (closure Ω)) (hu_conv : ConvexOn ℝ Ω u)
    (hlam₁ : 0 < lam₁) (_hlam₂ : 0 < lam₂) (_hlam : lam₁ ≤ lam₂)
    (hu_ge : DetHessianGE Ω u lam₁) (_hu_le : DetHessianLE Ω u lam₂)
    (hu_bd : ∀ x ∈ frontier Ω, u x = F x)
    (hchord : ∀ x₀ ∈ Ω, ¬ StrictConvexAt Ω u x₀ →
      ∃ (p : EuclideanSpace ℝ (Fin n)) (c : ℝ), (∀ x ∈ closure Ω, ⟪p, x⟫ + c ≤ u x) ∧
        ∃ X₁ ∈ frontier Ω, ∃ X₂ ∈ frontier Ω, X₁ ≠ X₂ ∧ openSegment ℝ X₁ X₂ ⊆ Ω ∧
          ∀ x ∈ segment ℝ X₁ X₂, u x = ⟪p, x⟫ + c) :
    ∀ x₀ ∈ Ω, StrictConvexAt Ω u x₀ := by
  intro x₀ hx₀
  by_contra hns
  obtain ⟨p, c, hL, X₁, hX₁, X₂, hX₂, hne, hseg, heq⟩ := hchord x₀ hx₀ hns
  exact false_of_chord_of_c1Alpha_boundary_data hn hα hΩ_open hΩ_conv hΩ_bdd hΩ_bdry hF hu_cont
    hu_conv hlam₁ hu_ge hu_bd hL hX₁ hX₂ hne hseg heq

end MongeAmpere

end
