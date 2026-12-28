/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Viscosity.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Strict comparison for viscosity Monge–Ampère inequalities

Lemma B (`lem:B`): comparison of a viscosity sub- or supersolution with a classical strict super- or
subsolution, and its consequences Lemma 2 (`lem:2`) and Lemma 2A (`lem:2A`), the bound
`u 0 ≤ -lam ^ (1 / n) / 2` for a function that is nonpositive on the unit sphere and satisfies
`det D²u ≥ lam` in the unit ball.

## Main results

* `le_of_detHessianLE`: Lemma B (a) (`lem:B#a`).
* `le_of_detHessianGE`: Lemma B (b) (`lem:B#b`).
* `le_neg_div_two_of_detHessianGE_ball`: the barrier step (`lem:2#barrier-qt`).
* `le_neg_rpow_div_two_of_detHessianGE_ball`: Lemma 2A (`lem:2A`).
* `le_neg_half_of_detHessianGE_ball`: Lemma 2 (`lem:2`).
* `le_neg_rpow_div_two_of_detHessianGE_interior`: Lemma 2A on a compact set whose interior
  contains the unit ball.

None of the results needs the function `u` or the set `U` to be convex.
-/

public section

namespace MongeAmpere

open Topology Set Filter
open scoped RealInnerProductSpace

variable {n : ℕ}

/-! ### Lemma B -/

/-- An interior extremum (`lem:B#interior-extremum`): if `f` is continuous on the closure of a
bounded open set `U`, nonnegative on the frontier and negative somewhere in `U`, then `f` has a
minimum over `U` at a point of `U` where it is negative. -/
private theorem exists_isMinOn_of_frontier_nonneg {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hf : ContinuousOn f (closure U)) (hbd : ∀ x ∈ frontier U, 0 ≤ f x)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hfx : f x < 0) :
    ∃ x₀ ∈ U, f x₀ < 0 ∧ IsMinOn f U x₀ := by
  obtain ⟨x₀, hx₀, hmin⟩ :=
    hUb.isCompact_closure.exists_isMinOn ⟨x, subset_closure hx⟩ hf
  have hlt : f x₀ < 0 := (hmin (subset_closure hx)).trans_lt hfx
  have hx₀U : x₀ ∈ U := by
    by_contra hnot
    have : x₀ ∈ frontier U := by
      rw [frontier, hUo.interior_eq]
      exact ⟨hx₀, hnot⟩
    exact absurd (hbd x₀ this) (not_le.2 hlt)
  exact ⟨x₀, hx₀U, hlt, fun y hy => hmin (subset_closure hy)⟩

/-- **Lemma B (a)** (`lem:B#a`), strict comparison from below. If `det D²u ≤ Lam` in the bounded
open set `U` in the viscosity sense, and `q` is continuous on the closure of `U`, `C²` in `U`
with positive semidefinite Hessian and `det D²q > Lam` in `U`, and `q ≤ u` on the boundary, then
`q ≤ u` in `U`. -/
theorem le_of_detHessianLE {U : Set (EuclideanSpace ℝ (Fin n))}
    {u q : EuclideanSpace ℝ (Fin n) → ℝ} {Lam : ℝ} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hu : ContinuousOn u (closure U))
    (hq : ContinuousOn q (closure U)) (hq2 : ContDiffOn ℝ 2 q U) (hLE : DetHessianLE U u Lam)
    (hpsd : ∀ x ∈ U, ∀ v, 0 ≤ ⟪hessian q x v, v⟫) (hdet : ∀ x ∈ U, Lam < (hessian q x).det)
    (hbd : ∀ x ∈ frontier U, q x ≤ u x) : ∀ x ∈ U, q x ≤ u x := by
  intro x hx
  by_contra hlt
  obtain ⟨x₀, hx₀, -, hmin⟩ := exists_isMinOn_of_frontier_nonneg (f := u - q) hUo hUb
    (hu.sub hq) (fun y hy => sub_nonneg.2 (hbd y hy)) hx (sub_neg.2 (not_le.1 hlt))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUo x₀ hx₀
  have hconv : ConvexOn ℝ (Metric.ball x₀ ε) q :=
    convexOn_of_hessian_nonneg Metric.isOpen_ball (convex_ball x₀ ε) (hq2.mono hball)
      fun y hy v => hpsd y (hball hy) v
  have key := hLE x₀ hx₀ q (hq2.contDiffAt (hUo.mem_nhds hx₀))
    ⟨Metric.ball x₀ ε, Metric.ball_mem_nhds x₀ hε, hconv⟩ hmin.isLocalMinOn
  exact absurd key (not_le.2 (hdet x₀ hx₀))

/-- **Lemma B (b)** (`lem:B#b`), strict comparison from above. If `det D²u ≥ lam` in the bounded
open set `U` in the viscosity sense, and `q` is continuous on the closure of `U`, `C²` in `U`
with `det D²q < lam` in `U`, and `u ≤ q` on the boundary, then `u ≤ q` in `U`. -/
theorem le_of_detHessianGE {U : Set (EuclideanSpace ℝ (Fin n))}
    {u q : EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hu : ContinuousOn u (closure U))
    (hq : ContinuousOn q (closure U)) (hq2 : ContDiffOn ℝ 2 q U) (hGE : DetHessianGE U u lam)
    (hdet : ∀ x ∈ U, (hessian q x).det < lam) (hbd : ∀ x ∈ frontier U, u x ≤ q x) :
    ∀ x ∈ U, u x ≤ q x := by
  intro x hx
  by_contra hlt
  obtain ⟨x₀, hx₀, -, hmin⟩ := exists_isMinOn_of_frontier_nonneg (f := q - u) hUo hUb
    (hq.sub hu) (fun y hy => sub_nonneg.2 (hbd y hy)) hx (sub_neg.2 (not_le.1 hlt))
  have hmax : IsLocalMaxOn (u - q) U x₀ := by
    have h : IsMaxOn (u - q) U x₀ := fun y hy => by
      have := hmin hy
      simp only [Pi.sub_apply, mem_ofPred_eq] at this ⊢
      linarith
    exact h.isLocalMaxOn
  have key := hGE x₀ hx₀ q (hq2.contDiffAt (hUo.mem_nhds hx₀)) hmax
  exact absurd key (not_le.2 (hdet x₀ hx₀))

/-! ### Lemma 2 and Lemma 2A -/

/-- The barrier step of Lemma 2 (`lem:2#barrier-qt`): if `u` is continuous on the closed unit
ball, nonpositive on the unit sphere and satisfies `det D²u ≥ lam` in the unit ball, then
`u x ≤ k / 2 * (‖x‖ ^ 2 - 1)` in the unit ball for every `k` with `k ^ n < lam`. -/
theorem le_quadratic_of_detHessianGE_ball {u : EuclideanSpace ℝ (Fin n) → ℝ} {lam k : ℝ}
    (hk : k ^ n < lam) (hu : ContinuousOn u (Metric.closedBall 0 1))
    (hbd : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u x ≤ 0)
    (hGE : DetHessianGE (Metric.ball 0 1) u lam) :
    ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, u x ≤ k / 2 * (‖x‖ ^ 2 - 1) := by
  have hcl : closure (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) = Metric.closedBall 0 1 :=
    closure_ball 0 one_ne_zero
  have hfr : frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) = Metric.sphere 0 1 :=
    frontier_ball 0 one_ne_zero
  have hqc : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) =>
      k / 2 * ‖x - 0‖ ^ 2 + ⟪(0 : EuclideanSpace ℝ (Fin n)), x⟫ + -(k / 2)) :=
    contDiff_quadratic k (-(k / 2)) 0 0
  have key := le_of_detHessianGE (u := u) (lam := lam) Metric.isOpen_ball Metric.isBounded_ball
    (hcl ▸ hu) hqc.continuous.continuousOn hqc.contDiffOn hGE
    (fun x _ => by rw [det_hessian_quadratic]; exact hk)
    (fun x hx => by
      rw [hfr, mem_sphere_zero_iff_norm] at hx
      have := hbd x (mem_sphere_zero_iff_norm.2 hx)
      simpa [hx] using this)
  intro x hx
  have := key x hx
  simp only [sub_zero, inner_zero_left, add_zero] at this
  linarith

/-- The barrier step of Lemma 2 (`lem:2#barrier-qt`) at the centre: `u 0 ≤ -k / 2` for every
`k` with `k ^ n < lam`. -/
theorem le_neg_div_two_of_detHessianGE_ball {u : EuclideanSpace ℝ (Fin n) → ℝ} {lam k : ℝ}
    (hk : k ^ n < lam) (hu : ContinuousOn u (Metric.closedBall 0 1))
    (hbd : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u x ≤ 0)
    (hGE : DetHessianGE (Metric.ball 0 1) u lam) : u 0 ≤ -k / 2 := by
  have := le_quadratic_of_detHessianGE_ball hk hu hbd hGE 0 (Metric.mem_ball_self one_pos)
  simp only [norm_zero] at this
  linarith

/-- **Lemma 2A** (`lem:2A`). If `u` is continuous on the closed unit ball, nonpositive on the
unit sphere and satisfies `det D²u ≥ lam > 0` in the unit ball in the viscosity sense, then
`u 0 ≤ -lam ^ (1 / n) / 2`. -/
theorem le_neg_rpow_div_two_of_detHessianGE_ball {n : ℕ} [NeZero n]
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hu : ContinuousOn u (Metric.closedBall 0 1))
    (hbd : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u x ≤ 0)
    (hGE : DetHessianGE (Metric.ball 0 1) u lam) : u 0 ≤ -(lam ^ (1 / (n : ℝ))) / 2 := by
  have hn : n ≠ 0 := NeZero.ne n
  set c : ℝ := lam ^ (1 / (n : ℝ)) with hc
  have hcpos : 0 < c := Real.rpow_pos_of_pos hlam _
  have hcn : c ^ n = lam := by
    rw [hc, one_div]
    exact Real.rpow_inv_natCast_pow hlam.le hn
  have hstep : ∀ t : ℝ, 0 < t → t < 1 → u 0 ≤ -((1 - t) * c) / 2 := by
    intro t ht0 ht1
    refine le_neg_div_two_of_detHessianGE_ball ?_ hu hbd hGE
    rw [mul_pow, hcn]
    have : (1 - t) ^ n < 1 := pow_lt_one₀ (by linarith) (by linarith) hn
    nlinarith
  by_contra hlt
  rw [not_le] at hlt
  set d : ℝ := u 0 + c / 2 with hd
  have hdpos : 0 < d := by rw [hd]; linarith
  have ht0 : 0 < min (1 / 2) (d / c) := lt_min (by norm_num) (div_pos hdpos hcpos)
  have ht1 : min (1 / 2) (d / c) < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have h1 := hstep _ ht0 ht1
  have h2 : min (1 / 2) (d / c) * c ≤ d := by
    calc min (1 / 2) (d / c) * c ≤ d / c * c :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hcpos.le
      _ = d := div_mul_cancel₀ d hcpos.ne'
  rw [hd] at h2
  linarith

/-- **Lemma 2A** (`lem:2A`), in the infimum form of the source: some point of the unit ball has
`u x ≤ -lam ^ (1 / n) / 2`. -/
theorem exists_le_neg_rpow_div_two_of_detHessianGE_ball {n : ℕ} [NeZero n]
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hu : ContinuousOn u (Metric.closedBall 0 1))
    (hbd : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u x ≤ 0)
    (hGE : DetHessianGE (Metric.ball 0 1) u lam) :
    ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, u x ≤ -(lam ^ (1 / (n : ℝ))) / 2 :=
  ⟨0, Metric.mem_ball_self one_pos, le_neg_rpow_div_two_of_detHessianGE_ball hlam hu hbd hGE⟩

/-- **Lemma 2** (`lem:2`). If `u` is continuous on the closed unit ball, nonpositive on the unit
sphere and satisfies `det D²u ≥ 1` in the unit ball in the viscosity sense, then
`u 0 ≤ -1 / 2`. -/
theorem le_neg_half_of_detHessianGE_ball {n : ℕ} [NeZero n]
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u (Metric.closedBall 0 1))
    (hbd : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u x ≤ 0)
    (hGE : DetHessianGE (Metric.ball 0 1) u 1) : u 0 ≤ -1 / 2 := by
  simpa using le_neg_rpow_div_two_of_detHessianGE_ball one_pos hu hbd hGE

/-- **Lemma 2A** (`lem:2A`) on a compact set whose interior contains the unit ball. If `w` is
continuous and nonpositive on `K` and satisfies `det D²w ≥ lam > 0` in the interior of `K` in
the viscosity sense, then `w 0 ≤ -lam ^ (1 / n) / 2`. -/
theorem le_neg_rpow_div_two_of_detHessianGE_interior {n : ℕ} [NeZero n]
    {K : Set (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hK : IsCompact K) (hball : Metric.ball 0 1 ⊆ interior K)
    (hw : ContinuousOn w K) (hle : ∀ x ∈ K, w x ≤ 0) (hGE : DetHessianGE (interior K) w lam) :
    w 0 ≤ -(lam ^ (1 / (n : ℝ))) / 2 := by
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ K := by
    rw [← closure_ball 0 one_ne_zero]
    exact closure_minimal (hball.trans interior_subset) hK.isClosed
  exact le_neg_rpow_div_two_of_detHessianGE_ball hlam (hw.mono hsub)
    (fun x hx => hle x (hsub (Metric.sphere_subset_closedBall hx)))
    (hGE.mono Metric.isOpen_ball hball)

end MongeAmpere

end
