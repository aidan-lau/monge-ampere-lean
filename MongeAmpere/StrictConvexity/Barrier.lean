/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.StrictConvexity.DetHessianLE
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import MongeAmpere.StrictConvexity.BarrierHessian
import MongeAmpere.Viscosity.Basic
import MongeAmpere.Viscosity.StrictComparison
import MongeAmpere.Convex.ConvexGeometry
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# The barrier lemmas: Lemma 1A and Lemma 1B

The boundary Hölder lower bounds of Section 1.

## Main definitions

* `betaN n`: the exponent `β_n` (`sec:1#beta-n`), `2 / n` for `n ≥ 3` and `1 / 2` for `n = 1, 2`.
* `barrierConst n β`: the constant `C_β = 4 + (8 β² + 2 ^ (4 - n - n β)) / (β (1 - β))` of
  Lemma 1A.

## Main results

* `betaN_pos`, `betaN_lt_one`, `natCast_mul_betaN_le_two`: `β_n` is admissible in Lemma 1A
  (`sec:1#beta-n-admissible`).
* `neg_barrierConst_mul_infDist_rpow_le`: Lemma 1A (`lem:1A`).
* `neg_barrierConst_mul_rpow_le`: Lemma 1B (`lem:1B`).

The source assumes in both lemmas that `u` is convex. That hypothesis is not used by the proofs
and is omitted here.
-/

@[expose] public section

namespace MongeAmpere

open Topology Set Filter Metric
open scoped RealInnerProductSpace Pointwise

/-! ### The exponent and the constant -/

/-- The barrier exponent `β_n` (`sec:1#beta-n`): `2 / n` for `n ≥ 3`, and `1 / 2` for
`n = 1, 2`. -/
noncomputable def betaN (n : ℕ) : ℝ := if 3 ≤ n then 2 / (n : ℝ) else 1 / 2

/-- `β_n > 0` (`sec:1#beta-n-admissible`). -/
theorem betaN_pos (n : ℕ) : 0 < betaN n := by
  unfold betaN
  split_ifs with h
  · have : (3 : ℝ) ≤ n := by exact_mod_cast h
    positivity
  · norm_num

/-- `β_n < 1` (`sec:1#beta-n-admissible`). -/
theorem betaN_lt_one (n : ℕ) : betaN n < 1 := by
  unfold betaN
  split_ifs with h
  · have : (3 : ℝ) ≤ n := by exact_mod_cast h
    rw [div_lt_one (by linarith)]
    linarith
  · norm_num

/-- `n β_n ≤ 2` (`sec:1#beta-n-admissible`). -/
theorem natCast_mul_betaN_le_two (n : ℕ) : (n : ℝ) * betaN n ≤ 2 := by
  unfold betaN
  split_ifs with h
  · have : (3 : ℝ) ≤ n := by exact_mod_cast h
    rw [mul_div_cancel₀ _ (by linarith)]
  · have : (n : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ (not_le.1 h)
    linarith

/-- The constant `C_β = 4 + (8 β² + 2 ^ (4 - n - n β)) / (β (1 - β))` of Lemma 1A (`lem:1A`).
It depends only on `n` and `β`. -/
noncomputable def holderBarrierConst (n : ℕ) (β : ℝ) : ℝ :=
  4 + (8 * β ^ 2 + (2 : ℝ) ^ ((4 : ℝ) - n - n * β)) / (β * (1 - β))

/-- `C_β > 4` for `0 < β < 1`. -/
theorem four_lt_barrierConst (n : ℕ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    4 < holderBarrierConst n β := by
  have h1 : 0 < (2 : ℝ) ^ ((4 : ℝ) - n - n * β) := Real.rpow_pos_of_pos two_pos _
  have h2 : 0 < β * (1 - β) := mul_pos hβ0 (sub_pos.2 hβ1)
  have h3 : 0 < (8 * β ^ 2 + (2 : ℝ) ^ ((4 : ℝ) - n - n * β)) / (β * (1 - β)) :=
    div_pos (by positivity) h2
  unfold holderBarrierConst
  linarith

/-- `C_β > 0` for `0 < β < 1`. -/
theorem holderBarrierConst_pos (n : ℕ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 < holderBarrierConst n β :=
  lt_trans (by norm_num) (four_lt_barrierConst n hβ0 hβ1)

/-- The defining property of `C_β` (`lem:1A#barrier-det-bound`):
`β (1 - β) (C_β - 4) - 8 β² = 2 ^ (4 - n - n β)`. -/
theorem barrierConst_spec (n : ℕ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    β * (1 - β) * (holderBarrierConst n β - 4) - 8 * β ^ 2 = (2 : ℝ) ^ ((4 : ℝ) - n - n * β) := by
  have h2 : β * (1 - β) ≠ 0 := (mul_pos hβ0 (sub_pos.2 hβ1)).ne'
  unfold holderBarrierConst
  rw [add_sub_cancel_left, mul_div_cancel₀ _ h2]
  ring

/-! ### Lemma 1A -/

/-- **Lemma 1A** (`lem:1A`). Let `0 < β < 1` with `n β ≤ 2`, let `Ω ⊆ B₁` be open and convex,
and let `u` be continuous on the closure of `Ω`, with `det D²u ≤ 1` in `Ω` in the viscosity
sense and `u = 0` on the boundary. Then `u X ≥ -C_β dist(X, ∂Ω) ^ β` for `X ∈ Ω`. (The source
also assumes `u` convex; this is not used.) -/
theorem neg_barrierConst_mul_infDist_rpow_le {n : ℕ} [NeZero n] {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hnβ : (n : ℝ) * β ≤ 2) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    (hΩc : Convex ℝ Ω) (hΩ1 : Ω ⊆ Metric.ball 0 1) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContinuousOn u (closure Ω)) (hLE : DetHessianLE Ω u 1)
    (hbd : ∀ x ∈ frontier Ω, u x = 0) :
    ∀ X ∈ Ω, -(holderBarrierConst n β) * Metric.infDist X (frontier Ω) ^ β ≤ u X := by
  intro X hX
  have hb : Bornology.IsBounded Ω := Metric.isBounded_ball.subset hΩ1
  have hne : Ω ≠ univ := ne_univ_of_isBounded hb
  obtain ⟨p, hp, hd⟩ := exists_mem_frontier_dist_eq_infDist hne hX
  have hdpos : 0 < dist X p := hd ▸ infDist_frontier_pos hΩo hne hX
  have hE := inner_sub_sub_neg_of_dist_eq_infDist_frontier hΩo hΩc hX hp hd
  rw [← hd]
  have hXp : ‖X - p‖ = dist X p := (dist_eq_norm X p).symm
  set d := dist X p with hd_def
  set ν : EuclideanSpace ℝ (Fin n) := d⁻¹ • (X - p) with hν_def
  have hν : ‖ν‖ = 1 := by
    rw [hν_def, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hdpos, hXp,
      inv_mul_cancel₀ hdpos.ne']
  -- Lemma E: `Ω ⊆ {y > 0}`
  have hypos : ∀ x ∈ Ω, 0 < ⟪ν, x - p⟫ := by
    intro x hx
    have h1 := hE x hx
    have h2 : ⟪ν, x - p⟫ = d⁻¹ * (-⟪x - p, p - X⟫) := by
      rw [hν_def, real_inner_smul_left, real_inner_comm, ← inner_neg_right, neg_sub]
    rw [h2]
    exact mul_pos (inv_pos.2 hdpos) (neg_pos.2 h1)
  have hynn : ∀ x ∈ closure Ω, 0 ≤ ⟪ν, x - p⟫ := by
    have hcl : IsClosed {x : EuclideanSpace ℝ (Fin n) | 0 ≤ ⟪ν, x - p⟫} :=
      isClosed_le continuous_const (by fun_prop)
    exact fun x hx => closure_minimal (fun x hx => (hypos x hx).le) hcl hx
  -- `Ω ⊆ B₂(p)`
  have hcl : closure Ω ⊆ Metric.closedBall 0 1 :=
    (closure_mono hΩ1).trans Metric.closure_ball_subset_closedBall
  have hp1 : ‖p‖ ≤ 1 := by simpa using hcl (frontier_subset_closure hp)
  have hnorm : ∀ x ∈ closure Ω, ‖x - p‖ ≤ 2 := by
    intro x hx
    have hx1 : ‖x‖ ≤ 1 := by simpa using hcl hx
    exact (norm_sub_le x p).trans (by linarith)
  have hyle : ∀ x ∈ closure Ω, ⟪ν, x - p⟫ ≤ 2 := by
    intro x hx
    have h1 := real_inner_le_norm ν (x - p)
    rw [hν, one_mul] at h1
    exact h1.trans (hnorm x hx)
  have hρle : ∀ x ∈ closure Ω, ‖x - p‖ ^ 2 - ⟪ν, x - p⟫ ^ 2 ≤ 4 := by
    intro x hx
    nlinarith [hnorm x hx, norm_nonneg (x - p), sq_nonneg ⟪ν, x - p⟫]
  have hC4 := four_lt_barrierConst n hβ0 hβ1
  have hspec := barrierConst_spec n hβ0 hβ1
  set C := holderBarrierConst n β with hC_def
  have hKpos : 0 < (2 : ℝ) ^ ((4 : ℝ) - n - n * β) := Real.rpow_pos_of_pos two_pos _
  -- comparison with the barrier
  have hcomp := le_of_detHessianLE (q := barrier p ν C β) hΩo hb hu
    (continuous_barrier p ν C hβ0.le).continuousOn
    (fun x hx => (contDiffAt_barrier p ν C β (hypos x hx)).contDiffWithinAt) hLE
    (fun x hx v => hessian_barrier_inner_nonneg hν (hypos x hx) (by
      have h1 : 0 ≤ (4 - (‖x - p‖ ^ 2 - ⟪ν, x - p⟫ ^ 2)) * (β * (1 - β) + 2 * β ^ 2) :=
        mul_nonneg (sub_nonneg.2 (hρle x (subset_closure hx)))
          (add_nonneg (mul_nonneg hβ0.le (sub_nonneg.2 hβ1.le)) (by positivity))
      nlinarith) v)
    (fun x hx => lt_of_lt_of_le one_lt_two
      (two_le_det_hessian_barrier hν hβ0 hβ1 hnβ hspec.ge (hypos x hx)
        (hyle x (subset_closure hx)) (hρle x (subset_closure hx))))
    (fun x hx => by
      rw [hbd x hx, barrier_def]
      exact mul_nonpos_of_nonpos_of_nonneg
        (by linarith [hρle x (frontier_subset_closure hx)])
        (Real.rpow_nonneg (hynn x (frontier_subset_closure hx)) β))
    X hX
  have hyX : ⟪ν, X - p⟫ = d := by
    rw [hν_def, real_inner_smul_left, real_inner_self_eq_norm_sq, hXp]
    field_simp
  have hbX : barrier p ν C β X = -C * d ^ β := by
    rw [barrier_def, hyX, hXp]
    ring
  rwa [hbX] at hcomp

/-! ### Lemma 1B -/

/-- **Lemma 1B** (`lem:1B`), the scaled form of Lemma 1A with `β = β_n`. Let `Ω ⊆ B_R` be open
and convex, and let `u` be continuous on the closure of `Ω`, with `det D²u ≤ Lam` in `Ω` in the
viscosity sense and `u = 0` on the boundary. Then
`u X ≥ -C_β R ^ (2 - β) Lam ^ (1 / n) dist(X, ∂Ω) ^ β` for `X ∈ Ω`. (The source also assumes `u`
convex; this is not used.) -/
theorem neg_barrierConst_mul_rpow_le {n : ℕ} [NeZero n] {R Lam : ℝ} (hR : 0 < R)
    (hLam : 0 < Lam) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hΩR : Ω ⊆ Metric.ball 0 R) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContinuousOn u (closure Ω)) (hLE : DetHessianLE Ω u Lam)
    (hbd : ∀ x ∈ frontier Ω, u x = 0) :
    ∀ X ∈ Ω, -(holderBarrierConst n (betaN n) * R ^ (2 - betaN n) * Lam ^ (1 / (n : ℝ))) *
      Metric.infDist X (frontier Ω) ^ betaN n ≤ u X := by
  intro X hX
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hR0 : R ≠ 0 := hR.ne'
  have hRi : R⁻¹ ≠ 0 := inv_ne_zero hR0
  set L := Lam ^ (1 / (n : ℝ)) with hL_def
  have hL : 0 < L := Real.rpow_pos_of_pos hLam _
  have hLn : L ^ n = Lam := by
    rw [hL_def, ← Real.rpow_natCast, ← Real.rpow_mul hLam.le, one_div, inv_mul_cancel₀ hn,
      Real.rpow_one]
  set a := (R ^ 2 * L)⁻¹ with ha_def
  have ha : 0 < a := by positivity
  -- the rescaled function on the rescaled domain
  have hLE' : DetHessianLE (R⁻¹ • Ω) (fun x => a * u (R • x)) 1 := by
    have h1 := hLE.dilation hR ha
    have h2 : Lam * (a ^ n * R ^ (2 * n)) = 1 := by
      rw [ha_def, inv_pow, mul_pow, hLn, ← pow_mul]
      field_simp
    rwa [h2] at h1
  have hmem : ∀ {s : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)},
      x ∈ R⁻¹ • s → R • x ∈ s := by
    intro s x hx
    obtain ⟨z, hz, rfl⟩ := hx
    simpa [smul_smul, hR0] using hz
  have hΩ1 : R⁻¹ • Ω ⊆ Metric.ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : ‖z‖ < R := by simpa using hΩR hz
    simp only [mem_ball, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos hR]
    rw [inv_mul_lt_iff₀ hR]
    simpa using hz'
  have hcl : closure (R⁻¹ • Ω) = R⁻¹ • closure Ω := closure_smul₀ R⁻¹ Ω
  have hfr : frontier (R⁻¹ • Ω) = R⁻¹ • frontier Ω := by
    have := (Homeomorph.smulOfNeZero R⁻¹ hRi).image_frontier Ω
    simpa [Set.image_smul] using this.symm
  have hu' : ContinuousOn (fun x => a * u (R • x)) (closure (R⁻¹ • Ω)) := by
    refine continuousOn_const.mul (hu.comp (by fun_prop) fun x hx => ?_)
    rw [hcl] at hx
    exact hmem hx
  have hbd' : ∀ x ∈ frontier (R⁻¹ • Ω), a * u (R • x) = 0 := by
    intro x hx
    rw [hfr] at hx
    rw [hbd _ (hmem hx), mul_zero]
  have key := neg_barrierConst_mul_infDist_rpow_le (betaN_pos n) (betaN_lt_one n)
    (natCast_mul_betaN_le_two n) (hΩo.smul₀ hRi) (hΩc.smul R⁻¹) hΩ1 hu' hLE' hbd'
    (R⁻¹ • X) (smul_mem_smul_set hX)
  simp only [smul_smul, mul_inv_cancel₀ hR0, one_smul] at key
  rw [hfr, infDist_smul₀, norm_inv, Real.norm_eq_abs, abs_of_pos hR,
    Real.mul_rpow (inv_nonneg.2 hR.le) Metric.infDist_nonneg, Real.inv_rpow hR.le] at key
  have hRβ : 0 < R ^ betaN n := Real.rpow_pos_of_pos hR _
  have h2 : R ^ (2 - betaN n) = R ^ 2 / R ^ betaN n := by
    rw [Real.rpow_sub hR, Real.rpow_two]
  have h3 : u X = R ^ 2 * L * (a * u X) := by
    rw [ha_def]
    field_simp
  rw [h2, h3]
  have h4 := mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ R ^ 2 * L)
  refine le_trans (le_of_eq ?_) h4
  field_simp

end MongeAmpere

end
