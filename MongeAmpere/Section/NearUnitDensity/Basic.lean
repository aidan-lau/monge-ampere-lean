/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.StrictConvexity.StrictConvexAtOfLtConvexEnvelope
public import MongeAmpere.Statements.StrictConvexity.ExistsUniqueIsSupportingAtOfStrictConvexAt
public import MongeAmpere.StrictConvexity.Barrier
public import MongeAmpere.Viscosity.StrictComparison
import MongeAmpere.Convex.BoundaryConvexEnvelope
import MongeAmpere.Convex.ConvexGeometry
import MongeAmpere.Viscosity.Basic
import MongeAmpere.Basic.Hessian

/-!
# Sections of solutions close to the model: constants, Lemma N(a) and N(b)

Section 3: the universal constants `m₁ = 2^{-1-1/n}`, `m₂ = n²`, `ρ₂`, `c₃ = ρ₂ / n`, and Lemma N
(a), (b).

The standing hypothesis `(H_ε)` (Definition 0.5, `w2p:def:H`) is bundled, for the helpers of this
module, in the structure `NearUnitSolution`; the node statements spell it out.

The facts of Lemma 4(d) that these parts use (`u < 0`, `-n² ≤ u`, `u ≤ -dist(x, ∂Ω)/(4n)`) are
proved here directly from the comparison principle and Lemma 2A of the 1990 restatement, without
the model solution `w_Ω`.

## Main results

* `lemN_a` (`w2p:lem:N.a`), `exists_unique_minimum_of_nearUnit` (`w2p:lem:N.b`).
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-! ### The standing hypothesis and the universal constants -/

/-- The standing hypothesis `(H_ε)` (Definition 0.5, `w2p:def:H`), bundled: `Ω` is a normalized
domain (open, convex, `B₁ ⊆ Ω ⊆ Bₙ`), `u` is continuous on `closure Ω`, convex on `Ω`, `u = 0` on
`∂Ω`, `0 < ε ≤ 1/2`, and `1 - ε ≤ det D²u ≤ 1 + ε` in `Ω` in the viscosity sense. -/
structure NearUnitSolution (Ω : Set (E n)) (u : (E n) → ℝ) (ε : ℝ) : Prop where
  isOpen : IsOpen Ω
  convex : Convex ℝ Ω
  ball_subset : ball 0 1 ⊆ Ω
  subset_ball : Ω ⊆ ball 0 n
  cont : ContinuousOn u (closure Ω)
  convexOn : ConvexOn ℝ Ω u
  frontier_eq : ∀ x ∈ frontier Ω, u x = 0
  eps_pos : 0 < ε
  eps_le : ε ≤ 1 / 2
  ge : DetHessianGE Ω u (1 - ε)
  le : DetHessianLE Ω u (1 + ε)

/-- The universal constant `m₁ = 2^{-1-1/n}` of Section 3 (L1444). -/
noncomputable def sectM₁ (n : ℕ) : ℝ := (2 : ℝ) ^ (-1 - 1 / (n : ℝ))

/-- The universal constant `m₂ = n²` of Section 3 (L1444). -/
noncomputable def sectM₂ (n : ℕ) : ℝ := (n : ℝ) ^ 2

/-- The universal constant
`ρ₂ = min {1/4, (1/3) (m₁ / (4 C_{β_n} n^{2-β_n}))^{1/β_n}}` of Section 3, with `β_n`, `C_{β_n}` the
constants of the 1990 Lemma 1A (`betaN`, `holderBarrierConst`). -/
noncomputable def sectRho₂ (n : ℕ) : ℝ :=
  min (1 / 4) ((1 / 3) * (sectM₁ n / (4 * holderBarrierConst n (betaN n) * (n : ℝ) ^
      (2 - betaN n))) ^
    (1 / betaN n))

/-- The universal constant `c₃ = ρ₂ / n` of Section 3 (L1447). -/
noncomputable def sectC₃ (n : ℕ) : ℝ := sectRho₂ n / n

theorem sectM₁_pos (n : ℕ) : 0 < sectM₁ n := Real.rpow_pos_of_pos two_pos _

/-- `m₁ = 2^{-1/n} / 2`. -/
theorem sectM₁_eq (n : ℕ) : sectM₁ n = (2 : ℝ) ^ (-1 / (n : ℝ)) / 2 := by
  rw [sectM₁, show (-1 - 1 / (n : ℝ)) = -1 / (n : ℝ) + (-1) by ring,
    Real.rpow_add two_pos, Real.rpow_neg_one]
  ring

/-- `m₁ ≥ 1/4` for `n ≥ 1`. -/
theorem quarter_le_sectM₁ (hn : 1 ≤ n) : 1 / 4 ≤ sectM₁ n := by
  rw [sectM₁_eq]
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (-1 : ℝ) ≤ -1 / (n : ℝ) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have h3 : (2 : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (-1 / (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
  rw [Real.rpow_neg_one] at h3
  linarith

/-- `m₁ ≤ 1/2`. -/
theorem sectM₁_le_half (n : ℕ) : sectM₁ n ≤ 1 / 2 := by
  rw [sectM₁_eq]
  have : (2 : ℝ) ^ (-1 / (n : ℝ)) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg n)
  linarith

theorem sectM₂_pos (hn : 1 ≤ n) : 0 < sectM₂ n := by
  unfold sectM₂
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  positivity

theorem sectM₁_le_sectM₂ (hn : 1 ≤ n) : sectM₁ n ≤ sectM₂ n := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  unfold sectM₂
  linarith [sectM₁_le_half n]

theorem sectRho₂_pos (n : ℕ) [NeZero n] : 0 < sectRho₂ n := by
  have hβ := betaN_pos n
  have hC := holderBarrierConst_pos n hβ (betaN_lt_one n)
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have := sectM₁_pos n
  refine lt_min (by norm_num) (mul_pos (by norm_num) (Real.rpow_pos_of_pos ?_ _))
  positivity

theorem sectRho₂_le_quarter (n : ℕ) : sectRho₂ n ≤ 1 / 4 := min_le_left _ _

theorem sectC₃_pos (n : ℕ) [NeZero n] : 0 < sectC₃ n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  exact div_pos (sectRho₂_pos n) hn

theorem sectC₃_le_quarter (n : ℕ) [NeZero n] : sectC₃ n ≤ 1 / 4 := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  unfold sectC₃
  rw [div_le_iff₀ (by linarith)]
  nlinarith [sectRho₂_le_quarter n, sectRho₂_pos n]

/-! ### Elementary consequences of `(H_ε)` -/

namespace NearUnitSolution

variable {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ}

theorem isBounded (h : NearUnitSolution Ω u ε) : Bornology.IsBounded Ω :=
  isBounded_ball.subset h.subset_ball

theorem isCompact_closure (h : NearUnitSolution Ω u ε) : IsCompact (closure Ω) :=
  h.isBounded.isCompact_closure

theorem zero_mem (h : NearUnitSolution Ω u ε) : (0 : E n) ∈ Ω :=
  h.ball_subset (mem_ball_self one_pos)

theorem nonempty (h : NearUnitSolution Ω u ε) : Ω.Nonempty := ⟨0, h.zero_mem⟩

theorem ne_univ [NeZero n] (h : NearUnitSolution Ω u ε) : Ω ≠ univ :=
    ne_univ_of_isBounded h.isBounded

theorem closure_subset_closedBall (h : NearUnitSolution Ω u ε) : closure Ω ⊆ closedBall 0 n :=
  (closure_mono h.subset_ball).trans closure_ball_subset_closedBall

theorem norm_le_of_mem_closure (h : NearUnitSolution Ω u ε) {x : E n} (hx : x ∈ closure Ω) :
    ‖x‖ ≤ n := by
  simpa using h.closure_subset_closedBall hx

theorem mem_of_mem_closure_of_ne_zero (h : NearUnitSolution Ω u ε) {x : E n} (hx : x ∈ closure Ω)
    (hu : u x ≠ 0) : x ∈ Ω := by
  by_contra hxΩ
  exact hu (h.frontier_eq x ⟨hx, by rwa [h.isOpen.interior_eq]⟩)

theorem lam_pos (h : NearUnitSolution Ω u ε) : 0 < 1 - ε := by linarith [h.eps_le]

theorem Lam_pos (h : NearUnitSolution Ω u ε) : 0 < 1 + ε := by linarith [h.eps_pos]

theorem half_le_lam (h : NearUnitSolution Ω u ε) : 1 / 2 ≤ 1 - ε := by linarith [h.eps_le]

theorem Lam_le (h : NearUnitSolution Ω u ε) : 1 + ε ≤ 3 / 2 := by linarith [h.eps_le]

/-- `u` is convex on `closure Ω`. -/
theorem convexOn_closure (h : NearUnitSolution Ω u ε) : ConvexOn ℝ (closure Ω) u :=
  convexOn_closure_of_continuousOn h.convexOn h.cont

/-- `u ≤ 0` on `closure Ω` (convexity and `u = 0` on `∂Ω`). -/
theorem nonpos [NeZero n] (h : NearUnitSolution Ω u ε) : ∀ x ∈ closure Ω, u x ≤ 0 := by
  have : Nontrivial (E n) := by
    have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
    infer_instance
  refine convexOn_nonpos_of_frontier_nonpos h.isCompact_closure h.convexOn_closure ?_
  intro x hx
  exact (h.frontier_eq x (frontier_closure_subset hx)).le

/-- Lemma 2A (1990) on `B₁ ⊆ Ω`: `u(0) ≤ -(1 - ε)^{1/n} / 2 ≤ -m₁`. -/
theorem le_neg_sectM₁_zero [NeZero n] (h : NearUnitSolution Ω u ε) : u 0 ≤ -sectM₁ n := by
  have hcl : closedBall (0 : E n) 1 ⊆ closure Ω := by
    rw [← closure_ball (0 : E n) one_ne_zero]; exact closure_mono h.ball_subset
  have key := le_neg_rpow_div_two_of_detHessianGE_ball h.lam_pos (h.cont.mono hcl)
    (fun x hx => h.nonpos x (hcl (sphere_subset_closedBall hx)))
    (h.ge.mono isOpen_ball h.ball_subset)
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have h1 : (1 / 2 : ℝ) ^ (1 / (n : ℝ)) ≤ (1 - ε) ^ (1 / (n : ℝ)) :=
    Real.rpow_le_rpow (by norm_num) h.half_le_lam (by positivity)
  have h2 : (1 / 2 : ℝ) ^ (1 / (n : ℝ)) = (2 : ℝ) ^ (-1 / (n : ℝ)) := by
    rw [Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow, neg_div,
      Real.rpow_neg (by norm_num), one_div]
  rw [sectM₁_eq]
  linarith

/-- `u ≤ -m₁ dist(x, ∂Ω) / n` in `Ω`, hence (Lemma 4(d)) `u ≤ -dist(x, ∂Ω) / (4n)`. -/
theorem le_neg_mul_infDist [NeZero n] (h : NearUnitSolution Ω u ε) {x : E n} (hx : x ∈ Ω) :
    u x ≤ -(sectM₁ n * infDist x (frontier Ω) / n) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hm := sectM₁_pos n
  have hu0 := h.le_neg_sectM₁_zero
  have hfr_ne : (frontier Ω).Nonempty :=
    frontier_nonempty_of_ne_univ h.ne_univ h.zero_mem
  by_cases hx0 : x = 0
  · subst hx0
    obtain ⟨z, hz⟩ := hfr_ne
    have hd : infDist (0 : E n) (frontier Ω) ≤ n := by
      refine (infDist_le_dist_of_mem hz).trans ?_
      rw [dist_comm, dist_zero_right]
      exact h.norm_le_of_mem_closure (frontier_subset_closure hz)
    have : sectM₁ n * infDist (0 : E n) (frontier Ω) / n ≤ sectM₁ n := by
      rw [div_le_iff₀ hn]; exact mul_le_mul_of_nonneg_left hd hm.le
    linarith
  · obtain ⟨t, ht0, hz⟩ := exists_nonneg_add_smul_mem_frontier h.isCompact_closure
      (subset_closure hx) hx0
    set z := x + t • x with hzdef
    have hzfr : z ∈ frontier Ω := frontier_closure_subset hz
    have hzcl : z ∈ closure Ω := frontier_subset_closure hzfr
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hzeq : z = (1 + t) • x := by rw [hzdef, add_smul, one_smul]
    have ht1 : 0 < 1 + t := by linarith
    -- `x = s • z + (1 - s) • 0` with `s = 1 / (1 + t)`
    set s := 1 / (1 + t) with hs
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s ≤ 1 := by rw [hs, div_le_one ht1]; linarith
    have hxz : s • z + (1 - s) • (0 : E n) = x := by
      rw [smul_zero, add_zero, hzeq, smul_smul, hs, one_div, inv_mul_cancel₀ ht1.ne', one_smul]
    have hconv := h.convexOn_closure.2 hzcl (subset_closure h.zero_mem) hs0
      (sub_nonneg.2 hs1) (by ring : s + (1 - s) = 1)
    rw [hxz, smul_eq_mul, smul_eq_mul, h.frontier_eq z hzfr, mul_zero, zero_add] at hconv
    -- `1 - s = t / (1 + t) ≥ dist(x, ∂Ω) / n`
    have hd : infDist x (frontier Ω) ≤ t * ‖x‖ := by
      refine (infDist_le_dist_of_mem hzfr).trans (le_of_eq ?_)
      rw [hzdef, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht0]
    have hzn : (1 + t) * ‖x‖ ≤ n := by
      have := h.norm_le_of_mem_closure hzcl
      rwa [hzeq, norm_smul, Real.norm_eq_abs, abs_of_pos ht1] at this
    have h1s : 1 - s = t / (1 + t) := by rw [hs]; field_simp; ring
    have key : infDist x (frontier Ω) / n ≤ 1 - s := by
      rw [h1s, div_le_div_iff₀ hn ht1]
      calc infDist x (frontier Ω) * (1 + t) ≤ t * ‖x‖ * (1 + t) :=
            mul_le_mul_of_nonneg_right hd ht1.le
        _ = t * ((1 + t) * ‖x‖) := by ring
        _ ≤ t * n := mul_le_mul_of_nonneg_left hzn ht0
    have hdn : 0 ≤ infDist x (frontier Ω) := infDist_nonneg
    calc u x ≤ (1 - s) * u 0 := hconv
      _ ≤ (1 - s) * (-sectM₁ n) := mul_le_mul_of_nonneg_left hu0 (by linarith)
      _ ≤ infDist x (frontier Ω) / n * (-sectM₁ n) :=
          mul_le_mul_of_nonpos_right key (by linarith)
      _ = -(sectM₁ n * infDist x (frontier Ω) / n) := by ring

/-- Lemma 4(d), upper bound: `u ≤ -dist(x, ∂Ω) / (4n)` in `Ω`. -/
theorem le_neg_infDist_div [NeZero n] (h : NearUnitSolution Ω u ε) {x : E n} (hx : x ∈ Ω) :
    u x ≤ -(infDist x (frontier Ω) / (4 * n)) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have h1 := h.le_neg_mul_infDist hx
  have hm := quarter_le_sectM₁ (Nat.one_le_iff_ne_zero.2 (NeZero.ne n))
  have hd : 0 ≤ infDist x (frontier Ω) := infDist_nonneg
  have : infDist x (frontier Ω) / (4 * n) ≤ sectM₁ n * infDist x (frontier Ω) / n := by
    rw [div_le_div_iff₀ (by positivity) hn]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ 4 * sectM₁ n - 1) hd) hn.le]
  linarith

/-- `u < 0` in `Ω`. -/
theorem neg [NeZero n] (h : NearUnitSolution Ω u ε) {x : E n} (hx : x ∈ Ω) : u x < 0 := by
  have h1 := h.le_neg_mul_infDist hx
  have hd := infDist_frontier_pos h.isOpen h.ne_univ hx
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have : 0 < sectM₁ n * infDist x (frontier Ω) / n := by
    have := sectM₁_pos n; positivity
  linarith

/-- Lemma 4(d), lower bound: `‖x‖² - n² ≤ u x` in `Ω`; in particular `-n² ≤ u`. -/
theorem norm_sq_sub_le [NeZero n] (h : NearUnitSolution Ω u ε) {x : E n} (hx : x ∈ Ω) :
    ‖x‖ ^ 2 - (n : ℝ) ^ 2 ≤ u x := by
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have hqc : ContDiff ℝ 2 (fun x : E n =>
      (2 : ℝ) / 2 * ‖x - 0‖ ^ 2 + ⟪(0 : E n), x⟫ + -(n : ℝ) ^ 2) :=
    contDiff_quadratic 2 (-(n : ℝ) ^ 2) 0 0
  have key := le_of_detHessianLE (u := u) h.isOpen h.isBounded h.cont
    hqc.continuous.continuousOn hqc.contDiffOn h.le
    (fun y _ v => by
      rw [hessian_quadratic]
      simp only [smul_apply, ContinuousLinearMap.id_apply,
        real_inner_smul_left]
      exact mul_nonneg (by norm_num) real_inner_self_nonneg)
    (fun y _ => by
      rw [det_hessian_quadratic]
      have : (2 : ℝ) ≤ 2 ^ n := by
        calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn1
      linarith [h.eps_le])
    (fun y hy => by
      rw [h.frontier_eq y hy]
      have := h.norm_le_of_mem_closure (frontier_subset_closure hy)
      have h0 : 0 ≤ ‖y‖ := norm_nonneg y
      simp only [sub_zero, inner_zero_left, add_zero]
      nlinarith)
    x hx
  simp only [sub_zero, inner_zero_left, add_zero] at key
  linarith

/-- Lemma 4(d), lower bound: `-m₂ = -n² ≤ u` on `closure Ω`. -/
theorem neg_sectM₂_le [NeZero n] (h : NearUnitSolution Ω u ε) {x : E n} (hx : x ∈ closure Ω) :
    -sectM₂ n ≤ u x := by
  unfold sectM₂
  by_cases hxΩ : x ∈ Ω
  · nlinarith [h.norm_sq_sub_le hxΩ, norm_nonneg x]
  · have hfr : x ∈ frontier Ω := ⟨hx, by rwa [h.isOpen.interior_eq]⟩
    rw [h.frontier_eq x hfr]
    have : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
    linarith

end NearUnitSolution

/-! ### Lemma N (a) -/

/-- **Lemma N (a)** (`w2p:lem:N.a`): if `(Ω, u)` satisfies `(H_ε)` (Definition 0.5: `n ≥ 2`,
`0 < ε ≤ 1/2`, `Ω` normalized, `u ∈ C(closure Ω)` convex, `u = 0` on `∂Ω`,
`1 - ε ≤ det D²u ≤ 1 + ε` in the viscosity sense), then `u` is strictly convex at every point of
`Ω` (`def:strict`) and `u ∈ C¹(Ω)`. Graph dependencies: `ext:1990:cor:2` (part (a), the public
`strictConvexAt_of_lt_convexEnvelope`), `ext:1990:cor:1` (the public
`existsUnique_isSupportingAt_of_strictConvexAt`), `ext:1990:lem:L` (`Γ(0) ≥ 0`), and `u < 0` in `Ω`
(the part of `w2p:lem:4.d` used, proved here directly). -/
theorem strictConvexAt_and_contDiffOn_of_nearUnit (hn : 2 ≤ n) {Ω : Set (E n)} {u : (E n) → ℝ}
    {ε : ℝ}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hB1 : ball 0 1 ⊆ Ω) (hBn : Ω ⊆ ball 0 n)
    (hu : ContinuousOn u (closure Ω)) (huc : ConvexOn ℝ Ω u) (hu0 : ∀ x ∈ frontier Ω, u x = 0)
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hGE : DetHessianGE Ω u (1 - ε))
    (hLE : DetHessianLE Ω u (1 + ε)) :
    (∀ x ∈ Ω, StrictConvexAt Ω u x) ∧ ContDiffOn ℝ 1 u Ω := by
  have : NeZero n := ⟨by omega⟩
  have h : NearUnitSolution Ω u ε := ⟨hΩo, hΩc, hB1, hBn, hu, huc, hu0, hε, hε2, hGE, hLE⟩
  have hstrict : ∀ x ∈ Ω, StrictConvexAt Ω u x := by
    intro x hx
    have henv : ((u x : ℝ) : EReal) < convexEnvelope Ω (fun _ => (0 : ℝ)) x := by
      have h0 := le_convexEnvelope_of_forall_le (Ω := Ω) (f := fun _ => (0 : ℝ)) (m := 0)
        (fun _ _ => le_rfl) x
      exact lt_of_lt_of_le (by exact_mod_cast h.neg hx) h0
    exact (Proofs.strictConvexAt_of_lt_convexEnvelope hΩo h.nonempty hΩc h.isBounded
      continuousOn_const hu huc h.lam_pos h.Lam_pos (by linarith) hGE hLE hu0 hx henv).1
  exact ⟨hstrict, ((Proofs.existsUnique_isSupportingAt_of_strictConvexAt hΩo h.nonempty hΩc huc
    h.lam_pos h.Lam_pos (by linarith) hGE hLE).2 hstrict).2⟩

theorem NearUnitSolution.lemN_a (hn : 2 ≤ n) {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ}
    (h : NearUnitSolution Ω u ε) : (∀ x ∈ Ω, StrictConvexAt Ω u x) ∧ ContDiffOn ℝ 1 u Ω :=
  MongeAmpere.strictConvexAt_and_contDiffOn_of_nearUnit hn h.isOpen h.convex h.ball_subset h.subset_ball h.cont h.convexOn h.frontier_eq
    h.eps_pos h.eps_le h.ge h.le

theorem NearUnitSolution.differentiableAt (hn : 2 ≤ n) {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ}
    (h : NearUnitSolution Ω u ε) {x : E n} (hx : x ∈ Ω) : DifferentiableAt ℝ u x :=
  ((h.lemN_a hn).2.differentiableOn one_ne_zero x hx).differentiableAt (h.isOpen.mem_nhds hx)

/-! ### Lemma N (b) -/

/-- The first claim of Lemma N (b): `u(y) ≤ -m₁/2` forces `dist(y, ∂Ω) > 2ρ₂` (1990 Lemma 1B
with `R = n`, `Λ = 3/2`). -/
theorem NearUnitSolution.two_mul_sectRho₂_lt [NeZero n] {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ}
    (h : NearUnitSolution Ω u ε) {y : E n} (hy : y ∈ Ω) (huy : u y ≤ -sectM₁ n / 2) :
    2 * sectRho₂ n < infDist y (frontier Ω) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  set β := betaN n with hβdef
  have hβ : 0 < β := betaN_pos n
  set C := holderBarrierConst n β with hCdef
  have hC : 0 < C := holderBarrierConst_pos n hβ (betaN_lt_one n)
  set K := C * (n : ℝ) ^ (2 - β) with hKdef
  have hK : 0 < K := by positivity
  set d := infDist y (frontier Ω) with hd
  have hd0 : 0 ≤ d := infDist_nonneg
  have key := neg_barrierConst_mul_rpow_le hn h.Lam_pos h.isOpen h.convex h.subset_ball h.cont
    h.le h.frontier_eq y hy
  -- `(1 + ε)^{1/n} ≤ 2`
  have hL : (1 + ε) ^ (1 / (n : ℝ)) ≤ 2 := by
    have h1 : (1 + ε) ^ (1 / (n : ℝ)) ≤ 1 + ε :=
      Real.rpow_le_self_of_one_le (by linarith [h.eps_pos])
        (by rw [div_le_one hn]; exact hn1)
    linarith [h.Lam_le]
  have hm := sectM₁_pos n
  -- `m₁ / (4 K) ≤ d^β`
  have hdβ : sectM₁ n / (4 * K) ≤ d ^ β := by
    have h2 : C * (n : ℝ) ^ (2 - β) * (1 + ε) ^ (1 / (n : ℝ)) * d ^ β ≤ 2 * K * d ^ β := by
      have := Real.rpow_nonneg hd0 β
      rw [hKdef]
      have hCn : 0 ≤ C * (n : ℝ) ^ (2 - β) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hL hCn]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  by_contra hlt
  push Not at hlt
  have hρ : 2 * sectRho₂ n ≤ 2 / 3 * (sectM₁ n / (4 * K)) ^ (1 / β) := by
    have := min_le_right (1 / 4 : ℝ) ((1 / 3) * (sectM₁ n / (4 * K)) ^ (1 / β))
    rw [sectRho₂, ← hβdef, ← hCdef]
    rw [show 4 * C * (n : ℝ) ^ (2 - β) = 4 * K by rw [hKdef]; ring]
    linarith
  have hdle : d ≤ 2 / 3 * (sectM₁ n / (4 * K)) ^ (1 / β) := hlt.trans hρ
  have hA : 0 < sectM₁ n / (4 * K) := by positivity
  have h3 : d ^ β ≤ (2 / 3 : ℝ) ^ β * (sectM₁ n / (4 * K)) := by
    have := Real.rpow_le_rpow hd0 hdle hβ.le
    rwa [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hA.le _), ← Real.rpow_mul hA.le,
      one_div_mul_cancel hβ.ne', Real.rpow_one] at this
  have h4 : (2 / 3 : ℝ) ^ β < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ
  nlinarith

/-- The facts of Lemma N (b) on the minimum point. -/
theorem NearUnitSolution.exists_min (hn : 2 ≤ n) {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ}
    (h : NearUnitSolution Ω u ε) :
    ∃ xs ∈ Ω, (∀ x ∈ closure Ω, u xs ≤ u x) ∧ (∀ x ∈ closure Ω, u x = u xs → x = xs) ∧
      -sectM₂ n ≤ u xs ∧ u xs ≤ -sectM₁ n ∧ 2 * sectRho₂ n < infDist xs (frontier Ω) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨xs, hxs, hmin⟩ := h.isCompact_closure.exists_isMinOn
    (h.nonempty.mono subset_closure) h.cont
  have hle0 : u xs ≤ -sectM₁ n := (hmin (subset_closure h.zero_mem)).trans h.le_neg_sectM₁_zero
  have hm := sectM₁_pos n
  have hxsΩ : xs ∈ Ω := h.mem_of_mem_closure_of_ne_zero hxs (by linarith)
  refine ⟨xs, hxsΩ, fun x hx => hmin hx, ?_, h.neg_sectM₂_le hxs, hle0,
    h.two_mul_sectRho₂_lt hxsΩ (by linarith)⟩
  intro x hx hux
  have hxΩ : x ∈ Ω := h.mem_of_mem_closure_of_ne_zero hx (by linarith)
  have hsupp : IsSupportingAt Ω u xs 0 := fun y hy => by
    simpa using hmin (subset_closure hy)
  have := (h.lemN_a hn).1 xs hxsΩ 0 hsupp
  have hmem : x ∈ {y ∈ Ω | u y = u xs + ⟪(0 : E n), y - xs⟫_ℝ} := ⟨hxΩ, by simpa using hux⟩
  rw [this] at hmem
  exact hmem

/-- **Lemma N (b)** (`w2p:lem:N.b`): let `(Ω, u)` satisfy `(H_ε)`. If `y ∈ Ω` and
`u(y) ≤ -m₁/2`, then `dist(y, ∂Ω) > 2ρ₂`. The minimum of `u` (over `closure Ω`) is attained at a
single point `x_*`, `-m₂ ≤ u(x_*) ≤ -m₁`, and `x_* ∈ Ω_{2ρ₂}`. The constants `m₁ = sectM₁ n`,
`m₂ = sectM₂ n`, `ρ₂ = sectRho₂ n` are universal. Graph dependencies: `ext:1990:lem:1B`,
`ext:1990:lem:2A` (on `B₁`, with the lower bound restricted to `B₁`, `w2p:lem:A.d`),
`w2p:lem:4.d` (`-m₂ ≤ u ≤ 0`, proved here directly), `w2p:lem:N.a` (uniqueness). -/
theorem exists_unique_minimum_of_nearUnit (hn : 2 ≤ n) {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hB1 : ball 0 1 ⊆ Ω) (hBn : Ω ⊆ ball 0 n)
    (hu : ContinuousOn u (closure Ω)) (huc : ConvexOn ℝ Ω u) (hu0 : ∀ x ∈ frontier Ω, u x = 0)
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hGE : DetHessianGE Ω u (1 - ε))
    (hLE : DetHessianLE Ω u (1 + ε)) :
    (∀ y ∈ Ω, u y ≤ -sectM₁ n / 2 → 2 * sectRho₂ n < infDist y (frontier Ω)) ∧
      ∃ xs ∈ Ω, (∀ x ∈ closure Ω, u xs ≤ u x) ∧ (∀ x ∈ closure Ω, u x = u xs → x = xs) ∧
        -sectM₂ n ≤ u xs ∧ u xs ≤ -sectM₁ n ∧ 2 * sectRho₂ n < infDist xs (frontier Ω) := by
  have : NeZero n := ⟨by omega⟩
  have h : NearUnitSolution Ω u ε := ⟨hΩo, hΩc, hB1, hBn, hu, huc, hu0, hε, hε2, hGE, hLE⟩
  exact ⟨fun y hy huy => h.two_mul_sectRho₂_lt hy huy, h.exists_min hn⟩

end MongeAmpere

end
