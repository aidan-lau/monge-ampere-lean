/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.W2p.ContactSet.Defs
import MongeAmpere.Convex.ConvexGeometry
import MongeAmpere.W2p.InnerParallelSet
import MongeAmpere.W2p.SectionLocalization

/-!
# The class `𝒩(δ, ε)` of solutions close to the paraboloid

Definition 4.2 (`w2p:def:N`) and display (Nballs) (`w2p:eq:Nballs`).

## Main results

* `IsNearParaboloid δ ε Ω u`: `(Ω, u) ∈ 𝒩(δ, ε)` (`w2p:def:N`).
* `isNearParaboloid_domain_inclusions`: `B_{√(2(1-δ))} ⊆ Ω ⊆ B_{√(2(1+δ))}`, `Ω` is normalized,
  `(Ω, u - 1)` satisfies `(H_ε)`, and `B_{3/4} ⊆ Ω_{1/5}` when `δ ≤ 1/64` (`w2p:eq:Nballs`).
-/

@[expose] public section

namespace MongeAmpere

open Set Metric
open scoped InnerProductSpace

variable {n : ℕ}

/-- **Definition 4.2** (`w2p:def:N`): for `0 < δ ≤ 1/4` and `0 < ε ≤ 1/2`, `(Ω, u) ∈ 𝒩(δ, ε)`
if `n ≥ 2`, `Ω ⊆ ℝⁿ` is a bounded convex domain (open, convex, bounded) containing `0`,
`u ∈ C(closure Ω)` is convex, `u = 1` on `∂Ω`, `1 - ε ≤ det D²u ≤ 1 + ε` in `Ω` in the viscosity
sense, and `|u - P| ≤ δ` on `closure Ω`, where `P(x) = |x|²/2`. (A convex open set containing `0`
is connected, so "domain" needs no separate clause; convexity of `u` on `Ω` is equivalent to
convexity on `closure Ω` for continuous `u`.) -/
def IsNearParaboloid (δ ε : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    Prop :=
  2 ≤ n ∧ 0 < δ ∧ δ ≤ 1 / 4 ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧ IsOpen Ω ∧ Convex ℝ Ω ∧
    Bornology.IsBounded Ω ∧ (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω ∧ ContinuousOn u (closure Ω) ∧
    ConvexOn ℝ Ω u ∧ (∀ x ∈ frontier Ω, u x = 1) ∧ DetHessianGE Ω u (1 - ε) ∧
    DetHessianLE Ω u (1 + ε) ∧ ∀ x ∈ closure Ω, |u x - ‖x‖ ^ 2 / 2| ≤ δ

/-- In `𝒩(δ, ε)`, `u ≤ 1` on `closure Ω` (convexity and `u = 1` on `∂Ω`). -/
theorem IsNearParaboloid.le_one {δ ε : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsNearParaboloid δ ε Ω u) : ∀ x ∈ closure Ω,
    u x ≤ 1 := by
  obtain ⟨hn, -, -, -, -, -, -, hb, -, hc, hcv, hfr, -⟩ := h
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    infer_instance
  have hcl := convexOn_closure_of_continuousOn hcv hc
  have hcv' : ConvexOn ℝ (closure Ω) (fun x => u x - 1) := hcl.sub (concaveOn_const 1 hcl.1)
  intro x hx
  have := convexOn_nonpos_of_frontier_nonpos hb.isCompact_closure hcv' (fun y hy => by
    rw [hfr y (frontier_closure_subset hy)]; simp) x hx
  linarith

/-- In `𝒩(δ, ε)`, `Ω ⊆ B_{√(2(1+δ))}`: `P ≤ u + δ ≤ 1 + δ` on the open set `Ω`. -/
theorem IsNearParaboloid.subset_ball {δ ε : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsNearParaboloid δ ε Ω u) :
    Ω ⊆ ball 0 (Real.sqrt (2 * (1 + δ))) := by
  have hle := h.le_one
  obtain ⟨-, hδ, -, -, -, hΩo, -, -, -, -, -, -, -, -, hP⟩ := h
  have key : ∀ y ∈ Ω, ‖y‖ ^ 2 ≤ 2 * (1 + δ) := fun y hy => by
    have h1 := hle y (subset_closure hy)
    have h2 := (abs_le.1 (hP y (subset_closure hy))).1
    linarith
  intro x hx
  rw [mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg _)]
  by_contra hcon
  push Not at hcon
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hcon
    linarith
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩo x hx
  set y := x + (r / 2 / ‖x‖) • x with hy
  have hyx : dist y x < r := by
    rw [hy, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), div_mul_cancel₀ _ hxn.ne']
    linarith
  have hyn : ‖y‖ = (1 + r / 2 / ‖x‖) * ‖x‖ := by
    rw [hy, show x + (r / 2 / ‖x‖) • x = (1 + r / 2 / ‖x‖) • x by module, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h1 := key y (hrΩ hyx)
  have h2 : ‖x‖ < ‖y‖ := by
    rw [hyn]
    have : 0 < r / 2 / ‖x‖ := by positivity
    nlinarith
  nlinarith [norm_nonneg x]

/-- In `𝒩(δ, ε)`, `B_{√(2(1-δ))} ⊆ Ω`: a point of `∂Ω` has `P ≥ u - δ = 1 - δ`. -/
theorem IsNearParaboloid.ball_subset {δ ε : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsNearParaboloid δ ε Ω u) :
    ball 0 (Real.sqrt (2 * (1 - δ))) ⊆ Ω := by
  obtain ⟨-, -, hδ4, -, -, hΩo, -, -, h0, -, -, hfr, -, -, hP⟩ := h
  have hdisj : Disjoint Ω (closure Ω)ᶜ := disjoint_compl_right.mono_right
    (compl_subset_compl.2 subset_closure)
  refine (convex_ball (0 : EuclideanSpace ℝ (Fin n)) _).isPreconnected.subset_left_of_subset_union
    hΩo isClosed_closure.isOpen_compl hdisj (fun y hy => ?_)
    ⟨0, mem_ball_self (Real.sqrt_pos.2 (by linarith)), h0⟩
  by_cases hyc : y ∈ closure Ω
  · left
    by_contra hyΩ
    have hyf : y ∈ frontier Ω := ⟨hyc, by rwa [hΩo.interior_eq]⟩
    have h1 := (abs_le.1 (hP y hyc)).2
    rw [hfr y hyf] at h1
    rw [mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg _)] at hy
    linarith
  · exact Or.inr hyc

/-- **Display (Nballs)** (`w2p:eq:Nballs`). If `(Ω, u) ∈ 𝒩(δ, ε)` then
`B_{√(2(1-δ))} ⊆ Ω ⊆ B_{√(2(1+δ))}`; in particular `Ω` is normalized (open, convex,
`B₁ ⊆ Ω ⊆ Bₙ`), `(Ω, u - 1)` satisfies `(H_ε)`, and `B_{3/4} ⊆ Ω_{1/5}` when `δ ≤ 1/64`.
Graph dependencies: `w2p:def:N`, `w2p:def:H`, `w2p:def:normalized`. -/
theorem isNearParaboloid_domain_inclusions {δ ε : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsNearParaboloid δ ε Ω u) :
    ball 0 (Real.sqrt (2 * (1 - δ))) ⊆ Ω ∧ Ω ⊆ ball 0 (Real.sqrt (2 * (1 + δ))) ∧
      (IsOpen Ω ∧ Convex ℝ Ω ∧ ball 0 1 ⊆ Ω ∧ Ω ⊆ ball 0 n) ∧
      IsNearUnitSolution ε Ω (fun x => u x - 1) ∧
      (δ ≤ 1 / 64 → ball 0 (3 / 4) ⊆ {x ∈ Ω | 1 / 5 < infDist x (frontier Ω)}) := by
  have hin := h.ball_subset
  have hout := h.subset_ball
  obtain ⟨hn, hδ, hδ4, hε, hε2, hΩo, hΩc, -, -, hc, hcv, hfr, hGE, hLE, -⟩ := h
  have hB1 : ball (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ Ω :=
    (ball_subset_ball (Real.le_sqrt_of_sq_le (by linarith))).trans hin
  have hBn : Ω ⊆ ball 0 n := by
    refine hout.trans (ball_subset_ball ?_)
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  refine ⟨hin, hout, ⟨hΩo, hΩc, hB1, hBn⟩, ⟨hn, hε, hε2, hΩo, hΩc, hB1, hBn,
    hc.sub continuousOn_const, hcv.sub (concaveOn_const 1 hΩc), fun x hx => by
      change u x - 1 = 0; rw [hfr x hx, sub_self], ?_, ?_⟩, fun hδ64 => ?_⟩
  · intro x₀ hx₀ φ hφ hmax
    exact detHessianGEFun_sub_affine (f := fun _ => 1 - ε) hGE 0 1 x₀ hx₀ φ hφ
      (by simpa only [inner_zero_left, zero_add] using hmax)
  · intro x₀ hx₀ φ hφ hcv hmin
    exact detHessianLEFun_sub_affine (f := fun _ => 1 + ε) hLE 0 1 x₀ hx₀ φ hφ hcv
      (by simpa only [inner_zero_left, zero_add] using hmin)
  · intro x hx
    have hx' : ‖x‖ < 3 / 4 := mem_ball_zero_iff.1 hx
    have h54 : (5 / 4 : ℝ) ≤ Real.sqrt (2 * (1 - δ)) := Real.le_sqrt_of_sq_le (by linarith)
    have hball : ball x (1 / 2) ⊆ Ω := by
      refine Subset.trans ?_ hin
      intro y hy
      rw [mem_ball_zero_iff]
      have := norm_le_insert' y x
      rw [← dist_eq_norm] at this
      have : dist y x < 1 / 2 := hy
      linarith [norm_le_insert' y x, dist_eq_norm y x]
    have hxΩ : x ∈ Ω := hball (mem_ball_self (by norm_num))
    have hne : (frontier Ω).Nonempty := by
      have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
        have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
        infer_instance
      exact MongeAmpere.frontier_nonempty_of_ne_univ
        (MongeAmpere.ne_univ_of_isBounded (isBounded_ball.subset hBn)) hxΩ
    exact ⟨hxΩ, lt_of_lt_of_le (by norm_num) (le_infDist_frontier_of_ball_subset hΩo hne hball)⟩

end MongeAmpere

end
