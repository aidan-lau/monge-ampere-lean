/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Geometry.UniformBoundaryGeometry
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Boundary charts and expansions from `UniformBoundaryGeometry`

Consequences of `UniformBoundaryGeometry α Ω μ M ν Q`
(`Boundary/Geometry/UniformBoundaryGeometry.lean`), all uniform over `x₀ ∈ ∂Ω`:

* position of `Ω` ([S] (3.1)): `inner_nonneg`, `inner_pos` (`Ω ⊆ {⟪x - x₀, ν⟫ > 0}`),
  `norm_sub_le` and `closure_subset_closedBall` (`Ω̄ ⊆ B̄_{1/μ}(x₀)`), `not_mem`;
* the normal is the only supporting direction: `eq_smul_normal_of_inner_nonneg`;
* graph of `∂Ω` over the tangent plane: `exists_frontier_on_normal_line` (for `x' ⊥ ν`,
  `‖x'‖ < μ`, the normal line `x₀ + x' + t ν`, `0 ≤ t ≤ μ`, meets `∂Ω` exactly once, at
  `t₀ ∈ [μ‖x'‖², ‖x'‖²/μ]`, and lies in `Ω` exactly for `t > t₀`);
* `C^{2,α}` expansions with the tangential part `v' = v - ⟪v, ν⟫ ν` ([S] (7.2), Thm 7.1
  hypotheses): `inner_le_sq` (`0 ≤ x_n ≤ C |x|²` on `∂Ω`), `abs_inner_sub_tangential_le`
  (`|x_n - q(x')| ≤ C |x|^{2+α}`), and for boundary data `φ ∈ C^{2,α}` near `Ω̄`
  `abs_trace_sub_le` (`|φ - φ(x₀) - Dφ(x₀) x' - p(x')| ≤ C |x|^{2+α}` on `∂Ω`, `p` quadratic);
* `exists_linearIsometryEquiv_apply_eq`: a rotation sending `ν x₀` to any unit vector (e.g.
  `e_n`), to pass to [S]'s coordinates.
-/

public section

open Set Metric
open scoped NNReal RealInnerProductSpace

namespace MongeAmpere.BoundaryGeometry

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- A linear isometry sending a vector to any other vector of the same norm (a reflection). -/
theorem exists_linearIsometryEquiv_apply_eq {u w : E d} (h : ‖u‖ = ‖w‖) :
    ∃ R : (E d) ≃ₗᵢ[ℝ] E d, R u = w :=
  ⟨Submodule.reflection (ℝ ∙ (u - w))ᗮ, Submodule.reflection_sub h⟩

namespace UniformBoundaryGeometry

variable {α : ℝ≥0} {Ω : Set (E d)} {μ M : ℝ} {ν : (E d) → E d}
  {Q : (E d) → (E d) →L[ℝ] (E d) →L[ℝ] ℝ} {x₀ : E d}

theorem not_mem (h : UniformBoundaryGeometry α Ω μ M ν Q) (hx₀ : x₀ ∈ frontier Ω) : x₀ ∉ Ω := by
  rw [h.isOpen.frontier_eq] at hx₀; exact hx₀.2

theorem inner_nonneg (h : UniformBoundaryGeometry α Ω μ M ν Q) (hx₀ : x₀ ∈ frontier Ω)
    {x : E d} (hx : x ∈ closure Ω) : 0 ≤ ⟪x - x₀, ν x₀⟫ :=
  le_trans (by have := h.μ_pos; positivity) (h.separation x₀ hx₀ x hx)

/-- `Ω` lies strictly on the inner side of the tangent plane at `x₀`. -/
theorem inner_pos (h : UniformBoundaryGeometry α Ω μ M ν Q) (hx₀ : x₀ ∈ frontier Ω) {x : E d}
    (hx : x ∈ Ω) : 0 < ⟪x - x₀, ν x₀⟫ := by
  have hne : x - x₀ ≠ 0 := sub_ne_zero.2 fun e => h.not_mem hx₀ (e ▸ hx)
  have := h.separation x₀ hx₀ x (subset_closure hx)
  have hpos : 0 < μ * ‖x - x₀‖ ^ 2 := mul_pos h.μ_pos (pow_pos (norm_pos_iff.2 hne) 2)
  linarith

/-- `Ω̄ ⊆ B̄_{1/μ}(x₀)`. -/
theorem norm_sub_le (h : UniformBoundaryGeometry α Ω μ M ν Q) (hx₀ : x₀ ∈ frontier Ω) {x : E d}
    (hx : x ∈ closure Ω) : ‖x - x₀‖ ≤ μ⁻¹ := by
  have h1 := h.separation x₀ hx₀ x hx
  have h2 : ⟪x - x₀, ν x₀⟫ ≤ ‖x - x₀‖ := by
    have := real_inner_le_norm (x - x₀) (ν x₀)
    rwa [h.norm_normal x₀ hx₀, mul_one] at this
  have hμ := h.μ_pos
  rcases eq_or_lt_of_le (norm_nonneg (x - x₀)) with h0 | h0
  · rw [← h0]; positivity
  have h3 : μ * ‖x - x₀‖ ≤ 1 := by
    have : μ * ‖x - x₀‖ * ‖x - x₀‖ ≤ 1 * ‖x - x₀‖ := by nlinarith
    exact le_of_mul_le_mul_right this h0
  rw [← one_div, le_div_iff₀ hμ, mul_comm]
  exact h3

theorem closure_subset_closedBall (h : UniformBoundaryGeometry α Ω μ M ν Q)
    (hx₀ : x₀ ∈ frontier Ω) : closure Ω ⊆ closedBall x₀ μ⁻¹ := fun x hx => by
  rw [mem_closedBall, dist_eq_norm]; exact h.norm_sub_le hx₀ hx

/-- The inner normal is the only supporting direction of `Ω` at `x₀`. -/
theorem eq_smul_normal_of_inner_nonneg (h : UniformBoundaryGeometry α Ω μ M ν Q)
    (hx₀ : x₀ ∈ frontier Ω) {w : E d} (hw : ∀ x ∈ Ω, 0 ≤ ⟪x - x₀, w⟫) : w = ‖w‖ • ν x₀ := by
  have hν := h.norm_normal x₀ hx₀
  have hμ := h.μ_pos
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  have hnw : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have key : ∀ s ∈ Ico (0 : ℝ) 1, s * ‖w‖ ≤ ⟪ν x₀, w⟫ := by
    intro s hs
    set y := x₀ + μ • ν x₀ - (s * μ / ‖w‖) • w with hy
    have hyΩ : y ∈ Ω := by
      apply h.ball_subset x₀ hx₀
      have e0 : y - (x₀ + μ • ν x₀) = -((s * μ / ‖w‖) • w) := by rw [hy]; abel
      rw [mem_ball, dist_eq_norm, e0, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by have := hs.1; positivity),
        div_mul_cancel₀ _ hnw.ne']
      nlinarith [hs.2]
    have h1 := hw y hyΩ
    have e : y - x₀ = μ • ν x₀ - (s * μ / ‖w‖) • w := by rw [hy]; abel
    rw [e, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at h1
    have e2 : s * μ / ‖w‖ * ‖w‖ ^ 2 = μ * (s * ‖w‖) := by field_simp
    rw [e2] at h1
    have : μ * (s * ‖w‖) ≤ μ * ⟪ν x₀, w⟫ := by linarith
    exact le_of_mul_le_mul_left this hμ
  have hge : ‖w‖ ≤ ⟪ν x₀, w⟫ := by
    by_contra hlt
    have hlt := not_le.1 hlt
    have h0 := key 0 ⟨le_rfl, one_pos⟩
    rw [zero_mul] at h0
    set a := ⟪ν x₀, w⟫
    have hs1 : (a / ‖w‖ + 1) / 2 < 1 := by
      rw [div_lt_one (by norm_num : (0 : ℝ) < 2)]
      have : a / ‖w‖ < 1 := (div_lt_one hnw).2 hlt
      linarith
    have hs0 : 0 ≤ (a / ‖w‖ + 1) / 2 := by positivity
    have := key _ ⟨hs0, hs1⟩
    have e : (a / ‖w‖ + 1) / 2 * ‖w‖ = (a + ‖w‖) / 2 := by field_simp
    rw [e] at this
    linarith
  have hle : ⟪ν x₀, w⟫ ≤ ‖w‖ := by
    have := real_inner_le_norm (ν x₀) w
    rwa [hν, one_mul] at this
  have heq : ⟪ν x₀, w⟫ = ‖ν x₀‖ * ‖w‖ := by rw [hν, one_mul]; linarith
  have := inner_eq_norm_mul_iff_real.1 heq
  rw [hν, one_smul] at this
  exact this.symm

/-- **Graph of `∂Ω` over the tangent plane.** For `x' ⊥ ν x₀` with `‖x'‖ < μ`, the normal line
`t ↦ x₀ + x' + t ν x₀`, `t ∈ [0, μ]`, meets `∂Ω` at a single `t₀ ∈ [μ ‖x'‖², ‖x'‖² / μ]`, lies in
`Ω` exactly for `t > t₀` and in `Ω̄` exactly for `t ≥ t₀`. -/
theorem exists_frontier_on_normal_line (h : UniformBoundaryGeometry α Ω μ M ν Q)
    (hx₀ : x₀ ∈ frontier Ω) {x' : E d} (horth : ⟪x', ν x₀⟫ = 0) (hx' : ‖x'‖ < μ) :
    ∃ t₀ : ℝ, μ * ‖x'‖ ^ 2 ≤ t₀ ∧ t₀ ≤ ‖x'‖ ^ 2 / μ ∧ x₀ + x' + t₀ • ν x₀ ∈ frontier Ω ∧
      (∀ t ∈ Icc (0 : ℝ) μ, x₀ + x' + t • ν x₀ ∈ Ω ↔ t₀ < t) ∧
      (∀ t ∈ Icc (0 : ℝ) μ, x₀ + x' + t • ν x₀ ∈ closure Ω ↔ t₀ ≤ t) := by
  have hμ := h.μ_pos
  have hν := h.norm_normal x₀ hx₀
  set p : ℝ → E d := fun t => x₀ + x' + t • ν x₀ with hp
  have hpx : ∀ t, p t - x₀ = x' + t • ν x₀ := fun t => by simp only [hp]; abel
  have hnorm2 : ∀ t, ‖x' + t • ν x₀‖ ^ 2 = ‖x'‖ ^ 2 + t ^ 2 := fun t => by
    rw [norm_add_sq_real, real_inner_smul_right, horth, norm_smul, Real.norm_eq_abs, hν,
      mul_one, sq_abs]
    ring
  have hinner : ∀ t, ⟪p t - x₀, ν x₀⟫ = t := fun t => by
    rw [hpx, inner_add_left, horth, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]; ring
  -- points of the line in the ball `B_μ(x₀ + μ ν)`
  have hball : ∀ t, ‖x'‖ ^ 2 + (t - μ) ^ 2 < μ ^ 2 → p t ∈ Ω := fun t ht => by
    apply h.ball_subset x₀ hx₀
    rw [mem_ball, dist_eq_norm]
    have e : p t - (x₀ + μ • ν x₀) = x' + (t - μ) • ν x₀ := by simp only [hp, sub_smul]; abel
    rw [e]
    have := hnorm2 (t - μ)
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hμ.le two_ne_zero).1 (by linarith)
  have hpμ : p μ ∈ Ω := hball μ (by nlinarith [norm_nonneg x'])
  -- separation along the line
  have hsep : ∀ t, p t ∈ closure Ω → μ * ‖x'‖ ^ 2 ≤ t := fun t ht => by
    have := h.separation x₀ hx₀ (p t) ht
    rw [hinner, hpx, hnorm2] at this
    nlinarith [sq_nonneg t]
  -- `p s` lies on the open segment between `p t` and `p u` for `t < s < u`
  have hseg : ∀ t s u, t < s → s < u → p s ∈ openSegment ℝ (p t) (p u) := by
    intro t s u hts hsu
    rw [openSegment_eq_image']
    refine ⟨(s - t) / (u - t), ⟨div_pos (by linarith) (by linarith),
      (div_lt_one (by linarith)).2 (by linarith)⟩, ?_⟩
    have e : p u - p t = (u - t) • ν x₀ := by simp only [hp, sub_smul]; abel
    simp only [e, smul_smul, div_mul_cancel₀ _ (sub_ne_zero.2 (by linarith : u ≠ t)).symm.symm]
    simp only [hp, sub_smul]; abel
  -- existence of a boundary point on the line
  obtain ⟨t₀, ht₀, hfr⟩ : ∃ t₀ ∈ Icc (0 : ℝ) μ, p t₀ ∈ frontier Ω := by
    rcases eq_or_ne x' 0 with h0 | h0
    · refine ⟨0, ⟨le_rfl, hμ.le⟩, ?_⟩
      simpa [hp, h0] using hx₀
    have hp0 : p 0 ∉ closure Ω := fun hc => by
      have := hsep 0 hc
      have : 0 < μ * ‖x'‖ ^ 2 := mul_pos hμ (pow_pos (norm_pos_iff.2 h0) 2)
      linarith
    set f : ℝ → ℝ := fun t => infDist (p t) Ωᶜ - infDist (p t) Ω with hf
    have hΩne : Ω.Nonempty := ⟨_, hpμ⟩
    have hΩcne : (Ωᶜ).Nonempty := ⟨p 0, fun hm => hp0 (subset_closure hm)⟩
    have hcont : Continuous f := by
      have hpc : Continuous p := by simp only [hp]; fun_prop
      exact ((continuous_infDist_pt _).comp hpc).sub ((continuous_infDist_pt _).comp hpc)
    have hf0 : f 0 < 0 := by
      simp only [hf]
      rw [infDist_zero_of_mem (fun hm => hp0 (subset_closure hm))]
      have := (infDist_pos_iff_notMem_closure hΩne).1 hp0
      linarith
    have hfμ : 0 < f μ := by
      simp only [hf]
      rw [infDist_zero_of_mem hpμ]
      have : p μ ∉ closure Ωᶜ := by
        rw [h.isOpen.isClosed_compl.closure_eq]; exact fun hm => hm hpμ
      have := (infDist_pos_iff_notMem_closure hΩcne).1 this
      linarith
    obtain ⟨t₀, ht₀, hft₀⟩ := intermediate_value_Icc hμ.le hcont.continuousOn
      ⟨hf0.le, hfμ.le⟩
    refine ⟨t₀, ht₀, ?_⟩
    rw [h.isOpen.frontier_eq]
    by_cases hin : p t₀ ∈ Ω
    · exfalso
      have : p t₀ ∉ closure Ωᶜ := by
        rw [h.isOpen.isClosed_compl.closure_eq]; exact fun hm => hm hin
      have := (infDist_pos_iff_notMem_closure hΩcne).1 this
      simp only [hf, infDist_zero_of_mem hin] at hft₀
      linarith
    · refine ⟨?_, hin⟩
      by_contra hc
      have := (infDist_pos_iff_notMem_closure hΩne).1 hc
      simp only [hf, infDist_zero_of_mem (show p t₀ ∈ Ωᶜ from hin)] at hft₀
      linarith
  have hnotin : p t₀ ∉ Ω := h.not_mem hfr
  have ht₀μ : t₀ < μ := lt_of_le_of_ne ht₀.2 fun e => hnotin (e ▸ hpμ)
  have hconv := h.convex
  -- characterization of `Ω` on the line
  have hiff : ∀ t ∈ Icc (0 : ℝ) μ, p t ∈ Ω ↔ t₀ < t := by
    intro t ht
    constructor
    · intro hin
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.1 hle) with e | hlt
      · exact hnotin (e ▸ hin)
      · exact hnotin (hconv.openSegment_subset hin hpμ (hseg t t₀ μ hlt ht₀μ))
    · intro hlt
      rcases eq_or_lt_of_le ht.2 with e | htμ
      · exact e ▸ hpμ
      · have := hconv.openSegment_closure_interior_subset_interior
          (frontier_subset_closure hfr) (by rwa [h.isOpen.interior_eq])
          (hseg t₀ t μ hlt htμ)
        rwa [h.isOpen.interior_eq] at this
  have hiffc : ∀ t ∈ Icc (0 : ℝ) μ, p t ∈ closure Ω ↔ t₀ ≤ t := by
    intro t ht
    constructor
    · intro hc
      by_contra hlt
      have hlt := not_le.1 hlt
      have := hconv.openSegment_closure_interior_subset_interior hc
        (by rwa [h.isOpen.interior_eq]) (hseg t t₀ μ hlt ht₀μ)
      rw [h.isOpen.interior_eq] at this
      exact hnotin this
    · intro hle
      rcases eq_or_lt_of_le hle with e | hlt
      · exact e ▸ frontier_subset_closure hfr
      · exact subset_closure ((hiff t ht).2 hlt)
  refine ⟨t₀, hsep t₀ (frontier_subset_closure hfr), ?_, hfr, hiff, hiffc⟩
  -- upper bound `t₀ ≤ ‖x'‖² / μ`
  rcases eq_or_ne x' 0 with h0 | h0
  · have := ht₀.1
    by_contra hgt
    have hgt := not_le.1 hgt
    simp only [h0, norm_zero] at hgt
    -- `p (t₀ / 2) ∈ Ω` by the interior ball, contradicting `hiff`
    have hb : p (t₀ / 2) ∈ Ω := hball _ (by
      simp only [h0, norm_zero]
      have : 0 < t₀ := by linarith [show (0 : ℝ) ^ 2 / μ = 0 by simp]
      nlinarith)
    have := (hiff (t₀ / 2) ⟨by linarith, by linarith⟩).1 hb
    linarith
  · have hx'pos : 0 < ‖x'‖ := norm_pos_iff.2 h0
    set t₁ := ‖x'‖ ^ 2 / μ with ht₁
    have ht₁μ : t₁ < μ := by
      rw [ht₁, div_lt_iff₀ hμ]; nlinarith
    have hb : p t₁ ∈ Ω := hball t₁ (by
      have e : t₁ * μ = ‖x'‖ ^ 2 := div_mul_cancel₀ _ hμ.ne'
      have h1 : ‖x'‖ ^ 2 < μ ^ 2 := pow_lt_pow_left₀ hx' (norm_nonneg _) two_ne_zero
      have h2 : 0 < t₁ := by positivity
      nlinarith)
    exact ((hiff t₁ ⟨by positivity, ht₁μ.le⟩).1 hb).le

end UniformBoundaryGeometry

end MongeAmpere.BoundaryGeometry

end
