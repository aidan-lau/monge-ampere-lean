/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.C1Alpha.SectionConeGeometry
import MongeAmpere.C1Alpha.ConeLimit
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uniform improvement of normalized section cones
-/

public section

namespace MongeAmpere

open Filter Set Metric
open scoped Topology InnerProductSpace

private structure NormalizedRay (n : ℕ) (A : ℝ) where
  S : Set (Space n)
  u : Space n → ℝ
  x : Space n
  e : Space n
  isOpen : IsOpen S
  convex : Convex ℝ S
  ball_subset : ball 0 1 ⊆ S
  subset_ball : S ⊆ ball 0 (n : ℝ)
  convexOn : ConvexOn ℝ (closure S) u
  continuousOn : ContinuousOn u (closure S)
  frontier_one : Set.EqOn u (fun _ ↦ 1) (frontier S)
  center_mem : x ∈ S
  center_zero : u x = 0
  nonneg : ∀ y ∈ closure S, 0 ≤ u y
  doubling : HasSectionDoubling S u A
  unit : ‖e‖ = 1

variable {n : ℕ} {A : ℝ}

private theorem NormalizedRay.direction_ne_zero (P : NormalizedRay n A) : P.e ≠ 0 := by
  intro he
  have hh := P.unit
  rw [he, norm_zero] at hh
  exact zero_ne_one hh

private noncomputable def NormalizedRay.full (P : NormalizedRay n A) : ℝ :=
  sectionCone P.S P.u P.x 1 P.e

private noncomputable def NormalizedRay.half (P : NormalizedRay n A) : ℝ :=
  sectionCone P.S P.u P.x (1 / 2) P.e

private noncomputable def NormalizedRay.radius (P : NormalizedRay n A) : ℝ := P.full⁻¹

private noncomputable def NormalizedRay.halfRadius (P : NormalizedRay n A) : ℝ :=
  (1 / 2 : ℝ) / P.half

private noncomputable def NormalizedRay.ratio (P : NormalizedRay n A) : ℝ := P.half / P.full

private theorem NormalizedRay.full_pos (P : NormalizedRay n A) : 0 < P.full :=
  sectionCone_pos zero_lt_one P.isOpen P.subset_ball P.continuousOn P.center_mem P.center_zero
    P.direction_ne_zero

private theorem NormalizedRay.half_pos (P : NormalizedRay n A) : 0 < P.half :=
  sectionCone_pos (by norm_num) P.isOpen P.subset_ball P.continuousOn P.center_mem P.center_zero
    P.direction_ne_zero

private theorem NormalizedRay.ratio_le_one (P : NormalizedRay n A) : P.ratio ≤ 1 := by
  exact (div_le_one₀ P.full_pos).mpr
    (sectionCone_le_full (by norm_num) (by norm_num) P.isOpen P.convex P.subset_ball
      P.convexOn P.frontier_one P.center_mem P.center_zero P.e)

private theorem NormalizedRay.closed (P : NormalizedRay n A) :
    closure P.S ⊆ closedBall 0 (n : ℝ) :=
  closure_minimal (P.subset_ball.trans ball_subset_closedBall) isClosed_closedBall

private theorem NormalizedRay.isCompact_closure (P : NormalizedRay n A) :
    IsCompact (closure P.S) :=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure P.closed

private theorem NormalizedRay.value_range (P : NormalizedRay n A) (y : Space n) (hy : y ∈ P.S) :
    P.u y ∈ Icc (0 : ℝ) 1 :=
  ⟨P.nonneg y (subset_closure hy),
    (normalized_value_lt_one P.isOpen P.convex P.subset_ball P.convexOn P.frontier_one
      P.center_mem P.center_zero y hy).le⟩

private theorem NormalizedRay.full_eq_gauge (P : NormalizedRay n A) :
    P.full = gauge ((fun y ↦ y - P.x) '' P.S) P.e :=
  sectionCone_one_eq_gauge P.isOpen P.convex P.subset_ball P.convexOn P.frontier_one
    P.center_mem P.center_zero P.e

private theorem NormalizedRay.frontier_endpoint (P : NormalizedRay n A) :
    P.x + P.radius • P.e ∈ frontier P.S := by
  unfold NormalizedRay.radius
  rw [P.full_eq_gauge]
  exact ray_endpoint_mem_frontier P.isOpen P.convex P.subset_ball P.center_mem
    P.direction_ne_zero

private theorem NormalizedRay.half_endpoint (P : NormalizedRay n A) :
    P.x + P.halfRadius • P.e ∈ P.S ∧ P.u (P.x + P.halfRadius • P.e) = 1 / 2 :=
  lower_section_ray_endpoint (by norm_num) (by norm_num) P.isOpen P.convex P.subset_ball
    P.convexOn P.continuousOn P.frontier_one P.center_mem P.center_zero P.direction_ne_zero

private theorem NormalizedRay.dist_endpoint (P : NormalizedRay n A) :
    dist (P.x + P.radius • P.e) P.x = P.radius := by
  have hr : 0 < P.radius := inv_pos.mpr P.full_pos
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, P.unit, mul_one]

private theorem NormalizedRay.radius_bounds (P : NormalizedRay n A) {ρ : ℝ}
    (hball : ball P.x ρ ⊆ P.S) : P.radius ∈ Icc ρ (2 * (n : ℝ)) := by
  have hy := P.frontier_endpoint
  have hx : P.x + P.radius • P.e ∉ P.S := by
    intro hx
    exact hy.2 (P.isOpen.interior_eq.symm ▸ hx)
  refine ⟨?_, ?_⟩
  · by_contra hn
    apply hx
    apply hball
    rw [mem_ball, P.dist_endpoint]
    exact lt_of_not_ge hn
  · have h₁ : dist (P.x + P.radius • P.e) 0 ≤ (n : ℝ) :=
      P.closed (frontier_subset_closure hy)
    have h₂ : dist P.x 0 < (n : ℝ) := P.subset_ball P.center_mem
    have hh := dist_triangle (P.x + P.radius • P.e) 0 P.x
    rw [P.dist_endpoint, dist_comm (0 : Space n) P.x] at hh
    linarith

private theorem NormalizedRay.chord_bound (P : NormalizedRay n A) (t : ℝ)
    (ht : t ∈ Icc 0 P.radius) : P.u (P.x + t • P.e) ≤ t / P.radius := by
  have hr : 0 < P.radius := inv_pos.mpr P.full_pos
  have hbound := normalized_ray_chord_bound P.isOpen P.convex P.subset_ball P.convexOn
    P.frontier_one P.center_mem P.center_zero P.direction_ne_zero
    (div_nonneg ht.1 hr.le) ((div_le_one₀ hr).mpr ht.2)
  have heq : (gauge ((fun y ↦ y - P.x) '' P.S) P.e)⁻¹ = P.radius :=
    congrArg Inv.inv P.full_eq_gauge.symm
  rwa [heq, div_mul_cancel₀ _ hr.ne'] at hbound

private theorem NormalizedRay.halfRadius_eq (P : NormalizedRay n A) :
    P.halfRadius = P.radius / (2 * P.ratio) := by
  have hhalf := P.half_pos.ne'
  have hfull := P.full_pos.ne'
  unfold NormalizedRay.halfRadius NormalizedRay.radius NormalizedRay.ratio
  field_simp

private theorem normalizing_direction (w : Space n) (hw : w ≠ 0) :
    ∃ e : Space n, ‖e‖ = 1 ∧ w = ‖w‖ • e := by
  have h := norm_pos_iff.mpr hw
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h.le), inv_mul_cancel₀ h.ne']
  · rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]

/-- A uniform weak bound on the ratios leaves room to choose a strict
improvement factor in the normalized section statement. -/
private theorem improve_factor_of_ratio_bound
    (h : ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ P : NormalizedRay n A, P.ratio ≤ b) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
      ∀ (S : Set (Space n)) (u : Space n → ℝ) (x₀ : Space n),
        IsOpen S → Convex ℝ S → ball 0 1 ⊆ S → S ⊆ ball 0 (n : ℝ) →
        ConvexOn ℝ (closure S) u → ContinuousOn u (closure S) →
        Set.EqOn u (fun _ ↦ 1) (frontier S) →
        x₀ ∈ S → u x₀ = 0 → (∀ x ∈ closure S, 0 ≤ u x) →
        HasSectionDoubling S u A →
        ∀ w, sectionCone S u x₀ (1 / 2) w ≤ γ * sectionCone S u x₀ 1 w ∧
          (w ≠ 0 → sectionCone S u x₀ (1 / 2) w < γ * sectionCone S u x₀ 1 w) := by
  obtain ⟨b, hb, hb₁, hweak⟩ := h
  let γ := (1 + b) / 2
  have hγ : b < γ := by dsimp [γ]; linarith
  refine ⟨γ, hb.trans hγ, by dsimp [γ]; linarith, ?_⟩
  intro S u x₀ hS hSc hIn hOut hu hcont hfront hx₀ hu₀ hnon hP w
  by_cases hw : w = 0
  · subst w
    simp
  obtain ⟨e, he, hwEq⟩ := normalizing_direction w hw
  let P : NormalizedRay n A :=
    ⟨S, u, x₀, e, hS, hSc, hIn, hOut, hu, hcont, hfront, hx₀, hu₀, hnon, hP, he⟩
  have hp : P.half < γ * P.full := (div_lt_iff₀ P.full_pos).mp ((hweak P).trans_lt hγ)
  have hp' : sectionCone S u x₀ (1 / 2) e < γ * sectionCone S u x₀ 1 e := hp
  have hm := mul_lt_mul_of_pos_left hp' (norm_pos_iff.mpr hw)
  have heq : sectionCone S u x₀ (1 / 2) w < γ * sectionCone S u x₀ 1 w := by
    conv_lhs => rw [hwEq]
    conv_rhs => rw [hwEq]
    rw [sectionCone_smul_of_nonneg (norm_nonneg w),
      sectionCone_smul_of_nonneg (norm_nonneg w), mul_left_comm γ]
    exact hm
  exact ⟨heq.le, fun _ ↦ heq⟩

/-- The ratios of the half-height cone to the full cone in unit directions
are uniformly bounded away from one (`srp:lem:2`, compactness argument). -/
private theorem exists_ratio_bound [NeZero n] (hA : 1 ≤ A) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ P : NormalizedRay n A, P.ratio ≤ b := by
  by_contra hcon
  push Not at hcon
  obtain ⟨C, hC, hbound⟩ := normalized_boundary_estimate (n := n) (R := (n : ℝ)) hA
  let ρ : ℝ := ((1 / 2 : ℝ) / C) ^ n
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hmargin (P : NormalizedRay n A) (z : Space n) (hz : z ∈ P.S) (hval : P.u z ≤ 1 / 2) :
      ball z ρ ⊆ P.S :=
    ball_subset_of_normalized_boundary_estimate hC
      (hbound P.S P.u P.x P.isOpen P.convex P.ball_subset P.subset_ball P.convexOn
        P.continuousOn P.frontier_one P.center_mem P.center_zero P.nonneg P.doubling) hz hval
  let b : ℕ → ℝ := fun j ↦ 1 - 1 / ((j : ℝ) + 1) / 2
  have hb₀ (j : ℕ) : 0 < b j := by
    have h : 1 / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    dsimp only [b]
    linarith
  have hb₁ (j : ℕ) : b j < 1 := by
    have h : 0 < 1 / ((j : ℝ) + 1) := by positivity
    dsimp only [b]
    linarith
  choose P hP using fun j ↦ hcon (b j) (hb₀ j) (hb₁ j)
  have hblim : Tendsto b atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2)
    rw [zero_div, sub_zero] at h
    exact h
  have hratio : Tendsto (fun j ↦ (P j).ratio) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hblim tendsto_const_nhds
      (fun j ↦ (hP j).le) (fun j ↦ (P j).ratio_le_one)
  have hcenter (j : ℕ) : ball (P j).x ρ ⊆ (P j).S :=
    hmargin (P j) _ (P j).center_mem (by rw [(P j).center_zero]; norm_num)
  have hradius (j : ℕ) : 0 < (P j).radius := hρ.trans_le ((P j).radius_bounds (hcenter j)).1
  have hquot : Tendsto (fun j ↦ (P j).halfRadius / (P j).radius) atTop (𝓝 (1 / 2)) := by
    have h := (hratio.const_mul 2).inv₀ (by norm_num)
    have hval : (2 * (1 : ℝ))⁻¹ = 1 / 2 := by norm_num
    rw [hval] at h
    refine h.congr fun j ↦ ?_
    rw [(P j).halfRadius_eq, div_right_comm, div_self (hradius j).ne', one_div]
  exact MongeAmpere.cone_sequence_absurd (A := A)
    (S := fun j ↦ (P j).S) (useq := fun j ↦ (P j).u) (xseq := fun j ↦ (P j).x)
    (eseq := fun j ↦ (P j).e) (Rseq := fun j ↦ (P j).radius)
    (rseq := fun j ↦ (P j).halfRadius)
    (fun j ↦ (P j).isOpen) (fun j ↦ (P j).convex) (fun j ↦ (P j).ball_subset)
    (fun j ↦ (P j).subset_ball)
    (fun j ↦ (P j).convexOn.subset subset_closure (P j).convex)
    (fun j ↦ (P j).doubling) (fun j ↦ (P j).value_range) hρ (fun j ↦ hmargin (P j))
    (fun j ↦ (P j).unit) (fun j ↦ (P j).radius_bounds (hcenter j)) hquot
    (fun j ↦ ⟨(P j).center_mem, (P j).center_zero⟩)
    (fun j ↦ frontier_subset_closure (P j).frontier_endpoint)
    (fun j ↦ (P j).half_endpoint) (fun j ↦ (P j).chord_bound)

/-- Lemma 2 (`srp:lem:2`): the half-height section
cone is a uniform strict contraction of the full-height cone. -/
theorem Proofs.exists_sectionCone_half_le_mul {n : ℕ} [NeZero n] {A : ℝ} (hA : 1 ≤ A) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
      ∀ (S : Set (Space n)) (u : Space n → ℝ) (x₀ : Space n),
        IsOpen S → Convex ℝ S → Metric.ball 0 1 ⊆ S → S ⊆ Metric.ball 0 (n : ℝ) →
        ConvexOn ℝ (closure S) u → ContinuousOn u (closure S) →
        Set.EqOn u (fun _ ↦ 1) (frontier S) →
        x₀ ∈ S → u x₀ = 0 → (∀ x ∈ closure S, 0 ≤ u x) →
        HasSectionDoubling S u A →
        ∀ w, sectionCone S u x₀ (1 / 2) w ≤ γ * sectionCone S u x₀ 1 w ∧
          (w ≠ 0 → sectionCone S u x₀ (1 / 2) w < γ * sectionCone S u x₀ 1 w) :=
  improve_factor_of_ratio_bound (exists_ratio_bound hA)

end MongeAmpere
