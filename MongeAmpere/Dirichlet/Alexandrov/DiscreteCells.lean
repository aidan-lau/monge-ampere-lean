/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Alexandrov.SharedSlopes
import MongeAmpere.Convex.ConvexGeometry
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Discrete Alexandrov solutions: cells and the envelope

For nodes `x : Fin N → U` and heights `h : Fin N → ℝ`, the envelope `alexEnvelope U x h` is the
supremum of the affine functions that are `≤ 0` on `U` and `≤ -h i` at `x i`. Its subgradient
image at `x j` is (up to shared slopes) the explicit closed cell
`alexCell U x h j = {p | ⟪p, z⟫ ≤ h j + ⟪p, x j⟫ on U, h i + ⟪p, x i⟫ ≤ h j + ⟪p, x j⟫}`,
and away from the nodes the envelope carries no Alexandrov mass.
-/

@[expose] public section

namespace MongeAmpere

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

variable {n N : ℕ} {U : Set (Space n)} {x : Fin N → Space n} {h : Fin N → ℝ}

/-- The Laguerre-type cell of slopes attached to the node `x j`. -/
def alexCell (U : Set (Space n)) (x : Fin N → Space n) (h : Fin N → ℝ) (j : Fin N) :
    Set (Space n) :=
  {p | (∀ z ∈ U, ⟪p, z⟫_ℝ ≤ h j + ⟪p, x j⟫_ℝ) ∧ ∀ i, h i + ⟪p, x i⟫_ℝ ≤ h j + ⟪p, x j⟫_ℝ}

/-- Affine functions `z ↦ ⟪p, z⟫ + c` below the discrete data. -/
def AlexAdmissible (U : Set (Space n)) (x : Fin N → Space n) (h : Fin N → ℝ)
    (pc : Space n × ℝ) : Prop :=
  (∀ z ∈ U, ⟪pc.1, z⟫_ℝ + pc.2 ≤ 0) ∧ ∀ i, ⟪pc.1, x i⟫_ℝ + pc.2 ≤ -h i

/-- The envelope of the admissible affine functions. -/
noncomputable def alexEnvelope (U : Set (Space n)) (x : Fin N → Space n) (h : Fin N → ℝ)
    (z : Space n) : ℝ :=
  ⨆ q : {pc : Space n × ℝ // AlexAdmissible U x h pc}, ⟪q.1.1, z⟫_ℝ + q.1.2

/-! ### Elementary geometric facts -/

theorem exists_pos_le_of_finite {ι : Type*} [Finite ι] (g : ι → ℝ) (hg : ∀ i, 0 < g i) :
    ∃ ε > 0, ∀ i, ε ≤ g i := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact ⟨1, one_pos, fun i ↦ isEmptyElim i⟩
  | inr _ =>
    obtain ⟨i₀, hi₀⟩ := Finite.exists_min g
    exact ⟨g i₀, hg i₀, hi₀⟩

/-- Testing the slope direction inside a ball. -/
theorem half_mul_norm_le_of_forall_inner_sub_le {y p : Space n} {r c : ℝ} (hr : 0 < r)
    (hball : ball y r ⊆ U) (hle : ∀ z ∈ U, ⟪p, z - y⟫_ℝ ≤ c) : r / 2 * ‖p‖ ≤ c := by
  by_cases hp : p = 0
  · have := hle y (hball (mem_ball_self hr))
    simp only [sub_self, inner_zero_right] at this
    simpa [hp] using this
  have hnorm : 0 < ‖p‖ := norm_pos_iff.mpr hp
  set z := y + (r / 2 / ‖p‖) • p
  have hz : z ∈ U := by
    apply hball
    rw [mem_ball, dist_eq_norm]
    simp only [z, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos (half_pos hr) hnorm), div_mul_cancel₀ _ hnorm.ne']
    linarith only [hr]
  have h1 := hle z hz
  simp only [z, add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
  have h2 : r / 2 / ‖p‖ * ‖p‖ ^ 2 = r / 2 * ‖p‖ := by field_simp
  linarith only [h1, h2]

theorem eq_zero_of_forall_inner_sub_nonpos (hU : IsOpen U) {y p : Space n} (hy : y ∈ U)
    (hle : ∀ z ∈ U, ⟪p, z - y⟫_ℝ ≤ 0) : p = 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU y hy
  have h := half_mul_norm_le_of_forall_inner_sub_le hr hball hle
  have : ‖p‖ ≤ 0 := by nlinarith only [h, hr, norm_nonneg p]
  exact norm_le_zero_iff.mp this

/-- Midpoint argument: an affine support at `x₀` which is `≥ 0` at a second point `y` of the
closure, for a convex function `≤ 0` on the closure, also supports at the midpoint. -/
theorem mem_multiSlopes_of_midpoint {f : Space n → ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    (hf : ConvexOn ℝ (closure U) f) (hf0 : ∀ z ∈ closure U, f z ≤ 0)
    {x₀ y p : Space n} (hx₀ : x₀ ∈ U) (hy : y ∈ closure U) (hne : y ≠ x₀)
    (hs : ∀ z ∈ U, f x₀ + ⟪p, z - x₀⟫_ℝ ≤ f z) (hy0 : 0 ≤ f x₀ + ⟪p, y - x₀⟫_ℝ) :
    p ∈ multiSlopes U f := by
  set z : Space n := (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • y
  have hzU : z ∈ U := by
    have := hUc.combo_interior_closure_mem_interior (by rwa [hU.interior_eq]) hy
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rwa [hU.interior_eq] at this
  have hzx : z - x₀ = (1 / 2 : ℝ) • (y - x₀) := by
    simp only [z, smul_sub]
    module
  have hzne : x₀ ≠ z := by
    intro heq
    have : (1 / 2 : ℝ) • (y - x₀) = 0 := by rw [← hzx, ← heq, sub_self]
    rw [smul_eq_zero] at this
    rcases this with h | h
    · norm_num at h
    · exact hne (sub_eq_zero.mp h)
  have hconv := hf.2 (subset_closure hx₀) hy (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hfy := hf0 y hy
  have hlow := hs z hzU
  rw [hzx, real_inner_smul_right] at hlow
  refine mem_multiSlopes_of_eq hx₀ hzU hzne hs ?_
  rw [hzx, real_inner_smul_right]
  linarith only [hconv, hfy, hlow, hy0]

/-! ### The envelope -/

section Envelope

variable (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U)

include hU_open hU_conv hU_bdd

omit hU_open hU_conv hU_bdd in
theorem alexAdmissible_nonempty : Nonempty {pc : Space n × ℝ // AlexAdmissible U x h pc} := by
  refine ⟨⟨(0, -∑ i, |h i|), fun z _ ↦ ?_, fun i ↦ ?_⟩⟩
  · simp only [inner_zero_left, zero_add, neg_nonpos]
    exact Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  · simp only [inner_zero_left, zero_add, neg_le_neg_iff]
    exact (le_abs_self _).trans
      (Finset.single_le_sum (fun i _ ↦ abs_nonneg (h i)) (Finset.mem_univ i))

omit hU_open hU_conv hU_bdd in
theorem admissible_le_zero_of_mem_closure {pc : Space n × ℝ} (hpc : AlexAdmissible U x h pc)
    {z : Space n} (hz : z ∈ closure U) : ⟪pc.1, z⟫_ℝ + pc.2 ≤ 0 := by
  have hcl : IsClosed {z : Space n | ⟪pc.1, z⟫_ℝ + pc.2 ≤ 0} :=
    isClosed_le ((continuous_const.inner continuous_id).add continuous_const) continuous_const
  exact hcl.closure_subset_iff.mpr (fun z hz ↦ hpc.1 z hz) hz

omit hU_open hU_conv hU_bdd in
theorem bddAbove_alexEnvelope {z : Space n} (hz : z ∈ closure U) :
    BddAbove (range fun q : {pc : Space n × ℝ // AlexAdmissible U x h pc} ↦
      ⟪q.1.1, z⟫_ℝ + q.1.2) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨q, rfl⟩
  exact admissible_le_zero_of_mem_closure q.2 hz

omit hU_open hU_conv hU_bdd in
theorem le_alexEnvelope {pc : Space n × ℝ} (hpc : AlexAdmissible U x h pc) {z : Space n}
    (hz : z ∈ closure U) : ⟪pc.1, z⟫_ℝ + pc.2 ≤ alexEnvelope U x h z :=
  le_ciSup (f := fun q : {pc : Space n × ℝ // AlexAdmissible U x h pc} ↦ ⟪q.1.1, z⟫_ℝ + q.1.2)
    (bddAbove_alexEnvelope hz) ⟨pc, hpc⟩

omit hU_open hU_conv hU_bdd in
theorem alexEnvelope_le {z : Space n} {B : ℝ}
    (hB : ∀ pc : Space n × ℝ, AlexAdmissible U x h pc → ⟪pc.1, z⟫_ℝ + pc.2 ≤ B) :
    alexEnvelope U x h z ≤ B := by
  have := alexAdmissible_nonempty (U := U) (x := x) (h := h)
  exact ciSup_le fun q ↦ hB q.1 q.2

omit hU_open hU_conv hU_bdd in
theorem alexEnvelope_nonpos {z : Space n} (hz : z ∈ closure U) : alexEnvelope U x h z ≤ 0 :=
  alexEnvelope_le fun _ hpc ↦ admissible_le_zero_of_mem_closure hpc hz

omit hU_open hU_conv hU_bdd in
theorem alexEnvelope_node_le (i : Fin N) : alexEnvelope U x h (x i) ≤ -h i :=
  alexEnvelope_le fun _ hpc ↦ hpc.2 i

omit hU_open hU_bdd in
theorem convexOn_closure_alexEnvelope : ConvexOn ℝ (closure U) (alexEnvelope U x h) := by
  refine ⟨hU_conv.closure, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
  refine alexEnvelope_le fun pc hpc ↦ ?_
  have h1 := le_alexEnvelope hpc hz₁
  have h2 := le_alexEnvelope hpc hz₂
  have heq : ⟪pc.1, a • z₁ + b • z₂⟫_ℝ + pc.2 =
      a * (⟪pc.1, z₁⟫_ℝ + pc.2) + b * (⟪pc.1, z₂⟫_ℝ + pc.2) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have : pc.2 = (a + b) * pc.2 := by rw [hab, one_mul]
    linarith only [this]
  rw [heq, smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

omit hU_open hU_bdd in
theorem convexOn_alexEnvelope : ConvexOn ℝ U (alexEnvelope U x h) :=
  (convexOn_closure_alexEnvelope hU_conv).subset subset_closure hU_conv

omit hU_bdd in
/-- At a frontier point some admissible affine function vanishes. -/
theorem exists_admissible_eq_zero (hxU : ∀ i, x i ∈ U) {y : Space n} (hy : y ∈ frontier U) :
    ∃ pc : Space n × ℝ, AlexAdmissible U x h pc ∧ ⟪pc.1, y⟫_ℝ + pc.2 = 0 := by
  have hyU : y ∉ U := by
    rw [hU_open.frontier_eq] at hy
    exact hy.2
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hU_conv hU_open hyU
  set ν : Space n := (InnerProductSpace.toDual ℝ (Space n)).symm f
  have hν (z : Space n) : ⟪ν, z⟫_ℝ = f z := InnerProductSpace.toDual_symm_apply
  have hg (i : Fin N) : 0 < f y - f (x i) := sub_pos.mpr (hf _ (hxU i))
  set t : ℝ := ∑ i, |h i| / (f y - f (x i))
  have ht : 0 ≤ t := Finset.sum_nonneg fun i _ ↦ div_nonneg (abs_nonneg _) (hg i).le
  refine ⟨(t • ν, -(t * f y)), ⟨fun z hz ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · simp only [real_inner_smul_left, hν]
    have := hf z hz
    nlinarith only [this, ht]
  · simp only [real_inner_smul_left, hν]
    have hti : |h i| / (f y - f (x i)) ≤ t :=
      Finset.single_le_sum (f := fun i ↦ |h i| / (f y - f (x i)))
        (fun i _ ↦ div_nonneg (abs_nonneg _) (hg i).le) (Finset.mem_univ i)
    have h1 : |h i| ≤ t * (f y - f (x i)) := by
      rwa [div_le_iff₀ (hg i)] at hti
    have h2 := le_abs_self (h i)
    nlinarith only [h1, h2]
  · simp only [real_inner_smul_left, hν]
    ring

omit hU_bdd in
theorem alexEnvelope_frontier (hxU : ∀ i, x i ∈ U) {y : Space n} (hy : y ∈ frontier U) :
    alexEnvelope U x h y = 0 := by
  obtain ⟨pc, hpc, hzero⟩ := exists_admissible_eq_zero hU_open hU_conv hxU hy
  exact le_antisymm (alexEnvelope_nonpos (frontier_subset_closure hy))
    (hzero ▸ le_alexEnvelope hpc (frontier_subset_closure hy))

omit hU_bdd in
theorem continuousOn_alexEnvelope (hxU : ∀ i, x i ∈ U) :
    ContinuousOn (alexEnvelope U x h) (closure U) := by
  intro y hy
  by_cases hyU : y ∈ U
  · exact (((convexOn_alexEnvelope hU_conv).continuousOn hU_open).continuousAt
      (hU_open.mem_nhds hyU)).continuousWithinAt
  have hfr : y ∈ frontier U := by
    rw [hU_open.frontier_eq]
    exact ⟨hy, hyU⟩
  obtain ⟨pc, hpc, hzero⟩ := exists_admissible_eq_zero hU_open hU_conv hxU hfr
  have hℓ : Continuous fun z : Space n ↦ ⟪pc.1, z⟫_ℝ + pc.2 :=
    (continuous_const.inner continuous_id).add continuous_const
  have hlim : Tendsto (fun z : Space n ↦ ⟪pc.1, z⟫_ℝ + pc.2) (𝓝[closure U] y) (𝓝 0) := by
    rw [← hzero]
    exact hℓ.continuousAt.continuousWithinAt
  change Tendsto _ _ _
  rw [alexEnvelope_frontier hU_open hU_conv hxU hfr]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact le_alexEnvelope hpc hz
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact alexEnvelope_nonpos hz

/-! ### Subgradients of the envelope -/

omit hU_open hU_conv hU_bdd in
/-- Every slope of the cell supports the envelope at its node. -/
theorem alexEnvelope_node_eq_and_support (hxU : ∀ i, x i ∈ U) {j : Fin N} {p : Space n}
    (hp : p ∈ alexCell U x h j) :
    alexEnvelope U x h (x j) = -h j ∧
      ∀ z ∈ U, alexEnvelope U x h (x j) + ⟪p, z - x j⟫_ℝ ≤ alexEnvelope U x h z := by
  have hadm : AlexAdmissible U x h (p, -h j - ⟪p, x j⟫_ℝ) := by
    refine ⟨fun z hz ↦ ?_, fun i ↦ ?_⟩
    · have := hp.1 z hz
      change ⟪p, z⟫_ℝ + (-h j - ⟪p, x j⟫_ℝ) ≤ 0
      linarith only [this]
    · have := hp.2 i
      change ⟪p, x i⟫_ℝ + (-h j - ⟪p, x j⟫_ℝ) ≤ -h i
      linarith only [this]
  have hnode : alexEnvelope U x h (x j) = -h j := by
    refine le_antisymm (alexEnvelope_node_le j) ?_
    have := le_alexEnvelope hadm (subset_closure (hxU j))
    change ⟪p, x j⟫_ℝ + (-h j - ⟪p, x j⟫_ℝ) ≤ _ at this
    linarith only [this]
  refine ⟨hnode, fun z hz ↦ ?_⟩
  have := le_alexEnvelope hadm (subset_closure hz)
  change ⟪p, z⟫_ℝ + (-h j - ⟪p, x j⟫_ℝ) ≤ _ at this
  rw [hnode, inner_sub_right]
  linarith only [this]

/-- A supporting slope of the envelope at a point of `U` is a cell slope supporting at a node,
or it is shared by two distinct points. -/
theorem support_alexEnvelope_cases [NeZero n] (hxU : ∀ i, x i ∈ U) {x₀ p : Space n}
    (hx₀ : x₀ ∈ U)
    (hs : ∀ z ∈ U, alexEnvelope U x h x₀ + ⟪p, z - x₀⟫_ℝ ≤ alexEnvelope U x h z) :
    (∃ j, p ∈ alexCell U x h j ∧
      ∀ z ∈ U, alexEnvelope U x h (x j) + ⟪p, z - x j⟫_ℝ ≤ alexEnvelope U x h z) ∨
      p ∈ multiSlopes U (alexEnvelope U x h) := by
  set u := alexEnvelope U x h
  set c := u x₀ - ⟪p, x₀⟫_ℝ
  have hval (z : Space n) : ⟪p, z⟫_ℝ + c = u x₀ + ⟪p, z - x₀⟫_ℝ := by
    simp only [c, inner_sub_right]
    ring
  have hadm : AlexAdmissible U x h (p, c) := by
    refine ⟨fun z hz ↦ ?_, fun i ↦ ?_⟩
    · change ⟪p, z⟫_ℝ + c ≤ 0
      rw [hval]
      exact (hs z hz).trans (alexEnvelope_nonpos (subset_closure hz))
    · change ⟪p, x i⟫_ℝ + c ≤ -h i
      rw [hval]
      exact (hs _ (hxU i)).trans (alexEnvelope_node_le i)
  by_cases htight : ∃ j, ⟪p, x j⟫_ℝ + c = -h j
  · obtain ⟨j, hj⟩ := htight
    left
    have hcell : p ∈ alexCell U x h j := by
      refine ⟨fun z hz ↦ ?_, fun i ↦ ?_⟩
      · have := hadm.1 z hz
        change ⟪p, z⟫_ℝ + c ≤ 0 at this
        linarith only [this, hj]
      · have := hadm.2 i
        change ⟪p, x i⟫_ℝ + c ≤ -h i at this
        linarith only [this, hj]
    exact ⟨j, hcell, (alexEnvelope_node_eq_and_support hxU hcell).2⟩
  right
  push Not at htight
  have hgap (i : Fin N) : 0 < -h i - (⟪p, x i⟫_ℝ + c) := by
    have := hadm.2 i
    change ⟪p, x i⟫_ℝ + c ≤ -h i at this
    have := htight i
    exact sub_pos.mpr (lt_of_le_of_ne (by assumption) (by assumption))
  obtain ⟨ε₁, hε₁, hε₁le⟩ := exists_pos_le_of_finite _ hgap
  have hcompact : IsCompact (closure U) := hU_bdd.isCompact_closure
  obtain ⟨y, hy, hymax⟩ := hcompact.exists_isMaxOn ⟨x₀, subset_closure hx₀⟩
    ((continuous_const.inner continuous_id).add continuous_const).continuousOn
    (f := fun z : Space n ↦ ⟪p, z⟫_ℝ + c)
  have hm : ⟪p, y⟫_ℝ + c = 0 := by
    refine le_antisymm (admissible_le_zero_of_mem_closure hadm hy) ?_
    by_contra hneg
    push Not at hneg
    set ε := min ε₁ (-(⟪p, y⟫_ℝ + c))
    have hε : 0 < ε := lt_min hε₁ (by linarith only [hneg])
    have hadm' : AlexAdmissible U x h (p, c + ε) := by
      refine ⟨fun z hz ↦ ?_, fun i ↦ ?_⟩
      · have h1 : ⟪p, z⟫_ℝ + c ≤ ⟪p, y⟫_ℝ + c := hymax (subset_closure hz)
        have h2 : ε ≤ -(⟪p, y⟫_ℝ + c) := min_le_right _ _
        change ⟪p, z⟫_ℝ + (c + ε) ≤ 0
        linarith only [h1, h2]
      · have h1 := hε₁le i
        have h2 : ε ≤ ε₁ := min_le_left _ _
        change ⟪p, x i⟫_ℝ + (c + ε) ≤ -h i
        linarith only [h1, h2]
    have := le_alexEnvelope hadm' (subset_closure hx₀)
    change ⟪p, x₀⟫_ℝ + (c + ε) ≤ u x₀ at this
    have h3 : ⟪p, x₀⟫_ℝ + c = u x₀ := by rw [hval, sub_self, inner_zero_right, add_zero]
    linarith only [this, h3, hε]
  -- find a frontier point where the affine function vanishes
  have hfr : ∃ y' ∈ frontier U, ⟪p, y'⟫_ℝ + c = 0 := by
    by_cases hyU : y ∈ U
    · have hp0 : p = 0 := by
        refine eq_zero_of_forall_inner_sub_nonpos hU_open hyU fun z hz ↦ ?_
        have h1 : ⟪p, z⟫_ℝ + c ≤ ⟪p, y⟫_ℝ + c := hymax (subset_closure hz)
        rw [inner_sub_right]
        linarith only [h1]
      have hne := MongeAmpere.frontier_nonempty_of_ne_univ
        (MongeAmpere.ne_univ_of_isBounded hU_bdd) hx₀
      obtain ⟨y', hy'⟩ := hne
      refine ⟨y', hy', ?_⟩
      rw [hp0, inner_zero_left] at hm ⊢
      exact hm
    · refine ⟨y, ?_, hm⟩
      rw [hU_open.frontier_eq]
      exact ⟨hy, hyU⟩
  obtain ⟨y', hy'fr, hy'0⟩ := hfr
  have hy'U : y' ∉ U := by
    rw [hU_open.frontier_eq] at hy'fr
    exact hy'fr.2
  refine mem_multiSlopes_of_midpoint hU_open hU_conv (convexOn_closure_alexEnvelope hU_conv)
    (fun z hz ↦ alexEnvelope_nonpos hz) hx₀ (frontier_subset_closure hy'fr)
    (fun h ↦ hy'U (h ▸ hx₀)) hs ?_
  rw [← hval, hy'0]

end Envelope

end MongeAmpere
