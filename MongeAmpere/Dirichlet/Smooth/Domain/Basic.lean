/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorW2p.IsSmoothUniformlyConvexDomain
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.Compact

/-!
# Basic facts on smooth uniformly convex domains (for (F7))

Elementary consequences of the public definition `MongeAmpere.IsSmoothUniformlyConvexDomain` used in
the continuity method for (F7) (`w2p:F:cns`):

* `IsSmoothUniformlyConvexDomain.isCompact_closure`, `.isCompact_frontier`;
* `IsSmoothUniformlyConvexDomain.exists_uniform_definingFunction`: a defining function `r` with
  `r ≤ 0` on `closure U`, `r = 0` on `∂U`, and *uniform* constants `c > 0` with `|∇r| ≥ c` on
  `∂U` and `D²r(x)[v, v] ≥ c |v|²` for tangent `v` at `x ∈ ∂U`.
-/

public section

namespace MongeAmpere

open Set Filter Topology
open scoped InnerProductSpace ContDiff

variable {n : ℕ}

/-- A function that is `C^∞` at `x` has continuous gradient and continuous derivative of the
gradient at `x`. -/
theorem continuousAt_gradient_and_fderiv_gradient_of_contDiffAt
    {r : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : ContDiffAt ℝ ∞ r x) :
    ContinuousAt (gradient r) x ∧ ContinuousAt (fun y => fderiv ℝ (gradient r) y) x := by
  let e : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
  have h3 : ContDiffAt ℝ 3 r x := h.of_le (WithTop.coe_le_coe.2 le_top)
  have hf : ContDiffAt ℝ 2 (fderiv ℝ r) x := h3.fderiv_right (m := 2) (by norm_num)
  have hg : ContDiffAt ℝ 2 (gradient r) x := by
    have : gradient r = fun y => e (fderiv ℝ r y) := rfl
    rw [this]
    exact e.contDiff.contDiffAt.comp x hf
  exact ⟨hg.continuousAt, (hg.fderiv_right (m := 1) (by norm_num)).continuousAt⟩

namespace IsSmoothUniformlyConvexDomain

variable {U : Set (EuclideanSpace ℝ (Fin n))}

theorem isCompact_closure (hU : MongeAmpere.IsSmoothUniformlyConvexDomain U) :
    IsCompact (closure U) :=
  Bornology.IsBounded.isCompact_closure hU.2.2.1

theorem isCompact_frontier (hU : MongeAmpere.IsSmoothUniformlyConvexDomain U) :
    IsCompact (frontier U) :=
  (isCompact_closure hU).of_isClosed_subset isClosed_frontier frontier_subset_closure

/-- **Uniform defining function.** A smooth uniformly convex domain has a defining function `r`,
`C^∞` on an open `O ⊇ closure U`, with `U = {r < 0} ∩ O`, `r ≤ 0` on `closure U`, `r = 0` on
`∂U`, and a uniform constant `c > 0` such that `|∇r| ≥ c` on `∂U` and `D²r(x)[v,v] ≥ c |v|²`
for every `x ∈ ∂U` and every `v ⊥ ∇r(x)`. -/
theorem exists_uniform_definingFunction
    (hU : MongeAmpere.IsSmoothUniformlyConvexDomain U) :
    ∃ (O : Set (EuclideanSpace ℝ (Fin n))) (r : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen O ∧ closure U ⊆ O ∧ ContDiffOn ℝ ∞ r O ∧
      U = {x ∈ O | r x < 0} ∧ (∀ x ∈ closure U, r x ≤ 0) ∧ (∀ x ∈ frontier U, r x = 0) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ x ∈ frontier U, c ≤ ‖gradient r x‖ ∧
        ∀ v : EuclideanSpace ℝ (Fin n), ⟪gradient r x, v⟫_ℝ = 0 →
          c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient r) x v, v⟫_ℝ := by
  have hcomp : IsCompact (frontier U) := isCompact_frontier hU
  obtain ⟨hUo, -, -, -, O, r, hO, hUO, hr, hUr, hgeo⟩ := hU
  have hrat : ∀ x ∈ O, ContDiffAt ℝ ∞ r x := fun x hx => hr.contDiffAt (hO.mem_nhds hx)
  have hfO : frontier U ⊆ O := frontier_subset_closure.trans hUO
  -- `r ≤ 0` on the closure
  have hle : ∀ x ∈ closure U, r x ≤ 0 := by
    intro x hx
    by_contra hpos
    rw [not_le] at hpos
    have hev : ∀ᶠ y in 𝓝 x, 0 < r y :=
      (hrat x (hUO hx)).continuousAt.eventually (lt_mem_nhds hpos)
    obtain ⟨y, hy, hyU⟩ := mem_closure_iff_nhds.1 hx _ hev
    rw [hUr] at hyU
    exact absurd hyU.2 (not_lt.2 hy.le)
  have hzero : ∀ x ∈ frontier U, r x = 0 := by
    intro x hx
    refine le_antisymm (hle x (frontier_subset_closure hx)) ?_
    by_contra hneg
    rw [not_le] at hneg
    have hxU : x ∈ U := by rw [hUr]; exact ⟨hfO hx, hneg⟩
    rw [hUo.frontier_eq] at hx
    exact hx.2 hxU
  refine ⟨O, r, hO, hUO, hr, hUr, hle, hzero, ?_⟩
  have hgc : ContinuousOn (gradient r) (frontier U) := fun x hx =>
    (continuousAt_gradient_and_fderiv_gradient_of_contDiffAt (hrat x (hfO hx))).1.continuousWithinAt
  have hHc : ContinuousOn (fun y => fderiv ℝ (gradient r) y) (frontier U) := fun x hx =>
    (continuousAt_gradient_and_fderiv_gradient_of_contDiffAt (hrat x (hfO hx))).2.continuousWithinAt
  -- constant for the gradient
  obtain ⟨c₁, hc₁, hc₁le⟩ : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ x ∈ frontier U, c₁ ≤ ‖gradient r x‖ := by
    rcases (frontier U).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    obtain ⟨x₀, hx₀, hmin⟩ := hcomp.exists_isMinOn hne hgc.norm
    exact ⟨‖gradient r x₀‖, norm_pos_iff.2 (hgeo x₀ hx₀).1, fun x hx => hmin hx⟩
  -- constant for the tangential Hessian
  set K : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    (frontier U ×ˢ Metric.sphere 0 1) ∩
      (fun p => ⟪gradient r p.1, p.2⟫_ℝ) ⁻¹' {0} with hK
  have hcont1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      ⟪gradient r p.1, p.2⟫_ℝ) (frontier U ×ˢ Metric.sphere 0 1) :=
    ((hgc.comp continuousOn_fst fun p (hp : p ∈ frontier U ×ˢ Metric.sphere 0 1) => hp.1).inner
      continuousOn_snd)
  have hKc : IsCompact K := by
    have hcl : IsClosed K :=
      hcont1.preimage_isClosed_of_isClosed (isClosed_frontier.prod Metric.isClosed_sphere)
        isClosed_singleton
    exact (hcomp.prod (isCompact_sphere 0 1)).of_isClosed_subset hcl inter_subset_left
  have hcont2 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      ⟪fderiv ℝ (gradient r) p.1 p.2, p.2⟫_ℝ) K :=
    (((hHc.comp continuousOn_fst fun p (hp : p ∈ K) => hp.1.1).clm_apply continuousOn_snd).inner
      continuousOn_snd)
  obtain ⟨c₂, hc₂, hc₂le⟩ : ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ p ∈ K,
      c₂ ≤ ⟪fderiv ℝ (gradient r) p.1 p.2, p.2⟫_ℝ := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    obtain ⟨p₀, hp₀, hmin⟩ := hKc.exists_isMinOn hne hcont2
    refine ⟨_, ?_, fun p hp => hmin hp⟩
    have h1 : ‖p₀.2‖ = 1 := by simpa using hp₀.1.2
    exact (hgeo p₀.1 hp₀.1.1).2 p₀.2 (by rw [← norm_ne_zero_iff, h1]; norm_num) hp₀.2
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun x hx => ⟨(min_le_left _ _).trans (hc₁le x hx), ?_⟩⟩
  intro v hv
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv0
  set u : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v with hu
  have huK : (x, u) ∈ K := by
    refine ⟨⟨hx, ?_⟩, ?_⟩
    · simp only [Metric.mem_sphere, dist_zero_right, hu, norm_smul, norm_inv, norm_norm]
      field_simp
    · simp only [mem_preimage, mem_singleton_iff, hu, inner_smul_right, hv, mul_zero]
  have h := hc₂le _ huK
  have hvu : v = ‖v‖ • u := by
    rw [hu, smul_smul, mul_inv_cancel₀ hnv.ne', one_smul]
  have hexp : ⟪fderiv ℝ (gradient r) x v, v⟫_ℝ =
      ‖v‖ ^ 2 * ⟪fderiv ℝ (gradient r) x u, u⟫_ℝ := by
    conv_lhs => rw [hvu]
    rw [map_smul, inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]
    ring
  rw [hexp]
  calc min c₁ c₂ * ‖v‖ ^ 2 ≤ c₂ * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    _ ≤ ‖v‖ ^ 2 * ⟪fderiv ℝ (gradient r) x u, u⟫_ℝ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left h (by positivity)

end IsSmoothUniformlyConvexDomain

end MongeAmpere

end
