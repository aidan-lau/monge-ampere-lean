/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Alexandrov.SharedSlopes
import MongeAmpere.Convex.ConvexGeometry
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Tools for uniqueness in the Alexandrov Dirichlet problem

Gutiérrez, Lemma 1.4.1: if `w < v` in an open `G` compactly inside the domain and `w = v` on
`∂G`, then `∂v(G) ⊆ ∂w(G)`. The comparison principle and uniqueness, for every finite measure, are in
`MongeAmpere.Dirichlet.Alexandrov.General.FiniteMeasureComparison`.
-/

public section

namespace MongeAmpere

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology Pointwise

variable {n : ℕ} {U : Set (Space n)}

/-- Gutiérrez, Lemma 1.4.1. -/
theorem subgradientImage_subset_of_lt {G : Set (Space n)} {w v : Space n → ℝ}
    (hG : IsOpen G) (hGc : IsCompact (closure G)) (hGU : closure G ⊆ U)
    (hw : ConvexOn ℝ U w) (hwc : ContinuousOn w (closure G))
    (hlt : ∀ x ∈ G, w x < v x) (heq : ∀ x ∈ frontier G, w x = v x) :
    subgradientImage U v G ⊆ subgradientImage U w G := by
  rintro p ⟨x₁, ⟨hx₁G, hx₁U⟩, hp⟩
  let ℓ : Space n → ℝ := fun z ↦ v x₁ + ⟪p, z - x₁⟫_ℝ
  have hℓc : Continuous ℓ := continuous_const.add
    (continuous_const.inner (continuous_id.sub continuous_const))
  obtain ⟨x₂, hx₂, hmin⟩ := hGc.exists_isMinOn ⟨x₁, subset_closure hx₁G⟩
    (hwc.sub hℓc.continuousOn)
  have h1 : w x₂ - ℓ x₂ ≤ w x₁ - ℓ x₁ := hmin (subset_closure hx₁G)
  have h2 : ℓ x₁ = v x₁ := by simp [ℓ]
  have hneg : w x₂ - ℓ x₂ < 0 := by linarith only [h1, h2, hlt x₁ hx₁G]
  have hx₂G : x₂ ∈ G := by
    by_contra hnot
    have hfr : x₂ ∈ frontier G := by
      rw [hG.frontier_eq]
      exact ⟨hx₂, hnot⟩
    have := hp x₂ (hGU hx₂)
    linarith only [heq x₂ hfr, this, hneg]
  refine ⟨x₂, ⟨hx₂G, hGU (subset_closure hx₂G)⟩, ?_⟩
  refine support_on_domain_of_support_on_open hw hG (subset_closure.trans hGU) hx₂G
    fun z hz ↦ ?_
  have h3 : w x₂ - ℓ x₂ ≤ w z - ℓ z := hmin (subset_closure hz)
  have h4 : ℓ z - ℓ x₂ = ⟪p, z - x₂⟫_ℝ := by
    simp only [ℓ]
    rw [add_sub_add_left_eq_sub, ← inner_sub_right]
    congr 1
    abel
  linarith only [h3, h4]

/-- Subgradient images of `λ w - δ` are the `λ`-dilates of those of `w`. -/
theorem subgradientImage_smul_sub {w : Space n → ℝ} {E : Set (Space n)} {lam δ : ℝ}
    (hlam : 0 < lam) :
    subgradientImage U (fun z ↦ lam * w z - δ) E = lam • subgradientImage U w E := by
  ext p
  constructor
  · rintro ⟨x, hx, hp⟩
    refine Set.mem_smul_set.mpr ⟨lam⁻¹ • p, ⟨x, hx, fun z hz ↦ ?_⟩, ?_⟩
    · have h := hp z hz
      rw [inner_smul_left]
      simp only [RCLike.conj_to_real]
      have h' : lam * (w x + lam⁻¹ * ⟪p, z - x⟫_ℝ) ≤ lam * w z := by
        rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
        linarith only [h]
      exact le_of_mul_le_mul_left h' hlam
    · rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
  · intro hp
    obtain ⟨q, ⟨x, hx, hq⟩, rfl⟩ := Set.mem_smul_set.mp hp
    refine ⟨x, hx, fun z hz ↦ ?_⟩
    have h := hq z hz
    change lam * w x - δ + ⟪lam • q, z - x⟫_ℝ ≤ lam * w z - δ
    rw [inner_smul_left]
    simp only [RCLike.conj_to_real]
    nlinarith only [h, hlam]

/-- A convex function continuous on the closure of a bounded convex open set and vanishing on its
frontier is nonpositive on the closure. -/
theorem nonpos_of_frontier_eq_zero [NeZero n] {w : Space n → ℝ}
    (hU_bdd : Bornology.IsBounded U) (hwc : ContinuousOn w (closure U)) (hw : ConvexOn ℝ U w)
    (hfr : ∀ x ∈ frontier U, w x = 0) : ∀ x ∈ closure U, w x ≤ 0 := by
  have hcl : ConvexOn ℝ (closure U) w := MongeAmpere.convexOn_closure_of_continuousOn hw hwc
  refine MongeAmpere.convexOn_nonpos_of_frontier_nonpos hU_bdd.isCompact_closure hcl
    fun x hx ↦ ?_
  exact (hfr x (frontier_closure_subset hx)).le

end MongeAmpere
