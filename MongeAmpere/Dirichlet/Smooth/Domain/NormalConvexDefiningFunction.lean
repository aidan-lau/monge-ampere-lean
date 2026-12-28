/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Smooth.Domain.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# A defining function that is uniformly convex in the normal direction near `∂U`

For a smooth uniformly convex domain `U` with defining function `r`, the quadratic form
`D²r(x) + A ∇r(x) ⊗ ∇r(x)` is uniformly positive definite on a neighbourhood of `∂U` once `A` is
large (`exists_definingFunction_posDef_near_frontier`). This is the algebraic core of the
construction of a uniformly convex defining function `ρ = e^{A r} - 1` used in the continuity
method for (F7) (`w2p:F:cns`), see `ConvexDefiningFunction.lean`.
-/

public section

namespace MongeAmpere

open Set Filter Topology Metric
open scoped InnerProductSpace ContDiff

/-- Linear algebra: if `⟪Hτ, τ⟫ ≥ c |τ|²` for `τ ⊥ ν`, `|ν| ≥ c > 0` and `‖H‖ ≤ M`, then
`⟪Hv, v⟫ + A ⟪ν, v⟫² ≥ (c / 2) |v|²` for `A c² ≥ M + 2 M² / c + c / 2`. -/
theorem half_mul_norm_sq_le_inner_add_mul_inner_sq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (H : F →L[ℝ] F) (ν : F) {c M A : ℝ} (hc : 0 < c) (hν : c ≤ ‖ν‖)
    (hM : ‖H‖ ≤ M) (htan : ∀ τ : F, ⟪ν, τ⟫_ℝ = 0 → c * ‖τ‖ ^ 2 ≤ ⟪H τ, τ⟫_ℝ)
    (hA : M + 2 * M ^ 2 / c + c / 2 ≤ A * c ^ 2) (v : F) :
    c / 2 * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ + A * ⟪ν, v⟫_ℝ ^ 2 := by
  have hνpos : 0 < ‖ν‖ := hc.trans_le hν
  have hν2 : ‖ν‖ ^ 2 ≠ 0 := by positivity
  set t : ℝ := ⟪ν, v⟫_ℝ / ‖ν‖ ^ 2 with ht
  set w : F := t • ν with hw
  set τ : F := v - w with hτ
  have hvτ : v = τ + w := by rw [hτ]; abel
  have hντ : ⟪ν, τ⟫_ℝ = 0 := by
    rw [hτ, inner_sub_right, hw, inner_smul_right, real_inner_self_eq_norm_sq, ht]
    field_simp
    ring
  have hτw : ⟪τ, w⟫_ℝ = 0 := by
    rw [hw, inner_smul_right, real_inner_comm, hντ, mul_zero]
  have hnv : ‖v‖ ^ 2 = ‖τ‖ ^ 2 + ‖w‖ ^ 2 := by
    rw [hvτ, sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_real hτw]
  have hνv : ⟪ν, v⟫_ℝ ^ 2 = ‖w‖ ^ 2 * ‖ν‖ ^ 2 := by
    rw [hw, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ht]
    field_simp
  have hM0 : 0 ≤ M := (norm_nonneg H).trans hM
  set a := ‖τ‖
  set b := ‖w‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hbound : ∀ x y : F, |⟪H x, y⟫_ℝ| ≤ M * ‖x‖ * ‖y‖ := by
    intro x y
    calc |⟪H x, y⟫_ℝ| ≤ ‖H x‖ * ‖y‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖H‖ * ‖x‖ * ‖y‖ := by gcongr; exact H.le_opNorm x
      _ ≤ M * ‖x‖ * ‖y‖ := by gcongr
  have hexp : ⟪H v, v⟫_ℝ = ⟪H τ, τ⟫_ℝ + ⟪H τ, w⟫_ℝ + ⟪H w, τ⟫_ℝ + ⟪H w, w⟫_ℝ := by
    rw [hvτ, map_add, inner_add_left, inner_add_right, inner_add_right]
    ring
  have h1 := htan τ hντ
  have h2 := neg_abs_le ⟪H τ, w⟫_ℝ
  have h3 := neg_abs_le ⟪H w, τ⟫_ℝ
  have h4 := neg_abs_le ⟪H w, w⟫_ℝ
  have h2' := hbound τ w
  have h3' := hbound w τ
  have h4' := hbound w w
  have hνc : c ^ 2 ≤ ‖ν‖ ^ 2 := by gcongr
  have hAb : (M + 2 * M ^ 2 / c + c / 2) * b ^ 2 ≤ A * ⟪ν, v⟫_ℝ ^ 2 := by
    rw [hνv]
    have hA0 : 0 ≤ A := by
      have : 0 ≤ M + 2 * M ^ 2 / c + c / 2 := by positivity
      by_contra hneg
      rw [not_le] at hneg
      nlinarith [sq_pos_of_pos hc]
    calc (M + 2 * M ^ 2 / c + c / 2) * b ^ 2 ≤ A * c ^ 2 * b ^ 2 := by gcongr
      _ ≤ A * (b ^ 2 * ‖ν‖ ^ 2) := by
        rw [mul_comm (b ^ 2)]; rw [mul_assoc]; gcongr
  have hsq : 0 ≤ c / 2 * a ^ 2 - 2 * M * a * b + 2 * M ^ 2 / c * b ^ 2 := by
    have : c / 2 * a ^ 2 - 2 * M * a * b + 2 * M ^ 2 / c * b ^ 2 =
        (c * a - 2 * M * b) ^ 2 / (2 * c) := by
      field_simp
      ring
    rw [this]
    positivity
  rw [hexp, hnv]
  nlinarith

/-- **Normal convexification near `∂U`.** For a smooth uniformly convex domain `U` there are a
defining function `r` and constants `A`, `c > 0`, `δ > 0` such that the `δ`-neighbourhood of
`∂U` lies in the domain `O` of `r` and `D²r(x)[v,v] + A ⟪∇r(x), v⟫² ≥ c |v|²` there. -/
theorem exists_definingFunction_posDef_near_frontier {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : MongeAmpere.IsSmoothUniformlyConvexDomain U) :
    ∃ (O : Set (EuclideanSpace ℝ (Fin n))) (r : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen O ∧ closure U ⊆ O ∧ ContDiffOn ℝ ∞ r O ∧
      U = {x ∈ O | r x < 0} ∧ (∀ x ∈ closure U, r x ≤ 0) ∧ (∀ x ∈ frontier U, r x = 0) ∧
      ∃ A c δ : ℝ, 0 < c ∧ 0 < δ ∧ thickening δ (frontier U) ⊆ O ∧
        (∀ x ∈ thickening δ (frontier U), c ≤ ‖gradient r x‖) ∧
        ∀ x ∈ thickening δ (frontier U), ∀ v : EuclideanSpace ℝ (Fin n),
          c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient r) x v, v⟫_ℝ + A * ⟪gradient r x, v⟫_ℝ ^ 2 := by
  have hcomp : IsCompact (frontier U) := IsSmoothUniformlyConvexDomain.isCompact_frontier hU
  obtain ⟨O, r, hO, hUO, hr, hUr, hle, hzero, c, hc, hcr⟩ :=
    IsSmoothUniformlyConvexDomain.exists_uniform_definingFunction hU
  refine ⟨O, r, hO, hUO, hr, hUr, hle, hzero, ?_⟩
  have hfO : frontier U ⊆ O := frontier_subset_closure.trans hUO
  have hcontAt : ∀ x ∈ O, ContinuousAt (gradient r) x ∧
      ContinuousAt (fun y => fderiv ℝ (gradient r) y) x := fun x hx =>
    continuousAt_gradient_and_fderiv_gradient_of_contDiffAt (hr.contDiffAt (hO.mem_nhds hx))
  -- bound on the Hessian over `∂U`
  obtain ⟨M, hM⟩ : ∃ M, ∀ x ∈ frontier U, ‖fderiv ℝ (gradient r) x‖ ≤ M :=
    hcomp.exists_bound_of_continuousOn fun x hx => (hcontAt x (hfO hx)).2.continuousWithinAt
  set A : ℝ := (M + 2 * M ^ 2 / c + c / 2) / c ^ 2 with hAdef
  have hA : M + 2 * M ^ 2 / c + c / 2 ≤ A * c ^ 2 := by
    rw [hAdef, div_mul_cancel₀ _ (by positivity)]
  -- the continuous function `f` on `O × E`
  set f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun p =>
    ⟪fderiv ℝ (gradient r) p.1 p.2, p.2⟫_ℝ + A * ⟪gradient r p.1, p.2⟫_ℝ ^ 2 -
      c / 4 * ‖p.2‖ ^ 2 with hf
  have hfc : ContinuousOn f (O ×ˢ univ) := by
    intro p hp
    have h1 := hcontAt p.1 hp.1
    have hg : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        gradient r q.1) p := h1.1.comp continuousAt_fst
    have hH : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        fderiv ℝ (gradient r) q.1) p := h1.2.comp continuousAt_fst
    exact ((((hH.clm_apply continuousAt_snd).inner continuousAt_snd).add
      (continuousAt_const.mul ((hg.inner continuousAt_snd).pow 2))).sub
      (continuousAt_const.mul (continuousAt_snd.norm.pow 2))).continuousWithinAt
  set V := (O ×ˢ univ) ∩ f ⁻¹' Ioi 0 with hV
  have hVo : IsOpen V := hfc.isOpen_inter_preimage (hO.prod isOpen_univ) isOpen_Ioi
  set K := frontier U ×ˢ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 with hK
  have hKc : IsCompact K := hcomp.prod (isCompact_sphere 0 1)
  have hKV : K ⊆ V := by
    rintro ⟨x, u⟩ ⟨hx, hu⟩
    refine ⟨⟨hfO hx, mem_univ _⟩, ?_⟩
    have hu1 : ‖u‖ = 1 := by simpa using hu
    have := half_mul_norm_sq_le_inner_add_mul_inner_sq (fderiv ℝ (gradient r) x)
      (gradient r x) hc (hcr x hx).1 (hM x hx) (hcr x hx).2 hA u
    simp only [mem_preimage, mem_Ioi, hf]
    rw [hu1] at this ⊢
    linarith
  obtain ⟨δ₁, hδ₁, hδ₁V⟩ := hKc.exists_thickening_subset_open hVo hKV
  obtain ⟨δ₂, hδ₂, hδ₂O⟩ := hcomp.exists_thickening_subset_open hO hfO
  -- lower bound for the gradient near `∂U`
  set G := O ∩ (fun x => ‖gradient r x‖) ⁻¹' Ioi (c / 2) with hG
  have hGo : IsOpen G := by
    refine ContinuousOn.isOpen_inter_preimage (fun x hx => ?_) hO isOpen_Ioi
    exact (hcontAt x hx).1.norm.continuousWithinAt
  have hfG : frontier U ⊆ G := fun x hx =>
    ⟨hfO hx, by simp only [mem_preimage, mem_Ioi]; linarith [(hcr x hx).1]⟩
  obtain ⟨δ₃, hδ₃, hδ₃G⟩ := hcomp.exists_thickening_subset_open hGo hfG
  refine ⟨A, c / 4, min δ₁ (min δ₂ δ₃), by positivity, lt_min hδ₁ (lt_min hδ₂ hδ₃), ?_, ?_, ?_⟩
  · exact (thickening_mono ((min_le_right _ _).trans (min_le_left _ _)) _).trans hδ₂O
  · intro x hx
    have := (hδ₃G (thickening_mono ((min_le_right _ _).trans (min_le_right _ _)) _ hx)).2
    simp only [mem_preimage, mem_Ioi] at this
    linarith
  · intro x hx v
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv0
    obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin n), u = ‖v‖⁻¹ • v := ⟨_, rfl⟩
    have hu1 : ‖u‖ = 1 := by
      rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv.ne']
    obtain ⟨x₀, hx₀, hxx₀⟩ := mem_thickening_iff.1 hx
    have hxu : (x, u) ∈ thickening δ₁ K := by
      refine mem_thickening_iff.2 ⟨(x₀, u), ⟨hx₀, by simpa using hu1⟩, ?_⟩
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hxx₀.trans_le (min_le_left _ _)
    have hpos := (hδ₁V hxu).2
    simp only [mem_preimage, mem_Ioi, hf, hu1] at hpos
    have hvu : v = ‖v‖ • u := by
      rw [hu, smul_smul, mul_inv_cancel₀ hnv.ne', one_smul]
    have hexp : ⟪fderiv ℝ (gradient r) x v, v⟫_ℝ + A * ⟪gradient r x, v⟫_ℝ ^ 2 =
        ‖v‖ ^ 2 * (⟪fderiv ℝ (gradient r) x u, u⟫_ℝ + A * ⟪gradient r x, u⟫_ℝ ^ 2) := by
      have key : ∀ s : ℝ, ⟪fderiv ℝ (gradient r) x (s • u), s • u⟫_ℝ +
          A * ⟪gradient r x, s • u⟫_ℝ ^ 2 =
          s ^ 2 * (⟪fderiv ℝ (gradient r) x u, u⟫_ℝ + A * ⟪gradient r x, u⟫_ℝ ^ 2) := by
        intro s
        rw [map_smul, inner_smul_left, inner_smul_right, inner_smul_right]
        simp only [RCLike.conj_to_real]
        ring
      have := key ‖v‖
      rwa [← hvu] at this
    rw [hexp]
    have : c / 4 ≤ ⟪fderiv ℝ (gradient r) x u, u⟫_ℝ + A * ⟪gradient r x, u⟫_ℝ ^ 2 := by
      linarith
    nlinarith [sq_nonneg ‖v‖]

end MongeAmpere

end
