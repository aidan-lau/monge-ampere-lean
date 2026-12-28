/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.InteriorC2Alpha.Applications.ViscosityOfAlexandrov
public import MongeAmpere.InteriorC2Alpha.Applications.SchauderBootstrap

/-!
# Packaging the pointwise interior estimate into the form of the public statement

`InteriorC2Alpha.of_core`: if, for every `ϱ' > 0`, the pointwise estimate (`C²` at points at
distance `> ϱ'` from `∂G`, Hessian and Hölder bounds between such points) holds with a constant
depending only on the data bounds, then the conclusion of
`exists_interior_c2Alpha_bound_of_isMongeAmpereMeasure` holds (`ContDiffOn` on all of `G` uses the
estimate with `ϱ' = dist(x, ∂G)/2` at each `x`). `InteriorC2Alpha.interior_zero`: the case `d = 0`.
-/

public section

open MeasureTheory Set Metric
open scoped NNReal ENNReal ContDiff

namespace MongeAmpere.InteriorC2Alpha

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

theorem of_core [NeZero n] {lam Λ D ϱ : ℝ} {γ K : ℝ≥0} (hϱ : 0 < ϱ)
    (hcore : ∀ ϱ' : ℝ, 0 < ϱ' → ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : Set (E n)) (V F : (E n) → ℝ),
      IsOpen G → Convex ℝ G → ball 0 1 ⊆ G → G ⊆ ball 0 D →
      ConvexOn ℝ G V → ContinuousOn V (closure G) → (∀ x ∈ frontier G, V x = 0) →
      (∀ x ∈ G, lam ≤ F x ∧ F x ≤ Λ) → HolderNormLE 0 γ G F K →
      IsMongeAmpereMeasure G V (volume.withDensity fun x => ENNReal.ofReal (F x)) →
      ∀ x ∈ G, ϱ' < infDist x (frontier G) → ∀ y ∈ G, ϱ' < infDist y (frontier G) →
        ContDiffAt ℝ 2 V x ∧ ‖fderiv ℝ (fderiv ℝ V) x‖ ≤ C ∧
        ‖fderiv ℝ (fderiv ℝ V) x - fderiv ℝ (fderiv ℝ V) y‖ ≤ C * dist x y ^ (γ : ℝ)) :
    ∃ C : ℝ≥0, ∀ (G : Set (E n)) (V F : (E n) → ℝ),
      IsOpen G → Convex ℝ G → Metric.ball 0 1 ⊆ G → G ⊆ Metric.ball 0 D →
      StrictConvexOn ℝ G V → ContinuousOn V (closure G) → (∀ x ∈ frontier G, V x = 0) →
      (∀ x ∈ G, lam ≤ F x ∧ F x ≤ Λ) → HolderNormLE 0 γ G F K →
      IsMongeAmpereMeasure G V (volume.withDensity fun x => ENNReal.ofReal (F x)) →
      ContDiffOn ℝ 2 V G ∧
        (∀ x ∈ G, ϱ < Metric.infDist x (frontier G) → ‖iteratedFDeriv ℝ 2 V x‖ ≤ C) ∧
        HolderOnWith C γ (iteratedFDeriv ℝ 2 V)
          {x | x ∈ G ∧ ϱ < Metric.infDist x (frontier G)} := by
  obtain ⟨C, hC0, hC⟩ := hcore ϱ hϱ
  refine ⟨C.toNNReal, fun G V F hG hGc hB1 hBD hsc hVc hV0 hFb hFh hMA => ?_⟩
  have hV := hsc.convexOn
  have hCC : ((C.toNNReal : ℝ≥0) : ℝ) = C := Real.coe_toNNReal _ hC0
  have hGne : G.Nonempty := ⟨0, hB1 (mem_ball_self one_pos)⟩
  have hGb : Bornology.IsBounded G := isBounded_ball.subset hBD
  have hfrne : (frontier G).Nonempty :=
    nonempty_frontier_iff.2 ⟨hGne, fun h => NormedSpace.unbounded_univ ℝ (E n) (h ▸ hGb)⟩
  have hest := fun ϱ' hϱ' x hx hxϱ y hy hyϱ =>
    (hcore ϱ' hϱ').choose_spec.2 G V F hG hGc hB1 hBD hV hVc hV0 hFb hFh hMA x hx hxϱ y hy hyϱ
  refine ⟨fun x hx => ?_, fun x hx hxϱ => ?_, ?_⟩
  · have hpos : 0 < infDist x (frontier G) := by
      rw [← infDist_pos_iff_notMem_closure hfrne, isClosed_frontier.closure_eq,
        hG.frontier_eq]
      exact fun h => h.2 hx
    exact (hest _ (half_pos hpos) x hx (half_lt_self hpos) x hx
      (half_lt_self hpos)).1.contDiffWithinAt
  · rw [Compat.norm_iteratedFDeriv_two, hCC]
    exact (hC G V F hG hGc hB1 hBD hV hVc hV0 hFb hFh hMA x hx hxϱ x hx hxϱ).2.1
  · rw [Compat.holderOnWith_iteratedFDeriv_two_iff]
    refine Compat.holderOnWith_of_dist_le fun x hx y hy => ?_
    rw [hCC, dist_eq_norm]
    exact (hC G V F hG hGc hB1 hBD hV hVc hV0 hFb hFh hMA x hx.1 hx.2 y hy.1 hy.2).2.2

/-- `d = 0`: the space is a point. -/
theorem interior_zero {lam Λ D ϱ : ℝ} {γ K : ℝ≥0} :
    ∃ C : ℝ≥0, ∀ (G : Set (E 0)) (V F : (E 0) → ℝ),
      IsOpen G → Convex ℝ G → Metric.ball 0 1 ⊆ G → G ⊆ Metric.ball 0 D →
      StrictConvexOn ℝ G V → ContinuousOn V (closure G) → (∀ x ∈ frontier G, V x = 0) →
      (∀ x ∈ G, lam ≤ F x ∧ F x ≤ Λ) → HolderNormLE 0 γ G F K →
      IsMongeAmpereMeasure G V (volume.withDensity fun x => ENNReal.ofReal (F x)) →
      ContDiffOn ℝ 2 V G ∧
        (∀ x ∈ G, ϱ < Metric.infDist x (frontier G) → ‖iteratedFDeriv ℝ 2 V x‖ ≤ C) ∧
        HolderOnWith C γ (iteratedFDeriv ℝ 2 V)
          {x | x ∈ G ∧ ϱ < Metric.infDist x (frontier G)} := by
  refine ⟨0, fun G V F _ _ _ _ _ _ _ _ _ _ => ?_⟩
  have hV' : V = fun _ => V 0 := funext fun y => congrArg V (Subsingleton.elim _ _)
  have hit : iteratedFDeriv ℝ 2 V = 0 := by
    rw [hV']; exact iteratedFDeriv_const_of_ne two_ne_zero _
  refine ⟨by rw [hV']; exact contDiffOn_const, fun x _ _ => ?_, fun x _ y _ => ?_⟩
  · rw [hit]; simp
  · rw [hit]; simp

end MongeAmpere.InteriorC2Alpha

end
