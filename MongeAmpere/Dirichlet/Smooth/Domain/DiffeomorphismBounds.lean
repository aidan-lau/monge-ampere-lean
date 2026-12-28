/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.LinearDirichlet.C2AlphaComposition
public import MongeAmpere.Elliptic.LinearDirichlet.HolderBound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Bounds of smooth maps and transfer of `C^{2,α}` bounds

Part of step L9 of the linear Schauder theory used in the continuity method for (F7).

## Main results

* `exists_c3_bounds_diffeo`: a `C³` map of the whole space has bounded `DF`, `D²F` and Lipschitz
  `F`, `DF`, `D²F` on every closed ball.
* `exists_hasC2AlphaBound_comp_unif_diffeo`: the same uniformly over all open convex
  `V ⊆ closedBall 0 R`.
* `exists_hasC2AlphaBound_comp_diffeo`: for such `F` and a bounded open convex `V` with
  `F(V) ⊆ W`, `‖u ∘ F‖_{C^{2,α}(V)} ≤ C ‖u‖_{C^{2,α}(W)}`, `C` depending only on `F`, `V`, `α`
  (from `hasC2AlphaBound_comp`). With the diffeomorphism of
  `Dirichlet/Smooth/Domain/BallDiffeomorphism.lean` this transfers solutions between `ball 0 1` and
  `U` in both directions.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped ContDiff

variable {n m : ℕ}

/-- `C³` maps have bounded first and second derivatives and Lipschitz `F`, `DF`, `D²F` on every
closed ball. -/
theorem exists_c3_bounds_diffeo {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hF : ContDiff ℝ 3 F) (R : ℝ) :
    ∃ L, 1 ≤ L ∧ ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R, ∀ z ∈ closedBall 0 R,
      ‖F y - F z‖ ≤ L * dist y z ∧ ‖fderiv ℝ F y‖ ≤ L ∧
      ‖fderiv ℝ F y - fderiv ℝ F z‖ ≤ L * dist y z ∧ ‖fderiv ℝ (fderiv ℝ F) y‖ ≤ L ∧
      ‖fderiv ℝ (fderiv ℝ F) y - fderiv ℝ (fderiv ℝ F) z‖ ≤ L * dist y z := by
  have hK : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin n)) R) := isCompact_closedBall _ _
  have hc : Convex ℝ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R) := convex_closedBall _ _
  have hF1 : ContDiff ℝ 2 (fderiv ℝ F) := hF.fderiv_right (m := 2) (by norm_num)
  have hF2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ F)) := hF1.fderiv_right (m := 1) (by norm_num)
  obtain ⟨B1, hB1⟩ := hK.exists_bound_of_continuousOn hF1.continuous.continuousOn
  obtain ⟨B2, hB2⟩ := hK.exists_bound_of_continuousOn
    (E := EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (f := fderiv ℝ (fderiv ℝ F)) hF2.continuous.continuousOn
  obtain ⟨K0, hK0⟩ := (hF.contDiffOn (s := closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    ).exists_lipschitzOnWith (by norm_num) hc hK
  obtain ⟨K1, hK1⟩ := (hF1.contDiffOn (s := closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    ).exists_lipschitzOnWith (by norm_num) hc hK
  obtain ⟨K2, hK2⟩ := (hF2.contDiffOn (s := closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    ).exists_lipschitzOnWith (by norm_num) hc hK
  set L := max 1 (max (max B1 B2) (max (K0 : ℝ) (max (K1 : ℝ) (K2 : ℝ))))
  have hB1L : B1 ≤ L := le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
  have hB2L : B2 ≤ L := le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
  have hK0L : (K0 : ℝ) ≤ L := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hK1L : (K1 : ℝ) ≤ L :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have hK2L : (K2 : ℝ) ≤ L :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  refine ⟨L, le_max_left _ _, fun y hy z hz => ⟨?_, (hB1 y hy).trans hB1L, ?_,
    (hB2 y hy).trans hB2L, ?_⟩⟩
  · rw [← dist_eq_norm]
    exact (hK0.dist_le_mul y hy z hz).trans (mul_le_mul_of_nonneg_right hK0L dist_nonneg)
  · rw [← dist_eq_norm]
    exact (hK1.dist_le_mul y hy z hz).trans (mul_le_mul_of_nonneg_right hK1L dist_nonneg)
  · have h := hK2.dist_le_mul y hy z hz
    rw [dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right hK2L dist_nonneg)

/-- `L dist ≤ L D^{1-α} dist^α` for `dist ≤ D`. -/
theorem lip_le_holder_diffeo {L D α d : ℝ} (hL : 0 ≤ L) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hd : 0 ≤ d) (hdD : d ≤ D) : L * d ≤ L * D ^ (1 - α) * d ^ α := by
  rcases hd.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, Real.zero_rpow hα₀.ne', mul_zero]
  have e : d = d ^ (1 - α) * d ^ α := by
    rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
  have h1 : d ^ (1 - α) ≤ D ^ (1 - α) := Real.rpow_le_rpow hd hdD (by linarith)
  calc L * d = L * d ^ (1 - α) * d ^ α := by rw [mul_assoc, ← e]
    _ ≤ L * D ^ (1 - α) * d ^ α :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hL) (Real.rpow_nonneg hd _)

/-- **Transfer of `C^{2,α}` bounds under a `C³` map**, uniformly over all open convex
`V ⊆ closedBall 0 R`: the constant depends only on `F`, `R`, `α`. -/
theorem exists_hasC2AlphaBound_comp_unif_diffeo
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hF : ContDiff ℝ 3 F) {R : ℝ}
    (hR : 0 ≤ R) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    ∃ C, 0 ≤ C ∧ ∀ (V : Set (EuclideanSpace ℝ (Fin n))) (W : Set (EuclideanSpace ℝ (Fin m)))
      (u : EuclideanSpace ℝ (Fin m) → ℝ) (A : ℝ), IsOpen V → Convex ℝ V →
      V ⊆ closedBall 0 R → MapsTo F V W → MongeAmpere.HasC2AlphaBound W u α A →
      MongeAmpere.HasC2AlphaBound V (fun y => u (F y)) α (C * A) := by
  obtain ⟨L, hL1, hL⟩ := exists_c3_bounds_diffeo hF R
  set D := 2 * R
  have hD : 0 ≤ D := by positivity
  set L' := L * max 1 (D ^ (1 - α))
  have hL' : L ≤ L' := le_mul_of_one_le_right (by linarith) (le_max_left _ _)
  have hDα : 0 ≤ D ^ (1 - α) := Real.rpow_nonneg hD _
  refine ⟨2 * max 1 L' ^ 3 + 3 * max 1 L' ^ 2 * D ^ (1 - α), by positivity,
    fun V W u A hVo hVc hVR hFV hu => ?_⟩
  have hVD : ∀ y ∈ V, ∀ z ∈ V, dist y z ≤ D := fun y hy z hz => by
    have h1 := mem_closedBall_zero_iff.1 (hVR hy)
    have h2 := mem_closedBall_zero_iff.1 (hVR hz)
    rw [dist_eq_norm]
    calc ‖y - z‖ ≤ ‖y‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ D := by simp only [D]; linarith
  refine hasC2AlphaBound_comp hα₀ hα₁ hVo hVc hVD hu
    (hF.contDiffOn.of_le (by norm_num)) hFV (fun y hy => ?_) (fun y hy => ?_)
    (fun y hy z hz => ?_)
  · exact ((hL y (hVR hy) y (hVR hy)).2.1).trans hL'
  · exact ((hL y (hVR hy) y (hVR hy)).2.2.2.1).trans hL'
  · refine ((hL y (hVR hy) z (hVR hz)).2.2.2.2).trans ?_
    refine (lip_le_holder_diffeo (by linarith) hα₀ hα₁ dist_nonneg (hVD y hy z hz)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)) (Real.rpow_nonneg dist_nonneg _)

/-- **Transfer of `C^{2,α}` bounds under a `C³` map** of the whole space, on a bounded open
convex set `V`: the constant depends only on `F`, `V`, `α`. -/
theorem exists_hasC2AlphaBound_comp_diffeo
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hF : ContDiff ℝ 3 F)
    {V : Set (EuclideanSpace ℝ (Fin n))} {W : Set (EuclideanSpace ℝ (Fin m))} (hVo : IsOpen V)
    (hVc : Convex ℝ V)
    (hVb : Bornology.IsBounded V) (hFV : MapsTo F V W) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    ∃ C, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ) (A : ℝ),
      MongeAmpere.HasC2AlphaBound W u α A →
      MongeAmpere.HasC2AlphaBound V (fun y => u (F y)) α (C * A) := by
  obtain ⟨R₀, hR₀⟩ := hVb.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hVR : V ⊆ closedBall 0 (max R₀ 0) :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨C, hC, hCb⟩ := exists_hasC2AlphaBound_comp_unif_diffeo hF (le_max_right R₀ 0) hα₀ hα₁
  exact ⟨C, hC, fun u A hu => hCb V W u A hVo hVc hVR hFV hu⟩

end MongeAmpere

end
