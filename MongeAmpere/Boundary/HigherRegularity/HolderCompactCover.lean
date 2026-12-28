/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.HigherRegularity.HolderComposition
import MongeAmpere.Basic.HessianEntries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! # Hölder estimates across a compact collection of charts -/

public section

open Set Filter Metric
open scoped Topology NNReal

namespace MongeAmpere

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A compact set has a uniform Hölder estimate if the function is continuous on it
and has a Hölder estimate on a neighbourhood of every point. -/
theorem exists_holderOnWith_of_isCompact_of_locally {F : Type}
    [NormedAddCommGroup F] {S : Set E} (hS : IsCompact S) {f : E → F}
    (hf : ContinuousOn f S) {α : ℝ≥0}
    (h : ∀ x ∈ S, ∃ r > (0 : ℝ), ∃ C : ℝ≥0, HolderOnWith C α f (S ∩ ball x r)) :
    ∃ C, HolderOnWith C α f S := by
  classical
  have h' (i : S) := h i i.property
  choose r hr K hK using h'
  have hCover : S ⊆ ⋃ i : S, ball (i : E) (r i) := fun x hx =>
    mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hr ⟨x, hx⟩)⟩
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover (fun i : S => ball (i : E) (r i))
    (fun _ => isOpen_ball) hCover
  let I := {i : S // i ∈ t}
  have hCover' : S ⊆ ⋃ i : I, ball (i.val : E) (r i.val) := by
    intro x hx
    obtain ⟨i, hi, hix⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hix⟩
  obtain ⟨δ, hδ, hLeb⟩ := lebesgue_number_lemma_of_metric hS (fun _ : I => isOpen_ball) hCover'
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hf
  let B' := max 0 B
  let K' : ℝ≥0 := ∑ i ∈ t, K i
  let L := Real.toNNReal (2 * B' / δ ^ (α : ℝ))
  let C := max K' L
  have hB' : 0 ≤ B' := le_max_left _ _
  have hL : (L : ℝ) = 2 * B' / δ ^ (α : ℝ) :=
    Real.coe_toNNReal _ (div_nonneg (by positivity) (Real.rpow_nonneg hδ.le _))
  refine ⟨C, holderOnWith_of_forall_dist_le fun x hx y hy => ?_⟩
  by_cases hxy : dist x y < δ
  · obtain ⟨i, hi⟩ := hLeb x hx
    have hx' : x ∈ S ∩ ball (i.val : E) (r i.val) := ⟨hx, hi (mem_ball_self hδ)⟩
    have hy' : y ∈ S ∩ ball (i.val : E) (r i.val) := ⟨hy, hi (mem_ball.mpr (by rwa [dist_comm]))⟩
    have hKi : K i.val ≤ C :=
      (Finset.single_le_sum (fun _ _ => zero_le) i.property).trans (le_max_left K' L)
    exact ((hK i.val).mono_const hKi).dist_le hx' hy'
  · have hδ' := Real.rpow_pos_of_pos hδ (α : ℝ)
    have hLC : (L : ℝ) ≤ (C : ℝ) := by exact_mod_cast le_max_right K' L
    rw [dist_eq_norm]
    calc
      _ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
      _ ≤ B' + B' := add_le_add ((hB x hx).trans (le_max_right _ _))
        ((hB y hy).trans (le_max_right _ _))
      _ = (L : ℝ) * δ ^ (α : ℝ) := by rw [hL, div_mul_cancel₀ _ hδ'.ne']; ring
      _ ≤ _ := mul_le_mul hLC (Real.rpow_le_rpow hδ.le (le_of_not_gt hxy) α.coe_nonneg)
        hδ'.le C.coe_nonneg

/-- A smooth function with a Hölder estimate for the top derivative has a bounded
Hölder norm on a compact set. -/
theorem exists_holderNormLE_of_top_holderOn_compact
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} (hS : IsCompact S) {m : ℕ} {α K : ℝ≥0} {f : E → F} (hf : ContDiff ℝ m f)
    (hD : HolderOnWith K α (iteratedFDeriv ℝ m f) S) : ∃ C, HolderNormLE m α S f C := by
  have hPoint (j : Fin (m + 1)) :
      ∃ B : ℝ≥0, ∀ x ∈ S, ‖iteratedFDeriv ℝ j.val f x‖ ≤ B := by
    have hj : j.val ≤ m := by omega
    obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn
      (hf.continuous_iteratedFDeriv (by exact_mod_cast hj)).continuousOn
    exact ⟨B.toNNReal, fun x hx => (hB x hx).trans (Real.le_coe_toNNReal B)⟩
  choose B hB using hPoint
  let C := max K (∑ j, B j)
  refine ⟨C, hf.contDiffOn, fun j hj x hx => ?_, hD.mono_const (le_max_left K _)⟩
  let k : Fin (m + 1) := ⟨j, by omega⟩
  have hk : B k ≤ C := (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ k)).trans
    (le_max_right K _)
  exact (hB k x hx).trans (by exact_mod_cast hk)

/-- The forward level-set chart has the fourth Hölder regularity of the defining
function, since its nonlinear term is a fixed linear image of that function. -/
theorem exists_holderNormLE_four_forward_level_set {S : Set E} (hS : IsCompact S)
    {α K : ℝ≥0} {χ : E → E} {ρ : E → ℝ} (hχ : ContDiff ℝ 4 χ) (hρ : ContDiff ℝ 4 ρ)
    (hD : HolderOnWith K α (iteratedFDeriv ℝ 4 ρ) S) {x₀ : E} {n : Fin d}
    (hformula : ∀ y, χ y = y - x₀ + (-ρ y - (y n - x₀ n)) • EuclideanSpace.single n 1) :
    ∃ C, HolderNormLE 4 α S χ C := by
  let p : E →L[ℝ] ℝ := EuclideanSpace.proj n
  let e : E := EuclideanSpace.single n 1
  let A := ContinuousLinearMap.id ℝ E - p.smulRight e
  let L := ContinuousLinearMap.toSpanSingleton ℝ (-e)
  let aff (y : E) := A y - A x₀
  have hAff : ContDiff ℝ 4 aff := A.contDiff.sub contDiff_const
  have hEq : χ = fun y => aff y + L (ρ y) := by
    funext y
    rw [hformula]
    ext k
    simp only [aff, A, L, p, e, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
      sub_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [show (EuclideanSpace.proj n : E →L[ℝ] ℝ) y = y n from rfl,
      show (EuclideanSpace.proj n : E →L[ℝ] ℝ) x₀ = x₀ n from rfl]
    ring
  have hDA : fderiv ℝ aff = fun _ => A := funext fun x => by
    change fderiv ℝ (fun y => A y - A x₀) x = A
    rw [fderiv_sub_const, (A.hasFDerivAt (x := x)).fderiv]
  have hDA' (x : E) : iteratedFDeriv ℝ 4 aff x = 0 := by
    rw [iteratedFDeriv_succ_eq_comp_right (n := 3), Function.comp_apply, hDA,
      iteratedFDeriv_const_of_ne (by decide)]
    simp
  let L' := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin 4 => E) ℝ E L
  have hTop (x : E) : iteratedFDeriv ℝ 4 χ x = L' (iteratedFDeriv ℝ 4 ρ x) := by
    rw [hEq]
    change iteratedFDeriv ℝ 4 (fun y => aff y + (L ∘ ρ) y) x = L' (iteratedFDeriv ℝ 4 ρ x)
    rw [fun_iteratedFDeriv_add_apply hAff.contDiffAt (L.contDiff.comp hρ).contDiffAt,
      hDA', zero_add]
    exact L.iteratedFDeriv_comp_left hρ.contDiffAt le_rfl
  have h := (L'.lipschitzWith.holderWith.holderOnWith univ).comp hD (mapsTo_univ _ _)
  rw [NNReal.coe_one, NNReal.rpow_one, one_mul] at h
  exact exists_holderNormLE_of_top_holderOn_compact hS hχ fun x hx y hy => by
    rw [hTop x, hTop y]
    exact h.edist_le hx hy

end MongeAmpere

end
