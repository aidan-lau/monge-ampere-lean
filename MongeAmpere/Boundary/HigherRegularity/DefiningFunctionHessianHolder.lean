/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Defs.HolderNormLE
public import MongeAmpere.Defs.HessianMatrix
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Hölder estimates for the Hessian of the defining function -/

public section

open Set Filter
open scoped Topology NNReal ContDiff

namespace MongeAmpere

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Taking two derivatives preserves the Hölder bound on the top derivative, by the
linear isometries that curry the fourth derivative. -/
theorem holderOnWith_hessian_iteratedFDeriv_two {ρ : E → ℝ} {α K : ℝ≥0} {S : Set E}
    (hρ : HolderOnWith K α (iteratedFDeriv ℝ 4 ρ) S) :
    HolderOnWith K α (iteratedFDeriv ℝ 2 (fderiv ℝ (fderiv ℝ ρ))) S := by
  let C₁ := (continuousMultilinearCurryRightEquiv' ℝ 3 E ℝ).symm
  let C₂ := (continuousMultilinearCurryRightEquiv' ℝ 2 E (E →L[ℝ] ℝ)).symm
  have he (x : E) : iteratedFDeriv ℝ 4 ρ x =
      C₁ (C₂ (iteratedFDeriv ℝ 2 (fderiv ℝ (fderiv ℝ ρ)) x)) := by
    have h₁ : iteratedFDeriv ℝ 4 ρ x = C₁ (iteratedFDeriv ℝ 3 (fderiv ℝ ρ) x) :=
      iteratedFDeriv_succ_eq_comp_right (n := 3)
    have h₂ : iteratedFDeriv ℝ 3 (fderiv ℝ ρ) x =
        C₂ (iteratedFDeriv ℝ 2 (fderiv ℝ (fderiv ℝ ρ)) x) :=
      iteratedFDeriv_succ_eq_comp_right (n := 2)
    exact h₁.trans (congrArg C₁ h₂)
  intro x hx y hy
  have h := hρ.edist_le hx hy
  rw [he x, he y, C₁.isometry.edist_eq, C₂.isometry.edist_eq] at h
  exact h

/-- Each Hessian entry of a `C^{4,α}` defining function has a bounded `C^{2,α}`
norm on a compact subset of its domain. -/
theorem exists_holderNormLE_two_hessian_entry {ρ : E → ℝ} (hρ : ContDiff ℝ 4 ρ)
    {S : Set E} (hS : IsCompact S) {α K : ℝ≥0}
    (hH : HolderOnWith K α (iteratedFDeriv ℝ 4 ρ) S) (i j : Fin d) :
    ∃ C, HolderNormLE 2 α S (fun x => hessianMatrix ρ x i j) C := by
  let G := fderiv ℝ (fderiv ℝ ρ)
  let L : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (EuclideanSpace.single i 1))
  let U := L ∘ G
  have hG : ContDiff ℝ 2 G :=
    (hρ.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num)
  have hU : ContDiff ℝ 2 U := L.contDiff.comp hG
  have hTop (x : E) : iteratedFDeriv ℝ 2 U x =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ 2 G x) :=
    L.iteratedFDeriv_comp_left hG.contDiffAt (by norm_num)
  let A := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin 2 => E)
    (E →L[ℝ] E →L[ℝ] ℝ) ℝ L
  have hAg : HolderOnWith (‖A‖₊ * K) α (iteratedFDeriv ℝ 2 U) S := by
    have h := (A.lipschitzWith.holderWith.holderOnWith univ).comp
      (holderOnWith_hessian_iteratedFDeriv_two hH)
      (mapsTo_univ _ _)
    rw [NNReal.coe_one, NNReal.rpow_one, one_mul] at h
    intro x hx y hy
    rw [hTop x, hTop y]
    exact h.edist_le hx hy
  have hpoint (n : Fin 3) : ∃ B : ℝ≥0, ∀ x ∈ S, ‖iteratedFDeriv ℝ n.val U x‖ ≤ B := by
    have hn : n.val ≤ 2 := by omega
    have hCont : Continuous (iteratedFDeriv ℝ n.val U) :=
      hU.continuous_iteratedFDeriv (by exact_mod_cast hn)
    obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hCont.continuousOn
    exact ⟨B.toNNReal, fun x hx => (hB x hx).trans (Real.le_coe_toNNReal B)⟩
  choose B hB using hpoint
  let C := max (‖A‖₊ * K) (∑ n, B n)
  refine ⟨C, hU.contDiffOn, fun n hn x hx => ?_, hAg.mono_const (le_max_left _ _)⟩
  let j : Fin 3 := ⟨n, by omega⟩
  have hBj : B j ≤ C :=
    (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j)).trans
      (le_max_right (‖A‖₊ * K) _)
  exact (hB j x hx).trans (by exact_mod_cast hBj)

end MongeAmpere

end
