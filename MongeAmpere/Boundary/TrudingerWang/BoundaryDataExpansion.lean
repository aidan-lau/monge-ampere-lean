/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.TrudingerWang.ThirdOrderTaylor
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Second-order expansion of `C³(Ω̄)` boundary data with a `|x - z|^{2+α}` remainder

The global estimate `GlobalRegularity.exists_global_c2Alpha_of_separation` takes the boundary datum
`φ` through a bound `|φ| ≤ Mφ` and a second-order expansion at every point with remainder
`Mφ ‖x - z‖^{2+α}`. For `φ ∈ C³(Ω̄)` (Trudinger–Wang's hypothesis) both follow from the third-order
Taylor estimates (`BoundarySeparation.exists_taylor_three`, within-derivatives on the compact convex
set `Ω̄`, no extension of `φ`):

* `exists_expansion_of_contDiffOn_three`: for `Ω` open, convex, bounded, nonempty, `α ≤ 1` and
  `φ ∈ C³(Ω̄)`, there is `Mφ` with `|φ| ≤ Mφ` on `Ω̄` and, at every `z ∈ Ω̄`, a vector `g` and a
  bilinear form `B` (the within-derivatives `Dφ(z)`, `D²φ(z)`) of norm `≤ Mφ` such that
  `|φ x - φ z - ⟪g, x - z⟫ - B (x - z) (x - z) / 2| ≤ Mφ ‖x - z‖^{2+α}` on `Ω̄`.

The remainder is first bounded by `C₃ ‖x - z‖³` (third-order expansion for `‖x - z‖ ≤ δ`, the
second-order bound for `‖x - z‖ > δ`), then `‖x - z‖³ ≤ R ‖x - z‖^{2+α}` with `R ≥ max(1, diam Ω̄)`.
-/

public section

open Set Metric
open scoped NNReal RealInnerProductSpace

namespace MongeAmpere.BoundarySeparation

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- `t³ ≤ R t^{2+α}` for `0 ≤ t ≤ R`, `1 ≤ R`, `α ≤ 1`. -/
theorem pow_three_le_mul_rpow {t R : ℝ} {α : ℝ≥0} (hα : α ≤ 1) (ht : 0 ≤ t) (htR : t ≤ R)
    (hR : 1 ≤ R) : t ^ 3 ≤ R * t ^ (2 + (α : ℝ)) := by
  have hα' : (α : ℝ) ≤ 1 := by exact_mod_cast hα
  have h3 : t ^ 3 = t ^ (2 + (α : ℝ)) * t ^ (1 - (α : ℝ)) := by
    rw [← Real.rpow_add' ht (by norm_num), show 2 + (α : ℝ) + (1 - α) = (3 : ℕ) by norm_num,
      Real.rpow_natCast]
  have h1 : t ^ (1 - (α : ℝ)) ≤ R := by
    calc t ^ (1 - (α : ℝ)) ≤ R ^ (1 - (α : ℝ)) :=
          Real.rpow_le_rpow ht htR (by linarith [α.coe_nonneg])
      _ ≤ R ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR (by linarith [α.coe_nonneg])
      _ = R := Real.rpow_one R
  rw [h3, mul_comm R]
  exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht _)

/-- **Boundary data expansion** for `φ ∈ C³(Ω̄)`: a uniform bound and a second-order expansion
at every point of `Ω̄` with remainder `Mφ ‖x - z‖^{2+α}` on `Ω̄`. -/
theorem exists_expansion_of_contDiffOn_three {α : ℝ≥0} (hα : α ≤ 1) {Ω : Set (E d)}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩb : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    {φ : (E d) → ℝ} (hφ : ContDiffOn ℝ 3 φ (closure Ω)) :
    ∃ Mφ : ℝ, (∀ z ∈ closure Ω, |φ z| ≤ Mφ) ∧
      ∀ z ∈ closure Ω, ∃ (g : E d) (B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ), ‖g‖ ≤ Mφ ∧ ‖B‖ ≤ Mφ ∧
        ∀ x ∈ closure Ω,
          |φ x - φ z - ⟪g, x - z⟫ - B (x - z) (x - z) / 2| ≤ Mφ * ‖x - z‖ ^ (2 + (α : ℝ)) := by
  set K := closure Ω with hK
  have hKc : Convex ℝ K := hΩc.closure
  have hKk : IsCompact K := hΩb.isCompact_closure
  have hU : UniqueDiffOn ℝ K :=
    uniqueDiffOn_convex hKc (hne.mono (interior_maximal subset_closure hΩo))
  obtain ⟨C, hC0, hCb, hC2, hT⟩ := BoundarySeparation.exists_taylor_three hKc hKk hU hφ
  obtain ⟨δ, hδ, hδT⟩ := hT 1 one_pos
  obtain ⟨B0, hB0⟩ := hKk.exists_bound_of_continuousOn hφ.continuousOn
  obtain ⟨R0, hR0⟩ := Metric.isBounded_iff.1 hKk.isBounded
  set R := max R0 1 with hR
  have hR1 : 1 ≤ R := le_max_right _ _
  set D₁ := fderivWithin ℝ φ K with hD₁
  set D₂ := fderivWithin ℝ D₁ K with hD₂
  set D₃ := fderivWithin ℝ D₂ K with hD₃
  set C₃ := C / 6 + 1 + 3 * C / 2 / δ with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  -- cubic bound on the second-order remainder
  have hcub : ∀ z ∈ K, ∀ x ∈ K,
      |φ x - φ z - D₁ z (x - z) - D₂ z (x - z) (x - z) / 2| ≤ C₃ * ‖x - z‖ ^ 3 := by
    intro z hz x hx
    set v := x - z
    have hD2v : |D₂ z v v| ≤ C * ‖v‖ ^ 2 := by
      have := (D₂ z).le_opNorm₂ v v
      rw [Real.norm_eq_abs] at this
      calc |D₂ z v v| ≤ ‖D₂ z‖ * ‖v‖ * ‖v‖ := this
        _ ≤ C * ‖v‖ * ‖v‖ := by gcongr; exact (hCb z hz).2.1
        _ = C * ‖v‖ ^ 2 := by ring
    rcases le_or_gt ‖v‖ δ with hv | hv
    · have h3 := hδT z hz x hx hv
      have hD3 := (hCb z hz).2.2 v v v
      have : |D₃ z v v v| ≤ C * ‖v‖ ^ 3 := by
        calc |D₃ z v v v| ≤ C * ‖v‖ * ‖v‖ * ‖v‖ := hD3
          _ = C * ‖v‖ ^ 3 := by ring
      have hv3 : 0 ≤ ‖v‖ ^ 3 := by positivity
      calc |φ x - φ z - D₁ z v - D₂ z v v / 2|
          ≤ |φ x - φ z - D₁ z v - D₂ z v v / 2 - D₃ z v v v / 6| + |D₃ z v v v / 6| := by
            have := abs_add_le (φ x - φ z - D₁ z v - D₂ z v v / 2 - D₃ z v v v / 6)
              (D₃ z v v v / 6)
            simpa using this
        _ ≤ 1 * ‖v‖ ^ 3 + C * ‖v‖ ^ 3 / 6 := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
            gcongr
        _ ≤ C₃ * ‖v‖ ^ 3 := by
            have : 0 ≤ 3 * C / 2 / δ * ‖v‖ ^ 3 := by positivity
            rw [hC₃]; nlinarith
    · have h2 := hC2 z hz x hx
      have hvpos : 0 < ‖v‖ := hδ.trans hv
      have hsq : ‖v‖ ^ 2 ≤ ‖v‖ ^ 3 / δ := by
        rw [le_div_iff₀ hδ]
        have : ‖v‖ ^ 2 * δ ≤ ‖v‖ ^ 2 * ‖v‖ := mul_le_mul_of_nonneg_left hv.le (by positivity)
        nlinarith
      calc |φ x - φ z - D₁ z v - D₂ z v v / 2|
          ≤ |φ x - φ z - D₁ z v| + |D₂ z v v / 2| := by
            have := abs_sub (φ x - φ z - D₁ z v) (D₂ z v v / 2)
            simpa using this
        _ ≤ C * ‖v‖ ^ 2 + C * ‖v‖ ^ 2 / 2 := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            gcongr
        _ = 3 * C / 2 * ‖v‖ ^ 2 := by ring
        _ ≤ 3 * C / 2 * (‖v‖ ^ 3 / δ) := by gcongr
        _ = 3 * C / 2 / δ * ‖v‖ ^ 3 := by ring
        _ ≤ C₃ * ‖v‖ ^ 3 := by
            have : 0 ≤ (C / 6 + 1) * ‖v‖ ^ 3 := by positivity
            rw [hC₃]; nlinarith
  refine ⟨max (max B0 C) (C₃ * R), fun z hz => ?_, fun z hz => ?_⟩
  · exact ((Real.norm_eq_abs _).symm.le.trans (hB0 z hz)).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · refine ⟨(InnerProductSpace.toDual ℝ (E d)).symm (D₁ z), D₂ z, ?_, ?_, fun x hx => ?_⟩
    · rw [LinearIsometryEquiv.norm_map]
      exact (hCb z hz).1.trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact (hCb z hz).2.1.trans ((le_max_right _ _).trans (le_max_left _ _))
    · rw [InnerProductSpace.toDual_symm_apply]
      have hxz : ‖x - z‖ ≤ R := by
        rw [← dist_eq_norm]; exact (hR0 hx hz).trans (le_max_left _ _)
      calc |φ x - φ z - D₁ z (x - z) - D₂ z (x - z) (x - z) / 2| ≤ C₃ * ‖x - z‖ ^ 3 :=
            hcub z hz x hx
        _ ≤ C₃ * (R * ‖x - z‖ ^ (2 + (α : ℝ))) :=
            mul_le_mul_of_nonneg_left (pow_three_le_mul_rpow hα (norm_nonneg _) hxz hR1) hC₃0
        _ = C₃ * R * ‖x - z‖ ^ (2 + (α : ℝ)) := by ring
        _ ≤ max (max B0 C) (C₃ * R) * ‖x - z‖ ^ (2 + (α : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)

end MongeAmpere.BoundarySeparation

end
