/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.InnerEllipsoidInclusion
public import MongeAmpere.Boundary.Localization.LargeWeightWidthBound
public import MongeAmpere.Boundary.Localization.WidthBound

/-!
# Savin, Theorem 3.1 and Lemmas 4.2, 4.3, unconditionally

Source: O. Savin, JAMS 2013 (arXiv 1101.5436), Theorem 3.1, Lemmas 4.2 and 4.3. The results
`exists_ellipsoid_localization_of_widthBound`, `exists_le_bU_of_widthBound`,
`exists_two_mul_bU_le_of_widthBound` assume `LargeWeightWidthBound m` (Proposition 5.1). Here it is
discharged by `largeWeightWidthBound_holds`: `largeWeightWidthBound_zero` for `m = 0`, and
`largeWeightWidthBound_of_widthLowerBound` applied to Proposition 5.2 at `k = m - 1`
(`widthLowerBound_holds`) for `m > 0`.
-/

public section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryLocalization

open MongeAmpere MongeAmpere.LocalizationClass

variable {m : ℕ}

local notation "F" => EuclideanSpace ℝ (Fin (m + 1))

variable {μ lam Lam : ℝ}

/-- **Savin, Proposition 5.1**, in the form `LargeWeightWidthBound`. -/
theorem largeWeightWidthBound_holds (m : ℕ) : LargeWeightWidthBound m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact largeWeightWidthBound_zero
  exact largeWeightWidthBound_of_widthLowerBound fun _ _ hlam hle => widthLowerBound_holds hm hlam hle (m - 1) (by omega)

/-- **Savin, Lemma 4.3**, unconditionally. -/
theorem exists_two_mul_bU_le (hμ : 0 < μ) (hlam : 0 < lam) :
    ∃ θ > 0, ∃ κ > 0, κ ≤ 1 / 2 ∧ ∀ ρ > 0, ∃ c > 0, c ≤ 1 ∧
      ∀ (e : F) (Ω : Set F) (u : F → ℝ), SavinSetting ρ μ lam Lam e Ω u →
        ∀ h, 0 < h → h ≤ c → bU Ω u e h ≤ θ →
          ∃ r, κ * h ≤ r ∧ r ≤ h ∧ 2 * bU Ω u e h ≤ bU Ω u e r :=
  exists_two_mul_bU_le_of_widthBound (largeWeightWidthBound_holds m) hμ hlam

/-- **Savin, Lemma 4.2**, unconditionally. -/
theorem exists_le_bU (hμ : 0 < μ) (hlam : 0 < lam) :
    ∀ ρ > 0, ∃ c > 0, c ≤ 1 ∧ ∃ c₁ > 0, ∀ (e : F) (Ω : Set F) (u : F → ℝ),
      SavinSetting ρ μ lam Lam e Ω u → ∀ h, 0 < h → h ≤ c → c₁ ≤ bU Ω u e h :=
  exists_le_bU_of_widthBound (largeWeightWidthBound_holds m) hμ hlam

/-- **Savin, Theorem 3.1**, unconditionally. -/
theorem exists_ellipsoid_localization (hμ : 0 < μ) (hlam : 0 < lam) :
    ∃ k₀ > 0, ∀ ρ > 0, ∃ C > 0, ∃ K > 0, ∃ K₃ > 0, ∃ c > 0, ∃ k > 0, ∃ Cν > 0,
      ∀ (e : F) (Ω : Set F) (u : F → ℝ), SavinSetting ρ μ lam Lam e Ω u →
        ∀ h, 0 < h → h ≤ c → ∃ ν : F, LocalizedSectionFrame ρ μ lam Lam k₀ C K K₃ h e Ω u ν ∧
          ‖ν‖ ≤ Cν * (1 + |Real.log h|) ∧
          (∀ x ∈ closure Ω, ‖slide e ν x‖ ≤ k * Real.sqrt h → x ∈ sec Ω u h) ∧
          ∀ x ∈ sec Ω u h, ‖slide e ν x‖ < k⁻¹ * Real.sqrt h :=
  exists_ellipsoid_localization_of_widthBound (largeWeightWidthBound_holds m) hμ hlam

end MongeAmpere.BoundaryLocalization

end
