/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.NormalizedWidthLowerBound
public import MongeAmpere.Boundary.Localization.WidthBoundOfSlidingBound

/-!
# `LargeWeightWidthBound` from Proposition 5.1

`largeWeightWidthBound_of_widthLowerBound` derives the premise `LargeWeightWidthBound m` (used in
Lemmas 4.2, 4.3, Thm 3.1) from `exists_le_bOf_of_widthLowerBound`
(`Boundary/Localization/WidthBoundOfSlidingBound.lean`), given Proposition 5.2 at the top level
`k = m - 1` for all `0 < λ ≤ Λ`.

* `IsClassDSigma → IsClassD` is the first projection.
* `m = 0` (`n = 1`): `LargeWeightWidthBound 0` holds outright, since its hypothesis `∃ i : Fin 0, …`
  is false (`largeWeightWidthBound_zero`).
-/

public section

namespace MongeAmpere.BoundaryLocalization

open MongeAmpere.LocalizationClass

/-- `LargeWeightWidthBound 0` is vacuous: there is no weight `aᵢ` to be large. -/
theorem largeWeightWidthBound_zero : LargeWeightWidthBound 0 := fun _ _ _ _ _ _ _ _ =>
  ⟨1, one_pos, fun _ _ _ _ _ _ _ _ ⟨i, _⟩ => i.elim0⟩

/-- **Adapter**: Proposition 5.1 (`exists_le_bOf_of_widthLowerBound`) gives
`LargeWeightWidthBound m`. -/
theorem largeWeightWidthBound_of_widthLowerBound {m : ℕ}
    (h52 : ∀ lam Lam : ℝ, 0 < lam → lam ≤ Lam → WidthLowerBound m lam Lam (m - 1)) :
    LargeWeightWidthBound m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact largeWeightWidthBound_zero
  intro μ lam Lam M _ hlam hle _
  obtain ⟨Cs, hCs, H⟩ := exists_le_bOf_of_widthLowerBound hm hlam hle (h52 lam Lam hlam hle) μ M
  exact ⟨Cs, zero_lt_one.trans_le hCs, fun σ a Ω u φ G hD hσ hi => H σ a Ω u φ G hD.1 hσ hi⟩

end MongeAmpere.BoundaryLocalization

end
