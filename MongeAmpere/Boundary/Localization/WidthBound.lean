/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.SlidingBound

/-!
# Savin, Propositions 5.2 and 5.1

Source: O. Savin, JAMS 2013 (arXiv 1101.5436), §5, p. 17–24. The unconditional forms of
`widthLowerBound_of_slidingBound` and `exists_le_bOf_of_slidingBound`
(`Boundary/Localization/WidthBoundOfSlidingBound.lean`), with Lemma 5.6 from
`slidingBoundOfWidthBound_holds` (`SlidingBoundOfWidthBound`).
-/

public section

open Set

namespace MongeAmpere.LocalizationClass

open MongeAmpere.BoundaryViscosity

variable {m : ℕ} {lam Lam : ℝ}

/-- **Savin, Proposition 5.2** (p. 18–24) for every `k ≤ n - 2`. -/
theorem widthLowerBound_holds (hm : 0 < m) (hlam : 0 < lam) (hle : lam ≤ Lam) :
    ∀ k, k < m → WidthLowerBound m lam Lam k :=
  widthLowerBound_of_slidingBound hm hlam hle (slidingBoundOfWidthBound_holds hlam hle)

/-- **Savin, Proposition 5.1** (p. 17). -/
theorem exists_le_bOf_of_large_weight (hm : 0 < m) (hlam : 0 < lam) (hle : lam ≤ Lam) (μ M : ℝ) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ (σ : ℝ) (a : Fin m → EReal) (Ω : Set (Ep m)) (u : Ep m → ℝ)
      (φ : Ep m → EReal) (G : Set (Ep m)), IsClassD μ σ lam Lam a Ω u φ G → σ ≤ Cs⁻¹ →
        (∃ i, (Cs : EReal) ≤ a i) → ∃ h, Cs⁻¹ ≤ h ∧ h ≤ 1 ∧ M ≤ bOf Ω u h :=
  exists_le_bOf_of_slidingBound hm hlam hle (slidingBoundOfWidthBound_holds hlam hle) μ M

end MongeAmpere.LocalizationClass

end
