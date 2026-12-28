/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Defs.MongeAmpereSection
import Mathlib.Tactic.Linarith

/-!
# Elementary properties of sections

`x ∈ S_t(V, x)`, sections increase with the height, and they lie in the domain.
-/

public section

open Set

namespace MongeAmpere

variable {d : ℕ}

/-- `x ∈ S_t(V, x)` for `x ∈ G` and `t > 0`. -/
theorem mem_mongeAmpereSection_self {G : Set (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} (hx : x ∈ G)
    (ht : 0 < t) : x ∈ mongeAmpereSection G V x t :=
  ⟨hx, by simp [ht]⟩

/-- Sections increase with the height. -/
theorem mongeAmpereSection_mono {G : Set (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {s t : ℝ} (hst : s ≤ t) :
    mongeAmpereSection G V x s ⊆ mongeAmpereSection G V x t := fun _ ⟨hy, h⟩ =>
  ⟨hy, by linarith⟩

theorem mongeAmpereSection_subset (G : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    mongeAmpereSection G V x t ⊆ G := fun _ h => h.1

end MongeAmpere

end
