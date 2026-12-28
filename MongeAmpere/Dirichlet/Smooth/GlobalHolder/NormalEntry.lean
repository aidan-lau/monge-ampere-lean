/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.EvansKrylov.Supergradient
import MongeAmpere.Elliptic.EvansKrylov.Directions
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# The normal–normal entry from the equation

Step B4 of the global `C^{2,α}` estimate along the continuity path.

For a uniformly elliptic `F` (the ellipticity form used in the statement of (F8b)), self-adjoint
`A`, `B` and a unit vector `ν`, write `A - B = S + s ν ⊗ ν` with `s = ⟪(A - B) ν, ν⟫`. Then
`lam |s| ≤ |F A - F B| + Lam ‖S‖` (`mul_abs_inner_le_of_ellipticity`): the `νν` entry of `A - B` is
controlled by the equation and by the other entries. No concavity is needed.
-/

public section

namespace MongeAmpere

open scoped InnerProductSpace RealInnerProductSpace

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

theorem norm_rankOne_eq_one {ν : E} (hν : ‖ν‖ = 1) : ‖MongeAmpere.rankOneSymm ν‖ = 1 :=
  le_antisymm ((MongeAmpere.norm_rankOne_le ν).trans (by rw [hν, one_pow]))
    (by have := MongeAmpere.sq_norm_le_norm_rankOne ν; rwa [hν, one_pow] at this)

theorem mul_le_of_ellipticity_of_nonneg {lam Lam : ℝ} {F : (E →L[ℝ] E) → ℝ}
    (hlam : 0 ≤ lam) (hLam : 0 ≤ Lam)
    (hell : ∀ A P : E →L[ℝ] E, IsSelfAdjoint A → P.IsPositive →
      lam * ‖P‖ ≤ F (A + P) - F A ∧ F (A + P) - F A ≤ Lam * ‖P‖)
    {B S P : E →L[ℝ] E} (hB : IsSelfAdjoint B) (hS : IsSelfAdjoint S) (hP : P.IsPositive)
    (hP1 : ‖P‖ = 1) {s : ℝ} (hs : 0 ≤ s) :
    lam * s ≤ F (B + S + s • P) - F B + Lam * ‖S‖ := by
  have h1 := (hell (B + S) (s • P) (MongeAmpere.isSA_add hB hS) (hP.smul_of_nonneg hs)).1
  have h3 : ‖s • P‖ = s := by rw [norm_smul, hP1, Real.norm_eq_abs, abs_of_nonneg hs, mul_one]
  rw [h3] at h1
  have h2 := MongeAmpere.le_add_norm_of_ellipticity hlam hLam hell (MongeAmpere.isSA_add hB hS)
    (IsSelfAdjoint.neg (R := E →L[ℝ] E) hS)
  rw [add_neg_cancel_right, norm_neg] at h2
  linarith

theorem mul_inner_le_of_ellipticity_of_nonneg {lam Lam : ℝ} {F : (E →L[ℝ] E) → ℝ}
    (hlam : 0 ≤ lam) (hLam : 0 ≤ Lam)
    (hell : ∀ A P : E →L[ℝ] E, IsSelfAdjoint A → P.IsPositive →
      lam * ‖P‖ ≤ F (A + P) - F A ∧ F (A + P) - F A ≤ Lam * ‖P‖)
    {A B : E →L[ℝ] E} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {ν : E} (hν : ‖ν‖ = 1)
    (hs : 0 ≤ ⟪(A - B) ν, ν⟫) :
    lam * ⟪(A - B) ν, ν⟫ ≤ F A - F B + Lam * ‖A - B - ⟪(A - B) ν,
        ν⟫ • MongeAmpere.rankOneSymm ν‖ := by
  have hPp : (MongeAmpere.rankOneSymm ν).IsPositive := MongeAmpere.isPositive_rankOne ν
  have hSsa : IsSelfAdjoint (A - B - ⟪(A - B) ν, ν⟫ • MongeAmpere.rankOneSymm ν) :=
    MongeAmpere.isSA_sub (MongeAmpere.isSA_sub hA hB) (MongeAmpere.isSA_smul _ hPp.isSelfAdjoint)
  have h := mul_le_of_ellipticity_of_nonneg hlam hLam hell hB hSsa hPp
    (norm_rankOne_eq_one hν) hs
  have heq : B + (A - B - ⟪(A - B) ν, ν⟫ • MongeAmpere.rankOneSymm ν) + ⟪(A - B) ν,
      ν⟫ • MongeAmpere.rankOneSymm ν = A := by
    rw [add_assoc, sub_add_cancel, add_sub_cancel]
  rwa [heq] at h

/-- **B4**: `lam |⟪(A - B) ν, ν⟫| ≤ |F A - F B| + Lam ‖A - B - ⟪(A - B) ν, ν⟫ ν ⊗ ν‖`. -/
theorem mul_abs_inner_le_of_ellipticity {lam Lam : ℝ} {F : (E →L[ℝ] E) → ℝ}
    (hlam : 0 ≤ lam) (hLam : 0 ≤ Lam)
    (hell : ∀ A P : E →L[ℝ] E, IsSelfAdjoint A → P.IsPositive →
      lam * ‖P‖ ≤ F (A + P) - F A ∧ F (A + P) - F A ≤ Lam * ‖P‖)
    {A B : E →L[ℝ] E} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {ν : E} (hν : ‖ν‖ = 1) :
    lam * |⟪(A - B) ν, ν⟫| ≤
      |F A - F B| + Lam * ‖A - B - ⟪(A - B) ν, ν⟫ • MongeAmpere.rankOneSymm ν‖ := by
  rcases le_total 0 ⟪(A - B) ν, ν⟫ with hs | hs
  · rw [abs_of_nonneg hs]
    have := mul_inner_le_of_ellipticity_of_nonneg hlam hLam hell hA hB hν hs
    linarith [le_abs_self (F A - F B)]
  · have hs' : 0 ≤ ⟪(B - A) ν, ν⟫ := by
      rw [← neg_sub, neg_apply, inner_neg_left]; linarith
    have := mul_inner_le_of_ellipticity_of_nonneg hlam hLam hell hB hA hν hs'
    have hrel : ⟪(B - A) ν, ν⟫ = -⟪(A - B) ν, ν⟫ := by
      rw [← neg_sub, neg_apply, inner_neg_left]
    have hnorm : ‖B - A - ⟪(B - A) ν, ν⟫ • MongeAmpere.rankOneSymm ν‖ =
        ‖A - B - ⟪(A - B) ν, ν⟫ • MongeAmpere.rankOneSymm ν‖ := by
      rw [← norm_neg, hrel]
      congr 1
      ext v
      simp only [neg_apply, sub_apply, smul_apply, neg_smul]
      abel_nf
    rw [hnorm, hrel] at this
    rw [abs_of_nonpos hs]
    have := neg_abs_le (F A - F B)
    linarith

end MongeAmpere

end
