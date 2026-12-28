/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Defs.HolderNormLE
public import MongeAmpere.Compat.Hessian
public import MongeAmpere.Basic.SegmentTaylor

/-!
# `C^{2,α}` Taylor expansion along a segment

* `abs_taylor_two_le_of_holderOnWith`: if `w` is `C²` on an open `U ⊇ [x, x + z]` and
  `D(Dw)` is `α`-Hölder on `U` with constant `C`, then
  `|w (x + z) - w x - Dw(x) z - D²w(x)(z, z) / 2| ≤ C ‖z‖^{2+α} / 2`.
* `abs_taylor_two_le_of_holderNormLE`: the same from `HolderNormLE 2 α U w K`.
* Elementary powers: `rpow_two_add_le_sq`, `pow_three_le_rpow_two_add`.
* `abs_bilin_sub_le`: `|L v v - L v' v'| ≤ 3 ‖L‖ ‖v‖ |t|` for `v = v' + t ν`, `‖ν‖ = 1`,
  `|t| ≤ ‖v‖` (used to pass from full to tangential quadratic forms).

Reuse: `MongeAmpere.taylor_two_lower`, `taylor_two_upper` (the one-sided
second-order bounds of the `MongeAmpere` library) and the Hessian bridge B2
(`Compat.holderOnWith_iteratedFDeriv_two_iff`).
-/

public section

open Set Metric
open scoped NNReal

namespace MongeAmpere.BoundaryGeometry

section Powers

/-- `s^{2+α} = s^2 s^α` for `s ≥ 0`. -/
theorem rpow_two_add_eq {s α : ℝ} (hs : 0 ≤ s) (hα : 0 ≤ α) : s ^ (2 + α) = s ^ 2 * s ^ α := by
  rw [Real.rpow_add' hs (by linarith), Real.rpow_two]

/-- For `0 ≤ s ≤ 1` and `α ≥ 0`: `s^{2+α} ≤ s^2`. -/
theorem rpow_two_add_le_sq {s α : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hα : 0 ≤ α) :
    s ^ (2 + α) ≤ s ^ 2 := by
  rw [rpow_two_add_eq hs0 hα]
  have : s ^ α ≤ 1 := Real.rpow_le_one hs0 hs1 hα
  nlinarith [sq_nonneg s]

/-- For `0 ≤ s ≤ 1` and `α ≤ 1`: `s^3 ≤ s^{2+α}`. -/
theorem pow_three_le_rpow_two_add {s α : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) : s ^ 3 ≤ s ^ (2 + α) := by
  rw [rpow_two_add_eq hs0 hα0]
  have h : s ≤ s ^ α := by
    have := Real.rpow_le_rpow_of_exponent_ge' hs0 hs1 hα0 hα1
    simpa using this
  have : s ^ 3 = s ^ 2 * s := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg s)

end Powers

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `|L v v - L v' v'| ≤ 3 ‖L‖ ‖v‖ |t|` when `v = v' + t ν`, `‖ν‖ = 1` and `|t| ≤ ‖v‖`. -/
theorem abs_bilin_sub_le (L : F →L[ℝ] F →L[ℝ] ℝ) {v v' ν : F} {t : ℝ} (hv : v = v' + t • ν)
    (hν : ‖ν‖ = 1) (ht : |t| ≤ ‖v‖) : |L v v - L v' v'| ≤ 3 * ‖L‖ * ‖v‖ * |t| := by
  have hv' : v' = v - t • ν := by rw [hv]; abel
  have hnv' : ‖v'‖ ≤ 2 * ‖v‖ := by
    rw [hv']
    calc ‖v - t • ν‖ ≤ ‖v‖ + ‖t • ν‖ := norm_sub_le _ _
      _ = ‖v‖ + |t| := by rw [norm_smul, hν, Real.norm_eq_abs, mul_one]
      _ ≤ 2 * ‖v‖ := by linarith
  have e : L v v - L v' v' = L (t • ν) v + L v' (t • ν) := by
    rw [hv']
    simp only [map_sub, sub_apply]
    ring
  rw [e]
  have h1 : |L (t • ν) v| ≤ ‖L‖ * |t| * ‖v‖ := by
    have := L.le_opNorm₂ (t • ν) v
    rw [norm_smul, hν, Real.norm_eq_abs, mul_one] at this
    simpa [Real.norm_eq_abs] using this
  have h2 : |L v' (t • ν)| ≤ ‖L‖ * (2 * ‖v‖) * |t| := by
    have := L.le_opNorm₂ v' (t • ν)
    rw [norm_smul, hν, Real.norm_eq_abs, mul_one] at this
    refine (by simpa [Real.norm_eq_abs] using this : |L v' (t • ν)| ≤ ‖L‖ * ‖v'‖ * |t|).trans ?_
    gcongr
  calc |L (t • ν) v + L v' (t • ν)| ≤ |L (t • ν) v| + |L v' (t • ν)| := abs_add_le _ _
    _ ≤ ‖L‖ * |t| * ‖v‖ + ‖L‖ * (2 * ‖v‖) * |t| := add_le_add h1 h2
    _ = 3 * ‖L‖ * ‖v‖ * |t| := by ring

/-- **`C^{2,α}` Taylor bound along a segment.** If `w` is `C²` on an open set `U` containing the
segment `[x, x + z]` and `D(Dw)` is `α`-Hölder on `U` with constant `C`, then
`|w (x + z) - w x - Dw(x) z - D²w(x)(z, z) / 2| ≤ C ‖z‖^{2+α} / 2`. -/
theorem abs_taylor_two_le_of_holderOnWith {w : F → ℝ} {U : Set F} (hU : IsOpen U)
    (hw : ContDiffOn ℝ 2 w U) {C α : ℝ≥0}
    (hhol : HolderOnWith C α (fderiv ℝ (fderiv ℝ w)) U) {x z : F}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • z ∈ U) :
    |w (x + z) - w x - fderiv ℝ w x z - fderiv ℝ (fderiv ℝ w) x z z / 2| ≤
      C * ‖z‖ ^ (2 + (α : ℝ)) / 2 := by
  have hx : x ∈ U := by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩
  set B := fderiv ℝ (fderiv ℝ w) x z z
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      |fderiv ℝ (fderiv ℝ w) (x + t • z) z z - B| ≤ C * ‖z‖ ^ (2 + (α : ℝ)) := by
    intro t ht
    have hd := hhol.dist_le (hseg t ht) hx
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1] at hd
    have hz : (t * ‖z‖) ^ (α : ℝ) ≤ ‖z‖ ^ (α : ℝ) :=
      Real.rpow_le_rpow (mul_nonneg ht.1 (norm_nonneg z)) (by nlinarith [ht.2, norm_nonneg z])
        α.coe_nonneg
    have e : fderiv ℝ (fderiv ℝ w) (x + t • z) z z - B =
        (fderiv ℝ (fderiv ℝ w) (x + t • z) - fderiv ℝ (fderiv ℝ w) x) z z := by
      simp [B]
    rw [e]
    have := (fderiv ℝ (fderiv ℝ w) (x + t • z) - fderiv ℝ (fderiv ℝ w) x).le_opNorm₂ z z
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    rw [rpow_two_add_eq (norm_nonneg z) α.coe_nonneg]
    calc ‖fderiv ℝ (fderiv ℝ w) (x + t • z) - fderiv ℝ (fderiv ℝ w) x‖ * ‖z‖ * ‖z‖
        ≤ C * (t * ‖z‖) ^ (α : ℝ) * ‖z‖ * ‖z‖ := by gcongr
      _ ≤ C * ‖z‖ ^ (α : ℝ) * ‖z‖ * ‖z‖ := by gcongr
      _ = C * (‖z‖ ^ 2 * ‖z‖ ^ (α : ℝ)) := by ring
  have hlo := MongeAmpere.taylor_two_lower hU hw hseg
    (a := B - C * ‖z‖ ^ (2 + (α : ℝ))) fun t ht => by
      linarith [(abs_le.1 (hbound t ht)).1]
  have hup := MongeAmpere.taylor_two_upper hU hw hseg
    (b := B + C * ‖z‖ ^ (2 + (α : ℝ))) fun t ht => by
      linarith [(abs_le.1 (hbound t ht)).2]
  rw [abs_le]
  constructor <;> linarith

/-- **`C^{2,α}` Taylor bound from `HolderNormLE`.** If `‖w‖_{C^{2,α}(U)} ≤ K` on an open set `U`
containing the segment `[x, x + z]`, then
`|w (x + z) - w x - Dw(x) z - D²w(x)(z, z) / 2| ≤ K ‖z‖^{2+α} / 2`. -/
theorem abs_taylor_two_le_of_holderNormLE {d : ℕ} {w : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {α K : ℝ≥0}
    (hw : HolderNormLE 2 α U w K) {x z : EuclideanSpace ℝ (Fin d)}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • z ∈ U) :
    |w (x + z) - w x - fderiv ℝ w x z - fderiv ℝ (fderiv ℝ w) x z z / 2| ≤
      K * ‖z‖ ^ (2 + (α : ℝ)) / 2 :=
  abs_taylor_two_le_of_holderOnWith hU (by exact_mod_cast hw.1)
    (Compat.holderOnWith_iteratedFDeriv_two_iff.1 hw.2.2) hseg

/-- The first and second derivative bounds contained in `HolderNormLE 2 α U w K`. -/
theorem norm_fderiv_le_of_holderNormLE {d : ℕ} {w : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {α K : ℝ≥0} (hw : HolderNormLE 2 α U w K)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) : ‖fderiv ℝ w x‖ ≤ K := by
  have := hw.2.1 1 (by norm_num) x hx
  rwa [Compat.iteratedFDeriv_one_eq, LinearIsometryEquiv.norm_map] at this

theorem norm_fderiv_fderiv_le_of_holderNormLE {d : ℕ} {w : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {α K : ℝ≥0} (hw : HolderNormLE 2 α U w K)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) : ‖fderiv ℝ (fderiv ℝ w) x‖ ≤ K := by
  have := hw.2.1 2 le_rfl x hx
  rwa [Compat.norm_iteratedFDeriv_two] at this

end MongeAmpere.BoundaryGeometry

end
