/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.LinearDirichlet.HolderBound
public import MongeAmpere.Elliptic.Schauder.Interior.Interpolation
import Mathlib.Analysis.Calculus.MeanValue
import MongeAmpere.Elliptic.Schauder.Interior.AbsorptionStep

/-!
# Lipschitz bounds and global interpolation

Part of step L2 of the linear Schauder theory used in the continuity method for (F7).

## Main results

* `CAlphaBound.of_fderiv_le`: a `C¹` function with `|f| ≤ M`, `‖Df‖ ≤ L` on a convex set of
  diameter `≤ D` satisfies `CAlphaBound s f α (max M (L D^{1-α}))`.
* `norm_fderiv_sub_le_of_hess`: `Du` is `S`-Lipschitz on a convex open set where `‖D²u‖ ≤ S`.
* `norm_hess_le_interp_convex`, `norm_fderiv_le_interp_convex`: interpolation up to the boundary
  of a convex open set `U` containing a ball `B_r(c)`, by moving the base point towards `c`.
* `exists_interp_convex`: the `ε`-form `‖D²u‖₀ ≤ ε [D²u]_β + C_ε |u|₀`,
  `‖Du‖₀ ≤ ε [D²u]_β + C_ε |u|₀` on such a set (`C_ε` depends on `ε, β, r, R` only).
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- A `C¹` function on a convex set is `C^α` with the Lipschitz constant `L`. -/
theorem CAlphaBound.of_fderiv_le {s : Set (E n)} {f : (E n) → ℝ} {α M L D : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hL : 0 ≤ L) (hs : Convex ℝ s)
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x) (hM : ∀ x ∈ s, |f x| ≤ M)
    (hDf : ∀ x ∈ s, ‖fderiv ℝ f x‖ ≤ L) (hD : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) :
    CAlphaBound s f α (max M (L * D ^ (1 - α))) :=
  CAlphaBound.of_lipschitz hα₀ hα₁ hL hM (fun x hx y hy => by
    have := hs.norm_image_sub_le_of_norm_fderiv_le hf hDf hy hx
    rwa [← Real.norm_eq_abs, ← dist_eq_norm]) hD

/-- `Du` is `S`-Lipschitz on a convex open set where `‖D²u‖ ≤ S`. -/
theorem norm_fderiv_sub_le_of_hess {U : Set (E n)} (hUo : IsOpen U) (hUc : Convex ℝ U)
    {u : (E n) → ℝ} (hu : ContDiffOn ℝ 2 u U) {S : ℝ}
    (hS : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ S) {x y : E n} (hx : x ∈ U) (hy : y ∈ U) :
    ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ S * ‖x - y‖ := by
  have hd : ∀ z ∈ U, DifferentiableAt ℝ (fderiv ℝ u) z := fun z hz =>
    ((hu.fderiv_of_isOpen hUo (m := 1) (by norm_num)).differentiableOn
      (by norm_num)).differentiableAt (hUo.mem_nhds hz)
  exact hUc.norm_image_sub_le_of_norm_fderiv_le hd hS hy hx

/-- Moving towards the centre of an interior ball: for `x ∈ U`, `0 < t ≤ 1`, the closed ball of
radius `t r / 2` around `x + t (c - x)` lies in `U`. -/
theorem closedBall_shift_subset {U : Set (E n)} (hUc : Convex ℝ U) {c x : E n} {r t : ℝ}
    (hr : 0 < r) (hcU : ball c r ⊆ U) (hx : x ∈ U) (ht : 0 < t) (ht1 : t ≤ 1) :
    closedBall (x + t • (c - x)) (t * r / 2) ⊆ U := by
  intro q hq
  rw [mem_closedBall, dist_eq_norm] at hq
  set w : E n := c + t⁻¹ • (q - (x + t • (c - x))) with hw
  have hwU : w ∈ U := by
    apply hcU
    rw [mem_ball, dist_eq_norm, hw, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.2 ht.le)]
    calc t⁻¹ * ‖q - (x + t • (c - x))‖ ≤ t⁻¹ * (t * r / 2) :=
          mul_le_mul_of_nonneg_left hq (inv_nonneg.2 ht.le)
      _ = r / 2 := by field_simp
      _ < r := by linarith
  have e : q = (1 - t) • x + t • w := by
    rw [hw, smul_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    module
  rw [e]
  exact hUc hx hwU (by linarith) ht.le (by ring)

/-- **Hessian interpolation up to the boundary** of a convex open set containing `B_r(c)`. -/
theorem norm_hess_le_interp_convex {U : Set (E n)} (hUo : IsOpen U) (hUc : Convex ℝ U)
    {c : E n} {r R : ℝ} (hr : 0 < r) (hcU : ball c r ⊆ U) {u : (E n) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) {M K β : ℝ} (hβ : 0 ≤ β) (hK0 : 0 ≤ K)
    (hM : ∀ p ∈ U, |u p| ≤ M)
    (hK : ∀ p ∈ U, ∀ q ∈ U, ‖fderiv ℝ (fderiv ℝ u) p - fderiv ℝ (fderiv ℝ u) q‖ ≤
      K * ‖p - q‖ ^ β)
    {x : E n} (hx : x ∈ U) (hxR : ‖x - c‖ ≤ R) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖fderiv ℝ (fderiv ℝ u) x‖ ≤
      2 * (4 * M / (t * r / 2) ^ 2 + 2 * K * (t * r / 2) ^ β) + K * (t * R) ^ β := by
  set x' := x + t • (c - x) with hx'
  have hB := closedBall_shift_subset hUc hr hcU hx ht ht1
  have hx'U : x' ∈ U := hB (mem_closedBall_self (by positivity))
  have h1 := norm_hess_le_interp hUo hu (x := x') (t := t * r / 2) (by positivity) hβ hK0 hB
    (fun p hp => hM p (hB hp)) (fun q hq => hK q (hB hq) x' hx'U)
  have h2 := hK x hx x' hx'U
  have hd : ‖x - x'‖ ≤ t * R := by
    rw [hx', sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.le, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left hxR ht.le
  have h3 : ‖x - x'‖ ^ β ≤ (t * R) ^ β := Real.rpow_le_rpow (norm_nonneg _) hd hβ
  have h4 := norm_le_norm_add_norm_sub' (fderiv ℝ (fderiv ℝ u) x) (fderiv ℝ (fderiv ℝ u) x')
  have h5 := mul_le_mul_of_nonneg_left h3 hK0
  rw [norm_sub_rev] at h4
  linarith [norm_sub_rev (fderiv ℝ (fderiv ℝ u) x) (fderiv ℝ (fderiv ℝ u) x')]

/-- **Gradient interpolation up to the boundary** of a convex open set containing `B_r(c)`. -/
theorem norm_fderiv_le_interp_convex {U : Set (E n)} (hUo : IsOpen U) (hUc : Convex ℝ U)
    {c : E n} {r R : ℝ} (hr : 0 < r) (hcU : ball c r ⊆ U) {u : (E n) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) {M S : ℝ} (hM : ∀ p ∈ U, |u p| ≤ M)
    (hS : ∀ p ∈ U, ‖fderiv ℝ (fderiv ℝ u) p‖ ≤ S)
    {x : E n} (hx : x ∈ U) (hxR : ‖x - c‖ ≤ R) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖fderiv ℝ u x‖ ≤ M / (t * r / 2) + S * (t * r / 2) + S * (t * R) := by
  set x' := x + t • (c - x) with hx'
  have hB := closedBall_shift_subset hUc hr hcU hx ht ht1
  have hx'U : x' ∈ U := hB (mem_closedBall_self (by positivity))
  have h1 := norm_fderiv_le_interp hUo hu (x := x') (t := t * r / 2) (by positivity) hB
    (fun p hp => hM p (hB hp)) (fun q hq => hS q (hB hq))
  have h2 := norm_fderiv_sub_le_of_hess hUo hUc hu hS hx hx'U
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS x hx)
  have hd : ‖x - x'‖ ≤ t * R := by
    rw [hx', sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.le, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left hxR ht.le
  have h4 := norm_le_norm_add_norm_sub' (fderiv ℝ u x) (fderiv ℝ u x')
  have h5 := mul_le_mul_of_nonneg_left hd hS0
  rw [norm_sub_rev] at h4
  linarith [norm_sub_rev (fderiv ℝ u x) (fderiv ℝ u x')]

/-- **Interpolation, `ε`-form**, on a convex open set `U` with `B_r(c) ⊆ U ⊆ B̄_R(c)`:
`‖D²u‖₀ ≤ ε [D²u]_β + C_ε |u|₀` and `‖Du‖₀ ≤ ε [D²u]_β + C_ε |u|₀`. -/
theorem exists_interp_convex {r R β ε : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hβ : 0 < β)
    (hε : 0 < ε) :
    ∃ Cε : ℝ, 0 ≤ Cε ∧ ∀ (U : Set (E n)) (c : E n) (u : (E n) → ℝ) (M K : ℝ),
      IsOpen U → Convex ℝ U → ball c r ⊆ U → (∀ x ∈ U, ‖x - c‖ ≤ R) →
      ContDiffOn ℝ 2 u U → 0 ≤ K → (∀ p ∈ U, |u p| ≤ M) →
      (∀ p ∈ U, ∀ q ∈ U, ‖fderiv ℝ (fderiv ℝ u) p - fderiv ℝ (fderiv ℝ u) q‖ ≤
        K * ‖p - q‖ ^ β) →
      ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε * K + Cε * M ∧
        ‖fderiv ℝ u x‖ ≤ ε * K + Cε * M := by
  -- first an `ε'` for the Hessian, with `ε' (r/2 + R) ≤ ε`
  set ε' := min ε (ε / (r / 2 + R)) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by positivity)
  set Q := 4 * (r / 2) ^ β + R ^ β with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have htend : Tendsto (fun t : ℝ => t ^ β * Q) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_rpow_nhdsGT_zero hβ).mul_const Q
  obtain ⟨t, ht0, ht1, htε⟩ := exists_small htend hε'0 one_pos
  set C₂ := 32 / (t * r) ^ 2 with hC₂
  set C₁ := 2 / r + C₂ * (r / 2 + R) with hC₁
  refine ⟨max C₂ C₁, by positivity, ?_⟩
  intro U c u M K hUo hUc hcU hUR hu hK0 hM hK x hx
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x hx)
  -- the Hessian bound at every point
  have hess : ∀ p ∈ U, ‖fderiv ℝ (fderiv ℝ u) p‖ ≤ ε' * K + C₂ * M := by
    intro p hp
    have h := norm_hess_le_interp_convex hUo hUc hr hcU hu hβ.le hK0 hM hK hp (hUR p hp) ht0 ht1
    have e1 : (t * r / 2) ^ β = t ^ β * (r / 2) ^ β := by
      rw [mul_div_assoc, Real.mul_rpow ht0.le (by positivity)]
    have e2 : (t * R) ^ β = t ^ β * R ^ β := Real.mul_rpow ht0.le hR
    have e3 : 2 * (4 * M / (t * r / 2) ^ 2 + 2 * K * (t * r / 2) ^ β) + K * (t * R) ^ β =
        K * (t ^ β * Q) + C₂ * M := by
      rw [e1, e2, hQ, hC₂]; field_simp; ring
    rw [e3] at h
    have := mul_le_mul_of_nonneg_left htε hK0
    linarith [mul_comm ε' K]
  have hS0 : 0 ≤ ε' * K + C₂ * M := (norm_nonneg _).trans (hess x hx)
  have hmax2 : C₂ * M ≤ max C₂ C₁ * M := mul_le_mul_of_nonneg_right (le_max_left _ _) hM0
  have hmax1 : C₁ * M ≤ max C₂ C₁ * M := mul_le_mul_of_nonneg_right (le_max_right _ _) hM0
  have hε'ε : ε' ≤ ε := min_le_left _ _
  refine ⟨?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right hε'ε hK0
    linarith [hess x hx]
  · have h := norm_fderiv_le_interp_convex hUo hUc hr hcU hu hM hess hx (hUR x hx)
      one_pos le_rfl
    have e : M / (1 * r / 2) + (ε' * K + C₂ * M) * (1 * r / 2) +
        (ε' * K + C₂ * M) * (1 * R) = ε' * (r / 2 + R) * K + C₁ * M := by
      rw [hC₁]; field_simp; ring
    rw [e] at h
    have h3 : ε' * (r / 2 + R) ≤ ε := by
      have : ε' ≤ ε / (r / 2 + R) := min_le_right _ _
      rwa [le_div_iff₀ (by positivity)] at this
    have := mul_le_mul_of_nonneg_right h3 hK0
    linarith

end MongeAmpere

end
