/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pogorelov.TangentialKrylovData
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.BoundaryGradientHolder
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.GradientInterpolation
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.BoundaryAuxiliary
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# The oscillation hypothesis of the localized cone estimate

`cone_estimate_local` (in `MongeAmpere.Dirichlet.Smooth.GlobalHolder.BoundaryGradientHolder`) needs a
bound `|Dφ(y) - Dφ(x)| ≤ T₀ |H(y) - H(x)| + L |y - x|`. In a half-domain setting
`norm_fderiv_tangentPhi_sub_le` supplies it for `φ = φ_τ`, `H = D²u`.
-/

public section

open Set Metric Filter Topology
open scoped InnerProductSpace

namespace MongeAmpere.HalfDomainPogorelov

open MongeAmpere

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

namespace HalfDomainSetting

variable {δ k : ℝ} {e : EuclideanSpace ℝ (Fin n)} {Ω V : Set (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → ℝ}

theorem tangentField_sub (δ : ℝ) (e τ x y : E) :
    tangentField δ e τ y - tangentField δ e τ x = tangentFieldDeriv δ e τ (y - x) := by
  rw [tangentField_def, tangentField_def, tangentFieldDeriv_apply, inner_sub_right,
    inner_sub_right, real_inner_comm e y, real_inner_comm e x, real_inner_comm τ y,
    real_inner_comm τ x]
  module

/-- `|Du(y) - Du(x)| ≤ C₃ |y - x|` on `Ω̄ ∩ B̄_{r₃}`. -/
theorem norm_fderiv_sub_le (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2)
    (hδs : δ ≤ deltaSmall n k) {x y : E} (hx : x ∈ closure Ω) (hxr : ‖x‖ ≤ pogRadius n k)
    (hy : y ∈ closure Ω) (hyr : ‖y‖ ≤ pogRadius n k) :
    ‖fderiv ℝ u y - fderiv ℝ u x‖ ≤ hessBound n k * ‖y - x‖ := by
  set s := closure Ω ∩ closedBall (0 : E) (pogRadius n k) with hs
  have hsc : Convex ℝ s := h.convex.closure.inter (convex_closedBall 0 _)
  have hmem : ∀ w, w ∈ closure Ω → ‖w‖ ≤ pogRadius n k → w ∈ s := fun w hw hwr =>
    ⟨hw, by rwa [mem_closedBall, dist_zero_right]⟩
  have hdiff : ∀ w ∈ s, DifferentiableAt ℝ (fderiv ℝ u) w := fun w hw =>
    ((h.contDiffAt hw.1).fderiv_right (m := 3) (by norm_num)).differentiableAt (by norm_num)
  have hbd : ∀ w ∈ s, ‖fderiv ℝ (fderiv ℝ u) w‖ ≤ hessBound n k := fun w hw => by
    rw [← norm_hessian_eq]
    exact h.norm_hessian_le hδ2 hδs hw.1 (by
      have := hw.2; rwa [mem_closedBall, dist_zero_right] at this)
  exact hsc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) hdiff hbd (hmem x hx hxr)
    (hmem y hy hyr)

/-- **Oscillation of `Dφ_τ`**: `|Dφ_τ(y) - Dφ_τ(x)| ≤ 2 |D²u(y) - D²u(x)| + (2 C₃ + 1) |y - x|`
on `Ω̄ ∩ B̄_{r₃}`. -/
theorem norm_fderiv_tangentPhi_sub_le (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2)
    (hδs : δ ≤ deltaSmall n k) {τ : E} (hτ : ‖τ‖ ≤ 1) {x y : E} (hx : x ∈ closure Ω)
    (hxr : ‖x‖ ≤ pogRadius n k) (hy : y ∈ closure Ω) (hyr : ‖y‖ ≤ pogRadius n k) :
    ‖fderiv ℝ (tangentPhi δ e τ u) y - fderiv ℝ (tangentPhi δ e τ u) x‖ ≤
      2 * ‖hessian u y - hessian u x‖ + (2 * hessBound n k + 1) * ‖y - x‖ := by
  have hk := h.k_pos
  have hδ := h.delta_nonneg
  have he := h.norm_e
  have hyk : ‖y‖ ≤ k / 2 := hyr.trans (pogRadius_le hk h.k_le_one)
  have hy1 : ‖y‖ ≤ 1 := by linarith [h.k_le_one]
  have hHx := h.norm_hessian_le hδ2 hδs hx hxr
  have hTy := norm_tangentField_le hδ hδ2 he hτ hy1
  have hDT := opNorm_tangentFieldDeriv_le hδ hδ2 he hτ
  have hDu := h.norm_fderiv_sub_le hδ2 hδs hx hxr hy hyr
  have hK := hessBound_pos n hk
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  set T := tangentFieldDeriv δ e τ with hTdef
  have hid : (fderiv ℝ (tangentPhi δ e τ u) y - fderiv ℝ (tangentPhi δ e τ u) x) v =
      ⟪(hessian u y - hessian u x) v, tangentField δ e τ y⟫_ℝ + ⟪hessian u x v, T (y - x)⟫_ℝ +
        (fderiv ℝ u y - fderiv ℝ u x) (T v) +
        (δ * ⟪y - x, e⟫_ℝ * ⟪τ, v⟫_ℝ + δ * ⟪y - x, τ⟫_ℝ * ⟪e, v⟫_ℝ) := by
    rw [sub_apply, h.fderiv_tangentPhi_apply hy, h.fderiv_tangentPhi_apply hx, ← hTdef,
      ← tangentField_sub, sub_apply, sub_apply, inner_sub_left, inner_sub_right,
      inner_sub_left, inner_sub_left]
    ring
  rw [hid, Real.norm_eq_abs]
  have h1 : |⟪(hessian u y - hessian u x) v, tangentField δ e τ y⟫_ℝ| ≤
      2 * ‖hessian u y - hessian u x‖ * ‖v‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖(hessian u y - hessian u x) v‖ * ‖tangentField δ e τ y‖
        ≤ (‖hessian u y - hessian u x‖ * ‖v‖) * 2 :=
          mul_le_mul ((hessian u y - hessian u x).le_opNorm v) hTy (norm_nonneg _)
            (by positivity)
      _ = 2 * ‖hessian u y - hessian u x‖ * ‖v‖ := by ring
  have h2 : |⟪hessian u x v, T (y - x)⟫_ℝ| ≤ hessBound n k * ‖y - x‖ * ‖v‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖hessian u x v‖ * ‖T (y - x)‖ ≤ (hessBound n k * ‖v‖) * (1 * ‖y - x‖) :=
          mul_le_mul ((hessian u x).le_of_opNorm_le hHx v) (T.le_of_opNorm_le hDT _)
            (norm_nonneg _) (by positivity)
      _ = hessBound n k * ‖y - x‖ * ‖v‖ := by ring
  have h3 : |(fderiv ℝ u y - fderiv ℝ u x) (T v)| ≤ hessBound n k * ‖y - x‖ * ‖v‖ := by
    rw [← Real.norm_eq_abs]
    calc ‖(fderiv ℝ u y - fderiv ℝ u x) (T v)‖ ≤ ‖fderiv ℝ u y - fderiv ℝ u x‖ * ‖T v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (hessBound n k * ‖y - x‖) * (1 * ‖v‖) :=
          mul_le_mul hDu (T.le_of_opNorm_le hDT v) (norm_nonneg _) (by positivity)
      _ = hessBound n k * ‖y - x‖ * ‖v‖ := by ring
  have h4 : |δ * ⟪y - x, e⟫_ℝ * ⟪τ, v⟫_ℝ + δ * ⟪y - x, τ⟫_ℝ * ⟪e, v⟫_ℝ| ≤ ‖y - x‖ * ‖v‖ := by
    have a1 : |⟪y - x, e⟫_ℝ| ≤ ‖y - x‖ :=
      (abs_real_inner_le_norm _ _).trans (by rw [he, mul_one])
    have a2 : |⟪τ, v⟫_ℝ| ≤ ‖v‖ :=
      (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg v])
    have a3 : |⟪y - x, τ⟫_ℝ| ≤ ‖y - x‖ :=
      (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg (y - x)])
    have a4 : |⟪e, v⟫_ℝ| ≤ ‖v‖ := (abs_real_inner_le_norm _ _).trans (by rw [he, one_mul])
    have b1 : |δ * ⟪y - x, e⟫_ℝ * ⟪τ, v⟫_ℝ| ≤ δ * (‖y - x‖ * ‖v‖) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hδ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul a1 a2 (abs_nonneg _) (norm_nonneg _)) hδ
    have b2 : |δ * ⟪y - x, τ⟫_ℝ * ⟪e, v⟫_ℝ| ≤ δ * (‖y - x‖ * ‖v‖) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hδ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul a3 a4 (abs_nonneg _) (norm_nonneg _)) hδ
    have := mul_nonneg (norm_nonneg (y - x)) (norm_nonneg v)
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ δ * (‖y - x‖ * ‖v‖) + δ * (‖y - x‖ * ‖v‖) := add_le_add b1 b2
      _ ≤ ‖y - x‖ * ‖v‖ := by nlinarith
  calc _ ≤ |⟪(hessian u y - hessian u x) v, tangentField δ e τ y⟫_ℝ| +
        |⟪hessian u x v, T (y - x)⟫_ℝ| + |(fderiv ℝ u y - fderiv ℝ u x) (T v)| +
        |δ * ⟪y - x, e⟫_ℝ * ⟪τ, v⟫_ℝ + δ * ⟪y - x, τ⟫_ℝ * ⟪e, v⟫_ℝ| := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ 2 * ‖hessian u y - hessian u x‖ * ‖v‖ + hessBound n k * ‖y - x‖ * ‖v‖ +
        hessBound n k * ‖y - x‖ * ‖v‖ + ‖y - x‖ * ‖v‖ := by linarith
    _ = (2 * ‖hessian u y - hessian u x‖ + (2 * hessBound n k + 1) * ‖y - x‖) * ‖v‖ := by
        ring

end HalfDomainSetting

end MongeAmpere.HalfDomainPogorelov

end
