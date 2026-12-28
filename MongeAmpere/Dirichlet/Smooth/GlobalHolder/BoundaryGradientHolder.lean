/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Basic.Hessian
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.BoundaryAuxiliary
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.GradientInterpolation
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Pointwise Hölder bound for the gradient at the boundary

Step B2 of the global `C^{2,α}` estimate along the continuity path.

Abstract form of the upgrade of the boundary Taylor expansion (B1) to a pointwise Hölder bound for
`Dφ`, using the interpolation inequality B3 and an interior Hölder bound for a "Hessian" `Hs` that
controls the oscillation of `Dφ`:

* `cone_estimate_local`: the estimate below, with every hypothesis required only on the ball
  `B_{κ|x - x̄|}(x)` and at the single boundary point `x̄`;
* `cone_estimate`: at `x ∈ U`, `x̄ ∈ ∂U` with `B_{κ|x - x̄|}(x) ⊆ U`, `|x - x̄| ≤ 1`:
  `‖Dφ(x) - Dφ(x̄)‖ ≤ (32 C_T / κ + T₀ C_E + L) |x - x̄|^{α₁ ᾱ / 2}`
  (B3 on `B_s(x)`, `s = κ |x - x̄|^{1 + α₁/2} / 4`);
* `exists_boundary_holder_of_taylor`: the same bound (with another constant) for every
  `x ∈ closure U`, `x̄ ∈ ∂U`, for a bounded convex domain (nearest boundary point, and an interior
  point on the segment towards a fixed interior ball for pairs of boundary points).
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Localized cone estimate.** -/
theorem cone_estimate_local {φ : E → ℝ} {Hs : E → E →L[ℝ] E}
    {CT T0 L CE α₁ ᾱ κ : ℝ} (hCT : 0 ≤ CT) (hT0 : 0 ≤ T0) (hL : 0 ≤ L) (hCE : 0 ≤ CE)
    (hα₁ : 0 < α₁) (hα₁1 : α₁ ≤ 1) (hᾱ : 0 < ᾱ) (hᾱ1 : ᾱ ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    {x xb : E} (hR0 : 0 < ‖x - xb‖) (hR1 : ‖x - xb‖ ≤ 1)
    (hd : ∀ y ∈ ball x (κ * ‖x - xb‖), DifferentiableAt ℝ φ y)
    (hT : ∀ y ∈ ball x (κ * ‖x - xb‖),
      |φ y - fderiv ℝ φ xb (y - xb)| ≤ CT * ‖y - xb‖ ^ (1 + α₁))
    (hO : ∀ y ∈ ball x (κ * ‖x - xb‖),
      ‖fderiv ℝ φ y - fderiv ℝ φ x‖ ≤ T0 * ‖Hs y - Hs x‖ + L * ‖y - x‖)
    (hI : ∀ y ∈ ball x (κ * ‖x - xb‖ / 2),
      ‖Hs y - Hs x‖ ≤ CE * (dist y x / (κ * ‖x - xb‖)) ^ ᾱ) :
    ‖fderiv ℝ φ x - fderiv ℝ φ xb‖ ≤ (32 * CT / κ + T0 * CE + L) * ‖x - xb‖ ^ (α₁ / 2 * ᾱ) := by
  obtain ⟨R, hRdef⟩ : ∃ R, R = ‖x - xb‖ := ⟨_, rfl⟩
  rw [← hRdef] at hR1 hR0 hd hT hO hI ⊢
  set β : ℝ := α₁ / 2 with hβ
  have hβ0 : 0 < β := by positivity
  obtain ⟨Rβ, hRβ⟩ : ∃ Rβ, Rβ = R ^ β := ⟨_, rfl⟩
  have hRβ0 : 0 < Rβ := hRβ ▸ Real.rpow_pos_of_pos hR0 β
  have hRβ1 : Rβ ≤ 1 := hRβ ▸ Real.rpow_le_one hR0.le hR1 hβ0.le
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = κ * R := ⟨_, rfl⟩
  rw [← hρ] at hd hT hO hI
  have hρ0 : 0 < ρ := hρ ▸ mul_pos hκ hR0
  have hρR : ρ ≤ R := hρ ▸ (mul_le_of_le_one_left hR0.le hκ1)
  obtain ⟨s, hs⟩ : ∃ s, s = ρ * Rβ / 4 := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hsρ : s ≤ ρ / 4 := by
    rw [hs]; exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hρ0.le hRβ1) (by norm_num)
  have hsub : closedBall x s ⊆ ball x (ρ / 2) := closedBall_subset_ball (by linarith)
  have hsubB : closedBall x s ⊆ ball x ρ := hsub.trans (ball_subset_ball (by linarith))
  set ℓ := fderiv ℝ φ xb with hℓ
  set v : E → ℝ := fun y => φ y - ℓ y + ℓ xb with hv
  have hveq : ∀ y, v y = φ y - ℓ (y - xb) := fun y => by simp only [hv, map_sub]; ring
  have hvd : ∀ y ∈ closedBall x s, HasFDerivAt v (fderiv ℝ φ y - ℓ) y := fun y hy =>
    (((hd y (hsubB hy)).hasFDerivAt.sub ℓ.hasFDerivAt).add_const _)
  set M : ℝ := 4 * CT * (R * Rβ * Rβ) with hM
  have hvM : ∀ y ∈ closedBall x s, |v y| ≤ M := by
    intro y hy
    rw [hveq]
    refine (hT y (hsubB hy)).trans ?_
    have hy1 : ‖y - xb‖ ≤ 2 * R := by
      have : ‖y - x‖ ≤ s := by rw [← dist_eq_norm]; exact hy
      calc ‖y - xb‖ = ‖(y - x) + (x - xb)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖y - x‖ + ‖x - xb‖ := norm_add_le _ _
        _ ≤ 2 * R := by rw [← hRdef]; linarith
    have h1 : ‖y - xb‖ ^ (1 + α₁) ≤ (2 * R) ^ (1 + α₁) :=
      Real.rpow_le_rpow (norm_nonneg _) hy1 (by linarith)
    have h2 : (2 * R) ^ (1 + α₁) = 2 ^ (1 + α₁) * (R * Rβ * Rβ) := by
      rw [Real.mul_rpow (by norm_num) hR0.le, show (1 : ℝ) + α₁ = 1 + β + β by rw [hβ]; ring,
        Real.rpow_add hR0, Real.rpow_add hR0, Real.rpow_one, hRβ]
    have h3 : (2 : ℝ) ^ (1 + α₁) ≤ 4 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show 1 + α₁ ≤ 2 by linarith)
      rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] at this
      exact this
    rw [h2] at h1
    have h4 : 0 ≤ R * Rβ * Rβ := by positivity
    calc CT * ‖y - xb‖ ^ (1 + α₁) ≤ CT * (2 ^ (1 + α₁) * (R * Rβ * Rβ)) :=
          mul_le_mul_of_nonneg_left h1 hCT
      _ ≤ CT * (4 * (R * Rβ * Rβ)) := by gcongr
      _ = M := by rw [hM]; ring
  set Kc : ℝ := T0 * CE * Rβ ^ ᾱ + L * R with hKc
  have hvK : ∀ y ∈ closedBall x s, ‖fderiv ℝ v y - fderiv ℝ v x‖ ≤ Kc := by
    intro y hy
    rw [(hvd y hy).fderiv, (hvd x (mem_closedBall_self hs0.le)).fderiv, sub_sub_sub_cancel_right]
    have hyx : dist y x ≤ s := hy
    refine (hO y (hsubB hy)).trans ?_
    have h1 := hI y (hsub hy)
    have h2 : (dist y x / ρ) ^ ᾱ ≤ Rβ ^ ᾱ := by
      refine Real.rpow_le_rpow (by positivity) ?_ hᾱ.le
      rw [div_le_iff₀ hρ0]
      calc dist y x ≤ s := hyx
        _ ≤ ρ * Rβ := by rw [hs]; linarith [mul_pos hρ0 hRβ0]
        _ = Rβ * ρ := by ring
    have h3 : ‖y - x‖ ≤ R := by rw [← dist_eq_norm]; linarith
    calc T0 * ‖Hs y - Hs x‖ + L * ‖y - x‖ ≤ T0 * (CE * Rβ ^ ᾱ) + L * R := by
          gcongr
          exact h1.trans (mul_le_mul_of_nonneg_left h2 hCE)
      _ = Kc := by rw [hKc]; ring
  have hB3 := norm_fderiv_le_of_osc hs0 (fun y hy => (hvd y hy).differentiableAt) hvM hvK
  rw [(hvd x (mem_closedBall_self hs0.le)).fderiv] at hB3
  set γ : ℝ := β * ᾱ with hγ
  have hγβ : γ ≤ β := mul_le_of_le_one_right hβ0.le hᾱ1
  have hγ1 : γ ≤ 1 := hγβ.trans (by rw [hβ]; linarith)
  have hγ0 : 0 ≤ γ := by positivity
  have e1 : Rβ ≤ R ^ γ := hRβ ▸ Real.rpow_le_rpow_of_exponent_ge' hR0.le hR1 hγ0 hγβ
  have e2 : Rβ ^ ᾱ = R ^ γ := by rw [hRβ, ← Real.rpow_mul hR0.le]
  have e3 : R ≤ R ^ γ := by
    have := Real.rpow_le_rpow_of_exponent_ge' hR0.le hR1 hγ0 hγ1
    rwa [Real.rpow_one] at this
  have e4 : 2 * M / s = 32 * CT / κ * Rβ := by
    rw [hM, hs, hρ]; field_simp; ring
  rw [e4] at hB3
  have hCTκ : 0 ≤ 32 * CT / κ := by positivity
  calc ‖fderiv ℝ φ x - ℓ‖ ≤ 32 * CT / κ * Rβ + (T0 * CE * Rβ ^ ᾱ + L * R) := hB3
    _ ≤ 32 * CT / κ * R ^ γ + (T0 * CE * R ^ γ + L * R ^ γ) := by
        rw [e2]; gcongr
    _ = (32 * CT / κ + T0 * CE + L) * R ^ γ := by ring

/-- **Cone estimate**, with the hypotheses on the whole domain. -/
theorem cone_estimate {U : Set E} (hUo : IsOpen U) {φ : E → ℝ} {Hs : E → E →L[ℝ] E}
    {CT T0 L CE α₁ ᾱ κ : ℝ} (hCT : 0 ≤ CT) (hT0 : 0 ≤ T0) (hL : 0 ≤ L) (hCE : 0 ≤ CE)
    (hα₁ : 0 < α₁) (hα₁1 : α₁ ≤ 1) (hᾱ : 0 < ᾱ) (hᾱ1 : ᾱ ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hd : ∀ x ∈ closure U, DifferentiableAt ℝ φ x)
    (hT : ∀ xb ∈ frontier U, ∀ x ∈ closure U,
      |φ x - fderiv ℝ φ xb (x - xb)| ≤ CT * ‖x - xb‖ ^ (1 + α₁))
    (hO : ∀ x ∈ closure U, ∀ y ∈ closure U,
      ‖fderiv ℝ φ y - fderiv ℝ φ x‖ ≤ T0 * ‖Hs y - Hs x‖ + L * ‖y - x‖)
    (hI : ∀ (z : E) (r : ℝ), 0 < r → r ≤ 1 → ball z r ⊆ U → ∀ x ∈ ball z (r / 2),
      ∀ y ∈ ball z (r / 2), ‖Hs x - Hs y‖ ≤ CE * (dist x y / r) ^ ᾱ)
    {x xb : E} (hx : x ∈ U) (hxb : xb ∈ frontier U) (hR1 : ‖x - xb‖ ≤ 1)
    (hball : ball x (κ * ‖x - xb‖) ⊆ U) :
    ‖fderiv ℝ φ x - fderiv ℝ φ xb‖ ≤ (32 * CT / κ + T0 * CE + L) * ‖x - xb‖ ^ (α₁ / 2 * ᾱ) := by
  have hxbU : xb ∉ U := fun h => by
    have := hxb.2; rw [hUo.interior_eq] at this; exact this h
  have hR0 : 0 < ‖x - xb‖ := by
    rw [norm_pos_iff, sub_ne_zero]; rintro rfl; exact hxbU hx
  have hρ0 : 0 < κ * ‖x - xb‖ := mul_pos hκ hR0
  have hρ1 : κ * ‖x - xb‖ ≤ 1 := (mul_le_of_le_one_left hR0.le hκ1).trans hR1
  have hcl : ∀ y ∈ ball x (κ * ‖x - xb‖), y ∈ closure U := fun y hy => subset_closure (hball hy)
  exact cone_estimate_local hCT hT0 hL hCE hα₁ hα₁1 hᾱ hᾱ1 hκ hκ1 hR0 hR1
    (fun y hy => hd y (hcl y hy)) (fun y hy => hT xb hxb y (hcl y hy))
    (fun y hy => hO x (subset_closure hx) y (hcl y hy))
    (fun y hy => hI x _ hρ0 hρ1 hball y hy x (mem_ball_self (half_pos hρ0)))

/-- **Boundary pointwise Hölder bound for `Dφ`** on a bounded convex domain. -/
theorem exists_boundary_holder_of_taylor [NeZero n] {U : Set E} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty)
    {CT T0 L CE C₀ α₁ ᾱ : ℝ} (hCT : 0 ≤ CT) (hT0 : 0 ≤ T0) (hL : 0 ≤ L) (hCE : 0 ≤ CE)
    (hC₀ : 0 ≤ C₀) (hα₁ : 0 < α₁) (hα₁1 : α₁ ≤ 1) (hᾱ : 0 < ᾱ) (hᾱ1 : ᾱ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : E → ℝ) (Hs : E → E →L[ℝ] E),
      (∀ x ∈ closure U, DifferentiableAt ℝ φ x) →
      (∀ xb ∈ frontier U, ∀ x ∈ closure U,
        |φ x - fderiv ℝ φ xb (x - xb)| ≤ CT * ‖x - xb‖ ^ (1 + α₁)) →
      (∀ x ∈ closure U, ∀ y ∈ closure U,
        ‖fderiv ℝ φ y - fderiv ℝ φ x‖ ≤ T0 * ‖Hs y - Hs x‖ + L * ‖y - x‖) →
      (∀ (z : E) (r : ℝ), 0 < r → r ≤ 1 → ball z r ⊆ U → ∀ x ∈ ball z (r / 2),
        ∀ y ∈ ball z (r / 2), ‖Hs x - Hs y‖ ≤ CE * (dist x y / r) ^ ᾱ) →
      (∀ x ∈ closure U, ‖fderiv ℝ φ x‖ ≤ C₀) →
      ∀ xb ∈ frontier U, ∀ x ∈ closure U,
        ‖fderiv ℝ φ x - fderiv ℝ φ xb‖ ≤ C * ‖x - xb‖ ^ (α₁ / 2 * ᾱ) := by
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨ϱ₀, hϱ₀, hϱ₀U⟩ := Metric.isOpen_iff.1 hUo z₀ hz₀
  obtain ⟨D, hD⟩ := hUb.subset_closedBall z₀
  set D' : ℝ := max D 0 with hD'
  have hD'0 : 0 ≤ D' := le_max_right _ _
  have hclD : closure U ⊆ closedBall z₀ D' :=
    (isClosed_closedBall.closure_subset_iff).2 (hD.trans (closedBall_subset_closedBall
      (le_max_left _ _)))
  set κ : ℝ := min 1 (ϱ₀ / (D' + 2)) with hκ
  have hκ0 : 0 < κ := lt_min one_pos (by positivity)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκϱ : κ * (D' + 2) ≤ ϱ₀ := by
    have : κ ≤ ϱ₀ / (D' + 2) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  set R₀ : ℝ := 1 / (D' + 2) with hR₀
  have hR₀0 : 0 < R₀ := by positivity
  have hR₀1 : R₀ ≤ 1 := by rw [hR₀, div_le_one (by positivity)]; linarith
  have hR₀D : (D' + 2) * R₀ = 1 := by rw [hR₀]; field_simp
  set γ : ℝ := α₁ / 2 * ᾱ with hγ
  have hγ0 : 0 ≤ γ := by positivity
  have hγ1 : γ ≤ 1 := by
    rw [hγ]
    calc α₁ / 2 * ᾱ ≤ 1 * 1 := mul_le_mul (by linarith) hᾱ1 hᾱ.le zero_le_one
      _ = 1 := by ring
  set Cc : ℝ := 32 * CT / κ + T0 * CE + L with hCc
  have hCc0 : 0 ≤ Cc := by positivity
  set A : ℝ := Cc + 2 * Cc * (D' + 2) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A + 2 * C₀ / R₀ ^ γ, by positivity, ?_⟩
  intro φ Hs hd hT hO hI hB xb hxb x hx
  have cone := fun {x xb : E} => cone_estimate (x := x) (xb := xb) hUo hCT hT0 hL hCE hα₁ hα₁1
    hᾱ hᾱ1 hκ0 hκ1 hd hT hO hI
  -- pairs of boundary points
  have hpair : ∀ p ∈ frontier U, ∀ q ∈ frontier U, ∀ R : ℝ, 0 < R → R ≤ R₀ → ‖p - q‖ ≤ 2 * R →
      ‖fderiv ℝ φ p - fderiv ℝ φ q‖ ≤ 2 * Cc * (D' + 2) * R ^ γ := by
    intro p hp q hq R hR0 hRR₀ hpq
    have hR1 : R ≤ 1 := hRR₀.trans hR₀1
    set z : E := p + R • (z₀ - p) with hz
    have hzball : ball z (R * ϱ₀) ⊆ U :=
      ball_subset_of_convex hUo hUc hϱ₀U (frontier_subset_closure hp) hR0 hR1
    have hzU : z ∈ U := hzball (mem_ball_self (by positivity))
    have hzp : ‖z - p‖ ≤ D' * R := by
      have h1 : ‖z₀ - p‖ ≤ D' := by
        have := hclD (frontier_subset_closure hp)
        rw [mem_closedBall, dist_eq_norm] at this
        rw [norm_sub_rev]; exact this
      rw [hz, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hR0, mul_comm]
      exact mul_le_mul_of_nonneg_right h1 hR0.le
    have hzq : ‖z - q‖ ≤ (D' + 2) * R := by
      calc ‖z - q‖ = ‖(z - p) + (p - q)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖z - p‖ + ‖p - q‖ := norm_add_le _ _
        _ ≤ (D' + 2) * R := by linarith
    have hzp' : ‖z - p‖ ≤ (D' + 2) * R := hzp.trans (mul_le_mul_of_nonneg_right (by linarith) hR0.le)
    have hsmall : (D' + 2) * R ≤ 1 := by
      calc (D' + 2) * R ≤ (D' + 2) * R₀ := mul_le_mul_of_nonneg_left hRR₀ (by positivity)
        _ = 1 := hR₀D
    have hcone : ∀ w ∈ frontier U, ‖z - w‖ ≤ (D' + 2) * R →
        ‖fderiv ℝ φ z - fderiv ℝ φ w‖ ≤ Cc * (D' + 2) * R ^ γ := by
      intro w hw hzw
      have hball : ball z (κ * ‖z - w‖) ⊆ U := by
        refine (ball_subset_ball ?_).trans hzball
        calc κ * ‖z - w‖ ≤ κ * ((D' + 2) * R) := mul_le_mul_of_nonneg_left hzw hκ0.le
          _ = κ * (D' + 2) * R := by ring
          _ ≤ ϱ₀ * R := mul_le_mul_of_nonneg_right hκϱ hR0.le
          _ = R * ϱ₀ := by ring
      have h1 := cone hzU hw (hzw.trans hsmall) hball
      have h2 : ‖z - w‖ ^ γ ≤ ((D' + 2) * R) ^ γ :=
        Real.rpow_le_rpow (norm_nonneg _) hzw hγ0
      have h3 : ((D' + 2) * R) ^ γ ≤ (D' + 2) * R ^ γ := by
        rw [Real.mul_rpow (by positivity) hR0.le]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hR0.le _)
        have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ D' + 2) hγ1
        rwa [Real.rpow_one] at this
      calc ‖fderiv ℝ φ z - fderiv ℝ φ w‖ ≤ Cc * ‖z - w‖ ^ γ := h1
        _ ≤ Cc * ((D' + 2) * R ^ γ) := mul_le_mul_of_nonneg_left (h2.trans h3) hCc0
        _ = Cc * (D' + 2) * R ^ γ := by ring
    have e1 := hcone p hp hzp'
    have e2 := hcone q hq hzq
    calc ‖fderiv ℝ φ p - fderiv ℝ φ q‖ =
          ‖(fderiv ℝ φ z - fderiv ℝ φ q) - (fderiv ℝ φ z - fderiv ℝ φ p)‖ := by
          congr 1; abel
      _ ≤ ‖fderiv ℝ φ z - fderiv ℝ φ q‖ + ‖fderiv ℝ φ z - fderiv ℝ φ p‖ := norm_sub_le _ _
      _ ≤ 2 * Cc * (D' + 2) * R ^ γ := by linarith
  -- global bound
  have hglob : ‖fderiv ℝ φ x - fderiv ℝ φ xb‖ ≤ 2 * C₀ := by
    have := norm_sub_le (fderiv ℝ φ x) (fderiv ℝ φ xb)
    linarith [hB x hx, hB xb (frontier_subset_closure hxb)]
  refine le_mul_rpow_of_small (norm_nonneg _) hR₀0 hR₀1 hγ0 le_rfl hA0 (by positivity) ?_ hglob
  intro hRR₀
  rcases eq_or_lt_of_le (norm_nonneg (x - xb)) with h0 | hRpos
  · have : x = xb := sub_eq_zero.1 (norm_eq_zero.1 h0.symm)
    rw [this, sub_self, norm_zero]
    exact mul_nonneg hA0 (Real.rpow_nonneg (norm_nonneg _) _)
  have hxcl : x ∈ U ∪ frontier U := by rw [← closure_eq_self_union_frontier]; exact hx
  rcases hxcl with hxU | hxf
  · obtain ⟨x₀, hx₀, hd0, hdball⟩ := exists_frontier_ball hUo hUb hxU
    have hdR : dist x x₀ ≤ ‖x - xb‖ := by
      by_contra h
      push Not at h
      have hxbU : xb ∈ U := hdball (by rw [mem_ball, dist_comm, dist_eq_norm]; exact h)
      have := hxb.2
      rw [hUo.interior_eq] at this
      exact this hxbU
    have hx₀R : ‖x - x₀‖ ≤ ‖x - xb‖ := by rwa [← dist_eq_norm]
    have h1 := cone hxU hx₀ (hx₀R.trans (hRR₀.trans hR₀1))
      ((ball_subset_ball (by
        rw [← dist_eq_norm]; exact mul_le_of_le_one_left dist_nonneg hκ1)).trans hdball)
    have h1' : ‖x - x₀‖ ^ γ ≤ ‖x - xb‖ ^ γ := Real.rpow_le_rpow (norm_nonneg _) hx₀R hγ0
    have hx₀xb : ‖x₀ - xb‖ ≤ 2 * ‖x - xb‖ := by
      calc ‖x₀ - xb‖ = ‖(x - xb) - (x - x₀)‖ := by congr 1; abel
        _ ≤ ‖x - xb‖ + ‖x - x₀‖ := norm_sub_le _ _
        _ ≤ 2 * ‖x - xb‖ := by linarith
    have h2 := hpair x₀ hx₀ xb hxb ‖x - xb‖ hRpos hRR₀ hx₀xb
    calc ‖fderiv ℝ φ x - fderiv ℝ φ xb‖ =
          ‖(fderiv ℝ φ x - fderiv ℝ φ x₀) + (fderiv ℝ φ x₀ - fderiv ℝ φ xb)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ ‖fderiv ℝ φ x - fderiv ℝ φ x₀‖ + ‖fderiv ℝ φ x₀ - fderiv ℝ φ xb‖ := norm_add_le _ _
      _ ≤ Cc * ‖x - xb‖ ^ γ + 2 * Cc * (D' + 2) * ‖x - xb‖ ^ γ := by
          gcongr
          exact h1.trans (mul_le_mul_of_nonneg_left h1' hCc0)
      _ = A * ‖x - xb‖ ^ γ := by rw [hA]; ring
  · have h2 := hpair x hxf xb hxb ‖x - xb‖ hRpos hRR₀ (by linarith)
    have : 0 ≤ Cc * ‖x - xb‖ ^ γ := mul_nonneg hCc0 (Real.rpow_nonneg (norm_nonneg _) _)
    calc ‖fderiv ℝ φ x - fderiv ℝ φ xb‖ ≤ 2 * Cc * (D' + 2) * ‖x - xb‖ ^ γ := h2
      _ ≤ A * ‖x - xb‖ ^ γ := by rw [hA]; linarith

end MongeAmpere

end
