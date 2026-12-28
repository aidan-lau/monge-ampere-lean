/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Compat.Hessian
public import MongeAmpere.Statements.InteriorW2p.DetHessianGEFun
public import MongeAmpere.Statements.InteriorW2p.DetHessianLEFun
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Calculus on the line `ℝ¹ = EuclideanSpace ℝ (Fin 1)` for the case `d = 1`

For `k : ℝ → ℝ` with `k' = Dk`, `k'' = Dk'` continuous, the function `y ↦ k (π y)` (`π y = y 0`)
is `C²` with `D²(k ∘ π)(y) = (k''(π y) • π) ⊗ π` and `det D(∇(k ∘ π))(y) = k''(π y)`.
Strict comparison with such functions for viscosity solutions of `det D²V = Fb` on a ball
(`le_of_detHessianLEFun_ball`, `le_of_detHessianGEFun_ball`).
-/

public section

open Set Metric Filter
open scoped Topology ContDiff

namespace MongeAmpere.InteriorC2Alpha

local notation "E1" => EuclideanSpace ℝ (Fin 1)

/-- The coordinate of a point of `ℝ¹`. -/
noncomputable abbrev π1 : E1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)

/-- The unit vector of `ℝ¹`. -/
noncomputable abbrev e1 : E1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

theorem π1_apply (y : E1) : π1 y = y 0 := rfl

theorem π1_e1 : π1 e1 = 1 := by simp

theorem eq_smul_e1 (y : E1) : y = π1 y • e1 := by
  ext i
  fin_cases i
  simp

theorem norm_eq_abs_π1 (y : E1) : ‖y‖ = |π1 y| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  rfl

theorem norm_π1_le : ‖π1‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [one_mul, norm_eq_abs_π1, Real.norm_eq_abs]

variable {k k' k'' : ℝ → ℝ}

theorem contDiff_two_of_hasDerivAt (hk : ∀ t, HasDerivAt k (k' t) t)
    (hk' : ∀ t, HasDerivAt k' (k'' t) t) (hk''c : Continuous k'') : ContDiff ℝ 2 k := by
  have hd : deriv k = k' := funext fun t => (hk t).deriv
  have hd' : deriv k' = k'' := funext fun t => (hk' t).deriv
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t => (hk t).differentiableAt, by simp, ?_⟩
  rw [hd, show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiff_succ_iff_deriv, hd']
  exact ⟨fun t => (hk' t).differentiableAt, by simp, contDiff_zero.2 hk''c⟩

theorem hasFDerivAt_comp_π1 (hk : ∀ t, HasDerivAt k (k' t) t) (y : E1) :
    HasFDerivAt (fun y => k (π1 y)) (k' (π1 y) • π1) y :=
  (hk (π1 y)).comp_hasFDerivAt y π1.hasFDerivAt

theorem fderiv_fderiv_comp_π1 (hk : ∀ t, HasDerivAt k (k' t) t)
    (hk' : ∀ t, HasDerivAt k' (k'' t) t) (y : E1) :
    fderiv ℝ (fderiv ℝ fun y => k (π1 y)) y = (k'' (π1 y) • π1).smulRight π1 := by
  have h1 : (fderiv ℝ fun y => k (π1 y)) = fun y => k' (π1 y) • π1 :=
    funext fun y => (hasFDerivAt_comp_π1 hk y).fderiv
  rw [h1]
  exact ((hasFDerivAt_comp_π1 hk' y).smul_const π1).fderiv

theorem det_fderiv_gradient_comp_π1 (hk : ∀ t, HasDerivAt k (k' t) t)
    (hk' : ∀ t, HasDerivAt k' (k'' t) t) (hk''c : Continuous k'') (y : E1) :
    (fderiv ℝ (gradient fun y => k (π1 y)) y).det = k'' (π1 y) := by
  have h2 : ContDiff ℝ 2 fun y => k (π1 y) :=
    (contDiff_two_of_hasDerivAt hk hk' hk''c).comp π1.contDiff
  rw [Compat.det_fderiv_gradient_eq_det_hessianMatrix isOpen_univ h2.contDiffOn (mem_univ y),
    Matrix.det_unique]
  change fderiv ℝ (fderiv ℝ fun y => k (π1 y)) y e1 e1 = _
  rw [fderiv_fderiv_comp_π1 hk hk']
  simp

/-- An interior minimum on a ball for a function nonnegative on the sphere and negative
somewhere inside. -/
theorem exists_isMinOn_ball {x₀ : E1} {r : ℝ} {ψ : E1 → ℝ}
    (hψ : ContinuousOn ψ (closedBall x₀ r)) (hbd : ∀ y ∈ sphere x₀ r, 0 ≤ ψ y) {y : E1}
    (hy : y ∈ ball x₀ r) (hψy : ψ y < 0) : ∃ y₁ ∈ ball x₀ r, IsMinOn ψ (ball x₀ r) y₁ := by
  obtain ⟨y₁, hy₁, hmin⟩ := (isCompact_closedBall x₀ r).exists_isMinOn
    ⟨y, ball_subset_closedBall hy⟩ hψ
  have hlt : ψ y₁ < 0 := (hmin (ball_subset_closedBall hy)).trans_lt hψy
  have hy₁b : y₁ ∈ ball x₀ r := by
    rw [mem_closedBall] at hy₁
    rcases hy₁.lt_or_eq with h | h
    · exact h
    · exact absurd (hbd y₁ h) (not_le.2 hlt)
  exact ⟨y₁, hy₁b, fun z hz => hmin (ball_subset_closedBall hz)⟩

variable {G : Set E1} {V Fb : E1 → ℝ}

/-- Strict comparison from below: a convex `C²` function `k ∘ π` with `(k ∘ π)'' > Fb` in the
ball, below `V` on the sphere, stays below `V` in the ball. -/
theorem le_of_detHessianLEFun_ball (hLE : MongeAmpere.DetHessianLEFun G V Fb) {x₀ : E1}
    {r : ℝ} (hcb : closedBall x₀ r ⊆ G) (hVc : ContinuousOn V G)
    (hk : ∀ t, HasDerivAt k (k' t) t) (hk' : ∀ t, HasDerivAt k' (k'' t) t)
    (hk''c : Continuous k'') (hconv : ∀ t, 0 ≤ k'' t)
    (hlt : ∀ y ∈ ball x₀ r, Fb y < k'' (π1 y)) (hbd : ∀ y ∈ sphere x₀ r, k (π1 y) ≤ V y) :
    ∀ y ∈ ball x₀ r, k (π1 y) ≤ V y := by
  intro y hy
  by_contra hneg
  have hk2 := contDiff_two_of_hasDerivAt hk hk' hk''c
  obtain ⟨y₁, hy₁, hmin⟩ := exists_isMinOn_ball (ψ := V - fun y => k (π1 y))
    ((hVc.mono hcb).sub (hk2.comp π1.contDiff).continuous.continuousOn)
    (fun z hz => sub_nonneg.2 (hbd z hz)) hy (sub_neg.2 (not_le.1 hneg))
  have hd : deriv k = k' := funext fun t => (hk t).deriv
  have hd' : deriv k' = k'' := funext fun t => (hk' t).deriv
  have hkconv : ConvexOn ℝ univ k := convexOn_univ_of_deriv2_nonneg
    (fun t => (hk t).differentiableAt) (by rw [hd]; exact fun t => (hk' t).differentiableAt)
    (fun t => by simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      id_eq, hd, hd']; exact hconv t)
  have hφconv : ConvexOn ℝ univ fun y : E1 => k (π1 y) := by
    refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
    have := hkconv.2 (mem_univ (π1 a)) (mem_univ (π1 b)) hs ht hst
    simp only [smul_eq_mul] at this ⊢
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact this
  have key := hLE y₁ (hcb (ball_subset_closedBall hy₁)) (fun y => k (π1 y))
    (hk2.comp π1.contDiff).contDiffAt ⟨univ, univ_mem, hφconv⟩
    ((hmin.isLocalMin (isOpen_ball.mem_nhds hy₁)).isLocalMinOn G)
  rw [det_fderiv_gradient_comp_π1 hk hk' hk''c] at key
  exact absurd key (not_le.2 (hlt y₁ hy₁))

/-- Strict comparison from above: a `C²` function `k ∘ π` with `(k ∘ π)'' < Fb` in the ball,
above `V` on the sphere, stays above `V` in the ball. -/
theorem le_of_detHessianGEFun_ball (hGE : MongeAmpere.DetHessianGEFun G V Fb) {x₀ : E1}
    {r : ℝ} (hcb : closedBall x₀ r ⊆ G) (hVc : ContinuousOn V G)
    (hk : ∀ t, HasDerivAt k (k' t) t) (hk' : ∀ t, HasDerivAt k' (k'' t) t)
    (hk''c : Continuous k'') (hlt : ∀ y ∈ ball x₀ r, k'' (π1 y) < Fb y)
    (hbd : ∀ y ∈ sphere x₀ r, V y ≤ k (π1 y)) :
    ∀ y ∈ ball x₀ r, V y ≤ k (π1 y) := by
  intro y hy
  by_contra hneg
  have hk2 := contDiff_two_of_hasDerivAt hk hk' hk''c
  obtain ⟨y₁, hy₁, hmin⟩ := exists_isMinOn_ball (ψ := (fun y => k (π1 y)) - V)
    ((hk2.comp π1.contDiff).continuous.continuousOn.sub (hVc.mono hcb))
    (fun z hz => sub_nonneg.2 (hbd z hz)) hy (sub_neg.2 (not_le.1 hneg))
  have hmax : IsMaxOn (V - fun y => k (π1 y)) (ball x₀ r) y₁ := fun z hz => by
    have := hmin hz
    simp only [Pi.sub_apply, mem_ofPred_eq] at this ⊢
    linarith
  have key := hGE y₁ (hcb (ball_subset_closedBall hy₁)) (fun y => k (π1 y))
    (hk2.comp π1.contDiff).contDiffAt
    ((hmax.isLocalMax (isOpen_ball.mem_nhds hy₁)).isLocalMaxOn G)
  rw [det_fderiv_gradient_comp_π1 hk hk' hk''c] at key
  exact absurd key (not_le.2 (hlt y₁ hy₁))

end MongeAmpere.InteriorC2Alpha

end
