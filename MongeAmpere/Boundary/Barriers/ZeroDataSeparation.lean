/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Barriers.LowerBarrier
public import MongeAmpere.Boundary.Geometry.BoundaryCharts
import MongeAmpere.Basic.Hessian
import MongeAmpere.Viscosity.Stability
import MongeAmpere.Convex.ConvexGeometry

/-!
# Quadratic separation for zero boundary data

Source: O. Savin, JAMS 2013, Prop. 3.2(1) (`φ` affine, here `φ = 0`, `Ω` uniformly convex).

Let `Ω` carry a `UniformBoundaryGeometry` (inner normal `ν`, interior balls
`B_μ(z + μ ν(z)) ⊆ Ω`, separation `μ ‖x - z‖² ≤ ⟪x - z, ν(z)⟫` on `Ω̄`), and let `u` be convex on
`Ω̄`, continuous on `Ω̄`, `C²` in `Ω`, `det D²u ≥ λ > 0` in `Ω`, `u = 0` on `∂Ω`. Then:

* `nonpos_of_convexOn_of_frontier_eq_zero`: `u ≤ 0` on `Ω̄`;
* `apply_le_of_ball_subset`: in a ball `B_r(x₁) ⊆ Ω`, `u(x₁) ≤ -a r²/2`, `a = min 1 (λ/2)`
  (comparison with `a/2 (‖x - x₁‖² - r²)`, whose determinant is `aᵈ < λ`; strict classical
  comparison `le_of_det_hessian_lt_of_frontier_le` of the `MongeAmpere` library);
* `separation_of_supporting`: every supporting slope `p` of `u` at `z ∈ ∂Ω`
  (`u(z) + ⟪p, y - z⟫ ≤ u(y)` on `Ω̄`) is `p = -‖p‖ ν(z)` with `‖p‖ ≥ a μ / 2`, and
  `u(y) - u(z) - ⟪p, y - z⟫ ≥ (a μ² / 2) ‖y - z‖²` for `y ∈ ∂Ω` (Savin's (3.3) with
  `ϱ = a μ² / 2`, for **every** supporting plane, in particular for the one "not tilted further
  inward");
* `exists_supporting_zero`: if also `det D²u ≤ Λ`, the slope `-A ν(z)`, `A = (Λ + 1)/(2μ)`, is
  supporting (lower barrier of `Boundary/Barriers/LowerBarrier.lean` with `φ = 0`).

The constants depend only on `λ`, `Λ` and the geometry constant `μ`: uniform in `u` and `z`.
-/

public section

open Set Metric
open scoped NNReal RealInnerProductSpace Gradient

namespace MongeAmpere.BoundaryGeometry

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

theorem nontrivial_of_one_le (hd : 1 ≤ d) : Nontrivial (E d) :=
  nontrivial_of_ne (EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)) 0 fun h => by
    have := congrArg norm h
    simp at this

/-- A convex function on `Ω̄` (`Ω` bounded) vanishing on `∂Ω` is nonpositive on `Ω̄`. -/
theorem nonpos_of_convexOn_of_frontier_eq_zero (hd : 1 ≤ d) {Ω : Set (E d)}
    (hΩb : Bornology.IsBounded Ω) {u : (E d) → ℝ} (hucv : ConvexOn ℝ (closure Ω) u)
    (hbd : ∀ x ∈ frontier Ω, u x = 0) : ∀ x ∈ closure Ω, u x ≤ 0 := by
  have := nontrivial_of_one_le hd
  exact MongeAmpere.convexOn_nonpos_of_frontier_nonpos hΩb.isCompact_closure hucv
    fun x hx => (hbd x (frontier_closure_subset hx)).le

/-- **Interior upper barrier.** If `B_r(x₁) ⊆ Ω`, `u` is convex in `Ω`, continuous on `Ω̄`, `C²`
in `Ω` with `det D²u ≥ λ > 0`, and `u ≤ 0` on `Ω̄`, then `u(x₁) ≤ -a r² / 2` with
`a = min 1 (λ/2)`. -/
theorem apply_le_of_ball_subset (hd : 1 ≤ d) {Ω : Set (E d)} (hΩo : IsOpen Ω)
    {u : (E d) → ℝ} {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) {x₁ : E d}
    (hball : ball x₁ r ⊆ Ω) (hucv : ConvexOn ℝ Ω u) (huc : ContinuousOn u (closure Ω))
    (hu2 : ContDiffOn ℝ 2 u Ω) (hudet : ∀ x ∈ Ω, lam ≤ (hessianMatrix u x).det)
    (hu0 : ∀ x ∈ closure Ω, u x ≤ 0) :
    u x₁ ≤ -(min 1 (lam / 2) * r ^ 2 / 2) := by
  set a := min 1 (lam / 2) with ha
  have ha0 : 0 < a := lt_min one_pos (by positivity)
  have ha1 : a ≤ 1 := min_le_left _ _
  have hapow : a ^ d < lam :=
    (pow_le_of_le_one ha0.le ha1 (by omega)).trans_lt
      ((min_le_right _ _).trans_lt (by linarith))
  set q : (E d) → ℝ := fun x => a / 2 * ‖x - x₁‖ ^ 2 + ⟪(0 : E d), x⟫ + -(a * r ^ 2 / 2)
    with hq
  have hqC : ContDiff ℝ 2 q := MongeAmpere.contDiff_quadratic _ _ _ _
  have hcl : closure (ball x₁ r) ⊆ closure Ω := closure_mono hball
  have key := MongeAmpere.le_of_det_hessian_lt_of_frontier_le isOpen_ball
    isBounded_ball (huc.mono hcl) (hu2.mono hball) (fun x hx v => ?_)
    hqC.continuous.continuousOn hqC.contDiffOn (fun x hx => ?_) (fun x hx => ?_) x₁
    (subset_closure (mem_ball_self hr))
  · have : q x₁ = -(a * r ^ 2 / 2) := by simp [hq]
    rw [this] at key
    exact key
  · exact MongeAmpere.hessian_inner_nonneg_of_convexOn
      (hu2.contDiffAt (hΩo.mem_nhds (hball hx))) ⟨Ω, hΩo.mem_nhds (hball hx), hucv⟩ v
  · rw [Compat.det_fderiv_gradient_eq_det_hessianMatrix hΩo hu2 (hball hx)]
    have h1 : (MongeAmpere.hessian q x).det = a ^ d :=
      MongeAmpere.det_hessian_quadratic _ _ _ _ _
    rw [MongeAmpere.hessian_def] at h1
    rw [h1]
    linarith [hudet x (hball hx)]
  · have hs := frontier_ball_subset_sphere hx
    rw [mem_sphere_iff_norm] at hs
    have h1 : q x = 0 := by simp only [hq, hs, inner_zero_left]; ring
    rw [h1]
    exact hu0 x (hcl (frontier_subset_closure hx))

/-- **Separation for zero boundary data** ([S] Prop. 3.2(1), (3.3)). Let `Ω` carry a
`UniformBoundaryGeometry` and `u` be convex and continuous on `Ω̄`, `C²` in `Ω`, with
`det D²u ≥ λ > 0` in `Ω` and `u = 0` on `∂Ω`. If `p` is a supporting slope of `u` at `z ∈ ∂Ω`,
then `p = -‖p‖ ν(z)`, `‖p‖ ≥ a μ / 2`, and `u(y) - u(z) - ⟪p, y - z⟫ ≥ (a μ² / 2) ‖y - z‖²` on
`∂Ω`, where `a = min 1 (λ/2)`. -/
theorem separation_of_supporting (hd : 1 ≤ d) {α : ℝ≥0} {Ω : Set (E d)} {μ M : ℝ}
    {ν : (E d) → E d} {Q : (E d) → (E d) →L[ℝ] (E d) →L[ℝ] ℝ}
    (h : UniformBoundaryGeometry α Ω μ M ν Q) (hΩb : Bornology.IsBounded Ω) {u : (E d) → ℝ}
    {lam : ℝ} (hlam : 0 < lam) (hucv : ConvexOn ℝ (closure Ω) u)
    (huc : ContinuousOn u (closure Ω)) (hu2 : ContDiffOn ℝ 2 u Ω)
    (hudet : ∀ x ∈ Ω, lam ≤ (hessianMatrix u x).det) (hbd : ∀ x ∈ frontier Ω, u x = 0)
    {z : E d} (hz : z ∈ frontier Ω) {p : E d}
    (hp : ∀ y ∈ closure Ω, u z + ⟪p, y - z⟫ ≤ u y) :
    p = -(‖p‖ • ν z) ∧ min 1 (lam / 2) * μ / 2 ≤ ‖p‖ ∧
      ∀ y ∈ frontier Ω, min 1 (lam / 2) * μ ^ 2 / 2 * ‖y - z‖ ^ 2 ≤ u y - u z - ⟪p, y - z⟫ := by
  set a := min 1 (lam / 2) with ha
  have hμ := h.μ_pos
  have hu0 := nonpos_of_convexOn_of_frontier_eq_zero hd hΩb hucv hbd
  have huz : u z = 0 := hbd z hz
  have hν1 := h.norm_normal z hz
  -- the slope points along the outer normal
  have hw : ∀ x ∈ Ω, 0 ≤ ⟪x - z, -p⟫ := fun x hx => by
    have h1 := hp x (subset_closure hx)
    have h2 := hu0 x (subset_closure hx)
    rw [inner_neg_right, real_inner_comm]
    linarith
  have hpe : p = -(‖p‖ • ν z) := by
    have := h.eq_smul_normal_of_inner_nonneg hz hw
    rw [norm_neg] at this
    rw [← this, neg_neg]
  have hpw : ∀ w : E d, ⟪p, w⟫ = -(‖p‖ * ⟪ν z, w⟫) := fun w => by
    conv_lhs => rw [hpe]
    rw [inner_neg_left, real_inner_smul_left]
  -- size of the slope, from the deep point `z + μ ν(z)`
  have hdeep := apply_le_of_ball_subset hd h.isOpen hlam hμ (h.ball_subset z hz)
    (hucv.subset subset_closure h.convex) huc hu2 hudet hu0
  have hx₁ : z + μ • ν z ∈ closure Ω :=
    subset_closure (h.ball_subset z hz (mem_ball_self hμ))
  have h1 := hp _ hx₁
  rw [add_sub_cancel_left, hpw, real_inner_smul_right, real_inner_self_eq_norm_sq, hν1,
    huz] at h1
  have hpμ : a * μ / 2 ≤ ‖p‖ := by
    have h2 : μ * (a * μ / 2) ≤ μ * ‖p‖ := by nlinarith
    exact le_of_mul_le_mul_left h2 hμ
  refine ⟨hpe, hpμ, fun y hy => ?_⟩
  rw [hbd y hy, huz, hpw, real_inner_comm]
  have h3 := h.separation z hz y (frontier_subset_closure hy)
  have h4 : a * μ / 2 * (μ * ‖y - z‖ ^ 2) ≤ ‖p‖ * ⟪y - z, ν z⟫ :=
    mul_le_mul hpμ h3 (by positivity) (norm_nonneg _)
  nlinarith

/-- **Existence of a supporting slope for zero data.** Under `UniformBoundaryGeometry`, if `u`
is continuous on `Ω̄`, `C²` in `Ω`, `det D²u ≤ Λ` (`Λ ≥ 0`) and `u = 0` on `∂Ω`, then
`-A ν(z)`, `A = (Λ + 1) / (2μ)`, is a supporting slope of `u` at every `z ∈ ∂Ω`. -/
theorem exists_supporting_zero (hd : 1 ≤ d) {α : ℝ≥0} {Ω : Set (E d)} {μ M : ℝ}
    {ν : (E d) → E d} {Q : (E d) → (E d) →L[ℝ] (E d) →L[ℝ] ℝ}
    (h : UniformBoundaryGeometry α Ω μ M ν Q) (hΩb : Bornology.IsBounded Ω) {u : (E d) → ℝ}
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (huc : ContinuousOn u (closure Ω)) (hu2 : ContDiffOn ℝ 2 u Ω)
    (hudet : ∀ x ∈ Ω, (hessianMatrix u x).det ≤ Λ) (hbd : ∀ x ∈ frontier Ω, u x = 0)
    {z : E d} (hz : z ∈ frontier Ω) :
    ∀ y ∈ closure Ω, u z + ⟪-(((Λ + 1) / (2 * μ)) • ν z), y - z⟫ ≤ u y := by
  have key := supporting_of_lowerBarrier (φ := fun _ => 0) (M := 0) (g := 0) hd h.isOpen hΩb
    le_rfl hΛ h.μ_pos continuousOn_const contDiffOn_const (fun x _ v => by simp) huc hu2 hudet
    hbd hz (fun x hx => h.separation z hz x (frontier_subset_closure hx))
    (fun y _ => by simp)
  intro y hy
  have := key y hy
  simpa [zero_add] using this

end MongeAmpere.BoundaryGeometry

end
