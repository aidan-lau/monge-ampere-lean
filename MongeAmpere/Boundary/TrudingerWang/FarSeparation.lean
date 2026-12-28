/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.TrudingerWang.ThirdOrderTangentialExpansion
public import MongeAmpere.Boundary.TrudingerWang.EllipsoidsInSections

/-!
# Separation away from the base point (far case)

The step "`ψ ≥ c > 0` away from `x₀`".

Let `w ≥ 0` be convex on `Ω̄`, `det D²w ≥ λ` in `Ω` (viscosity sense), and `w(y) ≤ C₆ |y - z|²`
on `∂Ω`. Then `w(y) > C₆ κ²` for `y ∈ ∂Ω` with `|y - z| ≥ r₁`, where `κ` is small in terms of
`λ, μ, C₆, r₁` (`lt_of_far`).

Proof. On the cap disc `D = {z + η ν + v : v ⊥ ν, |v| ≤ μ κ}` (`η = μ κ²`), every chord in a
tangent direction ends at boundary points within `κ` of `z`, so `w ≤ C₆ κ²` on `D`. If also
`w(y) ≤ C₆ κ²`, then `w ≤ C₆ κ²` on the convex hull of `D` and `y`, which contains the ellipsoid
`X₀ + A(B̄₁)`, `A ξ = c ξ + ⟪ν, ξ⟫ (W/4 - c ν)`, `c = μ κ / 4`, `W = y - z - η ν`, of determinant
`c^{d-1} ⟪ν, W⟫ / 4 ≥ c^{d-1} μ r₁² / 8`; `lam_mul_det_sq_le` then contradicts the smallness of
`κ`.
-/

public section

open Set Metric
open scoped NNReal RealInnerProductSpace

namespace MongeAmpere.BoundarySeparation

open MongeAmpere.BoundaryGeometry

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

variable {Ω : Set (E d)} {μ M : ℝ} {ν : (E d) → E d}
  {Q : (E d) → (E d) →L[ℝ] (E d) →L[ℝ] ℝ}

/-- A point `z + β ν + v` (`v ⊥ ν`) with `‖v‖² < β (2μ - β)` lies in `Ω`. -/
theorem mem_of_orth2 (h : UniformBoundaryGeometry 1 Ω μ M ν Q) {z : E d} (hz : z ∈ frontier Ω)
    {v : E d} (hvν : ⟪v, ν z⟫ = 0) {β : ℝ} (hlt : ‖v‖ ^ 2 < β * (2 * μ - β)) :
    z + β • ν z + v ∈ Ω := by
  have hν := h.norm_normal z hz
  have hμ := h.μ_pos
  apply h.ball_subset z hz
  rw [mem_ball, dist_eq_norm]
  have e1 : z + β • ν z + v - (z + μ • ν z) = (β - μ) • ν z + v := by module
  rw [e1]
  have hn : ‖(β - μ) • ν z + v‖ ^ 2 = (β - μ) ^ 2 + ‖v‖ ^ 2 := by
    rw [norm_add_sq_of_inner_eq_zero (by rw [real_inner_smul_left, real_inner_comm, hvν,
      mul_zero]), norm_smul, hν, mul_one, Real.norm_eq_abs, sq_abs]
  have : ‖(β - μ) • ν z + v‖ ^ 2 < μ ^ 2 := by rw [hn]; nlinarith
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hμ.le two_ne_zero).1 this

/-- The cap disc: for `v ⊥ ν` with `‖v‖ ≤ μ κ` (`0 < κ < 1`), `X = z + μ κ² ν + v` lies in `Ω`
and `w X ≤ C₆ κ²`. -/
theorem cap_le (hd : 2 ≤ d) (h : UniformBoundaryGeometry 1 Ω μ M ν Q)
    (hΩb : Bornology.IsBounded Ω) {z : E d} (hz : z ∈ frontier Ω) {w : (E d) → ℝ}
    (hwcv : ConvexOn ℝ (closure Ω) w) {C₆ : ℝ} (hC₆ : 0 ≤ C₆)
    (hup : ∀ y ∈ frontier Ω, w y ≤ C₆ * ‖y - z‖ ^ 2) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1)
    {v : E d} (hvν : ⟪v, ν z⟫ = 0) (hv : ‖v‖ ≤ μ * κ) :
    z + (μ * κ ^ 2) • ν z + v ∈ Ω ∧ w (z + (μ * κ ^ 2) • ν z + v) ≤ C₆ * κ ^ 2 := by
  have hμ := h.μ_pos
  have hν := h.norm_normal z hz
  have hmem : z + (μ * κ ^ 2) • ν z + v ∈ Ω := by
    refine mem_of_orth2 h hz hvν ?_
    have h1 : ‖v‖ ^ 2 ≤ μ * (μ * κ ^ 2) := by
      have := pow_le_pow_left₀ (norm_nonneg _) hv 2; nlinarith
    have hκ2 : κ ^ 2 < 1 := by nlinarith
    have h2 : μ * (μ * κ ^ 2) < μ * κ ^ 2 * (2 * μ - μ * κ ^ 2) := by
      have h3 : 0 < μ * κ ^ 2 * μ * (1 - κ ^ 2) := by
        have : 0 < 1 - κ ^ 2 := by linarith
        positivity
      have h4 : μ * κ ^ 2 * (2 * μ - μ * κ ^ 2) - μ * (μ * κ ^ 2) =
          μ * κ ^ 2 * μ * (1 - κ ^ 2) := by ring
      linarith
    linarith
  refine ⟨hmem, ?_⟩
  obtain ⟨e, he1, heν, -, -⟩ := exists_min_tangent hd hν (0 : (E d) →L[ℝ] (E d) →L[ℝ] ℝ)
  have he0 : e ≠ 0 := fun h0 => by rw [h0, norm_zero] at he1; exact zero_ne_one he1
  refine apply_le_of_chord h.isOpen hΩb hwcv hmem he0 fun s hs => ?_
  have hYν : ⟪z + (μ * κ ^ 2) • ν z + v + s • e - z, ν z⟫ = μ * κ ^ 2 := by
    rw [show z + (μ * κ ^ 2) • ν z + v + s • e - z = (μ * κ ^ 2) • ν z + v + s • e by abel,
      inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hν, hvν, heν]; ring
  have hsep := h.separation z hz _ (frontier_subset_closure hs)
  rw [hYν] at hsep
  have h1 : ‖z + (μ * κ ^ 2) • ν z + v + s • e - z‖ ^ 2 ≤ κ ^ 2 := by
    have : μ * ‖z + (μ * κ ^ 2) • ν z + v + s • e - z‖ ^ 2 ≤ μ * κ ^ 2 := hsep
    exact le_of_mul_le_mul_left this hμ
  exact (hup _ hs).trans (mul_le_mul_of_nonneg_left h1 hC₆)

/-- The far ellipsoid: for `ξ ∈ B̄₁`, the point
`X₀ + A ξ = z + η ν + θ W + v'` (`θ = (1 + ⟪ν, ξ⟫)/4 ∈ [0, 1/2]`, `v' = c (ξ - ⟪ν, ξ⟫ ν)`) is the
convex combination `(1 - θ) X + θ y` of a cap point `X` and `y`, so it lies in `Ω` and
`w ≤ C₆ κ²` there when `w y ≤ C₆ κ²`. -/
theorem far_ellipsoid_le (hd : 2 ≤ d) (h : UniformBoundaryGeometry 1 Ω μ M ν Q)
    (hΩb : Bornology.IsBounded Ω) {z : E d} (hz : z ∈ frontier Ω) {w : (E d) → ℝ}
    (hwcv : ConvexOn ℝ (closure Ω) w) {C₆ : ℝ} (hC₆ : 0 ≤ C₆)
    (hup : ∀ y ∈ frontier Ω, w y ≤ C₆ * ‖y - z‖ ^ 2) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1)
    {y : E d} (hy : y ∈ closure Ω) (hwy : w y ≤ C₆ * κ ^ 2) (ξ : E d)
    (hξ : ξ ∈ closedBall (0 : E d) 1) :
    z + (μ * κ ^ 2) • ν z + (1 / 4 : ℝ) • (y - z - (μ * κ ^ 2) • ν z) +
        ((μ * κ / 4) • ξ + ⟪ν z, ξ⟫ • ((1 / 4 : ℝ) • (y - z - (μ * κ ^ 2) • ν z) -
          (μ * κ / 4) • ν z)) ∈ Ω ∧
      w (z + (μ * κ ^ 2) • ν z + (1 / 4 : ℝ) • (y - z - (μ * κ ^ 2) • ν z) +
        ((μ * κ / 4) • ξ + ⟪ν z, ξ⟫ • ((1 / 4 : ℝ) • (y - z - (μ * κ ^ 2) • ν z) -
          (μ * κ / 4) • ν z))) ≤ C₆ * κ ^ 2 := by
  have hμ := h.μ_pos
  have hν := h.norm_normal z hz
  rw [mem_closedBall_zero_iff] at hξ
  obtain ⟨a₂, ha₂⟩ : ∃ a₂, a₂ = ⟪ν z, ξ⟫ := ⟨_, rfl⟩
  rw [← ha₂]
  have ha₂1 : |a₂| ≤ 1 := by
    rw [ha₂]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hν, one_mul]; exact hξ
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (1 + a₂) / 4 := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by rw [hθ]; linarith [(abs_le.1 ha₂1).1]
  have hθ1 : θ ≤ 1 / 2 := by rw [hθ]; linarith [(abs_le.1 ha₂1).2]
  obtain ⟨v', hv'⟩ : ∃ v', v' = (μ * κ / 4) • (ξ - a₂ • ν z) := ⟨_, rfl⟩
  have hv'ν : ⟪v', ν z⟫ = 0 := by
    rw [hv', real_inner_smul_left, ha₂, real_inner_comm ξ (ν z), (tangential_spec hν ξ).1,
      mul_zero]
  have hv'n : ‖v'‖ ≤ μ * κ / 4 := by
    rw [hv', norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 := (tangential_spec hν ξ).2
    rw [real_inner_comm] at h1
    rw [← ha₂] at h1
    have : ‖ξ - a₂ • ν z‖ ≤ 1 := by
      have : ‖ξ - a₂ • ν z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg a₂, norm_nonneg ξ]
      nlinarith [norm_nonneg (ξ - a₂ • ν z)]
    calc μ * κ / 4 * ‖ξ - a₂ • ν z‖ ≤ μ * κ / 4 * 1 := by gcongr
      _ = μ * κ / 4 := mul_one _
  -- the cap point
  have h1θ : 0 < 1 - θ := by linarith
  obtain ⟨X, hX⟩ : ∃ X, X = z + (μ * κ ^ 2) • ν z + (1 - θ)⁻¹ • v' := ⟨_, rfl⟩
  have hXv : ⟪(1 - θ)⁻¹ • v', ν z⟫ = 0 := by rw [real_inner_smul_left, hv'ν, mul_zero]
  have hXn : ‖(1 - θ)⁻¹ • v'‖ ≤ μ * κ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h1θ.le)]
    have h2 : (1 - θ)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ h1θ two_pos]; linarith
    calc (1 - θ)⁻¹ * ‖v'‖ ≤ 2 * (μ * κ / 4) :=
          mul_le_mul h2 hv'n (norm_nonneg _) zero_le_two
      _ ≤ μ * κ := by nlinarith [mul_pos hμ hκ]
  obtain ⟨hXΩ, hwX⟩ := cap_le hd h hΩb hz hwcv hC₆ hup hκ hκ1 hXv hXn
  rw [← hX] at hXΩ hwX
  have hP : z + (μ * κ ^ 2) • ν z + (1 / 4 : ℝ) • (y - z - (μ * κ ^ 2) • ν z) +
      ((μ * κ / 4) • ξ + a₂ • ((1 / 4 : ℝ) • (y - z - (μ * κ ^ 2) • ν z) -
        (μ * κ / 4) • ν z)) = (1 - θ) • X + θ • y := by
    rw [hX, smul_add, smul_smul, mul_inv_cancel₀ h1θ.ne', one_smul, hv', hθ]
    module
  rw [hP]
  refine ⟨?_, ?_⟩
  · have := h.convex.combo_interior_closure_mem_interior (by rwa [h.isOpen.interior_eq])
      (by exact hy) h1θ hθ0 (by ring)
    rwa [h.isOpen.interior_eq] at this
  · have := hwcv.2 (subset_closure hXΩ) hy h1θ.le hθ0 (by ring)
    simp only [smul_eq_mul] at this
    refine this.trans ?_
    nlinarith

/-- **Separation away from the base point.** Under the smallness condition `hcond` on `κ`,
`C₆ κ² < w y` for every `y ∈ ∂Ω` with `r₁ ≤ ‖y - z‖`. -/
theorem lt_of_far (hd : 2 ≤ d) (h : UniformBoundaryGeometry 1 Ω μ M ν Q)
    (hΩb : Bornology.IsBounded Ω) {z : E d} (hz : z ∈ frontier Ω) {w : (E d) → ℝ}
    (hwcv : ConvexOn ℝ (closure Ω) w) (hwc : ContinuousOn w Ω) {lam : ℝ} (hlam : 0 < lam)
    (hGE : MongeAmpere.DetHessianGE Ω w lam) (hw0 : ∀ y ∈ closure Ω, 0 ≤ w y) {C₆ : ℝ}
    (hC₆ : 0 ≤ C₆) (hup : ∀ y ∈ frontier Ω, w y ≤ C₆ * ‖y - z‖ ^ 2) {κ r₁ : ℝ} (hκ : 0 < κ)
    (hκ1 : κ < 1) (hr₁ : 0 < r₁) (hκr : 2 * κ ^ 2 ≤ r₁ ^ 2)
    (hcond : (2 * C₆) ^ d * κ ^ 2 < lam * (μ / 4) ^ (2 * (d - 1)) * μ ^ 2 * r₁ ^ 4 / 64)
    {y : E d} (hy : y ∈ frontier Ω) (hyr : r₁ ≤ ‖y - z‖) : C₆ * κ ^ 2 < w y := by
  have : NeZero d := ⟨by omega⟩
  have hμ := h.μ_pos
  have hν := h.norm_normal z hz
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨W, hW⟩ : ∃ W, W = y - z - (μ * κ ^ 2) • ν z := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = μ * κ / 4 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  set A : (E d) →ₗ[ℝ] E d := c • LinearMap.id + (innerₛₗ ℝ (ν z)).smulRight
    ((1 / 4 : ℝ) • W - c • ν z) with hAdef
  have hAξ : ∀ ξ, A ξ = c • ξ + ⟪ν z, ξ⟫ • ((1 / 4 : ℝ) • W - c • ν z) := fun ξ => by
    simp [hAdef, innerₛₗ_apply_apply]
  have hWν : μ * r₁ ^ 2 / 2 ≤ ⟪ν z, W⟫ := by
    have hsep := h.separation z hz y (frontier_subset_closure hy)
    have h1 : ⟪ν z, W⟫ = ⟪y - z, ν z⟫ - μ * κ ^ 2 := by
      rw [hW, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hν,
        real_inner_comm]; ring
    have h2 : r₁ ^ 2 ≤ ‖y - z‖ ^ 2 := pow_le_pow_left₀ hr₁.le hyr 2
    have h3 : μ * r₁ ^ 2 ≤ μ * ‖y - z‖ ^ 2 := mul_le_mul_of_nonneg_left h2 hμ.le
    have h4 : μ * κ ^ 2 ≤ μ * (r₁ ^ 2 / 2) := mul_le_mul_of_nonneg_left (by linarith) hμ.le
    rw [h1]; linarith
  have hdet : LinearMap.det A = c ^ (d - 1) * (⟪ν z, W⟫ / 4) := by
    rw [hAdef, det_smul_id_add_rankOne (by omega) hc0.ne', inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hν]
    ring
  have hWpos : 0 < ⟪ν z, W⟫ := lt_of_lt_of_le (by positivity) hWν
  have hdet0 : LinearMap.det A ≠ 0 := by
    rw [hdet]; exact mul_ne_zero (pow_ne_zero _ hc0.ne') (by linarith)
  have hell : ∀ ξ ∈ closedBall (0 : E d) 1,
      z + (μ * κ ^ 2) • ν z + (1 / 4 : ℝ) • W + A ξ ∈ Ω ∧
        w (z + (μ * κ ^ 2) • ν z + (1 / 4 : ℝ) • W + A ξ) ≤ C₆ * κ ^ 2 := by
    intro ξ hξ
    have := far_ellipsoid_le hd h hΩb hz hwcv hC₆ hup hκ hκ1 (frontier_subset_closure hy) hle ξ hξ
    rw [← hW, ← hc] at this
    rwa [hAξ ξ]
  have hX₀ : 0 ≤ w (z + (μ * κ ^ 2) • ν z + (1 / 4 : ℝ) • W) := by
    have := (hell 0 (mem_closedBall_self zero_le_one)).1
    rw [map_zero, add_zero] at this
    exact hw0 _ (subset_closure this)
  have key := lam_mul_det_sq_le hlam hGE hwc A hdet0 _ (fun ξ hξ => (hell ξ hξ).1)
    (fun ξ hξ => (hell ξ hξ).2) hX₀
  rw [hdet] at key
  have hlow : c ^ (d - 1) * (μ * r₁ ^ 2 / 8) ≤ c ^ (d - 1) * (⟪ν z, W⟫ / 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hlow2 : lam * (c ^ (d - 1) * (μ * r₁ ^ 2 / 8)) ^ 2 ≤
      lam * (c ^ (d - 1) * (⟪ν z, W⟫ / 4)) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlow 2) hlam.le
  have key2 := hlow2.trans key
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel] at key2 hcond
  have hZ : 0 < κ ^ (2 * k) := by positivity
  have e1 : lam * (c ^ k * (μ * r₁ ^ 2 / 8)) ^ 2 =
      lam * (μ / 4) ^ (2 * k) * μ ^ 2 * r₁ ^ 4 / 64 * κ ^ (2 * k) := by
    rw [hc]; ring
  have e2 : (2 * (C₆ * κ ^ 2)) ^ (k + 1) = (2 * C₆) ^ (k + 1) * κ ^ 2 * κ ^ (2 * k) := by
    ring
  rw [e1, e2] at key2
  have := le_of_mul_le_mul_right key2 hZ
  linarith

end MongeAmpere.BoundarySeparation

end
