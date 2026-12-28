/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.TrudingerWang.ThirdOrderTangentialExpansion
public import MongeAmpere.Boundary.TrudingerWang.EllipsoidsInSections

/-!
# Tangential coercivity at a boundary point (near case)

Source: O. Savin, JAMS 2013, proof of Prop. 3.2(3) (p. 9), made quantitative.

Let `w ≥ 0` be convex on `Ω̄`, `det D²w ≥ λ` in `Ω` (viscosity sense), with the third-order
expansion `w(y) = H x x / 2 + G x x x / 6 + O(ε |x|³)` at boundary points `y = z + x`, and let
`e` be the minimizing unit tangent direction of `H` (`exists_min_tangent`). Then
`H e e ≥ K₂ ϑ² τ²` (`le_apply_min_tangent`) for parameters `τ, ϑ` satisfying explicit smallness
conditions depending only on `μ, M, K₂, K₃, λ, ε, δ`.

Proof (Savin's volume argument on an ellipsoid). If `a = H e e < γ T` (`T = τ²`, `γ = K₂ ϑ²`),
then by `le_of_partner` `w ≤ 4 γ T³` at the boundary points within `T` of `z` whose tangential
part is `t e + v` with `|v| ≤ r = ϑ τ³`. Every point of the ellipsoid
`X₀ + A(B̄₁)`, `X₀ = z + (μ T²/2) ν`, semi-axes `μ T / 4` (along `e`), `μ T² / 4` (along `ν`),
`r` (other directions), lies on a chord in direction `e` with such endpoints, so `w ≤ 4 γ T³` on
it (`apply_le_of_chord`), and `lam_mul_det_sq_le` gives
`λ (r^{d-2} μ² T³ / 16)² ≤ (8 γ T³)^d`, i.e. `λ μ⁴ ≤ 256 · 8^d K₂^d ϑ⁴`, a contradiction.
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

/-- The ellipsoid map `ξ ↦ r ξ + (ℓ - r) ⟪e, ξ⟫ e + (b - r) ⟪n, ξ⟫ n` for orthonormal `e, n`:
its determinant is `r^{d-2} ℓ b`. -/
theorem exists_ellipsoidMap (hd : 2 ≤ d) {e n : E d} (he : ‖e‖ = 1) (hn : ‖n‖ = 1)
    (hen : ⟪e, n⟫ = 0) {r ℓ b : ℝ} (hr : 0 < r) :
    ∃ A : (E d) →ₗ[ℝ] E d, LinearMap.det A = r ^ (d - 2) * ℓ * b ∧
      ∀ ξ, A ξ = r • ξ + ((ℓ - r) * ⟪e, ξ⟫) • e + ((b - r) * ⟪n, ξ⟫) • n := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  set c := (b - r) / r with hc
  have hrc : r * c = b - r := by rw [hc]; field_simp
  set A₁ : (E d) →ₗ[ℝ] E d := r • LinearMap.id + (innerₛₗ ℝ e).smulRight ((ℓ - r) • e)
  set A₂ : (E d) →ₗ[ℝ] E d := LinearMap.id + (innerₛₗ ℝ n).smulRight (c • n)
  refine ⟨A₁ ∘ₗ A₂, ?_, fun ξ => ?_⟩
  · rw [LinearMap.det_comp, det_smul_id_add_rankOne (by omega) hr.ne', det_id_add_rankOne,
      inner_smul_right, hee, inner_smul_right, hnn]
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 by omega, Nat.add_sub_cancel, pow_succ]
    have : 1 + c * 1 = b / r := by rw [hc]; field_simp; ring
    rw [this]
    field_simp
    ring
  · simp only [A₁, A₂, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, LinearMap.smulRight_apply, innerₛₗ_apply_apply, smul_add, smul_smul]
    rw [inner_add_right, real_inner_smul_right, hen, mul_zero, add_zero]
    have e1 : r * (⟪n, ξ⟫ * c) = (b - r) * ⟪n, ξ⟫ := by rw [← hrc]; ring
    rw [e1]
    module

/-- A point `z + (ℓ a₁) e + β ν + r ξp` (`ξp ⊥ e, ν`) lies in `Ω` when it lies in the interior
ball `B_μ(z + μ ν)`: `(ℓ a₁)² + r² ‖ξp‖² < β (2μ - β)`. -/
theorem mem_of_orth3 (h : UniformBoundaryGeometry 1 Ω μ M ν Q) {z : E d} (hz : z ∈ frontier Ω)
    {e : E d} (he1 : ‖e‖ = 1) (hen : ⟪e, ν z⟫ = 0) {v : E d} (hve : ⟪v, e⟫ = 0)
    (hvν : ⟪v, ν z⟫ = 0) {a β : ℝ} (hlt : a ^ 2 + ‖v‖ ^ 2 < β * (2 * μ - β)) :
    z + a • e + β • ν z + v ∈ Ω := by
  have hν := h.norm_normal z hz
  have hμ := h.μ_pos
  apply h.ball_subset z hz
  rw [mem_ball, dist_eq_norm]
  have e1 : z + a • e + β • ν z + v - (z + μ • ν z) = a • e + (β - μ) • ν z + v := by module
  rw [e1]
  have hn := norm_sq_orth3 he1 hν hen hve hvν a (β - μ)
  have : ‖a • e + (β - μ) • ν z + v‖ ^ 2 < μ ^ 2 := by rw [hn]; nlinarith
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hμ.le two_ne_zero).1 this

/-- The bound at the ends of a chord in direction `e`: if `Y ∈ ∂Ω`, `Y - z = t e + β ν + v`
(`v ⊥ e, ν`, `‖v‖ ≤ r`, `β ≤ μ T²`) and `H e e < γ T`, then `w Y ≤ 4 γ T³` under the
conditions `K₂ r² ≤ γ T³`, `16 (K₂ + K₃) C T ≤ γ`, `9 ε ≤ γ`, `T < μ`, `2T ≤ δ`. -/
theorem le_at_chord_end (h : UniformBoundaryGeometry 1 Ω μ M ν Q) {z : E d}
    (hz : z ∈ frontier Ω) {w : (E d) → ℝ} (hw0 : ∀ y ∈ closure Ω, 0 ≤ w y)
    {H : (E d) →L[ℝ] (E d) →L[ℝ] ℝ} {K₂ : ℝ} (hK₂ : 0 ≤ K₂)
    (hH : ∀ a b : E d, |H a b| ≤ K₂ * ‖a‖ * ‖b‖)
    {G : (E d) →L[ℝ] (E d) →L[ℝ] (E d) →L[ℝ] ℝ} {K₃ : ℝ} (hK₃ : 0 ≤ K₃)
    (hG : ∀ a b c : E d, |G a b c| ≤ K₃ * ‖a‖ * ‖b‖ * ‖c‖) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hexp : ∀ y ∈ frontier Ω, ‖y - z‖ ≤ δ →
      |w y - H (y - z) (y - z) / 2 - G (y - z) (y - z) (y - z) / 6| ≤ ε * ‖y - z‖ ^ 3)
    {e : E d} (he1 : ‖e‖ = 1) (hen : ⟪e, ν z⟫ = 0)
    (heH : ∀ v, ⟪v, ν z⟫ = 0 → ⟪v, e⟫ = 0 → H e v + H v e = 0)
    {T γ r : ℝ} (hT0 : 0 < T) (hγ0 : 0 ≤ γ) (hlt : H e e < γ * T) (hTμ : T < μ) (hTδ : 2 * T ≤ δ)
    (hr : K₂ * r ^ 2 ≤ γ * T ^ 3) (hC : 16 * (K₂ + K₃) * sepConst μ M * T ≤ γ) (hεγ : 9 * ε ≤ γ)
    {Y : E d} (hY : Y ∈ frontier Ω) {t β : ℝ} {v : E d} (hve : ⟪v, e⟫ = 0) (hvν : ⟪v, ν z⟫ = 0)
    (hYz : Y - z = t • e + β • ν z + v) (hβ : β ≤ μ * T ^ 2) (hv : ‖v‖ ≤ r) :
    w Y ≤ 4 * γ * T ^ 3 := by
  have hμ := h.μ_pos
  have hν := h.norm_normal z hz
  have hYν : ⟪Y - z, ν z⟫ = β := by
    rw [hYz, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hen,
      real_inner_self_eq_norm_sq, hν, hvν]; ring
  have hYn := norm_sq_orth3 he1 hν hen hve hvν t β
  rw [← hYz] at hYn
  have hsep := h.separation z hz Y (frontier_subset_closure hY)
  rw [hYν] at hsep
  have hYT2 : ‖Y - z‖ ^ 2 ≤ T ^ 2 := by
    have : μ * ‖Y - z‖ ^ 2 ≤ μ * T ^ 2 := by linarith
    exact le_of_mul_le_mul_left this hμ
  have hYT : ‖Y - z‖ ≤ T :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) hT0.le two_ne_zero).1 hYT2
  have hpart := le_of_partner h hz (fun y hy => hw0 y (frontier_subset_closure hy)) hK₂ hH
    hK₃ hG hε hexp hY (by linarith) (by linarith)
  have hx' : Y - z - ⟪Y - z, ν z⟫ • ν z = t • e + v := by rw [hYν, hYz]; abel
  rw [hx'] at hpart
  have hHx : H (t • e + v) (t • e + v) = t ^ 2 * H e e + t * (H e v + H v e) + H v v := by
    simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [heH v hvν hve, mul_zero, add_zero] at hHx
  have ht2 : t ^ 2 ≤ T ^ 2 := by nlinarith [sq_nonneg β, sq_nonneg ‖v‖]
  have hq1 : t ^ 2 * H e e ≤ γ * T ^ 3 := by
    have h1 : t ^ 2 * H e e ≤ t ^ 2 * (γ * T) := mul_le_mul_of_nonneg_left hlt.le (sq_nonneg t)
    have h2 : t ^ 2 * (γ * T) ≤ T ^ 2 * (γ * T) :=
      mul_le_mul_of_nonneg_right ht2 (by positivity)
    nlinarith
  have hq2 : H v v ≤ γ * T ^ 3 := by
    have h1 := (abs_le.1 (hH v v)).2
    have h2 : K₂ * ‖v‖ * ‖v‖ ≤ K₂ * r ^ 2 := by
      rw [mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) hK₂
    linarith
  have hC0 : 0 ≤ 16 * (K₂ + K₃) * sepConst μ M :=
    mul_nonneg (by positivity) (sepConst_nonneg hμ h.M_nonneg)
  have hq3 : 16 * (K₂ + K₃) * sepConst μ M * ‖Y - z‖ ^ 4 ≤ γ * T ^ 3 := by
    have h4 : ‖Y - z‖ ^ 4 ≤ T ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hYT 4
    calc 16 * (K₂ + K₃) * sepConst μ M * ‖Y - z‖ ^ 4
        ≤ 16 * (K₂ + K₃) * sepConst μ M * T ^ 4 := mul_le_mul_of_nonneg_left h4 hC0
      _ = 16 * (K₂ + K₃) * sepConst μ M * T * T ^ 3 := by ring
      _ ≤ γ * T ^ 3 := mul_le_mul_of_nonneg_right hC (by positivity)
  have hq4 : 9 * ε * ‖Y - z‖ ^ 3 ≤ γ * T ^ 3 := by
    have h4 : ‖Y - z‖ ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hYT 3
    calc 9 * ε * ‖Y - z‖ ^ 3 ≤ 9 * ε * T ^ 3 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ ≤ γ * T ^ 3 := mul_le_mul_of_nonneg_right hεγ (by positivity)
  rw [hHx] at hpart
  linarith

/-- The ellipsoid of the near-case argument: for `ξ ∈ B̄₁`, the point `X₀ + A ξ`
(`X₀ = z + (μT²/2) ν`, `A` of `exists_ellipsoidMap` with `ℓ = μT/4`, `b = μT²/4`, `r ≤ ℓ`)
lies in `Ω` and has the form `z + t e + β ν + v` of `le_at_chord_end` along every chord in
direction `e`; hence `w ≤ 4 γ T³` there. -/
theorem ellipsoid_le (h : UniformBoundaryGeometry 1 Ω μ M ν Q) (hΩb : Bornology.IsBounded Ω)
    {z : E d} (hz : z ∈ frontier Ω) {w : (E d) → ℝ} (hwcv : ConvexOn ℝ (closure Ω) w)
    {e : E d} (he1 : ‖e‖ = 1) (hen : ⟪e, ν z⟫ = 0) {T r h' : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1)
    (hr0 : 0 < r) (hrℓ : r ≤ μ * T / 4)
    (hend : ∀ Y ∈ frontier Ω, ∀ (t β : ℝ) (v : E d), ⟪v, e⟫ = 0 → ⟪v, ν z⟫ = 0 →
      Y - z = t • e + β • ν z + v → β ≤ μ * T ^ 2 → ‖v‖ ≤ r → w Y ≤ h')
    {A : (E d) →ₗ[ℝ] E d}
    (hA : ∀ ξ, A ξ = r • ξ + ((μ * T / 4 - r) * ⟪e, ξ⟫) • e +
      ((μ * T ^ 2 / 4 - r) * ⟪ν z, ξ⟫) • ν z) :
    ∀ ξ ∈ closedBall (0 : E d) 1, z + (μ * T ^ 2 / 2) • ν z + A ξ ∈ Ω ∧
      w (z + (μ * T ^ 2 / 2) • ν z + A ξ) ≤ h' := by
  have hμ := h.μ_pos
  have hν := h.norm_normal z hz
  intro ξ hξ
  rw [mem_closedBall_zero_iff] at hξ
  obtain ⟨hp1, hp2, hpn⟩ := decomp_orth3 he1 hν hen ξ
  obtain ⟨a₁, ha₁⟩ : ∃ a₁, a₁ = ⟪e, ξ⟫ := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a₂, a₂ = ⟪ν z, ξ⟫ := ⟨_, rfl⟩
  obtain ⟨ξp, hξp⟩ : ∃ ξp, ξp = ξ - a₁ • e - a₂ • ν z := ⟨_, rfl⟩
  rw [← ha₁, ← ha₂, ← hξp] at hp1 hp2 hpn
  have hsum : a₁ ^ 2 + a₂ ^ 2 + ‖ξp‖ ^ 2 ≤ 1 := by
    rw [← hpn]; nlinarith [norm_nonneg ξ]
  have ha₂1 : |a₂| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg a₁, sq_nonneg ‖ξp‖]
  obtain ⟨β, hβ⟩ : ∃ β, β = μ * T ^ 2 / 2 + μ * T ^ 2 / 4 * a₂ := ⟨_, rfl⟩
  have hX : z + (μ * T ^ 2 / 2) • ν z + A ξ =
      z + (μ * T / 4 * a₁) • e + β • ν z + r • ξp := by
    rw [hA ξ, hβ, hξp, ha₁, ha₂]; module
  have hμT : 0 ≤ μ * T ^ 2 := by positivity
  have hβlo : μ * T ^ 2 / 4 ≤ β := by
    have := mul_nonneg hμT (by linarith [(abs_le.1 ha₂1).1] : (0 : ℝ) ≤ a₂ + 1)
    rw [hβ]; nlinarith
  have hβhi : β ≤ 3 * (μ * T ^ 2) / 4 := by
    have := mul_nonneg hμT (by linarith [(abs_le.1 ha₂1).2] : (0 : ℝ) ≤ 1 - a₂)
    rw [hβ]; nlinarith
  have hT2 : T ^ 2 ≤ 1 := by nlinarith
  have hβμ : β ≤ μ := by nlinarith
  have hrξe : ⟪r • ξp, e⟫ = 0 := by rw [real_inner_smul_left, hp1, mul_zero]
  have hrξν : ⟪r • ξp, ν z⟫ = 0 := by rw [real_inner_smul_left, hp2, mul_zero]
  have hrξ : ‖r • ξp‖ ^ 2 = r ^ 2 * ‖ξp‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hr0.le, mul_pow]
  have hmem : z + (μ * T ^ 2 / 2) • ν z + A ξ ∈ Ω := by
    rw [hX]
    refine mem_of_orth3 h hz he1 hen hrξe hrξν ?_
    rw [hrξ]
    have h1 : (μ * T / 4 * a₁) ^ 2 + r ^ 2 * ‖ξp‖ ^ 2 ≤ (μ * T / 4) ^ 2 := by
      have : r ^ 2 ≤ (μ * T / 4) ^ 2 := pow_le_pow_left₀ hr0.le hrℓ 2
      nlinarith [sq_nonneg a₁, sq_nonneg ‖ξp‖, sq_nonneg (μ * T / 4)]
    have h2 : μ * T ^ 2 / 4 * μ ≤ β * (2 * μ - β) := by nlinarith
    have h3 : (μ * T / 4) ^ 2 < μ * T ^ 2 / 4 * μ := by nlinarith [mul_pos hμ hT0]
    linarith
  have he0 : e ≠ 0 := fun h0 => by rw [h0, norm_zero] at he1; exact zero_ne_one he1
  refine ⟨hmem, apply_le_of_chord h.isOpen hΩb hwcv hmem he0 fun s hs => ?_⟩
  refine hend _ hs (μ * T / 4 * a₁ + s) β (r • ξp) hrξe hrξν ?_ (by linarith) ?_
  · rw [hX]; module
  · rw [norm_smul, Real.norm_of_nonneg hr0.le]
    have : ‖ξp‖ ≤ 1 := by nlinarith [sq_nonneg a₁, sq_nonneg a₂, norm_nonneg ξp]
    nlinarith

/-- **Tangential coercivity in the minimizing direction** (Savin, Prop. 3.2(3), quantitative):
`K₂ ϑ² τ² ≤ H e e` under the smallness conditions `c1`–`c7`. -/
theorem le_apply_min_tangent (hd : 2 ≤ d) (h : UniformBoundaryGeometry 1 Ω μ M ν Q)
    (hΩb : Bornology.IsBounded Ω) {z : E d} (hz : z ∈ frontier Ω) {w : (E d) → ℝ}
    (hwcv : ConvexOn ℝ (closure Ω) w) (hwc : ContinuousOn w Ω) {lam : ℝ} (hlam : 0 < lam)
    (hGE : MongeAmpere.DetHessianGE Ω w lam) (hw0 : ∀ y ∈ closure Ω, 0 ≤ w y)
    {H : (E d) →L[ℝ] (E d) →L[ℝ] ℝ} {K₂ : ℝ} (hK₂ : 0 ≤ K₂)
    (hH : ∀ a b : E d, |H a b| ≤ K₂ * ‖a‖ * ‖b‖)
    {G : (E d) →L[ℝ] (E d) →L[ℝ] (E d) →L[ℝ] ℝ} {K₃ : ℝ} (hK₃ : 0 ≤ K₃)
    (hG : ∀ a b c : E d, |G a b c| ≤ K₃ * ‖a‖ * ‖b‖ * ‖c‖) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hexp : ∀ y ∈ frontier Ω, ‖y - z‖ ≤ δ →
      |w y - H (y - z) (y - z) / 2 - G (y - z) (y - z) (y - z) / 6| ≤ ε * ‖y - z‖ ^ 3)
    {e : E d} (he1 : ‖e‖ = 1) (heν : ⟪e, ν z⟫ = 0)
    (heH : ∀ v, ⟪v, ν z⟫ = 0 → ⟪v, e⟫ = 0 → H e v + H v e = 0)
    {τ ϑ : ℝ} (hτ : 0 < τ) (hϑ : 0 < ϑ) (c1 : τ ^ 2 < μ) (c2 : 2 * τ ^ 2 ≤ δ) (c3 : τ ≤ 1)
    (c4 : ϑ * τ ≤ μ / 4) (c5 : 16 * (K₂ + K₃) * sepConst μ M * τ ^ 2 ≤ K₂ * ϑ ^ 2)
    (c6 : 9 * ε ≤ K₂ * ϑ ^ 2) (c7 : 256 * 8 ^ d * K₂ ^ d * ϑ ^ 4 < lam * μ ^ 4) :
    K₂ * ϑ ^ 2 * τ ^ 2 ≤ H e e := by
  have : NeZero d := ⟨by omega⟩
  have hμ := h.μ_pos
  have hν := h.norm_normal z hz
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨T, hT⟩ : ∃ T, T = τ ^ 2 := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = K₂ * ϑ ^ 2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = ϑ * τ ^ 3 := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; positivity
  have hT1 : T ≤ 1 := by rw [hT]; nlinarith
  have hr0 : 0 < r := by rw [hr]; positivity
  have hγ0 : 0 ≤ γ := by rw [hγ]; positivity
  have hrℓ : r ≤ μ * T / 4 := by
    rw [hr, hT]
    have : ϑ * τ * τ ^ 2 ≤ μ / 4 * τ ^ 2 := mul_le_mul_of_nonneg_right c4 (by positivity)
    nlinarith
  have hlt' : H e e < γ * T := by rw [hγ, hT]; linarith
  obtain ⟨A, hAdet, hA⟩ := exists_ellipsoidMap hd he1 hν heν (ℓ := μ * T / 4)
    (b := μ * T ^ 2 / 4) hr0
  have hend : ∀ Y ∈ frontier Ω, ∀ (t β : ℝ) (v : E d), ⟪v, e⟫ = 0 → ⟪v, ν z⟫ = 0 →
      Y - z = t • e + β • ν z + v → β ≤ μ * T ^ 2 → ‖v‖ ≤ r → w Y ≤ 4 * γ * T ^ 3 :=
    fun Y hY t β v hve hvν hYz hβ hv => le_at_chord_end h hz hw0 hK₂ hH hK₃ hG hε hexp he1 heν
      heH hT0 hγ0 hlt' (by rw [hT]; exact c1) (by rw [hT]; exact c2)
      (by rw [hr, hγ, hT]; ring_nf; exact le_rfl) (by rw [hγ, hT]; exact c5)
      (by rw [hγ]; exact c6) hY hve hvν hYz hβ hv
  have hell := ellipsoid_le h hΩb hz hwcv he1 heν hT0 hT1 hr0 hrℓ hend hA
  -- the ellipsoid bound
  have hdet0 : LinearMap.det A ≠ 0 := by
    rw [hAdet]; have := mul_pos hμ hT0; positivity
  have hX₀ : 0 ≤ w (z + (μ * T ^ 2 / 2) • ν z) := by
    have := (hell 0 (mem_closedBall_self zero_le_one)).1
    rw [map_zero, add_zero] at this
    exact hw0 _ (subset_closure this)
  have key := lam_mul_det_sq_le hlam hGE hwc A hdet0 _ (fun ξ hξ => (hell ξ hξ).1)
    (fun ξ hξ => (hell ξ hξ).2) hX₀
  rw [hAdet] at key
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  rw [Nat.add_sub_cancel] at key
  have hZ : 0 < ϑ ^ (2 * k) * τ ^ (6 * k + 12) := by positivity
  have e1 : lam * (r ^ k * (μ * T / 4) * (μ * T ^ 2 / 4)) ^ 2 =
      lam * μ ^ 4 / 256 * (ϑ ^ (2 * k) * τ ^ (6 * k + 12)) := by
    rw [hr, hT]; ring
  have e2 : (2 * (4 * γ * T ^ 3)) ^ (k + 2) =
      8 ^ (k + 2) * K₂ ^ (k + 2) * ϑ ^ 4 * (ϑ ^ (2 * k) * τ ^ (6 * k + 12)) := by
    rw [hγ, hT]; ring
  rw [e1, e2] at key
  have := le_of_mul_le_mul_right key hZ
  linarith

end MongeAmpere.BoundarySeparation

end
