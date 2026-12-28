/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.TrudingerWang.ThirdOrderTangentialExpansion

/-!
# The multiplier step

At a boundary point `z` with supporting slope `p` of `u` (`u = φ` on `∂Ω`), set
`w = u - u(z) - ⟪p, · - z⟫`, so `w = ψ := φ - φ(z) - ⟪p, · - z⟫` on `∂Ω`. The differential
`Λψ = Dφ(z) - ⟪p, ·⟫` and `Dρ(z)` of the defining function both vanish on tangent vectors, so
`Λψ = a ⟪·, ν⟫`, `Dρ(z) = b ⟪·, ν⟫`, `|b| ≥ g`. Either `a ≥ (C_φ + 1)/μ`, and then `w ≥ |y - z|²` on
`∂Ω` directly; or `|a| ≤ T` (the lower bound `a ≥ -C_φ - L` comes from the Lipschitz bound `L` of
`u`), and then `Φ = φ + s ρ`, `s = -a/b`, gives the expansion
`w = H x x / 2 + G x x x / 6 + O(ε |x|³)` on `∂Ω` with `H = D²Φ(z)`, `G = D³Φ(z)` bounded uniformly
(`sep_or_expansion`).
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

noncomputable local instance instNormedAddCommGroupBilinE :
    NormedAddCommGroup ((E d) →L[ℝ] (E d) →L[ℝ] ℝ) := inferInstance
noncomputable local instance instNormedSpaceBilinE :
    NormedSpace ℝ ((E d) →L[ℝ] (E d) →L[ℝ] ℝ) := inferInstance

/-- The normal component of a supporting slope is at most the Lipschitz constant. -/
theorem inner_normal_le_of_lipschitz (h : UniformBoundaryGeometry 1 Ω μ M ν Q) {z : E d}
    (hz : z ∈ frontier Ω) {u : (E d) → ℝ} {L : ℝ}
    (hLip : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |u y - u x| ≤ L * ‖y - x‖) {p : E d}
    (hp : ∀ y ∈ closure Ω, u z + ⟪p, y - z⟫ ≤ u y) : ⟪p, ν z⟫ ≤ L := by
  have hμ := h.μ_pos
  have hν := h.norm_normal z hz
  have hmem : z + μ • ν z ∈ closure Ω :=
    subset_closure (h.ball_subset z hz (mem_ball_self hμ))
  have h1 := hp _ hmem
  have h2 := (abs_le.1 (hLip z (frontier_subset_closure hz) _ hmem)).2
  rw [add_sub_cancel_left, real_inner_smul_right] at h1
  rw [add_sub_cancel_left, norm_smul, hν, Real.norm_of_nonneg hμ.le, mul_one] at h2
  have : μ * ⟪p, ν z⟫ ≤ μ * L := by linarith
  exact le_of_mul_le_mul_left this hμ

/-- `⟪y - z, ν⟫ ≤ max (μ⁻¹/2 + M) 1 ‖y - z‖²` on `∂Ω`. -/
theorem inner_normal_le_sq (h : UniformBoundaryGeometry 1 Ω μ M ν Q) {z : E d}
    (hz : z ∈ frontier Ω) {y : E d} (hy : y ∈ frontier Ω) :
    ⟪y - z, ν z⟫ ≤ max (μ⁻¹ / 2 + M) 1 * ‖y - z‖ ^ 2 := by
  rcases le_or_gt ‖y - z‖ 1 with h1 | h1
  · exact (h.inner_le_sq hz hy h1).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · have h2 : ⟪y - z, ν z⟫ ≤ ‖y - z‖ := by
      have := real_inner_le_norm (y - z) (ν z)
      rwa [h.norm_normal z hz, mul_one] at this
    have h3 : ‖y - z‖ ≤ ‖y - z‖ ^ 2 := by nlinarith
    have h4 : ‖y - z‖ ^ 2 ≤ max (μ⁻¹ / 2 + M) 1 * ‖y - z‖ ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) (le_max_right _ _)
    linarith

/-- The differentials at `z`: `Λψ = Dφ(z) - ⟪p, ·⟫` and `Dρ(z)` are multiples of `⟪·, ν z⟫`. -/
theorem multiplier_forms (h : UniformBoundaryGeometry 1 Ω μ M ν Q) {z : E d}
    (hz : z ∈ frontier Ω) {φ ρ u : (E d) → ℝ} {p : E d} {Dφ Dρ : (E d) →L[ℝ] ℝ} {Cφ Cρ : ℝ}
    (hφ1 : ∀ y ∈ closure Ω, |φ y - φ z - Dφ (y - z)| ≤ Cφ * ‖y - z‖ ^ 2)
    (hρ1 : ∀ y ∈ closure Ω, |ρ y - ρ z - Dρ (y - z)| ≤ Cρ * ‖y - z‖ ^ 2)
    (hρ0 : ∀ y ∈ frontier Ω, ρ y = 0) (hbd : ∀ x ∈ frontier Ω, u x = φ x)
    (hp : ∀ y ∈ closure Ω, u z + ⟪p, y - z⟫ ≤ u y) (x : E d) :
    Dφ x - ⟪p, x⟫ = ⟪x, ν z⟫ * (Dφ (ν z) - ⟪p, ν z⟫) ∧ Dρ x = ⟪x, ν z⟫ * Dρ (ν z) := by
  have hν := h.norm_normal z hz
  constructor
  · have hT : ∀ y ∈ closure Ω, |(fun y => φ y - ⟪p, y⟫) y - (fun y => φ y - ⟪p, y⟫) z -
        (Dφ - innerSL ℝ p) (y - z)| ≤ Cφ * ‖y - z‖ ^ 2 := by
      intro y hy
      have e : (fun y => φ y - ⟪p, y⟫) y - (fun y => φ y - ⟪p, y⟫) z -
          (Dφ - innerSL ℝ p) (y - z) = φ y - φ z - Dφ (y - z) := by
        simp only [FunLike.coe_sub, Pi.sub_apply, innerSL_apply_apply, inner_sub_right]
        ring
      rw [e]; exact hφ1 y hy
    have hmin : ∀ y ∈ frontier Ω, (fun y => φ y - ⟪p, y⟫) z ≤ (fun y => φ y - ⟪p, y⟫) y := by
      intro y hy
      have := hp y (frontier_subset_closure hy)
      rw [hbd z hz, hbd y hy, inner_sub_right] at this
      simp only
      linarith
    have := apply_eq_inner_mul hν (fun v hv => apply_eq_zero_of_tangent h hz hT hmin hv) x
    simpa only [FunLike.coe_sub, Pi.sub_apply, innerSL_apply_apply] using this
  · have hmin : ∀ y ∈ frontier Ω, ρ z ≤ ρ y := fun y hy => by rw [hρ0 z hz, hρ0 y hy]
    exact apply_eq_inner_mul hν (fun v hv => apply_eq_zero_of_tangent h hz hρ1 hmin hv) x

/-- **Separation in the big-tilt case or a uniform boundary expansion.** -/
theorem sep_or_expansion (h : UniformBoundaryGeometry 1 Ω μ M ν Q) {z : E d}
    (hz : z ∈ frontier Ω) {φ ρ u : (E d) → ℝ} {p : E d}
    {Dφ Dρ : (E d) →L[ℝ] ℝ} {D2φ D2ρ : (E d) →L[ℝ] (E d) →L[ℝ] ℝ}
    {D3φ D3ρ : (E d) →L[ℝ] (E d) →L[ℝ] (E d) →L[ℝ] ℝ}
    {Cφ Cρ L g ε δ T S K₂ K₃ C₆ : ℝ} (hCφ : 0 ≤ Cφ) (hg : 0 < g)
    (hDφ : ‖Dφ‖ ≤ Cφ) (hD2φ : ‖D2φ‖ ≤ Cφ)
    (hD3φ : ∀ a b c : E d, |D3φ a b c| ≤ Cφ * ‖a‖ * ‖b‖ * ‖c‖)
    (hD2ρ : ‖D2ρ‖ ≤ Cρ) (hD3ρ : ∀ a b c : E d, |D3ρ a b c| ≤ Cρ * ‖a‖ * ‖b‖ * ‖c‖)
    (hgρ : g ≤ ‖Dρ‖)
    (hφ1 : ∀ y ∈ closure Ω, |φ y - φ z - Dφ (y - z)| ≤ Cφ * ‖y - z‖ ^ 2)
    (hρ1 : ∀ y ∈ closure Ω, |ρ y - ρ z - Dρ (y - z)| ≤ Cρ * ‖y - z‖ ^ 2)
    (hφ3 : ∀ y ∈ closure Ω, ‖y - z‖ ≤ δ → |φ y - φ z - Dφ (y - z) - D2φ (y - z) (y - z) / 2 -
      D3φ (y - z) (y - z) (y - z) / 6| ≤ ε * ‖y - z‖ ^ 3)
    (hρ3 : ∀ y ∈ closure Ω, ‖y - z‖ ≤ δ → |ρ y - ρ z - Dρ (y - z) - D2ρ (y - z) (y - z) / 2 -
      D3ρ (y - z) (y - z) (y - z) / 6| ≤ ε * ‖y - z‖ ^ 3)
    (hρ0 : ∀ y ∈ frontier Ω, ρ y = 0)
    (hLip : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |u y - u x| ≤ L * ‖y - x‖)
    (hbd : ∀ x ∈ frontier Ω, u x = φ x) (hp : ∀ y ∈ closure Ω, u z + ⟪p, y - z⟫ ≤ u y)
    (hT : Cφ + L + (Cφ + 1) / μ ≤ T) (hS : T / g ≤ S) (hK₂ : Cφ + S * Cρ ≤ K₂)
    (hK₃ : Cφ + S * Cρ ≤ K₃) (hC₆ : Cφ + T * max (μ⁻¹ / 2 + M) 1 ≤ C₆) :
    (∀ y ∈ frontier Ω, ‖y - z‖ ^ 2 ≤ u y - u z - ⟪p, y - z⟫) ∨
    ∃ (H : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) (G : (E d) →L[ℝ] (E d) →L[ℝ] (E d) →L[ℝ] ℝ),
      (∀ a b : E d, |H a b| ≤ K₂ * ‖a‖ * ‖b‖) ∧
      (∀ a b c : E d, |G a b c| ≤ K₃ * ‖a‖ * ‖b‖ * ‖c‖) ∧
      (∀ y ∈ frontier Ω, ‖y - z‖ ≤ δ →
        |(u y - u z - ⟪p, y - z⟫) - H (y - z) (y - z) / 2 - G (y - z) (y - z) (y - z) / 6| ≤
          ε * (1 + S) * ‖y - z‖ ^ 3) ∧
      (∀ y ∈ frontier Ω, u y - u z - ⟪p, y - z⟫ ≤ C₆ * ‖y - z‖ ^ 2) := by
  have hμ := h.μ_pos
  have hν := h.norm_normal z hz
  have hforms := multiplier_forms h hz hφ1 hρ1 hρ0 hbd hp
  obtain ⟨a, ha⟩ : ∃ a, a = Dφ (ν z) - ⟪p, ν z⟫ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Dρ (ν z) := ⟨_, rfl⟩
  have hψ : ∀ x, Dφ x - ⟪p, x⟫ = ⟪x, ν z⟫ * a := fun x => by rw [ha]; exact (hforms x).1
  have hρf : ∀ x, Dρ x = ⟪x, ν z⟫ * b := fun x => by rw [hb]; exact (hforms x).2
  -- `w` on the boundary
  have hw : ∀ y ∈ frontier Ω, u y - u z - ⟪p, y - z⟫ =
      (φ y - φ z - Dφ (y - z)) + ⟪y - z, ν z⟫ * a := by
    intro y hy
    rw [hbd y hy, hbd z hz, ← hψ]; ring
  -- `|b| ≥ g`
  have hbg : g ≤ |b| := by
    refine hgρ.trans (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun x => ?_)
    rw [hρf, Real.norm_eq_abs, abs_mul, mul_comm]
    have := abs_real_inner_le_norm x (ν z)
    rw [hν, mul_one] at this
    exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
  -- `a ≥ -Cφ - L`
  have haL : -Cφ - L ≤ a := by
    have h1 := inner_normal_le_of_lipschitz h hz hLip hp
    have h2 : |Dφ (ν z)| ≤ Cφ := by
      have := Dφ.le_opNorm (ν z)
      rw [hν, mul_one, ← Real.norm_eq_abs] at *
      exact this.trans hDφ
    rw [ha]; linarith [(abs_le.1 h2).1]
  rcases le_or_gt ((Cφ + 1) / μ) a with hbig | hsmall
  · -- big tilt
    left
    intro y hy
    rw [hw y hy]
    have h1 := (abs_le.1 (hφ1 y (frontier_subset_closure hy))).1
    have hsep := h.separation z hz y (frontier_subset_closure hy)
    have ha0 : 0 ≤ a := le_trans (by positivity) hbig
    have h2 : (Cφ + 1) / μ * (μ * ‖y - z‖ ^ 2) ≤ a * ⟪y - z, ν z⟫ :=
      mul_le_mul hbig hsep (by positivity) ha0
    have h3 : (Cφ + 1) / μ * (μ * ‖y - z‖ ^ 2) = (Cφ + 1) * ‖y - z‖ ^ 2 := by
      field_simp
    nlinarith
  · right
    have haT : |a| ≤ T := by
      have h0 : 0 ≤ (Cφ + 1) / μ := by positivity
      have hL0 : 0 ≤ L := by
        have h1 := hLip z (frontier_subset_closure hz) (z + μ • ν z)
          (subset_closure (h.ball_subset z hz (mem_ball_self hμ)))
        rw [add_sub_cancel_left, norm_smul, hν, Real.norm_of_nonneg hμ.le, mul_one] at h1
        have : 0 * μ ≤ L * μ := by rw [zero_mul]; exact (abs_nonneg _).trans h1
        exact le_of_mul_le_mul_right this hμ
      rw [abs_le]; constructor <;> linarith
    have hb0 : 0 < |b| := lt_of_lt_of_le hg hbg
    obtain ⟨s, hs⟩ : ∃ s, s = -a / b := ⟨_, rfl⟩
    have hsS : |s| ≤ S := by
      rw [hs, abs_div, abs_neg]
      refine le_trans ?_ hS
      exact div_le_div₀ ((abs_nonneg _).trans haT) haT hg hbg
    have hS0 : 0 ≤ S := (abs_nonneg _).trans hsS
    have hsb : a + s * b = 0 := by
      rw [hs]; field_simp [abs_pos.1 hb0]; ring
    refine ⟨D2φ + s • D2ρ, D3φ + s • D3ρ, fun a' b' => ?_, fun a' b' c' => ?_,
      fun y hy hyδ => ?_, fun y hy => ?_⟩
    · simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : |D2φ a' b'| ≤ Cφ * ‖a'‖ * ‖b'‖ :=
        (D2φ.le_opNorm₂ a' b').trans (by gcongr)
      have h2 : |D2ρ a' b'| ≤ Cρ * ‖a'‖ * ‖b'‖ :=
        (D2ρ.le_opNorm₂ a' b').trans (by gcongr)
      have h3 : |s * D2ρ a' b'| ≤ S * (Cρ * ‖a'‖ * ‖b'‖) := by
        rw [abs_mul]; exact mul_le_mul hsS h2 (abs_nonneg _) hS0
      calc |D2φ a' b' + s * D2ρ a' b'| ≤ |D2φ a' b'| + |s * D2ρ a' b'| := abs_add_le _ _
        _ ≤ (Cφ + S * Cρ) * ‖a'‖ * ‖b'‖ := by nlinarith
        _ ≤ K₂ * ‖a'‖ * ‖b'‖ := by gcongr
    · simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h3 : |s * D3ρ a' b' c'| ≤ S * (Cρ * ‖a'‖ * ‖b'‖ * ‖c'‖) := by
        rw [abs_mul]; exact mul_le_mul hsS (hD3ρ a' b' c') (abs_nonneg _) hS0
      calc |D3φ a' b' c' + s * D3ρ a' b' c'| ≤ |D3φ a' b' c'| + |s * D3ρ a' b' c'| :=
            abs_add_le _ _
        _ ≤ (Cφ + S * Cρ) * ‖a'‖ * ‖b'‖ * ‖c'‖ := by nlinarith [hD3φ a' b' c']
        _ ≤ K₃ * ‖a'‖ * ‖b'‖ * ‖c'‖ := by gcongr
    · obtain ⟨x, hx⟩ : ∃ x, x = y - z := ⟨_, rfl⟩
      have hyc := frontier_subset_closure hy
      have E1 := hφ3 y hyc hyδ
      have E2 := hρ3 y hyc hyδ
      rw [hρ0 y hy, hρ0 z hz, hρf] at E2
      rw [hw y hy]
      rw [← hx] at E1 E2 ⊢
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have e : φ y - φ z - Dφ x + ⟪x, ν z⟫ * a - (D2φ x x + s * D2ρ x x) / 2 -
          (D3φ x x x + s * D3ρ x x x) / 6 =
          (φ y - φ z - Dφ x - D2φ x x / 2 - D3φ x x x / 6) +
            s * (0 - 0 - ⟪x, ν z⟫ * b - D2ρ x x / 2 - D3ρ x x x / 6) +
            ⟪x, ν z⟫ * (a + s * b) := by ring
      rw [e, hsb, mul_zero, add_zero]
      have h3 : |s * (0 - 0 - ⟪x, ν z⟫ * b - D2ρ x x / 2 - D3ρ x x x / 6)| ≤
          S * (ε * ‖x‖ ^ 3) := by
        rw [abs_mul]; exact mul_le_mul hsS E2 (abs_nonneg _) hS0
      calc _ ≤ |φ y - φ z - Dφ x - D2φ x x / 2 - D3φ x x x / 6| +
            |s * (0 - 0 - ⟪x, ν z⟫ * b - D2ρ x x / 2 - D3ρ x x x / 6)| := abs_add_le _ _
        _ ≤ ε * ‖x‖ ^ 3 + S * (ε * ‖x‖ ^ 3) := add_le_add E1 h3
        _ = ε * (1 + S) * ‖x‖ ^ 3 := by ring
    · rw [hw y hy]
      have h1 := (abs_le.1 (hφ1 y (frontier_subset_closure hy))).2
      have h0 := h.inner_nonneg hz (frontier_subset_closure hy)
      have h2 := inner_normal_le_sq h hz hy
      have h3 : ⟪y - z, ν z⟫ * a ≤ T * (max (μ⁻¹ / 2 + M) 1 * ‖y - z‖ ^ 2) := by
        have : ⟪y - z, ν z⟫ * a ≤ ⟪y - z, ν z⟫ * |a| := mul_le_mul_of_nonneg_left
          (le_abs_self a) h0
        refine this.trans ?_
        rw [mul_comm]
        exact mul_le_mul haT h2 h0 ((abs_nonneg _).trans haT)
      have h4 : (Cφ + T * max (μ⁻¹ / 2 + M) 1) * ‖y - z‖ ^ 2 ≤ C₆ * ‖y - z‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hC₆ (sq_nonneg _)
      nlinarith

end MongeAmpere.BoundarySeparation

end
