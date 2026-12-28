/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pogorelov.TangentialGradientHolder
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.BoundaryAuxiliary
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.NormalEntry
import MongeAmpere.ModelSolution.ConcaveLogDetExtension
import MongeAmpere.Elliptic.EvansKrylov.Directions
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Pointwise boundary Hölder bound for `D²u` at face points

`exists_boundary_holder_hessian`: there are `γ ∈ (0,1)`, `C`, `r > 0` depending only on `n, k`
such that for every half-domain setting with `δ ≤ min(1/2, deltaSmall n k)`, every face point
`x̄` (`ρ_δ(x̄) = 0`, `|x̄| ≤ r`) and every `x ∈ Ω̄ ∩ B̄_r`,

  `‖D²u(x) - D²u(x̄)‖ ≤ C |x - x̄|^γ`.

Proof (MA's `exists_boundary_pointwise_holder`): `ν = faceNormal δ e x̄` is the unit normal. Every
`w ⊥ ν` is `T_τ(x̄)` for a tangential `τ` with `|τ| ≤ 3|w|` (`exists_tangentField_eq`), so by item
2a (`exists_boundary_holder_tangentPhi`) and `abs_inner_hessian_sub_tangentField_le` the tangential
entries of `M = D²u(x) - D²u(x̄)` are `O(|x - x̄|^γ)`; then `|M - M_{νν} ν⊗ν| ≤ 2ε`
(`norm_sub_rankOne_le`). The normal–normal entry comes from the equation: `log det D²u = 0` at both
points and the concave extension of `log det` is uniformly elliptic on `θ ≤ D²u ≤ θ⁻¹`
(`mul_abs_inner_le_of_ellipticity`), so `θ |M_{νν}| ≤ n θ⁻¹ · 2ε`.
-/

public section

open Set Metric Filter Topology
open scoped InnerProductSpace

namespace MongeAmpere.HalfDomainPogorelov

open MongeAmpere

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Item 2: pointwise boundary Hölder bound for `D²u` at face points.** -/
theorem exists_boundary_holder_hessian [NeZero n] {k : ℝ} (hk : 0 < k) :
    ∃ γ C r : ℝ, 0 < γ ∧ γ < 1 ∧ 0 ≤ C ∧ 0 < r ∧ r ≤ pogRadius n k / 16 ∧
      ∀ (δ : ℝ) (e : E) (Ω V : Set E) (u : E → ℝ), HalfDomainSetting δ k e Ω V u →
        δ ≤ 1 / 2 → δ ≤ deltaSmall n k →
        ∀ xb : E, ‖xb‖ ≤ r → rhoDelta δ e xb = 0 → ∀ x ∈ closure Ω, ‖x‖ ≤ r →
          ‖hessian u x - hessian u xb‖ ≤ C * ‖x - xb‖ ^ γ := by
  obtain ⟨γ, Ch, r, hγ0, hγ1, hCh, hr0, hrP, hD⟩ := exists_boundary_holder_tangentPhi (n := n) hk
  have hK := hessBound_pos n hk
  have hlam := ellipConst_pos n hk
  have hpr := pogRadius_pos n hk
  set L : ℝ := 2 * hessBound n k + 1 with hL
  have hL0 : 0 ≤ L := by positivity
  set θ : ℝ := min (ellipConst n k) (min (hessBound n k)⁻¹ 1) with hθ
  have hθ0 : 0 < θ := lt_min hlam (lt_min (inv_pos.2 hK) one_pos)
  have hθ1 : θ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hθlam : θ ≤ ellipConst n k := min_le_left _ _
  have hθK : hessBound n k ≤ θ⁻¹ := by
    have : θ ≤ (hessBound n k)⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_inv_comm₀ hK hθ0]; exact this
  obtain ⟨-, hell, hlog⟩ := concaveLogDetExt_concaveOn_and_elliptic (n := n) hθ0 hθ1
  set A : ℝ := (2 + θ⁻¹ * (n * θ⁻¹) * 2) * (3 * (Ch + L)) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨γ, A, r, hγ0, hγ1, hA0, hr0, hrP, ?_⟩
  intro δ e Ω V u h hδ2 hδs xb hxb hxb0 x hx hxr
  have hk1 := h.k_le_one
  have hPk : pogRadius n k ≤ k / 2 := pogRadius_le hk hk1
  have hxbk : ‖xb‖ < k := by linarith
  have hxbc : xb ∈ closure Ω :=
    frontier_subset_closure (h.mem_frontier_of_rhoDelta_eq_zero hxbk hxb0)
  have hxP : ‖x‖ ≤ pogRadius n k := by linarith
  have hxbP : ‖xb‖ ≤ pogRadius n k := by linarith
  set ν : E := faceNormal δ e xb with hν
  have hν1 : ‖ν‖ = 1 := norm_faceNormal h.norm_e hxb0
  set R : ℝ := ‖x - xb‖ with hR
  have hR1 : R ≤ 1 := (norm_sub_le _ _).trans (by linarith)
  have hRγ : R ≤ R ^ γ := by
    have := Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hR1 hγ0.le hγ1.le
    rwa [Real.rpow_one] at this
  have hRγ0 : 0 ≤ R ^ γ := Real.rpow_nonneg (norm_nonneg _) _
  set M : E →L[ℝ] E := hessian u x - hessian u xb with hM
  -- tangential entries
  set ε : ℝ := 3 * (Ch * R ^ γ + L * R) with hε
  have hε0 : 0 ≤ ε := by positivity
  have htan : ∀ v w : E, ⟪ν, w⟫_ℝ = 0 → |⟪M v, w⟫_ℝ| ≤ ε * ‖v‖ * ‖w‖ := by
    intro v w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · simp
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
    obtain ⟨τ, hτe, hτT, hτn⟩ := exists_tangentField_eq h.delta_nonneg hδ2 h.norm_e
      (by linarith) hw
    set c : ℝ := 3 * ‖w‖ with hc
    have hc0 : 0 < c := by positivity
    set τ' : E := c⁻¹ • τ with hτ'
    have hτ'1 : ‖τ'‖ ≤ 1 := by
      rw [hτ', norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc0, inv_mul_le_iff₀ hc0,
        mul_one]
      exact hτn
    have hτ'e : ⟪τ', e⟫_ℝ = 0 := by rw [hτ', real_inner_smul_left, hτe, mul_zero]
    have hT' : tangentField δ e τ' xb = c⁻¹ • w := by rw [hτ', tangentField_smul, hτT]
    have h1 := h.abs_inner_hessian_sub_tangentField_le hδ2 hδs hτ'1 hx hxP hxbc hxbP v
    have h2 := hD δ e Ω V u h hδ2 hδs τ' hτ'1 hτ'e xb hxb hxb0 x hx hxr
    rw [hT', real_inner_smul_right, abs_mul, abs_inv, abs_of_pos hc0] at h1
    have h3 : c⁻¹ * |⟪M v, w⟫_ℝ| ≤ (Ch * R ^ γ + L * R) * ‖v‖ :=
      h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    rw [inv_mul_le_iff₀ hc0] at h3
    calc |⟪M v, w⟫_ℝ| ≤ c * ((Ch * R ^ γ + L * R) * ‖v‖) := h3
      _ = ε * ‖v‖ * ‖w‖ := by rw [hc, hε]; ring
  have hSAx : IsSelfAdjoint (hessian u x) :=
    isSelfAdjoint_hessian ((h.contDiffAt hx).of_le (by norm_num))
  have hSAb : IsSelfAdjoint (hessian u xb) :=
    isSelfAdjoint_hessian ((h.contDiffAt hxbc).of_le (by norm_num))
  have hS := norm_sub_rankOne_le (MongeAmpere.isSA_sub hSAx hSAb) hν1 hε0 htan
  -- the normal–normal entry (B4); `log det D²u = 0`
  have hFx : ∀ y ∈ closure Ω, ‖y‖ ≤ pogRadius n k → concaveLogDetExt θ (hessian u y) = 0 :=
    fun y hy hyr => by
      rw [hlog _ ⟨isSelfAdjoint_hessian ((h.contDiffAt hy).of_le (by norm_num)), fun v => ⟨
        (mul_le_mul_of_nonneg_right hθlam (sq_nonneg _)).trans
          (h.inner_hessian_ge hδ2 hδs hy hyr v),
        (h.inner_hessian_le_hessBound hδ2 hδs hy hyr v).trans
          (mul_le_mul_of_nonneg_right hθK (sq_nonneg _))⟩⟩,
        h.det_hessian_eq_one_of_mem_closure hy, Real.log_one]
  have hB4 := mul_abs_inner_le_of_ellipticity (lam := θ) (Lam := n * θ⁻¹) hθ0.le (by positivity)
    hell hSAx hSAb hν1
  rw [hFx x hx hxP, hFx xb hxbc hxbP, sub_self, abs_zero, zero_add] at hB4
  set m : ℝ := ⟪M ν, ν⟫_ℝ with hm
  have hm' : θ * |m| ≤ n * θ⁻¹ * (2 * ε) :=
    hB4.trans (mul_le_mul_of_nonneg_left hS (by positivity))
  have hmb : |m| ≤ θ⁻¹ * (n * θ⁻¹ * (2 * ε)) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hθ0, mul_comm]; exact hm'
  have hMb : ‖M‖ ≤ 2 * ε + θ⁻¹ * (n * θ⁻¹ * (2 * ε)) := by
    have h1 : M = (M - m • MongeAmpere.rankOneSymm ν) + m • MongeAmpere.rankOneSymm ν := by abel
    have h2 : ‖m • MongeAmpere.rankOneSymm ν‖ = |m| := by
      rw [norm_smul, norm_rankOne_eq_one hν1, mul_one, Real.norm_eq_abs]
    calc ‖M‖ = ‖(M - m • MongeAmpere.rankOneSymm ν) + m • MongeAmpere.rankOneSymm ν‖ := by rw [← h1]
      _ ≤ ‖M - m • MongeAmpere.rankOneSymm ν‖ + ‖m • MongeAmpere.rankOneSymm ν‖ := norm_add_le _ _
      _ ≤ 2 * ε + θ⁻¹ * (n * θ⁻¹ * (2 * ε)) := by rw [h2]; linarith
  have hεb : ε ≤ 3 * (Ch + L) * R ^ γ := by
    rw [hε]
    have := mul_le_mul_of_nonneg_left hRγ hL0
    nlinarith
  calc ‖M‖ ≤ 2 * ε + θ⁻¹ * (n * θ⁻¹ * (2 * ε)) := hMb
    _ = (2 + θ⁻¹ * (n * θ⁻¹) * 2) * ε := by ring
    _ ≤ (2 + θ⁻¹ * (n * θ⁻¹) * 2) * (3 * (Ch + L) * R ^ γ) :=
        mul_le_mul_of_nonneg_left hεb (by positivity)
    _ = A * R ^ γ := by rw [hA]; ring

end MongeAmpere.HalfDomainPogorelov

end
