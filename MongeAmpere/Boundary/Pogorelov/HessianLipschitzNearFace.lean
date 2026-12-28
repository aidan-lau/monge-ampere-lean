/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pogorelov.TangentialBoundarySchauder
public import MongeAmpere.Boundary.Pogorelov.HessianHolderAtFace
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.BoundaryAuxiliary
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.NormalEntry
import MongeAmpere.ModelSolution.ConcaveLogDetExtension
import MongeAmpere.Elliptic.EvansKrylov.Directions
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bootstrap: `D²u` is Lipschitz near the face

* `exists_lipschitz_fderiv_tangentPhi`: `Dφ_τ` is Lipschitz on `Ω̄ ∩ B̄_r` (mean value theorem
  from the boundary Schauder bound `exists_norm_fderiv_fderiv_tangentPhi_le`, extended to `Ω̄`
  by continuity).
* `exists_lipschitz_hessian`: `‖D²u(x) - D²u(y)‖ ≤ C |x - y|` on `Ω̄ ∩ B̄_r`. This is the argument
  of `exists_boundary_holder_hessian` (item 2) with exponent `1`, run at an arbitrary base point
  `y ∈ Ω̄ ∩ B̄_r` instead of a face point: with `ν` the unit vector along `faceNormal δ e y`
  (`|faceNormal δ e y| ≥ 7/8`), every `w ⊥ ν` is `T_τ(y)` with `|τ| ≤ 3|w|`
  (`exists_tangentField_eq` only needs `|y| ≤ 1/4`), so the tangential entries of
  `D²u(x) - D²u(y)` are `O(|x - y|)`, and the normal–normal entry follows from `det D²u = 1`.
* `exists_hessian_holder_bootstrap` (**item 4**): for every `α ∈ (0,1)`,
  `‖D²u(x) - D²u(y)‖ ≤ C' |x - y|^{(1+α)/2}` on `Ω̄ ∩ B̄_{r'}`, with `r', C'` depending only on
  `n, k` (in fact not on `α`).

Deviation from the recorded route: no interior Schauder estimate or reassembly is needed; the
boundary Schauder estimate for `φ_τ` in the polynomial chart already bounds `D²φ_τ` up to the face
on a neighbourhood of `0`, which makes `D²u` Lipschitz there.
-/

public section

open Set Metric Filter Topology
open scoped InnerProductSpace

namespace MongeAmpere.HalfDomainPogorelov

open MongeAmpere

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

variable [NeZero n]

/-- **`Dφ_τ` is Lipschitz on `Ω̄ ∩ B̄_r`**, `r, C` depending only on `n, k`. -/
theorem exists_lipschitz_fderiv_tangentPhi {k : ℝ} (hk : 0 < k) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧ r ≤ pogRadius n k ∧ 0 ≤ C ∧
      ∀ (δ : ℝ) (e : E) (Ω V : Set E) (u : E → ℝ), HalfDomainSetting δ k e Ω V u →
        δ ≤ 1 / 2 → δ ≤ deltaSmall n k → ∀ τ : E, ⟪τ, e⟫_ℝ = 0 → ‖τ‖ ≤ 1 →
        ∀ x ∈ closure Ω, ‖x‖ ≤ r → ∀ y ∈ closure Ω, ‖y‖ ≤ r →
          ‖fderiv ℝ (tangentPhi δ e τ u) x - fderiv ℝ (tangentPhi δ e τ u) y‖ ≤ C * ‖x - y‖ := by
  obtain ⟨r, C, hr0, hr4, hrP, hC, hD⟩ := exists_norm_fderiv_fderiv_tangentPhi_le (n := n) hk
  refine ⟨r / 2, C, by positivity, by linarith, by linarith, hC, ?_⟩
  intro δ e Ω V u h hδ2 hδs τ hτe hτ x hx hxr y hy hyr
  have hφ1 : ContDiffOn ℝ 2 (fderiv ℝ (tangentPhi δ e τ u)) V :=
    (h.contDiffOn_tangentPhi τ).fderiv_of_isOpen h.isOpen_V (by norm_num)
  have hφ2 : ContinuousOn (fderiv ℝ (fderiv ℝ (tangentPhi δ e τ u))) V :=
    (hφ1.fderiv_of_isOpen h.isOpen_V (m := 1) (by norm_num)).continuousOn
  set s : Set E := closure Ω ∩ closedBall 0 (r / 2) with hs
  have hsc : Convex ℝ s := h.convex.closure.inter (convex_closedBall 0 _)
  have hmem : ∀ w ∈ closure Ω, ‖w‖ ≤ r / 2 → w ∈ s := fun w hw hwr =>
    ⟨hw, by rw [mem_closedBall, dist_zero_right]; exact hwr⟩
  have hdiff : ∀ w ∈ s, DifferentiableAt ℝ (fderiv ℝ (tangentPhi δ e τ u)) w := fun w hw =>
    (hφ1.differentiableOn (by norm_num)).differentiableAt
      (h.isOpen_V.mem_nhds (h.closure_subset hw.1))
  have hbound : ∀ w ∈ s, ‖fderiv ℝ (fderiv ℝ (tangentPhi δ e τ u)) w‖ ≤ C := by
    intro w hw
    have hwr : ‖w‖ < r := by
      have := hw.2; rw [mem_closedBall, dist_zero_right] at this; linarith
    have hcl : w ∈ closure (ball (0 : E) r ∩ Ω) :=
      isOpen_ball.inter_closure ⟨mem_ball_zero_iff.2 hwr, hw.1⟩
    have hsub : closure (ball (0 : E) r ∩ Ω) ⊆ V :=
      (closure_mono inter_subset_right).trans h.closure_subset
    exact le_on_closure (f := fun w => ‖fderiv ℝ (fderiv ℝ (tangentPhi δ e τ u)) w‖)
      (g := fun _ => C) (s := ball (0 : E) r ∩ Ω)
      (fun z hz => hD δ e Ω V u h hδ2 hδs τ hτe hτ z hz.2
        (mem_ball_zero_iff.1 hz.1)) ((hφ2.mono hsub).norm) continuousOn_const hcl
  have := hsc.norm_image_sub_le_of_norm_fderiv_le hdiff hbound (hmem y hy hyr) (hmem x hx hxr)
  exact this

/-- **`D²u` is Lipschitz on `Ω̄ ∩ B̄_r`**, `r, C` depending only on `n, k`. -/
theorem exists_lipschitz_hessian {k : ℝ} (hk : 0 < k) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ r ≤ 1 / 4 ∧
      ∀ (δ : ℝ) (e : E) (Ω V : Set E) (u : E → ℝ), HalfDomainSetting δ k e Ω V u →
        δ ≤ 1 / 2 → δ ≤ deltaSmall n k →
        ∀ x ∈ closure Ω, ‖x‖ ≤ r → ∀ y ∈ closure Ω, ‖y‖ ≤ r →
          ‖hessian u x - hessian u y‖ ≤ C * ‖x - y‖ := by
  obtain ⟨r, Ch, hr0, hr4, hrP, hCh, hD⟩ := exists_lipschitz_fderiv_tangentPhi (n := n) hk
  have hK := hessBound_pos n hk
  have hlam := ellipConst_pos n hk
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
  refine ⟨A, r, hA0, hr0, hr4, ?_⟩
  intro δ e Ω V u h hδ2 hδs x hx hxr xb hxbc hxb
  have he := h.norm_e
  have hδ := h.delta_nonneg
  have hxP : ‖x‖ ≤ pogRadius n k := hxr.trans hrP
  have hxbP : ‖xb‖ ≤ pogRadius n k := hxb.trans hrP
  -- the unit vector along `faceNormal δ e xb`
  set ν₀ : E := faceNormal δ e xb with hν₀
  have hν₀n : 7 / 8 ≤ ‖ν₀‖ := by
    have h1 : ‖δ • xb‖ ≤ 1 / 8 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ]
      calc δ * ‖xb‖ ≤ 1 / 2 * (1 / 4) := mul_le_mul hδ2 (hxb.trans hr4) (norm_nonneg _)
            (by norm_num)
        _ = 1 / 8 := by norm_num
    have h2 := norm_sub_norm_le e (δ • xb)
    rw [hν₀, faceNormal_def]
    linarith
  have hν₀0 : 0 < ‖ν₀‖ := by linarith
  set ν : E := ‖ν₀‖⁻¹ • ν₀ with hν
  have hν1 : ‖ν‖ = 1 := by
    rw [hν, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hν₀0, inv_mul_cancel₀ hν₀0.ne']
  set R : ℝ := ‖x - xb‖ with hR
  set M : E →L[ℝ] E := hessian u x - hessian u xb with hM
  -- tangential entries
  set ε : ℝ := 3 * (Ch * R + L * R) with hε
  have hε0 : 0 ≤ ε := by positivity
  have htan : ∀ v w : E, ⟪ν, w⟫_ℝ = 0 → |⟪M v, w⟫_ℝ| ≤ ε * ‖v‖ * ‖w‖ := by
    intro v w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · simp
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hw' : ⟪faceNormal δ e xb, w⟫_ℝ = 0 := by
      have : ⟪ν₀, w⟫_ℝ = ‖ν₀‖ * ⟪ν, w⟫_ℝ := by
        rw [hν, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hν₀0.ne', one_mul]
      rw [← hν₀, this, hw, mul_zero]
    obtain ⟨τ, hτe, hτT, hτn⟩ := exists_tangentField_eq hδ hδ2 he (hxb.trans hr4) hw'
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
    have h2 := hD δ e Ω V u h hδ2 hδs τ' hτ'e hτ'1 x hx hxr xb hxbc hxb
    rw [hT', real_inner_smul_right, abs_mul, abs_inv, abs_of_pos hc0] at h1
    have h3 : c⁻¹ * |⟪M v, w⟫_ℝ| ≤ (Ch * R + L * R) * ‖v‖ :=
      h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    rw [inv_mul_le_iff₀ hc0] at h3
    calc |⟪M v, w⟫_ℝ| ≤ c * ((Ch * R + L * R) * ‖v‖) := h3
      _ = ε * ‖v‖ * ‖w‖ := by rw [hc, hε]; ring
  have hSAx : IsSelfAdjoint (hessian u x) :=
    isSelfAdjoint_hessian ((h.contDiffAt hx).of_le (by norm_num))
  have hSAb : IsSelfAdjoint (hessian u xb) :=
    isSelfAdjoint_hessian ((h.contDiffAt hxbc).of_le (by norm_num))
  have hS := norm_sub_rankOne_le (MongeAmpere.isSA_sub hSAx hSAb) hν1 hε0 htan
  -- the normal–normal entry; `log det D²u = 0`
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
  calc ‖M‖ ≤ 2 * ε + θ⁻¹ * (n * θ⁻¹ * (2 * ε)) := hMb
    _ = A * R := by rw [hA, hε]; ring

/-- **Item 4 (bootstrap to `C^{2,(1+α)/2}`)**: for every `α ∈ (0,1)` there are `r', C'`
depending only on `n, k` (and in fact not on `α`) such that every half-domain setting with
`δ ≤ min(1/2, deltaSmall n k)` has `‖D²u(x) - D²u(y)‖ ≤ C' |x - y|^{(1+α)/2}` on
`Ω̄ ∩ B̄_{r'}` (with `‖D²u‖ ≤ hessBound n k` there, `norm_hessian_le`). -/
theorem exists_hessian_holder_bootstrap {k : ℝ} (hk : 0 < k) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    ∃ r' C' : ℝ, 0 < r' ∧ 0 ≤ C' ∧
      ∀ (δ : ℝ) (e : E) (Ω V : Set E) (u : E → ℝ), HalfDomainSetting δ k e Ω V u →
        δ ≤ 1 / 2 → δ ≤ deltaSmall n k →
        ∀ x ∈ closure Ω, ‖x‖ ≤ r' → ∀ y ∈ closure Ω, ‖y‖ ≤ r' →
          ‖hessian u x - hessian u y‖ ≤ C' * ‖x - y‖ ^ ((1 + α) / 2) := by
  obtain ⟨C, r, hC, hr0, hr4, hL⟩ := exists_lipschitz_hessian (n := n) hk
  refine ⟨r, C, hr0, hC, ?_⟩
  intro δ e Ω V u h hδ2 hδs x hx hxr y hy hyr
  have hR1 : ‖x - y‖ ≤ 1 := (norm_sub_le _ _).trans (by linarith)
  have hβ0 : 0 ≤ (1 + α) / 2 := by linarith
  have hβ1 : (1 + α) / 2 ≤ 1 := by linarith
  have hRβ : ‖x - y‖ ≤ ‖x - y‖ ^ ((1 + α) / 2) := by
    have := Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hR1 hβ0 hβ1
    rwa [Real.rpow_one] at this
  exact (hL δ e Ω V u h hδ2 hδs x hx hxr y hy hyr).trans (mul_le_mul_of_nonneg_left hRβ hC)

end MongeAmpere.HalfDomainPogorelov

end
