/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pogorelov.LocalizedConeEstimate
public import MongeAmpere.Boundary.Pogorelov.BoundaryKrylovEstimate
import MongeAmpere.Boundary.Pogorelov.InteriorHessianHolder
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.BoundaryAuxiliary
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.BoundaryGradientHolder
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.PathC2AlphaBound
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Pointwise boundary Hölder bound for `Dφ_τ` at face points

`exists_boundary_holder_tangentPhi`: there are `γ ∈ (0,1)`, `C` and `r > 0` depending only on
`n, k` such that, for `δ ≤ min(1/2, deltaSmall n k)`, tangential `τ`, a face point `x̄`
(`ρ_δ(x̄) = 0`, `|x̄| ≤ r`) and `x ∈ Ω̄ ∩ B̄_r`,

  `|Dφ_τ(x) - Dφ_τ(x̄)| ≤ C |x - x̄|^γ`,  `γ = α₁ ᾱ / 2`

(`α₁` from item 1, `ᾱ` the interior Evans–Krylov exponent). This is MA's
`exists_boundary_holder_of_taylor`, localized: the cone estimate (`cone_estimate_local`) from the
nearest boundary point, which near `0` is a face point, and for two face points an interior point
on the segment towards the fixed ball `B_{k/16}(k e/4) ⊆ Ω` (`ball_z0_subset`).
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

theorem zero_mem_frontier (h : HalfDomainSetting δ k e Ω V u) : (0 : E) ∈ frontier Ω :=
  h.mem_frontier_of_rhoDelta_eq_zero (by simpa using h.k_pos) (by simp [rhoDelta_def])

theorem notMem_of_frontier (h : HalfDomainSetting δ k e Ω V u) {p : E} (hp : p ∈ frontier Ω) :
    p ∉ Ω := fun hpΩ => by
  have := hp.2; rw [h.isOpen.interior_eq] at this; exact this hpΩ

/-- **Nearest boundary point.** -/
theorem exists_nearest (h : HalfDomainSetting δ k e Ω V u) [NeZero n] {x : E} (hx : x ∈ Ω) :
    ∃ x₀ ∈ frontier Ω, 0 < dist x x₀ ∧ ball x (dist x x₀) ⊆ Ω ∧ dist x x₀ ≤ ‖x‖ ∧
      ∀ p ∈ frontier Ω, dist x x₀ ≤ dist x p := by
  obtain ⟨x₀, hx₀, hd0, hball⟩ := exists_frontier_ball h.isOpen h.isBounded hx
  have hmin : ∀ p ∈ frontier Ω, dist x x₀ ≤ dist x p := fun p hp => by
    by_contra hlt
    exact h.notMem_of_frontier hp (hball (by rw [mem_ball, dist_comm]; exact lt_of_not_ge hlt))
  refine ⟨x₀, hx₀, hd0, hball, ?_, hmin⟩
  have := hmin 0 h.zero_mem_frontier
  rwa [dist_zero_right] at this

/-- The fixed interior ball `B_{k/16}(k e/4) ⊆ Ω`. -/
theorem ball_z0_subset (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2) :
    ball ((k / 4) • e) (k / 16) ⊆ Ω := by
  intro y hy
  have hk := h.k_pos
  have hk1 := h.k_le_one
  have he := h.norm_e
  rw [mem_ball, dist_eq_norm] at hy
  have hz : ‖(k / 4) • e‖ = k / 4 := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hy1 : ‖y‖ ≤ 5 * k / 16 := by
    have := norm_le_insert' y ((k / 4) • e)
    have h2 : ‖y‖ ≤ ‖y - (k / 4) • e‖ + ‖(k / 4) • e‖ := by
      have := norm_add_le (y - (k / 4) • e) ((k / 4) • e); rwa [sub_add_cancel] at this
    linarith
  have hye : 3 * k / 16 ≤ ⟪y, e⟫_ℝ := by
    have h1 : ⟪y, e⟫_ℝ = k / 4 + ⟪y - (k / 4) • e, e⟫_ℝ := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring
    have h2 : |⟪y - (k / 4) • e, e⟫_ℝ| ≤ ‖y - (k / 4) • e‖ :=
      (abs_real_inner_le_norm _ _).trans (by rw [he, mul_one])
    have := (abs_le.1 h2).1
    linarith
  refine h.mem_of_lt y (by linarith) ?_
  rw [rhoDelta_def]
  have hδ := h.delta_nonneg
  have h3 : ‖y‖ ^ 2 ≤ (5 * k / 16) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy1 2
  have h4 : δ / 2 * ‖y‖ ^ 2 ≤ 1 / 4 * (5 * k / 16) ^ 2 :=
    mul_le_mul (by linarith) h3 (sq_nonneg _) (by norm_num)
  nlinarith

end HalfDomainSetting

/-- **Item 2a: pointwise boundary Hölder bound for `Dφ_τ` at face points.** -/
theorem exists_boundary_holder_tangentPhi [NeZero n] {k : ℝ} (hk : 0 < k) :
    ∃ γ C r : ℝ, 0 < γ ∧ γ < 1 ∧ 0 ≤ C ∧ 0 < r ∧ r ≤ pogRadius n k / 16 ∧
      ∀ (δ : ℝ) (e : E) (Ω V : Set E) (u : E → ℝ), HalfDomainSetting δ k e Ω V u →
        δ ≤ 1 / 2 → δ ≤ deltaSmall n k → ∀ τ : E, ‖τ‖ ≤ 1 → ⟪τ, e⟫_ℝ = 0 →
        ∀ xb : E, ‖xb‖ ≤ r → rhoDelta δ e xb = 0 → ∀ x ∈ closure Ω, ‖x‖ ≤ r →
          ‖fderiv ℝ (tangentPhi δ e τ u) x - fderiv ℝ (tangentPhi δ e τ u) xb‖ ≤
            C * ‖x - xb‖ ^ γ := by
  obtain ⟨α₁, CT, rT, hα₁0, hα₁1, hCT, hrT, hTay⟩ := exists_boundary_taylor_tangentPhi (n := n) hk
  obtain ⟨ᾱ, CE, hᾱ0, hᾱ1, hCE, hInt⟩ := exists_interior_hessian_holder (n := n) hk
  have hK := hessBound_pos n hk
  have hpr := pogRadius_pos n hk
  set κ : ℝ := k / 48 with hκ
  have hκ0 : 0 < κ := by positivity
  set L : ℝ := 2 * hessBound n k + 1 with hL
  have hL0 : 0 ≤ L := by positivity
  set Cc : ℝ := 32 * CT / κ + 2 * CE + L with hCc
  have hCc0 : 0 ≤ Cc := by positivity
  set r : ℝ := min (min rT (pogRadius n k)) 1 / 16 with hr
  have hr0 : 0 < r := by positivity
  have hrT : 10 * r ≤ rT := by
    have h1 : min (min rT (pogRadius n k)) 1 ≤ rT :=
      (min_le_left _ _).trans (min_le_left _ _)
    have h2 : 0 < min (min rT (pogRadius n k)) 1 := by positivity
    rw [hr]; linarith
  have hrP : 10 * r ≤ pogRadius n k := by
    have h1 : min (min rT (pogRadius n k)) 1 ≤ pogRadius n k :=
      (min_le_left _ _).trans (min_le_right _ _)
    have h2 : 0 < min (min rT (pogRadius n k)) 1 := by positivity
    rw [hr]; linarith
  have hr1 : 16 * r ≤ 1 := by
    have h1 : min (min rT (pogRadius n k)) 1 ≤ 1 := min_le_right _ _
    rw [hr]; linarith
  have hrP16 : r ≤ pogRadius n k / 16 := by
    have h1 : min (min rT (pogRadius n k)) 1 ≤ pogRadius n k :=
      (min_le_left _ _).trans (min_le_right _ _)
    rw [hr]; linarith
  set γ : ℝ := α₁ / 2 * ᾱ with hγ
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ < 1 := by
    rw [hγ]
    calc α₁ / 2 * ᾱ < 1 * 1 := mul_lt_mul (by linarith) hᾱ1.le hᾱ0 zero_le_one
      _ = 1 := by ring
  refine ⟨γ, 7 * Cc, r, hγ0, hγ1, by positivity, hr0, hrP16, ?_⟩
  intro δ e Ω V u h hδ2 hδs τ hτ hτe xb hxb hxb0 x hx hxr
  set φ := tangentPhi δ e τ u with hφ
  have hk1 := h.k_le_one
  have hPk : pogRadius n k ≤ k / 2 := pogRadius_le hk hk1
  -- the cone estimate at `(z, w)`, `z ∈ Ω`, `w` a face point, both near `0`
  have cone : ∀ z w : E, z ∈ Ω → ‖z‖ ≤ 4 * r → w ∈ frontier Ω → ‖w‖ ≤ 2 * r →
      ball z (κ * ‖z - w‖) ⊆ Ω → ‖fderiv ℝ φ z - fderiv ℝ φ w‖ ≤ Cc * ‖z - w‖ ^ γ := by
    intro z w hz hzr hw hwr hball
    have hwk : ‖w‖ < k := by linarith
    have hw0 : rhoDelta δ e w = 0 := h.rhoDelta_eq_zero_of_frontier hw hwk
    have hR0 : 0 < ‖z - w‖ := by
      rw [norm_pos_iff, sub_ne_zero]; rintro rfl; exact h.notMem_of_frontier hw hz
    have hzw : ‖z - w‖ ≤ 6 * r := (norm_sub_le _ _).trans (by linarith)
    have hmem : ∀ y ∈ ball z (κ * ‖z - w‖), y ∈ Ω ∧ ‖y‖ ≤ 10 * r := fun y hy => by
      refine ⟨hball hy, ?_⟩
      have h1 : ‖y - z‖ < κ * ‖z - w‖ := by rw [← dist_eq_norm]; exact hy
      have h2 : κ * ‖z - w‖ ≤ ‖z - w‖ := mul_le_of_le_one_left (norm_nonneg _) (by
        rw [hκ]; linarith)
      have := norm_le_insert' y z
      have h3 : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by
        have := norm_add_le (y - z) z; rwa [sub_add_cancel] at this
      linarith
    refine cone_estimate_local (CT := CT) (T0 := 2) (L := L) (CE := CE) hCT (by norm_num) hL0
      hCE hα₁0 hα₁1.le hᾱ0 hᾱ1.le hκ0 (by rw [hκ]; linarith) hR0 (by linarith)
      (fun y hy => (h.contDiffAt_tangentPhi τ (subset_closure (hmem y hy).1)).differentiableAt
        (by norm_num))
      (fun y hy => hTay δ e Ω V u h hδ2 hδs τ hτ hτe w (by linarith) hw0 y
        (subset_closure (hmem y hy).1) (by linarith [(hmem y hy).2]))
      (fun y hy => h.norm_fderiv_tangentPhi_sub_le hδ2 hδs hτ (subset_closure hz)
        (by linarith) (subset_closure (hmem y hy).1) (by linarith [(hmem y hy).2])) ?_
    intro y hy
    have hρ0 : 0 < κ * ‖z - w‖ := mul_pos hκ0 hR0
    have hsub : ball z (κ * ‖z - w‖) ⊆ closedBall 0 (pogRadius n k) := fun q hq => by
      rw [mem_closedBall, dist_zero_right]; linarith [(hmem q hq).2]
    exact hInt δ e Ω V u h hδ2 hδs z _ hρ0 hball hsub y hy z (mem_ball_self (by positivity))
  -- the fixed interior ball
  set z₀ : E := (k / 4) • e with hz₀
  have hz₀b := h.ball_z0_subset hδ2
  have hz₀n : ‖z₀‖ = k / 4 := by
    rw [hz₀, norm_smul, h.norm_e, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  -- pairs of face points
  have hpair : ∀ p ∈ frontier Ω, ∀ q ∈ frontier Ω, ‖p‖ ≤ 2 * r → ‖q‖ ≤ 2 * r →
      ∀ R : ℝ, 0 < R → R ≤ 2 * r → ‖p - q‖ ≤ 2 * R →
      ‖fderiv ℝ φ p - fderiv ℝ φ q‖ ≤ 6 * Cc * R ^ γ := by
    intro p hp q hq hpr hqr R hR0 hR2 hpq
    have hR1 : R ≤ 1 := by linarith
    set z : E := p + R • (z₀ - p) with hz
    have hzball : ball z (R * (k / 16)) ⊆ Ω :=
      ball_subset_of_convex h.isOpen h.convex hz₀b (frontier_subset_closure hp) hR0 hR1
    have hzΩ : z ∈ Ω := hzball (mem_ball_self (by positivity))
    have hz₀p : ‖z₀ - p‖ ≤ 1 := (norm_sub_le _ _).trans (by rw [hz₀n]; linarith)
    have hzp : ‖z - p‖ ≤ R := by
      rw [hz, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hR0]
      nlinarith
    have hzr : ‖z‖ ≤ 4 * r := by
      have h3 : ‖z‖ ≤ ‖z - p‖ + ‖p‖ := by
        have := norm_add_le (z - p) p; rwa [sub_add_cancel] at this
      linarith
    have hcone : ∀ w ∈ frontier Ω, ‖w‖ ≤ 2 * r → ‖z - w‖ ≤ 3 * R →
        ‖fderiv ℝ φ z - fderiv ℝ φ w‖ ≤ 3 * Cc * R ^ γ := by
      intro w hw hwr hzw
      have hball : ball z (κ * ‖z - w‖) ⊆ Ω := by
        refine (ball_subset_ball ?_).trans hzball
        calc κ * ‖z - w‖ ≤ κ * (3 * R) := mul_le_mul_of_nonneg_left hzw hκ0.le
          _ = R * (k / 16) := by rw [hκ]; ring
      have h1 := cone z w hzΩ hzr hw hwr hball
      have h2 : ‖z - w‖ ^ γ ≤ 3 * R ^ γ :=
        (Real.rpow_le_rpow (norm_nonneg _) hzw hγ0.le).trans
          (mul_rpow_le_mul_rpow_of_one_le (by norm_num) hR0.le hγ1.le)
      calc ‖fderiv ℝ φ z - fderiv ℝ φ w‖ ≤ Cc * ‖z - w‖ ^ γ := h1
        _ ≤ Cc * (3 * R ^ γ) := mul_le_mul_of_nonneg_left h2 hCc0
        _ = 3 * Cc * R ^ γ := by ring
    have e1 := hcone p hp hpr (by linarith)
    have e2 := hcone q hq hqr (by
      calc ‖z - q‖ = ‖(z - p) + (p - q)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖z - p‖ + ‖p - q‖ := norm_add_le _ _
        _ ≤ 3 * R := by linarith)
    calc ‖fderiv ℝ φ p - fderiv ℝ φ q‖ =
          ‖(fderiv ℝ φ z - fderiv ℝ φ q) - (fderiv ℝ φ z - fderiv ℝ φ p)‖ := by
          congr 1; abel
      _ ≤ ‖fderiv ℝ φ z - fderiv ℝ φ q‖ + ‖fderiv ℝ φ z - fderiv ℝ φ p‖ := norm_sub_le _ _
      _ ≤ 6 * Cc * R ^ γ := by linarith
  -- conclusion
  have hxbf : xb ∈ frontier Ω := h.mem_frontier_of_rhoDelta_eq_zero (by linarith) hxb0
  set R : ℝ := ‖x - xb‖ with hRdef
  have hRγ0 : 0 ≤ R ^ γ := Real.rpow_nonneg (norm_nonneg _) _
  rcases eq_or_lt_of_le (norm_nonneg (x - xb)) with h0 | hRpos
  · have : x = xb := sub_eq_zero.1 (norm_eq_zero.1 h0.symm)
    rw [this, sub_self, norm_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
  have hR2 : R ≤ 2 * r := (norm_sub_le _ _).trans (by linarith)
  have hxcl : x ∈ Ω ∪ frontier Ω := by rw [← closure_eq_self_union_frontier]; exact hx
  rcases hxcl with hxΩ | hxf
  · obtain ⟨x₀, hx₀, hd0, hdball, hdx, hmin⟩ := h.exists_nearest hxΩ
    have hdR : ‖x - x₀‖ ≤ R := by
      rw [← dist_eq_norm, hRdef, ← dist_eq_norm]; exact hmin xb hxbf
    have hx₀r : ‖x₀‖ ≤ 2 * r := by
      have h3 : ‖x₀‖ ≤ ‖x₀ - x‖ + ‖x‖ := by
        have := norm_add_le (x₀ - x) x; rwa [sub_add_cancel] at this
      rw [norm_sub_rev, ← dist_eq_norm] at h3
      linarith
    have h1 := cone x x₀ hxΩ (by linarith) hx₀ hx₀r
      ((ball_subset_ball (by
        rw [← dist_eq_norm]; exact mul_le_of_le_one_left dist_nonneg (by rw [hκ]; linarith))).trans
        hdball)
    have h1' : ‖x - x₀‖ ^ γ ≤ R ^ γ := Real.rpow_le_rpow (norm_nonneg _) hdR hγ0.le
    have hx₀xb : ‖x₀ - xb‖ ≤ 2 * R := by
      calc ‖x₀ - xb‖ = ‖(x - xb) - (x - x₀)‖ := by congr 1; abel
        _ ≤ ‖x - xb‖ + ‖x - x₀‖ := norm_sub_le _ _
        _ ≤ 2 * R := by linarith
    have h2 := hpair x₀ hx₀ xb hxbf hx₀r (by linarith) R hRpos hR2 hx₀xb
    calc ‖fderiv ℝ φ x - fderiv ℝ φ xb‖ =
          ‖(fderiv ℝ φ x - fderiv ℝ φ x₀) + (fderiv ℝ φ x₀ - fderiv ℝ φ xb)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ ‖fderiv ℝ φ x - fderiv ℝ φ x₀‖ + ‖fderiv ℝ φ x₀ - fderiv ℝ φ xb‖ := norm_add_le _ _
      _ ≤ Cc * R ^ γ + 6 * Cc * R ^ γ := by
          gcongr
          exact h1.trans (mul_le_mul_of_nonneg_left h1' hCc0)
      _ = 7 * Cc * R ^ γ := by ring
  · have h2 := hpair x hxf xb hxbf (by linarith) (by linarith) R hRpos hR2 (by linarith)
    calc ‖fderiv ℝ φ x - fderiv ℝ φ xb‖ ≤ 6 * Cc * R ^ γ := h2
      _ ≤ 7 * Cc * R ^ γ := by nlinarith [mul_nonneg hCc0 hRγ0]

end MongeAmpere.HalfDomainPogorelov

end
