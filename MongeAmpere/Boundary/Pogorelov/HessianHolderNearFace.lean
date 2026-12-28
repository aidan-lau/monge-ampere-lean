/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pogorelov.HessianHolderAtFace
import MongeAmpere.Boundary.Pogorelov.InteriorHessianHolder
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.InteriorLogDet
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.PathC2AlphaBound
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# [S] Prop. 6.1, Step 4: the `C^{2,α₀}` estimate near the face

`exists_hessian_holder_near_face`: there are `α₀ ∈ (0,1)`, `C` and `r > 0` depending only on
`n, k` such that for every half-domain setting with `δ ≤ min(1/2, deltaSmall n k)`,

  `‖D²u(x) - D²u(y)‖ ≤ C |x - y|^{α₀}`  for `x, y ∈ Ω̄ ∩ B̄_r`.

The proof is MA's assembly (`exists_continuityPath_C2Alpha_bound`, G1), localized: from the
boundary bound at face points (`exists_boundary_holder_hessian`, item 2) and the interior
Evans–Krylov estimate with the oscillation as the `C⁰` input (`interior_hessian_holder_osc`),
splitting according to `|x - y|` versus the distance from `x` to `∂Ω` (near `0` the nearest
boundary point is a face point).

## The exponent needed for Lemma 7.6

Lemma 7.6 uses a `C^{2,β}` bound of `w` near the face with `β = (1+α)/2`, where `α ∈ (0,1)` is the
arbitrary Hölder exponent of the data of [S] Thm 7.1. The `α₀` of this file depends on `n, k` only
and need not exceed `α`. The bootstrap to a Lipschitz bound for `D²u` near the face, hence to every
exponent `≤ 1`, is proved in `Pogorelov/HessianLipschitzNearFace.lean` (`exists_lipschitz_hessian`,
`exists_hessian_holder_bootstrap`), by the boundary Schauder estimate.
-/

public section

open Set Metric Filter Topology
open scoped InnerProductSpace

namespace MongeAmpere.HalfDomainPogorelov

open MongeAmpere

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Interior Evans–Krylov with the oscillation as input**: on a ball `B_r(z) ⊆ Ω ∩ B̄_{r₃}` on
which `osc D²u ≤ Θ`, `‖D²u(x) - D²u(y)‖ ≤ C Θ (|x - y|/r)^ᾱ` on `B_{r/2}(z)`. -/
theorem interior_hessian_holder_osc [NeZero n] {k : ℝ} (hk : 0 < k) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 ≤ C ∧
      ∀ (δ : ℝ) (e : E) (Ω V : Set E) (u : E → ℝ), HalfDomainSetting δ k e Ω V u →
        δ ≤ 1 / 2 → δ ≤ deltaSmall n k →
        ∀ (z : E) (r Θ : ℝ), 0 < r → ball z r ⊆ Ω → ball z r ⊆ closedBall 0 (pogRadius n k) →
        (∀ x ∈ ball z r, ∀ y ∈ ball z r, ‖hessian u x - hessian u y‖ ≤ Θ) →
        ∀ x ∈ ball z (r / 2), ∀ y ∈ ball z (r / 2),
          ‖hessian u x - hessian u y‖ ≤ C * Θ * (dist x y / r) ^ α := by
  obtain ⟨α, C, hα0, hα1, hC0, hE1⟩ := exists_interior_holder_logdet (n := n)
    (ellipConst_pos n hk) (ellipConst_le_hessBound n hk)
  refine ⟨α, C, hα0, hα1, hC0, ?_⟩
  intro δ e Ω V u h hδ2 hδs z r Θ hr hzΩ hzr hΘ x hx y hy
  have hmem : ∀ w ∈ ball z r, w ∈ closure Ω ∧ ‖w‖ ≤ pogRadius n k := fun w hw =>
    ⟨subset_closure (hzΩ hw), by
      have := hzr hw; rwa [mem_closedBall, dist_zero_right] at this⟩
  have hC4 : ContDiffOn ℝ 4 u (ball z r) :=
    h.contDiffOn.mono ((hzΩ.trans subset_closure).trans h.closure_subset)
  have hdet : ∀ w ∈ ball z r, (fderiv ℝ (gradient u) w).det = 1 := fun w hw =>
    h.det_eq w (hzΩ hw)
  have key := hE1 u z r Θ 0 0 hr le_rfl le_rfl hC4
    (fun w hw v => ⟨h.inner_hessian_ge hδ2 hδs (hmem w hw).1 (hmem w hw).2 v,
      h.inner_hessian_le_hessBound hδ2 hδs (hmem w hw).1 (hmem w hw).2 v⟩)
    (fun w hw w' hw' => by rw [hdet w hw, hdet w' hw']; simp)
    (fun w hw v => by
      have hev : (fun y => Real.log (fderiv ℝ (gradient u) y).det) =ᶠ[𝓝 w]
          fun y => ⟪(0 : E), y⟫_ℝ + 0 := by
        filter_upwards [isOpen_ball.mem_nhds hw] with y hy
        rw [hdet y hy]; simp
      rw [hessian_congr hev, hessian_affine]; simp)
    hΘ x hx y hy
  have : C * (Θ + r * 0 + r ^ 2 * 0) * (dist x y / r) ^ α = C * Θ * (dist x y / r) ^ α := by
    ring
  rw [this] at key
  exact key

/-- **Item 3: the `C^{2,α₀}` estimate on `Ω̄ ∩ B̄_r`**, with `α₀, C, r` depending only on
`n, k`. -/
theorem exists_hessian_holder_near_face [NeZero n] {k : ℝ} (hk : 0 < k) :
    ∃ α C r : ℝ, 0 < α ∧ α < 1 ∧ 0 ≤ C ∧ 0 < r ∧
      ∀ (δ : ℝ) (e : E) (Ω V : Set E) (u : E → ℝ), HalfDomainSetting δ k e Ω V u →
        δ ≤ 1 / 2 → δ ≤ deltaSmall n k →
        ∀ x ∈ closure Ω, ‖x‖ ≤ r → ∀ y ∈ closure Ω, ‖y‖ ≤ r →
          ‖hessian u x - hessian u y‖ ≤ C * ‖x - y‖ ^ α := by
  obtain ⟨γ, CB, rB, hγ0, hγ1, hCB, hrB, hrBP, hB⟩ := exists_boundary_holder_hessian (n := n) hk
  obtain ⟨ᾱ, CE, hᾱ0, hᾱ1, hCE, hInt⟩ := interior_hessian_holder_osc (n := n) hk
  have hpr := pogRadius_pos n hk
  set α : ℝ := min γ ᾱ with hα
  have hα0 : 0 < α := lt_min hγ0 hᾱ0
  have hα1 : α < 1 := (min_le_left _ _).trans_lt hγ1
  have hαγ : α ≤ γ := min_le_left _ _
  have hαᾱ : α ≤ ᾱ := min_le_right _ _
  set r : ℝ := rB / 4 with hr
  have hr0 : 0 < r := by positivity
  set Kf : ℝ := 9 * CB + 4 * CE * CB with hKf
  refine ⟨α, Kf, r, hα0, hα1, by positivity, hr0, ?_⟩
  intro δ e Ω V u h hδ2 hδs x hx hxr y hy hyr
  have hk1 := h.k_le_one
  have hPk : pogRadius n k ≤ k / 2 := pogRadius_le hk hk1
  have hrB1 : rB ≤ 1 / 32 := by linarith
  -- the face bound with exponent `α`
  have hB' : ∀ xb ∈ frontier Ω, ‖xb‖ ≤ rB → ∀ p ∈ closure Ω, ‖p‖ ≤ rB →
      ‖hessian u p - hessian u xb‖ ≤ CB * ‖p - xb‖ ^ α := by
    intro xb hxb hxbr p hp hpr
    have hxb0 := h.rhoDelta_eq_zero_of_frontier hxb (by linarith)
    refine (hB δ e Ω V u h hδ2 hδs xb hxbr hxb0 p hp hpr).trans
      (mul_le_mul_of_nonneg_left ?_ hCB)
    exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _)
      ((norm_sub_le _ _).trans (by linarith)) hα0.le hαγ
  set R : ℝ := ‖x - y‖ with hR
  have hRα0 : 0 ≤ R ^ α := Real.rpow_nonneg (norm_nonneg _) _
  have hKf1 : CB ≤ Kf := by
    have : 0 ≤ CE * CB := mul_nonneg hCE hCB
    rw [hKf]; linarith
  have hxcl : x ∈ Ω ∪ frontier Ω := by rw [← closure_eq_self_union_frontier]; exact hx
  rcases hxcl with hxΩ | hxf
  swap
  · have := hB' x hxf (by linarith) y hy (by linarith)
    rw [norm_sub_rev, norm_sub_rev y x] at this
    exact this.trans (mul_le_mul_of_nonneg_right hKf1 hRα0)
  obtain ⟨x₀, hx₀, hd0, hdball, hdx, -⟩ := h.exists_nearest hxΩ
  set dd : ℝ := dist x x₀ with hdd
  have hx₀r : ‖x₀‖ ≤ rB / 2 := by
    have h3 : ‖x₀‖ ≤ ‖x₀ - x‖ + ‖x‖ := by
      have := norm_add_le (x₀ - x) x; rwa [sub_add_cancel] at this
    rw [norm_sub_rev, ← dist_eq_norm] at h3
    linarith
  have hx₀c : x₀ ∈ closure Ω := frontier_subset_closure hx₀
  rcases lt_or_ge R (dd / 4) with hsmall | hlarge
  · -- interior case
    have hbr : ∀ q ∈ ball x dd, ‖q‖ ≤ rB / 2 := fun q hq => by
      have h1 : ‖q - x‖ < dd := by rw [← dist_eq_norm]; exact hq
      have h3 : ‖q‖ ≤ ‖q - x‖ + ‖x‖ := by
        have := norm_add_le (q - x) x; rwa [sub_add_cancel] at this
      linarith
    have hsub : ball x dd ⊆ closedBall 0 (pogRadius n k) := fun q hq => by
      rw [mem_closedBall, dist_zero_right]; linarith [hbr q hq]
    have hΘ : ∀ p ∈ ball x dd, ∀ q ∈ ball x dd,
        ‖hessian u p - hessian u q‖ ≤ 4 * CB * dd ^ α := by
      have hone : ∀ p ∈ ball x dd, ‖hessian u p - hessian u x₀‖ ≤ 2 * CB * dd ^ α := by
        intro p hp
        have h1 : ‖p - x‖ < dd := by rw [← dist_eq_norm]; exact hp
        have h2 : ‖p - x₀‖ ≤ 2 * dd := by
          calc ‖p - x₀‖ = ‖(p - x) + (x - x₀)‖ := by rw [sub_add_sub_cancel]
            _ ≤ ‖p - x‖ + ‖x - x₀‖ := norm_add_le _ _
            _ ≤ 2 * dd := by
                have : ‖x - x₀‖ = dd := by rw [hdd, dist_eq_norm]
                linarith
        have e1 : ‖p - x₀‖ ^ α ≤ 2 * dd ^ α :=
          (Real.rpow_le_rpow (norm_nonneg _) h2 hα0.le).trans
            (mul_rpow_le_mul_rpow_of_one_le (by norm_num) hd0.le hα1.le)
        calc ‖hessian u p - hessian u x₀‖ ≤ CB * ‖p - x₀‖ ^ α :=
              hB' x₀ hx₀ (by linarith) p (subset_closure (hdball hp)) (by linarith [hbr p hp])
          _ ≤ CB * (2 * dd ^ α) := mul_le_mul_of_nonneg_left e1 hCB
          _ = 2 * CB * dd ^ α := by ring
      intro p hp q hq
      have := norm_sub_le (hessian u p - hessian u x₀) (hessian u q - hessian u x₀)
      rw [sub_sub_sub_cancel_right] at this
      linarith [hone p hp, hone q hq]
    have hE := hInt δ e Ω V u h hδ2 hδs x dd _ hd0 hdball hsub hΘ x (mem_ball_self (by linarith))
      y (by rw [mem_ball, dist_comm, dist_eq_norm, ← hR]; linarith)
    have hq0 : 0 ≤ R / dd := by positivity
    have hq1 : R / dd ≤ 1 := by rw [div_le_one hd0]; linarith
    have f1 : (dist x y / dd) ^ ᾱ ≤ (R / dd) ^ α := by
      rw [dist_eq_norm, ← hR]
      exact Real.rpow_le_rpow_of_exponent_ge' hq0 hq1 hα0.le hαᾱ
    have f3 : dd ^ α * (R / dd) ^ α = R ^ α := by
      rw [← Real.mul_rpow hd0.le hq0, mul_div_cancel₀ _ hd0.ne']
    have hdα : 0 ≤ dd ^ α := Real.rpow_nonneg hd0.le _
    calc ‖hessian u x - hessian u y‖ ≤ CE * (4 * CB * dd ^ α) * (dist x y / dd) ^ ᾱ := hE
      _ ≤ CE * (4 * CB * dd ^ α) * (R / dd) ^ α :=
          mul_le_mul_of_nonneg_left f1 (by positivity)
      _ = 4 * CE * CB * R ^ α := by rw [← f3]; ring
      _ ≤ Kf * R ^ α := by
          refine mul_le_mul_of_nonneg_right ?_ hRα0
          rw [hKf]; linarith [mul_nonneg hCE hCB]
  · -- far case: through the face point `x₀`
    have hR0 : 0 ≤ R := norm_nonneg _
    have hxx₀ : ‖x - x₀‖ ≤ 4 * R := by
      have : ‖x - x₀‖ = dd := by rw [hdd, dist_eq_norm]
      linarith
    have hyx₀ : ‖y - x₀‖ ≤ 5 * R := by
      calc ‖y - x₀‖ = ‖(x - x₀) - (x - y)‖ := by congr 1; abel
        _ ≤ ‖x - x₀‖ + ‖x - y‖ := norm_sub_le _ _
        _ ≤ 5 * R := by rw [← hR]; linarith
    have e1 : ‖x - x₀‖ ^ α ≤ 4 * R ^ α :=
      (Real.rpow_le_rpow (norm_nonneg _) hxx₀ hα0.le).trans
        (mul_rpow_le_mul_rpow_of_one_le (by norm_num) hR0 hα1.le)
    have e2 : ‖y - x₀‖ ^ α ≤ 5 * R ^ α :=
      (Real.rpow_le_rpow (norm_nonneg _) hyx₀ hα0.le).trans
        (mul_rpow_le_mul_rpow_of_one_le (by norm_num) hR0 hα1.le)
    have h1 := hB' x₀ hx₀ (by linarith) x hx (by linarith)
    have h2 := hB' x₀ hx₀ (by linarith) y hy (by linarith)
    have h3 : ‖hessian u x - hessian u y‖ ≤
        ‖hessian u x - hessian u x₀‖ + ‖hessian u y - hessian u x₀‖ := by
      have := norm_sub_le (hessian u x - hessian u x₀) (hessian u y - hessian u x₀)
      rwa [sub_sub_sub_cancel_right] at this
    have h4 := mul_le_mul_of_nonneg_left e1 hCB
    have h5 := mul_le_mul_of_nonneg_left e2 hCB
    have h6 : 0 ≤ 4 * CE * CB * R ^ α := by positivity
    have h7 : Kf * R ^ α = CB * (4 * R ^ α) + CB * (5 * R ^ α) + 4 * CE * CB * R ^ α := by
      rw [hKf]; ring
    rw [h7]
    linarith

end MongeAmpere.HalfDomainPogorelov

end
