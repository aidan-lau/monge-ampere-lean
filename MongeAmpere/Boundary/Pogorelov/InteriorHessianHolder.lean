/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pogorelov.HessianBoundNearFace
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.InteriorLogDet
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# [S] Prop. 6.1, Step 4 (interior part): Evans–Krylov at the scale of the distance

Source: O. Savin, JAMS 2013 (arXiv 1101.5436), §6, proof of Prop. 6.1, Step 4: "The
Monge–Ampère equation is uniformly elliptic in `{u < k²/8}` and by Evans–Krylov theorem and
Schauder estimates we obtain the desired `C^{3,1}` bound."

By Step 3 (`Boundary/Pogorelov/HessianBoundNearFace.lean`) `λ Id ≤ D²u ≤ C₃ Id` on `Ω̄ ∩ B̄_{r₃}`
with `λ, C₃, r₃` depending only on `n, k`. MA's interior Evans–Krylov estimate with right-hand side
(`exists_interior_holder_logdet`, E1 of its global `C^{2,α}` estimate; here `log det D²u = 0`)
gives, on every ball `B_r(z) ⊆ Ω ∩ B̄_{r₃}`,

  `‖D²u(x) - D²u(y)‖ ≤ C (|x - y| / r)^ᾱ`  for `x, y ∈ B_{r/2}(z)`,

with `ᾱ ∈ (0, 1)` and `C` depending only on `n, k` (`exists_interior_hessian_holder`). This is
the interior half of Step 4. The boundary half is in `Pogorelov/HessianHolderAtFace.lean` (the
pointwise boundary Hölder bound), `Pogorelov/HessianHolderNearFace.lean` (the assembly) and
`Pogorelov/HessianLipschitzNearFace.lean` (the Schauder bootstrap).
-/

public section

open Set Metric Filter Topology
open scoped InnerProductSpace

namespace MongeAmpere.HalfDomainPogorelov

open MongeAmpere

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

theorem ellipConst_le_hessBound (n : ℕ) {k : ℝ} (hk : 0 < k) : ellipConst n k ≤ hessBound n k := by
  have h4 : 4 ≤ hessConst n k := by
    unfold hessConst; have := le_max_left 2 (normalConst n k); linarith
  have hK : 1 ≤ hessBound n k := by linarith [hessConst_le_hessBound n hk]
  have h1 : ellipConst n k ≤ 1 := by
    unfold ellipConst
    have : 1 ≤ 2 ^ n * hessBound n k ^ (n - 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hK)
    rw [div_le_one (by positivity)]; exact this
  linarith

/-- **Step 4, interior part**: the Evans–Krylov estimate on balls `B_r(z) ⊆ Ω ∩ B̄_{r₃}`, with
`ᾱ, C` depending only on `n, k`. -/
theorem exists_interior_hessian_holder [NeZero n] {k : ℝ} (hk : 0 < k) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 ≤ C ∧
      ∀ (δ : ℝ) (e : E) (Ω V : Set E) (u : E → ℝ), HalfDomainSetting δ k e Ω V u →
        δ ≤ 1 / 2 → δ ≤ deltaSmall n k →
        ∀ (z : E) (r : ℝ), 0 < r → ball z r ⊆ Ω → ball z r ⊆ closedBall 0 (pogRadius n k) →
        ∀ x ∈ ball z (r / 2), ∀ y ∈ ball z (r / 2),
          ‖hessian u x - hessian u y‖ ≤ C * (dist x y / r) ^ α := by
  obtain ⟨α, C, hα0, hα1, hC0, hE1⟩ := exists_interior_holder_logdet (n := n)
    (ellipConst_pos n hk) (ellipConst_le_hessBound n hk)
  have hK := hessBound_pos n hk
  refine ⟨α, C * (2 * hessBound n k), hα0, hα1, by positivity, ?_⟩
  intro δ e Ω V u h hδ2 hδs z r hr hzΩ hzr x hx y hy
  have hmem : ∀ w ∈ ball z r, w ∈ closure Ω ∧ ‖w‖ ≤ pogRadius n k := fun w hw =>
    ⟨subset_closure (hzΩ hw), by
      have := hzr hw; rwa [mem_closedBall, dist_zero_right] at this⟩
  have hC4 : ContDiffOn ℝ 4 u (ball z r) :=
    h.contDiffOn.mono ((hzΩ.trans subset_closure).trans h.closure_subset)
  have hdet : ∀ w ∈ ball z r, (fderiv ℝ (gradient u) w).det = 1 := fun w hw =>
    h.det_eq w (hzΩ hw)
  have key := hE1 u z r (2 * hessBound n k) 0 0 hr le_rfl le_rfl hC4
    (fun w hw v => ⟨h.inner_hessian_ge hδ2 hδs (hmem w hw).1 (hmem w hw).2 v,
      h.inner_hessian_le_hessBound hδ2 hδs (hmem w hw).1 (hmem w hw).2 v⟩)
    (fun w hw w' hw' => by rw [hdet w hw, hdet w' hw']; simp)
    (fun w hw v => by
      have hev : (fun y => Real.log (fderiv ℝ (gradient u) y).det) =ᶠ[𝓝 w]
          fun y => ⟪(0 : E), y⟫_ℝ + 0 := by
        filter_upwards [isOpen_ball.mem_nhds hw] with y hy
        rw [hdet y hy]; simp
      rw [hessian_congr hev, hessian_affine]; simp)
    (fun w hw w' hw' => by
      calc ‖fderiv ℝ (gradient u) w - fderiv ℝ (gradient u) w'‖
          ≤ ‖fderiv ℝ (gradient u) w‖ + ‖fderiv ℝ (gradient u) w'‖ := norm_sub_le _ _
        _ ≤ hessBound n k + hessBound n k := add_le_add
            (h.norm_hessian_le hδ2 hδs (hmem w hw).1 (hmem w hw).2)
            (h.norm_hessian_le hδ2 hδs (hmem w' hw').1 (hmem w' hw').2)
        _ = 2 * hessBound n k := by ring)
    x hx y hy
  have : C * (2 * hessBound n k + r * 0 + r ^ 2 * 0) * (dist x y / r) ^ α =
      C * (2 * hessBound n k) * (dist x y / r) ^ α := by ring
  rw [this] at key
  exact key

end MongeAmpere.HalfDomainPogorelov

end
