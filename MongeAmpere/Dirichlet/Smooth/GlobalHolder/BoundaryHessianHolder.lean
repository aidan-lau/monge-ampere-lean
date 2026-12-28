/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorW2p.IsSmoothUniformlyConvexDomain
public import MongeAmpere.Basic.Hessian
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Module.Determinant
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.TangentialData
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.BoundaryGradientHolder
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.BoundaryAuxiliary
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.InteriorLogDet
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.NormalEntry
import MongeAmpere.ModelSolution.ConcaveLogDetExtension
import MongeAmpere.Elliptic.EvansKrylov.Directions
import MongeAmpere.Dirichlet.Smooth.Estimate.TangentField

/-!
# Boundary pointwise Hölder estimate for `D²w`

Steps B2 and B5 of the global `C^{2,α}` estimate along the continuity path.

* `interior_holder_of_bounds`: E1 (`exists_interior_holder_logdet`) for a function with
  `μ ≤ D²w ≤ K` on `closure U`, `log det D²w` `H`-Lipschitz on `closure U` and
  `D²(log det D²w) ≥ -H₂` in `U`, on balls `B_r(z) ⊆ U` with `r ≤ 1`;
* `exists_boundary_pointwise_holder` (**B5**): along the continuity path,
  `‖D²w(x) - D²w(x̄)‖ ≤ C |x - x̄|^α` for `x̄ ∈ ∂U`, `x ∈ closure U`, with `α, C` independent of
  `t` and `w`. Proof: the tangential functions `tangFn ρ g w e` (`exists_tangential_data`) have
  Hölder gradients at the boundary (`exists_boundary_holder_of_taylor`), which controls
  `(D²w(x) - D²w(x̄)) τ` for `τ ⊥ ∇ρ(x̄)` (`tangentField_of_inner_eq_zero`); the remaining
  normal–normal entry is controlled by the equation (B4, `mul_abs_inner_le_of_ellipticity`, for
  `concaveLogDetExt θ`) and `norm_sub_rankOne_le`.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace RealInnerProductSpace ContDiff

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- E1 under global bounds, on balls of radius `r ≤ 1` inside `U`. -/
theorem interior_holder_of_bounds {U O : Set E} {w : E → ℝ} {μ K H H₂ α C : ℝ}
    (hUO : U ⊆ O) (hw : ContDiffOn ℝ 4 w O) (hH : 0 ≤ H) (hH₂ : 0 ≤ H₂) (hC : 0 ≤ C)
    (hE1 : ∀ (w : E → ℝ) (z : E) (r Θ H₁ H₂ : ℝ), 0 < r → 0 ≤ H₁ → 0 ≤ H₂ →
        ContDiffOn ℝ 4 w (ball z r) →
        (∀ x ∈ ball z r, ∀ v : E, μ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient w) x v, v⟫ ∧
          ⟪fderiv ℝ (gradient w) x v, v⟫ ≤ K * ‖v‖ ^ 2) →
        (∀ x ∈ ball z r, ∀ y ∈ ball z r,
          |Real.log (fderiv ℝ (gradient w) x).det - Real.log (fderiv ℝ (gradient w) y).det| ≤
            H₁ * dist x y) →
        (∀ x ∈ ball z r, ∀ e : E, -(H₂ * ‖e‖ ^ 2) ≤
          ⟪hessian (fun y => Real.log (fderiv ℝ (gradient w) y).det) x e, e⟫) →
        (∀ x ∈ ball z r, ∀ y ∈ ball z r,
          ‖fderiv ℝ (gradient w) x - fderiv ℝ (gradient w) y‖ ≤ Θ) →
        ∀ x ∈ ball z (r / 2), ∀ y ∈ ball z (r / 2),
          ‖fderiv ℝ (gradient w) x - fderiv ℝ (gradient w) y‖ ≤
            C * (Θ + r * H₁ + r ^ 2 * H₂) * (dist x y / r) ^ α)
    (hq : ∀ x ∈ closure U, ∀ v : E,
      μ * ‖v‖ ^ 2 ≤ ⟪hessian w x v, v⟫ ∧ ⟪hessian w x v, v⟫ ≤ K * ‖v‖ ^ 2)
    (hlip : ∀ x ∈ closure U, ∀ y ∈ closure U,
      |Real.log (hessian w x).det - Real.log (hessian w y).det| ≤ H * ‖x - y‖)
    (hH2 : ∀ x ∈ U, ∀ v : E, -(H₂ * ‖v‖ ^ 2) ≤
      ⟪hessian (fun y => Real.log (fderiv ℝ (gradient w) y).det) x v, v⟫)
    {z : E} {r Θ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hball : ball z r ⊆ U)
    (hΘ : ∀ x ∈ ball z r, ∀ y ∈ ball z r, ‖hessian w x - hessian w y‖ ≤ Θ) :
    ∀ x ∈ ball z (r / 2), ∀ y ∈ ball z (r / 2),
      ‖hessian w x - hessian w y‖ ≤ C * (Θ + r * (H + H₂)) * (dist x y / r) ^ α := by
  intro x hx y hy
  have hxb : x ∈ ball z r := ball_subset_ball (by linarith) hx
  have hΘ0 : 0 ≤ Θ := (norm_nonneg _).trans (hΘ x hxb x hxb)
  have h := hE1 w z r Θ H H₂ hr hH hH₂ (hw.mono (hball.trans hUO))
    (fun x hx => hq x (subset_closure (hball hx)))
    (fun x hx y hy => by
      rw [dist_eq_norm]; exact hlip x (subset_closure (hball hx)) y (subset_closure (hball hy)))
    (fun x hx => hH2 x (hball hx)) hΘ x hx y hy
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC)
    (Real.rpow_nonneg (by positivity) _))
  have : r ^ 2 * H₂ ≤ r * H₂ := by
    refine mul_le_mul_of_nonneg_right ?_ hH₂
    rw [sq]; exact mul_le_of_le_one_left hr.le hr1
  linarith

/-- **B5: boundary pointwise Hölder estimate along the continuity path.** -/
theorem exists_boundary_pointwise_holder [NeZero n] {U : Set E}
    (hU : MongeAmpere.IsSmoothUniformlyConvexDomain U) {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    {S : Set E} (hS : IsOpen S) (hUS : closure U ⊆ S) {d : E → ℝ} (hd : ContDiffOn ℝ ∞ d S)
    {Λ Λ₁ Λ₂ : ℝ} (hΛ₁ : 0 < Λ₁)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closure U,
      Λ₁ ≤ (1 - t) * d x + t * Λ ∧ (1 - t) * d x + t * Λ ≤ Λ₂) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ (O : Set E) (w : E → ℝ),
      IsOpen O → closure U ⊆ O → ContDiffOn ℝ 4 w O → ConvexOn ℝ (closure U) w →
      (∀ x ∈ U, (fderiv ℝ (gradient w) x).det = (1 - t) * d x + t * Λ) →
      (∀ x ∈ frontier U, w x = g x) →
      ∀ xb ∈ frontier U, ∀ x ∈ closure U,
        ‖fderiv ℝ (gradient w) x - fderiv ℝ (gradient w) xb‖ ≤ C * ‖x - xb‖ ^ α := by
  have hUo : IsOpen U := hU.1
  have hUb : Bornology.IsBounded U := hU.2.2.1
  have hUc : Convex ℝ U := hU.2.2.2.1
  have hne : U.Nonempty := hU.2.1
  obtain ⟨ρ, μ, K, c, H, H₂, T0, L, C₀, CT, α₁, hμ, hμK, hc, hH, hH₂, hT0, hL, hC₀, hCT,
    hα₁0, hα₁1, hcg, hdata⟩ := exists_tangential_data hU hg hS hUS hd hΛ₁ hf
  obtain ⟨ᾱ, CE0, hᾱ0, hᾱ1, hCE0, hE1⟩ := exists_interior_holder_logdet (n := n) hμ hμK
  have hK0 : 0 < K := hμ.trans_le hμK
  set CE : ℝ := CE0 * (2 * K + (H + H₂)) with hCE
  have hCE0' : 0 ≤ CE := by positivity
  obtain ⟨Ch, hCh0, hCh⟩ := exists_boundary_holder_of_taylor hUo hUb hUc hne hCT hT0 hL hCE0'
    hC₀ hα₁0 hα₁1.le hᾱ0 hᾱ1.le
  set γ : ℝ := α₁ / 2 * ᾱ with hγ
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ < 1 := by
    rw [hγ]
    calc α₁ / 2 * ᾱ < 1 * 1 := mul_lt_mul (by linarith) hᾱ1.le hᾱ0 zero_le_one
      _ = 1 := by ring
  -- the concave extension of `log det`
  set θ : ℝ := min μ (min K⁻¹ 1) with hθ
  have hθ0 : 0 < θ := lt_min hμ (lt_min (inv_pos.2 hK0) one_pos)
  have hθ1 : θ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hθμ : θ ≤ μ := min_le_left _ _
  have hθK : K ≤ θ⁻¹ := by
    have : θ ≤ K⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_inv_comm₀ hK0 hθ0]; exact this
  obtain ⟨-, hell, hlog⟩ := concaveLogDetExt_concaveOn_and_elliptic (n := n) hθ0 hθ1
  have hc2 : 0 < c ^ 2 := by positivity
  set Eε : ℝ := (Ch + L) / c ^ 2 with hEε
  have hEε0 : 0 ≤ Eε := by positivity
  set A : ℝ := 2 * Eε + θ⁻¹ * H + θ⁻¹ * (n * θ⁻¹) * (2 * Eε) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨γ, A + 2 * K / 1 ^ γ, hγ0, hγ1, by positivity, ?_⟩
  intro t ht O w hO hUO hw hwc hdet hwg xb hxb x hx
  obtain ⟨hHq, hloglip, hlogH2, htang⟩ := hdata t ht O w hO hUO hw hwc hdet hwg
  have hUO' : U ⊆ O := subset_closure.trans hUO
  have hxbc : xb ∈ closure U := frontier_subset_closure hxb
  have hw2 : ∀ y ∈ closure U, ContDiffAt ℝ 2 w y := fun y hy =>
    (hw.of_le (by norm_num)).contDiffAt (hO.mem_nhds (hUO hy))
  -- interior Hölder bound with `Θ = 2 K`
  have hI : ∀ (z : E) (r : ℝ), 0 < r → r ≤ 1 → ball z r ⊆ U → ∀ x ∈ ball z (r / 2),
      ∀ y ∈ ball z (r / 2), ‖hessian w x - hessian w y‖ ≤ CE * (dist x y / r) ^ ᾱ := by
    intro z r hr hr1 hball x hx y hy
    have h := interior_holder_of_bounds hUO' hw hH hH₂ hCE0 hE1 (fun x hx => (hHq x hx).2)
      hloglip hlogH2 hr hr1 hball (Θ := 2 * K) (fun x hx y hy => by
        have := norm_sub_le (hessian w x) (hessian w y)
        linarith [(hHq x (subset_closure (hball hx))).1, (hHq y (subset_closure (hball hy))).1])
      x hx y hy
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _))
    rw [hCE]
    refine mul_le_mul_of_nonneg_left ?_ hCE0
    have : r * (H + H₂) ≤ H + H₂ := mul_le_of_le_one_left (by positivity) hr1
    linarith
  -- the boundary normal
  set N : E := gradient ρ xb with hN
  have hNc : c ≤ ‖N‖ := hcg xb hxb
  have hN0 : 0 < ‖N‖ := hc.trans_le hNc
  set ν : E := ‖N‖⁻¹ • N with hν
  have hν1 : ‖ν‖ = 1 := by
    rw [hν, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hN0.ne']
  set R : ℝ := ‖x - xb‖ with hR
  set M : E →L[ℝ] E := hessian w x - hessian w xb with hM
  -- tangential entries
  set ε : ℝ := (Ch * R ^ γ + L * R) / c ^ 2 with hε
  have hε0 : 0 ≤ ε := by positivity
  have htan : ∀ v u : E, ⟪ν, u⟫ = 0 → |⟪M v, u⟫| ≤ ε * ‖v‖ * ‖u‖ := by
    intro v u hu
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    have hun : 0 < ‖u‖ := norm_pos_iff.2 hu0
    set e : E := ‖u‖⁻¹ • u with he
    have he1 : ‖e‖ ≤ 1 := by
      rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hun.ne']
    have heN : ⟪e, N⟫ = 0 := by
      have : ⟪ν, u⟫ = ‖N‖⁻¹ * ⟪N, u⟫ := by rw [hν, real_inner_smul_left]
      rw [this] at hu
      have hNu : ⟪N, u⟫ = 0 := by
        rcases mul_eq_zero.1 hu with h | h
        · exact absurd h (inv_ne_zero hN0.ne')
        · exact h
      rw [he, real_inner_smul_left, real_inner_comm, hNu, mul_zero]
    obtain ⟨hgd, hosc, hconv, htay⟩ := htang e he1
    have hφ := hCh (tangFn ρ g w e) (hessian w) (fun y hy => (hgd y hy).1) htay hosc hI
      (fun y hy => (hgd y hy).2) xb hxb x hx
    have hcv := hconv x hx xb hxbc v
    rw [tangentField_of_inner_eq_zero ρ heN, real_inner_smul_right, abs_mul,
      abs_of_nonneg (sq_nonneg _)] at hcv
    have h1 : ‖N‖ ^ 2 * |⟪M v, e⟫| ≤ (Ch * R ^ γ + L * R) * ‖v‖ :=
      hcv.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    have h2 : c ^ 2 * |⟪M v, e⟫| ≤ (Ch * R ^ γ + L * R) * ‖v‖ :=
      le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le hNc 2) (abs_nonneg _)) h1
    have h3 : |⟪M v, e⟫| ≤ ε * ‖v‖ := by
      rw [hε, div_mul_eq_mul_div, le_div_iff₀ hc2]; linarith
    have hue : u = ‖u‖ • e := by
      rw [he, smul_smul, mul_inv_cancel₀ hun.ne', one_smul]
    calc |⟪M v, u⟫| = ‖u‖ * |⟪M v, e⟫| := by
          conv_lhs => rw [hue]
          rw [real_inner_smul_right, abs_mul, abs_of_pos hun]
      _ ≤ ‖u‖ * (ε * ‖v‖) := mul_le_mul_of_nonneg_left h3 hun.le
      _ = ε * ‖v‖ * ‖u‖ := by ring
  have hxO : x ∈ O := hUO hx
  have hSAx : IsSelfAdjoint (hessian w x) := isSelfAdjoint_hessian (hw2 x hx)
  have hSAb : IsSelfAdjoint (hessian w xb) := isSelfAdjoint_hessian (hw2 xb hxbc)
  have hS := norm_sub_rankOne_le (MongeAmpere.isSA_sub hSAx hSAb) hν1 hε0 htan
  -- the normal–normal entry (B4)
  have hFx : ∀ y ∈ closure U, concaveLogDetExt θ (hessian w y) = Real.log (hessian w y).det :=
    fun y hy => hlog _ ⟨isSelfAdjoint_hessian (hw2 y hy), fun v => ⟨
      (mul_le_mul_of_nonneg_right hθμ (sq_nonneg _)).trans ((hHq y hy).2 v).1,
      ((hHq y hy).2 v).2.trans (mul_le_mul_of_nonneg_right hθK (sq_nonneg _))⟩⟩
  have hB4 := mul_abs_inner_le_of_ellipticity (lam := θ) (Lam := n * θ⁻¹) hθ0.le (by positivity)
    hell hSAx hSAb hν1
  rw [hFx x hx, hFx xb hxbc] at hB4
  have hlx := hloglip x hx xb hxbc
  set m : ℝ := ⟪M ν, ν⟫ with hm
  have hm' : θ * |m| ≤ H * R + n * θ⁻¹ * (2 * ε) := by
    have := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ n * θ⁻¹)
    linarith
  have hmb : |m| ≤ θ⁻¹ * (H * R + n * θ⁻¹ * (2 * ε)) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hθ0, mul_comm]; exact hm'
  have hMb : ‖M‖ ≤ 2 * ε + θ⁻¹ * (H * R + n * θ⁻¹ * (2 * ε)) := by
    have h1 : M = (M - m • MongeAmpere.rankOneSymm ν) + m • MongeAmpere.rankOneSymm ν := by abel
    have h2 : ‖m • MongeAmpere.rankOneSymm ν‖ = |m| := by
      rw [norm_smul, norm_rankOne_eq_one hν1, mul_one, Real.norm_eq_abs]
    calc ‖M‖ = ‖(M - m • MongeAmpere.rankOneSymm ν) + m • MongeAmpere.rankOneSymm ν‖ := by rw [← h1]
      _ ≤ ‖M - m • MongeAmpere.rankOneSymm ν‖ + ‖m • MongeAmpere.rankOneSymm ν‖ := norm_add_le _ _
      _ ≤ 2 * ε + θ⁻¹ * (H * R + n * θ⁻¹ * (2 * ε)) := by rw [h2]; linarith
  -- conclusion
  have hglob : ‖M‖ ≤ 2 * K := by
    have := norm_sub_le (hessian w x) (hessian w xb)
    linarith [(hHq x hx).1, (hHq xb hxbc).1]
  refine le_mul_rpow_of_small (norm_nonneg _) one_pos le_rfl hγ0.le le_rfl hA0 (by positivity)
    ?_ hglob
  intro hR1
  have hRγ : R ≤ R ^ γ := by
    have := Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hR1 hγ0.le hγ1.le
    rwa [Real.rpow_one] at this
  have hεb : ε ≤ Eε * R ^ γ := by
    rw [hε, hEε, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hc2.le
    have := mul_le_mul_of_nonneg_left hRγ hL
    linarith
  have hθi : 0 ≤ θ⁻¹ := inv_nonneg.2 hθ0.le
  have hRγ0 : 0 ≤ R ^ γ := Real.rpow_nonneg (norm_nonneg _) _
  calc ‖M‖ ≤ 2 * ε + θ⁻¹ * (H * R + n * θ⁻¹ * (2 * ε)) := hMb
    _ ≤ 2 * (Eε * R ^ γ) + θ⁻¹ * (H * R ^ γ + n * θ⁻¹ * (2 * (Eε * R ^ γ))) := by
        gcongr
    _ = A * R ^ γ := by rw [hA]; ring

end MongeAmpere

end
