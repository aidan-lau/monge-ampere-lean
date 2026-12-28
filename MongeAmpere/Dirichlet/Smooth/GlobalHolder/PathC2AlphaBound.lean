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
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.BoundaryHessianHolder
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.TangentialData
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.BoundaryAuxiliary
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.InteriorLogDet
import MongeAmpere.Dirichlet.Smooth.Estimate.GradientBound

/-!
# Global `C^{2,α}` bound along the continuity path

Step G1 of the global `C^{2,α}` estimate along the continuity path.

`exists_continuityPath_C2Alpha_bound`: there are `α ∈ (0, 1)` and `K` such that every convex
`C⁴` solution `w` of `det D²w = f_t` in `U`, `w = g` on `∂U` (`t ∈ [0, 1]`) satisfies
`|w| + |∇w| ≤ K`, `‖D²w‖ ≤ K` and `‖D²w(x) - D²w(y)‖ ≤ K |x - y|^α` on `closure U`.

Proof: for `x ∈ U` with nearest boundary point `x₀`, `d = |x - x₀|`, `ρ = min d 1`: if
`|x - y| < ρ / 2`, E1 on `B_ρ(x)` with `osc_{B_ρ(x)} D²w ≤ (4 C_B + 2K) ρ^α` (B5 at `x₀`);
otherwise B5 at `x₀` twice (or the bound `2K` when `d > 1`). Boundary points: B5 directly.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace RealInnerProductSpace ContDiff

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- `(c r)^α ≤ c r^α` for `c ≥ 1`, `0 ≤ α ≤ 1`, `r ≥ 0`. -/
theorem mul_rpow_le_mul_rpow_of_one_le {c r α : ℝ} (hc : 1 ≤ c) (hr : 0 ≤ r) (hα1 : α ≤ 1) :
    (c * r) ^ α ≤ c * r ^ α := by
  rw [Real.mul_rpow (by linarith) hr]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr _)
  have := Real.rpow_le_rpow_of_exponent_le hc hα1
  rwa [Real.rpow_one] at this

/-- **G1: global `C^{2,α}` bound along the continuity path.** -/
theorem exists_continuityPath_C2Alpha_bound [NeZero n] {U : Set E}
    (hU : MongeAmpere.IsSmoothUniformlyConvexDomain U) {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    {S : Set E} (hS : IsOpen S) (hUS : closure U ⊆ S) {d : E → ℝ} (hd : ContDiffOn ℝ ∞ d S)
    {Λ Λ₁ Λ₂ : ℝ} (hΛ₁ : 0 < Λ₁)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closure U,
      Λ₁ ≤ (1 - t) * d x + t * Λ ∧ (1 - t) * d x + t * Λ ≤ Λ₂) :
    ∃ α K : ℝ, 0 < α ∧ α < 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ (O : Set E) (w : E → ℝ), IsOpen O →
      closure U ⊆ O → ContDiffOn ℝ 4 w O → ConvexOn ℝ (closure U) w →
      (∀ x ∈ U, (fderiv ℝ (gradient w) x).det = (1 - t) * d x + t * Λ) →
      (∀ x ∈ frontier U, w x = g x) →
      ∀ x ∈ closure U, ∀ y ∈ closure U, |w x| + ‖gradient w x‖ ≤ K ∧
        ‖fderiv ℝ (gradient w) x‖ ≤ K ∧
        ‖fderiv ℝ (gradient w) x - fderiv ℝ (gradient w) y‖ ≤ K * dist x y ^ α := by
  have hUo : IsOpen U := hU.1
  have hUb : Bornology.IsBounded U := hU.2.2.1
  obtain ⟨ρ, μ, K, c, H, H₂, T0, L, C₀, CT, α₁, hμ, hμK, hc, hH, hH₂, hT0, hL, hC₀, hCT,
    hα₁0, hα₁1, hcg, hdata⟩ := exists_tangential_data hU hg hS hUS hd hΛ₁ hf
  have hK0 : 0 < K := hμ.trans_le hμK
  obtain ⟨ᾱ, CE0, hᾱ0, hᾱ1, hCE0, hE1⟩ := exists_interior_holder_logdet (n := n) hμ hμK
  obtain ⟨αB, CB, hαB0, hαB1, hCB0, hB5⟩ := exists_boundary_pointwise_holder hU hg hS hUS hd hΛ₁ hf
  obtain ⟨C₁, hC₁⟩ := exists_C1_bound hU hg Λ₂
  set α : ℝ := min αB ᾱ with hα
  have hα0 : 0 < α := lt_min hαB0 hᾱ0
  have hα1 : α < 1 := (min_le_left _ _).trans_lt hαB1
  have hααB : α ≤ αB := min_le_left _ _
  have hαᾱ : α ≤ ᾱ := min_le_right _ _
  set CB' : ℝ := CB + 2 * K / 1 ^ α with hCB'
  have hCB'0 : 0 ≤ CB' := by positivity
  set A₀ : ℝ := 4 * CB' + 2 * K with hA₀
  set Kfin : ℝ := max C₁ 0 + K + 5 * CB' + CE0 * (A₀ + (H + H₂)) + 4 * K with hKfin
  have hA₀0 : 0 ≤ A₀ := by positivity
  have hX : 0 ≤ CE0 * (A₀ + (H + H₂)) := by positivity
  have hmax : 0 ≤ max C₁ 0 := le_max_right _ _
  have hKfin1 : max C₁ 0 ≤ Kfin := by rw [hKfin]; linarith
  have hKfin2 : K ≤ Kfin := by rw [hKfin]; linarith
  have hKfin3 : 5 * CB' ≤ Kfin := by rw [hKfin]; linarith
  have hKfin4 : CE0 * (A₀ + (H + H₂)) ≤ Kfin := by rw [hKfin]; linarith
  have hKfin5 : 4 * K ≤ Kfin := by rw [hKfin]; linarith
  refine ⟨α, Kfin, hα0, hα1, ?_⟩
  intro t ht O w hO hUO hw hwc hdet hwg
  obtain ⟨hHq, hloglip, hlogH2, -⟩ := hdata t ht O w hO hUO hw hwc hdet hwg
  have hB := hB5 t ht O w hO hUO hw hwc hdet hwg
  have hUO' : U ⊆ O := subset_closure.trans hUO
  have hw2O : ContDiffOn ℝ 2 w O := hw.of_le (by norm_num)
  have hC1 := hC₁ w (hw2O.continuousOn.mono hUO) (hw2O.mono hUO') hwc
    (fun x hx => (hdet x hx).trans_le (hf t ht x (subset_closure hx)).2) hwg
    (fun x hx => (hw2O.contDiffAt (hO.mem_nhds (hUO (frontier_subset_closure hx)))).differentiableAt
      (by norm_num))
  -- B5 with exponent `α`
  have hB' : ∀ xb ∈ frontier U, ∀ x ∈ closure U,
      ‖hessian w x - hessian w xb‖ ≤ CB' * ‖x - xb‖ ^ α := by
    intro xb hxb x hx
    refine le_mul_rpow_of_small (norm_nonneg _) one_pos le_rfl hα0.le hααB hCB0 (by positivity)
      (fun _ => hB xb hxb x hx) ?_
    have := norm_sub_le (hessian w x) (hessian w xb)
    linarith [(hHq x hx).1, (hHq xb (frontier_subset_closure hxb)).1]
  have hglob : ∀ x ∈ closure U, ∀ y ∈ closure U, ‖hessian w x - hessian w y‖ ≤ 2 * K := by
    intro x hx y hy
    have := norm_sub_le (hessian w x) (hessian w y)
    linarith [(hHq x hx).1, (hHq y hy).1]
  -- the Hölder bound
  have hhold : ∀ x ∈ closure U, ∀ y ∈ closure U,
      ‖hessian w x - hessian w y‖ ≤ Kfin * ‖x - y‖ ^ α := by
    intro x hx y hy
    have hRα0 : 0 ≤ ‖x - y‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
    have hxcl : x ∈ U ∪ frontier U := by rw [← closure_eq_self_union_frontier]; exact hx
    rcases hxcl with hxU | hxf
    · obtain ⟨x₀, hx₀, hd0, hdball⟩ := exists_frontier_ball hUo hUb hxU
      set dd : ℝ := dist x x₀ with hdd
      set r : ℝ := ‖x - y‖ with hr
      set ρ' : ℝ := min dd 1 with hρ'
      have hρ'0 : 0 < ρ' := lt_min hd0 one_pos
      have hρ'1 : ρ' ≤ 1 := min_le_right _ _
      have hρ'd : ρ' ≤ dd := min_le_left _ _
      have hx₀c : x₀ ∈ closure U := frontier_subset_closure hx₀
      rcases lt_or_ge r (ρ' / 2) with hsmall | hlarge
      · -- interior case: E1 on `B_ρ'(x)`
        have hball : ball x ρ' ⊆ U := (ball_subset_ball hρ'd).trans hdball
        have hΘ : ∀ p ∈ ball x ρ', ∀ q ∈ ball x ρ',
            ‖hessian w p - hessian w q‖ ≤ A₀ * ρ' ^ α := by
          intro p hp q hq
          have hpc : p ∈ closure U := subset_closure (hball hp)
          have hqc : q ∈ closure U := subset_closure (hball hq)
          rcases le_or_gt dd 1 with hd1 | hd1
          · have hρeq : ρ' = dd := min_eq_left hd1
            have hpx₀ : ‖p - x₀‖ ≤ 2 * ρ' := by
              have h1 : ‖p - x‖ < ρ' := by rw [← dist_eq_norm]; exact hp
              have h2 : ‖x - x₀‖ = ρ' := by rw [hρeq, hdd, dist_eq_norm]
              calc ‖p - x₀‖ = ‖(p - x) + (x - x₀)‖ := by rw [sub_add_sub_cancel]
                _ ≤ ‖p - x‖ + ‖x - x₀‖ := norm_add_le _ _
                _ ≤ 2 * ρ' := by linarith
            have hqx₀ : ‖q - x₀‖ ≤ 2 * ρ' := by
              have h1 : ‖q - x‖ < ρ' := by rw [← dist_eq_norm]; exact hq
              have h2 : ‖x - x₀‖ = ρ' := by rw [hρeq, hdd, dist_eq_norm]
              calc ‖q - x₀‖ = ‖(q - x) + (x - x₀)‖ := by rw [sub_add_sub_cancel]
                _ ≤ ‖q - x‖ + ‖x - x₀‖ := norm_add_le _ _
                _ ≤ 2 * ρ' := by linarith
            have e1 : ‖p - x₀‖ ^ α ≤ 2 * ρ' ^ α :=
              (Real.rpow_le_rpow (norm_nonneg _) hpx₀ hα0.le).trans
                (mul_rpow_le_mul_rpow_of_one_le (by norm_num) hρ'0.le hα1.le)
            have e2 : ‖q - x₀‖ ^ α ≤ 2 * ρ' ^ α :=
              (Real.rpow_le_rpow (norm_nonneg _) hqx₀ hα0.le).trans
                (mul_rpow_le_mul_rpow_of_one_le (by norm_num) hρ'0.le hα1.le)
            have h1 := hB' x₀ hx₀ p hpc
            have h2 := hB' x₀ hx₀ q hqc
            have h3 : ‖hessian w p - hessian w q‖ ≤
                ‖hessian w p - hessian w x₀‖ + ‖hessian w q - hessian w x₀‖ := by
              have := norm_sub_le (hessian w p - hessian w x₀) (hessian w q - hessian w x₀)
              rwa [sub_sub_sub_cancel_right] at this
            have h4 := mul_le_mul_of_nonneg_left e1 hCB'0
            have h5 := mul_le_mul_of_nonneg_left e2 hCB'0
            have h6 : 0 ≤ 2 * K * ρ' ^ α := by positivity
            have h7 : (4 * CB' + 2 * K) * ρ' ^ α =
                CB' * (2 * ρ' ^ α) + CB' * (2 * ρ' ^ α) + 2 * K * ρ' ^ α := by ring
            rw [hA₀, h7]
            linarith
          · have hρeq : ρ' = 1 := min_eq_right hd1.le
            rw [hρeq, Real.one_rpow, mul_one, hA₀]
            have := hglob p hpc q hqc
            linarith
        have hE := interior_holder_of_bounds hUO' hw hH hH₂ hCE0 hE1 (fun x hx => (hHq x hx).2)
          hloglip hlogH2 hρ'0 hρ'1 hball hΘ x (mem_ball_self (by linarith)) y
          (by rw [mem_ball, dist_comm, dist_eq_norm, ← hr]; exact hsmall)
        have hq0 : 0 ≤ r / ρ' := by positivity
        have hq1 : r / ρ' ≤ 1 := by rw [div_le_one hρ'0]; linarith
        have f1 : (dist x y / ρ') ^ ᾱ ≤ (r / ρ') ^ α := by
          rw [dist_eq_norm, ← hr]
          exact Real.rpow_le_rpow_of_exponent_ge' hq0 hq1 hα0.le hαᾱ
        have f2 : ρ' ≤ ρ' ^ α := by
          have := Real.rpow_le_rpow_of_exponent_ge' hρ'0.le hρ'1 hα0.le hα1.le
          rwa [Real.rpow_one] at this
        have f3 : ρ' ^ α * (r / ρ') ^ α = r ^ α := by
          rw [← Real.mul_rpow hρ'0.le hq0, mul_div_cancel₀ _ hρ'0.ne']
        have f4 : A₀ * ρ' ^ α + ρ' * (H + H₂) ≤ (A₀ + (H + H₂)) * ρ' ^ α := by
          have := mul_le_mul_of_nonneg_right f2 (by positivity : (0 : ℝ) ≤ H + H₂)
          linarith
        have hrα : 0 ≤ (r / ρ') ^ α := Real.rpow_nonneg hq0 _
        calc ‖hessian w x - hessian w y‖
            ≤ CE0 * (A₀ * ρ' ^ α + ρ' * (H + H₂)) * (dist x y / ρ') ^ ᾱ := hE
          _ ≤ CE0 * ((A₀ + (H + H₂)) * ρ' ^ α) * (r / ρ') ^ α := by
              gcongr
          _ = CE0 * (A₀ + (H + H₂)) * r ^ α := by rw [← f3]; ring
          _ ≤ Kfin * r ^ α := mul_le_mul_of_nonneg_right hKfin4 hRα0
      · -- far case
        rcases le_or_gt dd 1 with hd1 | hd1
        · have hρeq : ρ' = dd := min_eq_left hd1
          have hxx₀ : ‖x - x₀‖ ≤ 2 * r := by
            rw [← dist_eq_norm, ← hdd]; linarith
          have hyx₀ : ‖y - x₀‖ ≤ 3 * r := by
            calc ‖y - x₀‖ = ‖(x - x₀) - (x - y)‖ := by congr 1; abel
              _ ≤ ‖x - x₀‖ + ‖x - y‖ := norm_sub_le _ _
              _ ≤ 3 * r := by rw [← hr]; linarith
          have e1 : ‖x - x₀‖ ^ α ≤ 2 * r ^ α :=
            (Real.rpow_le_rpow (norm_nonneg _) hxx₀ hα0.le).trans
              (mul_rpow_le_mul_rpow_of_one_le (by norm_num) (norm_nonneg _) hα1.le)
          have e2 : ‖y - x₀‖ ^ α ≤ 3 * r ^ α :=
            (Real.rpow_le_rpow (norm_nonneg _) hyx₀ hα0.le).trans
              (mul_rpow_le_mul_rpow_of_one_le (by norm_num) (norm_nonneg _) hα1.le)
          have h1 := hB' x₀ hx₀ x hx
          have h2 := hB' x₀ hx₀ y hy
          have h3 : ‖hessian w x - hessian w y‖ ≤
              ‖hessian w x - hessian w x₀‖ + ‖hessian w y - hessian w x₀‖ := by
            have := norm_sub_le (hessian w x - hessian w x₀) (hessian w y - hessian w x₀)
            rwa [sub_sub_sub_cancel_right] at this
          have h4 := mul_le_mul_of_nonneg_left e1 hCB'0
          have h5 := mul_le_mul_of_nonneg_left e2 hCB'0
          have h6 := mul_le_mul_of_nonneg_right hKfin3 hRα0
          linarith
        · have hρeq : ρ' = 1 := min_eq_right hd1.le
          rw [hρeq] at hlarge
          have h1 : 1 ≤ (2 * r) ^ α := Real.one_le_rpow (by linarith) hα0.le
          have h2 := mul_rpow_le_mul_rpow_of_one_le
              (by norm_num : (1 : ℝ) ≤ 2) (norm_nonneg (x - y))
            hα1.le
          have h3 := hglob x hx y hy
          have h4 := mul_le_mul_of_nonneg_right hKfin5 hRα0
          have h5 : 2 * K ≤ 2 * K * (2 * r ^ α) := by
            have := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity : (0 : ℝ) ≤ 2 * K)
            linarith
          linarith
    · have h1 := hB' x hxf y hy
      rw [norm_sub_rev (hessian w x), norm_sub_rev x] at *
      have h2 := mul_le_mul_of_nonneg_right (le_trans (by linarith) hKfin3 : CB' ≤ Kfin) hRα0
      linarith
  intro x hx y hy
  refine ⟨(hC1 x hx).trans ((le_max_left _ _).trans hKfin1), (hHq x hx).1.trans hKfin2, ?_⟩
  rw [dist_eq_norm]
  exact hhold x hx y hy

end MongeAmpere

end
