/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Basic.Hessian
public import MongeAmpere.Statements.InteriorW2p.IsSmoothUniformlyConvexDomain
import MongeAmpere.Dirichlet.Smooth.Domain.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Krylov boundary lemma, geometry of the defining function

Step B1 of the global `C^{2,α}` estimate along the continuity path.

`KrylovGeom U ρ δ g G M`: on the closed `δ`-neighbourhood of `closure U` the defining function
`ρ` (`U = {ρ < 0}` there) is `C²` with `|∇ρ| ≤ G`, `‖D²ρ‖ ≤ M`, and `|∇ρ| ≥ g` within `δ` of `∂U`.
`exists_krylovGeom` provides such data for a smooth uniformly convex domain.

Consequences:
* `KrylovGeom.taylor`: `|ρ x - ρ z - ⟪∇ρ z, x - z⟫| ≤ M |x - z|²`;
* `KrylovGeom.interior_ball`: for `z ∈ closure U` with `ρ z = -2 |∇ρ z| s` the ball
  `B_r(z - (r - s) ν(z))` (`ν = ∇ρ / |∇ρ|`) lies in `U`, with `ρ ≤ -(g/2)(r - |x - y|)` there
  (`r` small): uniform interior balls through every point near `∂U`, no nearest-point projection;
* `KrylovGeom.exists_frontier_near`: `dist(z, ∂U) ≤ 2 (-ρ z) / g` near `∂U`.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace RealInnerProductSpace ContDiff

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Geometric data of a defining function `ρ` of `U` used in the Krylov boundary lemma. -/
structure KrylovGeom (U : Set E) (ρ : E → ℝ) (δ g G M : ℝ) : Prop where
  δ_pos : 0 < δ
  g_pos : 0 < g
  M_pos : 0 < M
  isOpen : IsOpen U
  convex : Convex ℝ U
  bdd : Bornology.IsBounded U
  smooth : ∀ z ∈ closure U, ∀ x ∈ closedBall z δ, ContDiffAt ℝ 2 ρ x
  mem : ∀ z ∈ closure U, ∀ x ∈ closedBall z δ, ρ x < 0 → x ∈ U
  neg : ∀ x ∈ U, ρ x < 0
  zero : ∀ x ∈ frontier U, ρ x = 0
  hess : ∀ z ∈ closure U, ∀ x ∈ closedBall z δ, ‖hessian ρ x‖ ≤ M
  grad_le : ∀ z ∈ closure U, ∀ x ∈ closedBall z δ, ‖gradient ρ x‖ ≤ G
  grad_ge : ∀ z ∈ frontier U, ∀ x ∈ closedBall z δ, g ≤ ‖gradient ρ x‖

theorem norm_fderiv_eq_norm_gradient' (f : E → ℝ) (x : E) :
    ‖fderiv ℝ f x‖ = ‖gradient f x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

theorem inner_gradient_left' (v : E → ℝ) (x w : E) : ⟪gradient v x, w⟫ = fderiv ℝ v x w :=
  InnerProductSpace.toDual_symm_apply

namespace KrylovGeom

variable {U : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {δ g G M : ℝ}

theorem g_le_G (hK : KrylovGeom U ρ δ g G M) (hne : (frontier U).Nonempty) : g ≤ G := by
  obtain ⟨z, hz⟩ := hne
  exact (hK.grad_ge z hz z (mem_closedBall_self hK.δ_pos.le)).trans
    (hK.grad_le z (frontier_subset_closure hz) z (mem_closedBall_self hK.δ_pos.le))

theorem grad_lip (hK : KrylovGeom U ρ δ g G M) {z x : E} (hz : z ∈ closure U)
    (hx : x ∈ closedBall z δ) : ‖gradient ρ x - gradient ρ z‖ ≤ M * ‖x - z‖ :=
  (convex_closedBall z δ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := gradient ρ)
    (fun y hy => differentiableAt_gradient (hK.smooth z hz y hy))
    (fun y hy => by rw [← hessian_def]; exact hK.hess z hz y hy)
    (mem_closedBall_self hK.δ_pos.le) hx

theorem lip (hK : KrylovGeom U ρ δ g G M) {z x : E} (hz : z ∈ closure U)
    (hx : x ∈ closedBall z δ) : |ρ x - ρ z| ≤ G * ‖x - z‖ := by
  have := (convex_closedBall z δ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := ρ)
    (fun y hy => (hK.smooth z hz y hy).differentiableAt (by norm_num))
    (fun y hy => by rw [norm_fderiv_eq_norm_gradient']; exact hK.grad_le z hz y hy)
    (mem_closedBall_self hK.δ_pos.le) hx
  rwa [Real.norm_eq_abs] at this

/-- Second-order Taylor bound for `ρ`. -/
theorem taylor (hK : KrylovGeom U ρ δ g G M) {z x : E} (hz : z ∈ closure U)
    (hx : x ∈ closedBall z δ) :
    |ρ x - ρ z - ⟪gradient ρ z, x - z⟫| ≤ M * ‖x - z‖ ^ 2 := by
  set R : ℝ := ‖x - z‖ with hR
  have hRδ : R ≤ δ := by rw [hR, ← dist_eq_norm]; exact hx
  have hsub : closedBall z R ⊆ closedBall z δ := closedBall_subset_closedBall hRδ
  set h : E → ℝ := fun y => ρ y - ⟪gradient ρ z, y⟫ with hh
  have hder : ∀ y ∈ closedBall z R, HasFDerivWithinAt h
      (innerSL ℝ (gradient ρ y - gradient ρ z)) (closedBall z R) y := by
    intro y hy
    have h1 := ((hK.smooth z hz y (hsub hy)).differentiableAt (by norm_num)).hasFDerivAt.sub
      ((innerSL ℝ (gradient ρ z)).hasFDerivAt (x := y))
    have h2 : fderiv ℝ ρ y - innerSL ℝ (gradient ρ z) =
        innerSL ℝ (gradient ρ y - gradient ρ z) := by
      refine ContinuousLinearMap.ext fun w => ?_
      simp only [sub_apply, innerSL_apply_apply, inner_sub_left,
        inner_gradient_left']
    rw [h2] at h1
    exact h1.hasFDerivWithinAt
  have hbd : ∀ y ∈ closedBall z R, ‖innerSL ℝ (gradient ρ y - gradient ρ z)‖ ≤ M * R := by
    intro y hy
    rw [innerSL_apply_norm]
    refine (hK.grad_lip hz (hsub hy)).trans (mul_le_mul_of_nonneg_left ?_ hK.M_pos.le)
    rw [← dist_eq_norm]; exact hy
  have hxR : x ∈ closedBall z R := by rw [mem_closedBall, dist_eq_norm]
  have := (convex_closedBall z R).norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbd
    (mem_closedBall_self (norm_nonneg _)) hxR
  have heq : h x - h z = ρ x - ρ z - ⟪gradient ρ z, x - z⟫ := by
    simp only [hh, inner_sub_right]; ring
  rw [heq, Real.norm_eq_abs] at this
  rw [sq]; linarith

/-- The unit inward/outward normal `ν = ∇ρ / |∇ρ|`. -/
@[expose] noncomputable def nrm (ρ : E → ℝ) (z : E) : E := ‖gradient ρ z‖⁻¹ • gradient ρ z

theorem nrm_def (ρ : E → ℝ) (z : E) : nrm ρ z = ‖gradient ρ z‖⁻¹ • gradient ρ z := rfl

theorem norm_nrm {ρ : E → ℝ} {z : E} (h : gradient ρ z ≠ 0) : ‖nrm ρ z‖ = 1 := by
  rw [nrm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

theorem gradient_eq_smul_nrm {ρ : E → ℝ} {z : E} (h : gradient ρ z ≠ 0) :
    gradient ρ z = ‖gradient ρ z‖ • nrm ρ z := by
  rw [nrm, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]

/-- **Interior balls.** -/
theorem interior_ball (hK : KrylovGeom U ρ δ g G M) {z : E} (hz : z ∈ closure U)
    (hgz : g ≤ ‖gradient ρ z‖) {r s : ℝ} (h2r : 2 * r ≤ δ) (hMr : 4 * M * r ≤ g)
    (hs0 : 0 ≤ s) (hsr : s ≤ r) (hMs : M * s ≤ g) (hρz : ρ z = -(2 * ‖gradient ρ z‖ * s)) :
    ∀ x : E, x ∈ ball (z - (r - s) • nrm ρ z : E) r →
      x ∈ U ∧ ρ x ≤ -(g / 2) * (r - ‖x - (z - (r - s) • nrm ρ z : E)‖) := by
  intro x hx
  set N : ℝ := ‖gradient ρ z‖ with hN
  have hN0 : 0 < N := hK.g_pos.trans_le hgz
  have hgne : gradient ρ z ≠ 0 := norm_ne_zero_iff.1 hN0.ne'
  set u : E := nrm ρ z with hu
  have hu1 : ‖u‖ = 1 := norm_nrm hgne
  set y : E := z - (r - s) • u with hy
  set w : E := x - y with hw
  have hwr : ‖w‖ < r := by rw [hw, ← dist_eq_norm]; exact hx
  set q : ℝ := ‖w‖ with hq
  set p : ℝ := ⟪u, w⟫ with hp
  have hpq : p ≤ q := by
    have := real_inner_le_norm u w; rw [hu1, one_mul] at this; exact this
  have hxz : x - z = w - (r - s) • u := by simp only [hw, hy]; abel
  have hxzn : ‖x - z‖ ^ 2 = q ^ 2 - 2 * (r - s) * p + (r - s) ^ 2 := by
    rw [hxz, norm_sub_sq_real, real_inner_smul_right, norm_smul, hu1, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ r - s), real_inner_comm]
    ring
  have hxzδ : x ∈ closedBall z δ := by
    rw [mem_closedBall, dist_eq_norm, hxz]
    calc ‖w - (r - s) • u‖ ≤ ‖w‖ + ‖(r - s) • u‖ := norm_sub_le _ _
      _ = q + (r - s) := by rw [norm_smul, hu1, Real.norm_eq_abs,
          abs_of_nonneg (by linarith : 0 ≤ r - s), mul_one]
      _ ≤ δ := by linarith
  have hT := hK.taylor hz hxzδ
  have hinner : ⟪gradient ρ z, x - z⟫ = N * (p - (r - s)) := by
    rw [gradient_eq_smul_nrm hgne, ← hu, ← hN, hxz, real_inner_smul_left, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hu1]
    ring
  have hρx : ρ x ≤ ρ z + N * (p - (r - s)) + M * ‖x - z‖ ^ 2 := by
    have := (abs_le.1 hT).2; rw [hinner] at this; linarith
  rw [hxzn, hρz] at hρx
  -- algebra
  have hq2 : q ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwr.le 2
  have hrp : 0 ≤ r - p := by linarith
  have hM0 := hK.M_pos.le
  have h1 : M * (q ^ 2 - 2 * (r - s) * p + (r - s) ^ 2) ≤
      M * (2 * (r - s) * (r - p) + s ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hM0; nlinarith
  have h2 : M * (2 * (r - s) * (r - p)) ≤ 2 * M * r * (r - p) := by
    have : M * (2 * (r - s) * (r - p)) = 2 * M * (r - s) * (r - p) := by ring
    rw [this]
    have : 2 * M * (r - s) ≤ 2 * M * r := by nlinarith
    exact mul_le_mul_of_nonneg_right this hrp
  have h3 : M * s ^ 2 ≤ N * s := by
    have : M * s ≤ N := hMs.trans hgz
    nlinarith
  have h4 : 2 * M * r * (r - p) ≤ N / 2 * (r - p) :=
    mul_le_mul_of_nonneg_right (by linarith) hrp
  have h5 : g / 2 * (r - q) ≤ N / 2 * (r - p) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hfin : ρ x ≤ -(g / 2) * (r - q) := by nlinarith
  refine ⟨hK.mem z hz x hxzδ ?_, hfin⟩
  have : 0 < g / 2 * (r - q) := mul_pos (by linarith [hK.g_pos]) (by linarith)
  linarith

/-- **Distance to the boundary.** Near `∂U`, `dist(z, ∂U) ≤ 2 (-ρ z) / g`. -/
theorem exists_frontier_near (hK : KrylovGeom U ρ δ g G M) {z : E} (hz : z ∈ U)
    (hgz : g ≤ ‖gradient ρ z‖) (hd : 8 * M * (-ρ z) ≤ g ^ 2) (hdδ : 2 * (-ρ z) ≤ g * δ) :
    ∃ b : E, b ∈ frontier U ∧ ‖z - b‖ ≤ 2 * (-ρ z) / g := by
  have hg := hK.g_pos
  set N : ℝ := ‖gradient ρ z‖ with hN
  have hN0 : 0 < N := hg.trans_le hgz
  have hgne : gradient ρ z ≠ 0 := norm_ne_zero_iff.1 hN0.ne'
  set d : ℝ := -ρ z with hd'
  have hd0 : 0 < d := by have := hK.neg z hz; linarith
  set t : ℝ := 2 * d / N with ht
  have ht0 : 0 < t := by positivity
  have htg : t ≤ 2 * d / g := div_le_div_of_nonneg_left (by linarith) hg hgz
  set b' : E := z + t • nrm ρ z with hb'
  have hb'z : ‖b' - z‖ = t := by
    rw [hb', add_sub_cancel_left, norm_smul, norm_nrm hgne, Real.norm_eq_abs, abs_of_pos ht0,
      mul_one]
  have htδ : t ≤ δ := htg.trans (by rw [div_le_iff₀ hg]; linarith)
  have hb'δ : b' ∈ closedBall z δ := by rw [mem_closedBall, dist_eq_norm, hb'z]; exact htδ
  have hT := hK.taylor (subset_closure hz) hb'δ
  have hinner : ⟪gradient ρ z, b' - z⟫ = 2 * d := by
    rw [hb', add_sub_cancel_left, real_inner_smul_right, gradient_eq_smul_nrm hgne,
      real_inner_smul_left, real_inner_self_eq_norm_sq, norm_nrm hgne, ← hN, ht]
    field_simp
  rw [hinner, hb'z] at hT
  have ht2 : M * t ^ 2 ≤ d / 2 := by
    have h1 : t ^ 2 ≤ (2 * d / g) ^ 2 := pow_le_pow_left₀ ht0.le htg 2
    have h2 : M * (2 * d / g) ^ 2 ≤ d / 2 := by
      rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    nlinarith [hK.M_pos]
  have hρb' : 0 < ρ b' := by have := (abs_le.1 hT).1; linarith
  have hb'U : b' ∉ U := fun h => by have := hK.neg b' h; linarith
  -- the segment `[z, b']` meets `∂U`
  by_contra hnot
  push Not at hnot
  have hsub : segment ℝ z b' ⊆ U ∪ (closure U)ᶜ := by
    intro p hp
    by_cases hpU : p ∈ U
    · exact Or.inl hpU
    · right
      intro hpc
      have hpf : p ∈ frontier U := by rw [hK.isOpen.frontier_eq]; exact ⟨hpc, hpU⟩
      have hpb : ‖z - p‖ ≤ t := by
        have := (convex_closedBall z t).segment_subset (mem_closedBall_self ht0.le)
          (by rw [mem_closedBall, dist_eq_norm, hb'z]) hp
        rw [mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub] at this; exact this
      exact absurd (hpb.trans htg) (not_le.2 (hnot p hpf))
  have hdisj : Disjoint U (closure U)ᶜ := disjoint_compl_right_iff_subset.2 subset_closure
  rcases (convex_segment z b').isPreconnected.subset_or_subset hK.isOpen
      isClosed_closure.isOpen_compl hdisj hsub with h | h
  · exact hb'U (h (right_mem_segment ℝ z b'))
  · exact h (left_mem_segment ℝ z b') (subset_closure hz)

end KrylovGeom

/-- `‖a/|a| - b/|b|‖ ≤ 2 |a - b| / |a|`. -/
theorem norm_normalize_sub_normalize_le {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖a - b‖ / ‖a‖ := by
  have ha0 : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 hb
  have heq : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b = ‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b := by
    rw [smul_sub, sub_smul]; abel
  rw [heq]
  have h1 : ‖‖a‖⁻¹ • (a - b)‖ = ‖a - b‖ / ‖a‖ := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  have h2 : ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ = |‖b‖ - ‖a‖| / ‖a‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have : ‖a‖⁻¹ - ‖b‖⁻¹ = (‖b‖ - ‖a‖) / (‖a‖ * ‖b‖) := by field_simp
    rw [this, abs_div, abs_of_pos (mul_pos ha0 hb0)]
    field_simp
  have h3 : |‖b‖ - ‖a‖| ≤ ‖a - b‖ := by
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le a b
  calc ‖‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b‖
      ≤ ‖‖a‖⁻¹ • (a - b)‖ + ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ := norm_add_le _ _
    _ = ‖a - b‖ / ‖a‖ + |‖b‖ - ‖a‖| / ‖a‖ := by rw [h1, h2]
    _ ≤ ‖a - b‖ / ‖a‖ + ‖a - b‖ / ‖a‖ := by gcongr
    _ = 2 * ‖a - b‖ / ‖a‖ := by ring

/-- A smooth uniformly convex domain carries Krylov geometric data. -/
theorem exists_krylovGeom {U : Set E} (hU : MongeAmpere.IsSmoothUniformlyConvexDomain U) :
    ∃ (ρ : E → ℝ) (δ g G M : ℝ), KrylovGeom U ρ δ g G M := by
  have hKc : IsCompact (closure U) := IsSmoothUniformlyConvexDomain.isCompact_closure hU
  have hUo : IsOpen U := hU.1
  have hUc : Convex ℝ U := hU.2.2.2.1
  have hUb : Bornology.IsBounded U := hU.2.2.1
  obtain ⟨O, ρ, hO, hUO, hρ, hUρ, -, hzero, c, hc, hgrad⟩ :=
    IsSmoothUniformlyConvexDomain.exists_uniform_definingFunction hU
  obtain ⟨δ₁, hδ₁, hδ₁O⟩ := hKc.exists_cthickening_subset_open hO hUO
  set K₁ := cthickening δ₁ (closure U) with hK₁
  have hK₁c : IsCompact K₁ := hKc.cthickening
  have hat : ∀ x ∈ O, ContDiffAt ℝ ∞ ρ x := fun x hx => hρ.contDiffAt (hO.mem_nhds hx)
  have hcont := fun x hx => continuousAt_gradient_and_fderiv_gradient_of_contDiffAt (hat x hx)
  obtain ⟨M₀, hM₀⟩ := hK₁c.exists_bound_of_continuousOn (f := fun y => fderiv ℝ (gradient ρ) y)
    fun x hx => (hcont x (hδ₁O hx)).2.continuousWithinAt
  obtain ⟨G, hG⟩ := hK₁c.exists_bound_of_continuousOn (f := gradient ρ)
    fun x hx => (hcont x (hδ₁O hx)).1.continuousWithinAt
  set M : ℝ := |M₀| + 1 with hM
  have hM0 : 0 < M := by positivity
  set δ : ℝ := min δ₁ (c / (2 * M)) with hδ
  have hδ0 : 0 < δ := lt_min hδ₁ (by positivity)
  have hball : ∀ z ∈ closure U, ∀ x ∈ closedBall z δ, x ∈ K₁ := fun z hz x hx =>
    cthickening_mono (min_le_left _ _) _ (closedBall_subset_cthickening hz δ hx)
  have h2 : ∀ z ∈ closure U, ∀ x ∈ closedBall z δ, ContDiffAt ℝ 2 ρ x := fun z hz x hx =>
    (hat x (hδ₁O (hball z hz x hx))).of_le (WithTop.coe_le_coe.2 le_top)
  have hhess : ∀ z ∈ closure U, ∀ x ∈ closedBall z δ, ‖hessian ρ x‖ ≤ M := fun z hz x hx =>
    (hM₀ x (hball z hz x hx)).trans ((le_abs_self _).trans (by linarith))
  refine ⟨ρ, δ, c / 2, G, M, ⟨hδ0, by positivity, hM0, hUo, hUc, hUb, h2, ?_, ?_, hzero, hhess,
    fun z hz x hx => hG x (hball z hz x hx), ?_⟩⟩
  · intro z hz x hx hneg
    rw [hUρ]; exact ⟨hδ₁O (hball z hz x hx), hneg⟩
  · intro x hx
    rw [hUρ] at hx; exact hx.2
  · intro z hz x hx
    have hzc := frontier_subset_closure hz
    have hlip : ‖gradient ρ x - gradient ρ z‖ ≤ M * ‖x - z‖ :=
      (convex_closedBall z δ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := gradient ρ)
        (fun y hy => differentiableAt_gradient (h2 z hzc y hy))
        (fun y hy => by rw [← hessian_def]; exact hhess z hzc y hy)
        (mem_closedBall_self hδ0.le) hx
    have hxz : ‖x - z‖ ≤ c / (2 * M) := by
      rw [← dist_eq_norm]; exact (mem_closedBall.1 hx).trans (min_le_right _ _)
    have h3 : M * ‖x - z‖ ≤ c / 2 := by
      calc M * ‖x - z‖ ≤ M * (c / (2 * M)) := mul_le_mul_of_nonneg_left hxz hM0.le
        _ = c / 2 := by field_simp
    have h4 := (hgrad z hz).1
    have h5 : ‖gradient ρ z‖ - ‖gradient ρ x‖ ≤ ‖gradient ρ x - gradient ρ z‖ := by
      have := norm_sub_norm_le (gradient ρ z) (gradient ρ x)
      rwa [norm_sub_rev] at this
    linarith

end MongeAmpere

end
