/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Global.BoundarySlope
public import MongeAmpere.Boundary.Global.PointwiseEstimateRotation
public import MongeAmpere.Boundary.Barriers.UniformBarrierConstants
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Savin's Theorem 7.1 at every boundary point

`exists_boundary_expansion`: under the hypotheses of the global estimate ([S] Thm 7.3, p. 28:
`Ω` uniformly convex `C^{2,α}`, boundary data with a `C^{2,α}` expansion on `∂Ω`,
`λ ≤ f`, `‖f‖_{C^α} ≤ K`, `u` `L`-Lipschitz, supporting slopes of norm `≤ P` and the uniform
quadratic separation `ϱ` of every supporting plane on `∂Ω`), the premise `PointwiseC2AlphaSep`
(`Boundary/Global/PointwiseEstimateRotation.lean`: [S] Thm 7.1 with the lower separation on all of
`∂Ω`) gives at every `z ∈ ∂Ω` a quadratic polynomial `P_z` with `det D²P_z = f(z)`, `‖D²P_z‖ ≤ C`
and `|u - P_z| ≤ C |x - z|^{2+α}` on `Ω ∩ B_r(z)`, with `C, r` uniform in `z` and in `(f, u)`.

The reduction to Savin's normalization at `z`: translate `z` to `0`, subtract the boundary
slope `p_z` of [S] (7.3) (`exists_boundary_slope`), inner normal `e = ν(z)`; then
(7.1) is the uniform boundary geometry with `ρ ≤ μ/2`; (7.2) is the equation; (7.3) is the choice of
`p_z`; (7.4) is the separation `ϱ` (lower bound) and the expansion of the data (upper bound near
`z`) plus the Lipschitz bound (far from `z`); the `C^{2,α}` expansions of `∂Ω` and of `u|_{∂Ω}` come
from the uniform boundary geometry and from the tangential cancellation
`sub_eq_inner_smul_of_expansion`.
-/

public section

open Set Metric Filter
open scoped NNReal RealInnerProductSpace Topology

namespace MongeAmpere.GlobalRegularity

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

theorem norm_tang_le {e : E d} (he : ‖e‖ = 1) (x : E d) : ‖tang e x‖ ≤ ‖x‖ := by
  have h : ‖tang e x‖ ^ 2 = ‖x‖ ^ 2 - ⟪x, e⟫ ^ 2 := by
    rw [tang, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, he]
    rw [mul_one, sq_abs]; ring
  have : ‖tang e x‖ ^ 2 ≤ ‖x‖ ^ 2 := by rw [h]; nlinarith [sq_nonneg ⟪x, e⟫]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

/-- **The boundary values separate along the tangential quadratic form.** With `p` supporting
`u` at `z ∈ ∂Ω` and a `C^{2,α}` expansion of `u|_{∂Ω}` at `z` with slope `g`, form `B`
(`‖B‖ ≤ M_φ`), and `‖g - p‖ ≤ C_w`, on `∂Ω ∩ B̄_1(z)`:
`|u(x) - u(z) - ⟪p, x - z⟫ - (B + c Q)(x', x')/2| ≤ M₁ |x - z|^{2+α}`, `c = ⟪g - p, ν⟫`. -/
theorem abs_sub_tang_le {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {Ω : Set (E d)} {μ M : ℝ}
    {ν : (E d) → E d} {Q : (E d) → (E d) →L[ℝ] (E d) →L[ℝ] ℝ}
    (h : BoundaryGeometry.UniformBoundaryGeometry α Ω μ M ν Q) {z : E d} (hz : z ∈ frontier Ω)
    {u : (E d) → ℝ} {p g : E d} {B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ} {Mφ Cw : ℝ}
    (hB : ‖B‖ ≤ Mφ) (hgp : ‖g - p‖ ≤ Cw)
    (hsupp : ∀ y ∈ closure Ω, u z + ⟪p, y - z⟫ ≤ u y)
    (hexp : ∀ x ∈ frontier Ω,
      |u x - u z - ⟪g, x - z⟫ - B (x - z) (x - z) / 2| ≤ Mφ * ‖x - z‖ ^ (2 + (α : ℝ)))
    {x : E d} (hx : x ∈ frontier Ω) (hx1 : ‖x - z‖ ≤ 1) :
    |u x - u z - ⟪p, x - z⟫ -
        (B + ⟪g - p, ν z⟫ • Q z) (tang (ν z) (x - z)) (tang (ν z) (x - z)) / 2| ≤
      (Cw * (M + 3 / 2 * μ⁻¹ * (μ⁻¹ / 2 + M)) + 3 / 2 * Mφ * (μ⁻¹ / 2 + M) + Mφ) *
        ‖x - z‖ ^ (2 + (α : ℝ)) := by
  have hν := h.norm_normal z hz
  have hcan := sub_eq_inner_smul_of_expansion h hz hsupp hexp
  set c := ⟪g - p, ν z⟫ with hc
  set v := x - z with hv
  set t := ⟪v, ν z⟫ with ht
  set v' := tang (ν z) v with hv'
  have hc_le : |c| ≤ Cw := by
    have := abs_real_inner_le_norm (g - p) (ν z)
    rw [hν, mul_one] at this; exact this.trans hgp
  have hCw : 0 ≤ Cw := (norm_nonneg _).trans hgp
  have hMφ : 0 ≤ Mφ := (norm_nonneg B).trans hB
  have hlin : ⟪g, v⟫ - ⟪p, v⟫ = c * t := by
    rw [← inner_sub_left, hcan, real_inner_smul_left, real_inner_comm, ← ht]
  have hq := h.abs_inner_sub_tangential_le hα1 hz hx hx1
  rw [← hv] at hq
  change |t - Q z v' v' / 2| ≤ _ at hq
  obtain ⟨ht0, htle⟩ := h.inner_le_sq hz hx hx1
  rw [← hv, ← ht] at ht0 htle
  have htv : |t| ≤ ‖v‖ := by
    have := abs_real_inner_le_norm v (ν z); rwa [hν, mul_one] at this
  have hvdec : v = v' + t • ν z := by rw [hv', tang]; abel
  have hbil := BoundaryGeometry.abs_bilin_sub_le B hvdec hν htv
  have hpow3 := BoundaryGeometry.pow_three_le_rpow_two_add (norm_nonneg v) hx1 α.coe_nonneg hα1
  set r := ‖v‖ ^ (2 + (α : ℝ)) with hr
  have hr0 : 0 ≤ r := by positivity
  have hBbil : |B v v - B v' v'| ≤ 3 * Mφ * (μ⁻¹ / 2 + M) * r := by
    have h1 : |t| ≤ (μ⁻¹ / 2 + M) * ‖v‖ ^ 2 := by rw [abs_of_nonneg ht0]; exact htle
    have hK0 : 0 ≤ μ⁻¹ / 2 + M := by
      have := h.M_nonneg; have := inv_pos.2 h.μ_pos; linarith
    calc |B v v - B v' v'| ≤ 3 * ‖B‖ * ‖v‖ * |t| := hbil
      _ ≤ 3 * Mφ * ‖v‖ * ((μ⁻¹ / 2 + M) * ‖v‖ ^ 2) := by gcongr
      _ = 3 * Mφ * (μ⁻¹ / 2 + M) * ‖v‖ ^ 3 := by ring
      _ ≤ 3 * Mφ * (μ⁻¹ / 2 + M) * r := by gcongr
  have hcq : |c * (t - Q z v' v' / 2)| ≤ Cw * (M + 3 / 2 * μ⁻¹ * (μ⁻¹ / 2 + M)) * r := by
    rw [abs_mul, mul_assoc]; exact mul_le_mul hc_le hq (abs_nonneg _) hCw
  have hR := hexp x hx
  rw [← hv] at hR
  have hform : (B + c • Q z) v' v' = B v' v' + c * Q z v' v' := by simp
  rw [hform]
  have e : u x - u z - ⟪p, v⟫ - (B v' v' + c * Q z v' v') / 2 =
      (u x - u z - ⟪g, v⟫ - B v v / 2) + c * (t - Q z v' v' / 2) + (B v v - B v' v') / 2 := by
    have : ⟪p, v⟫ = ⟪g, v⟫ - c * t := by linarith [hlin]
    rw [this]; ring
  rw [e]
  have h3 := abs_add_three (u x - u z - ⟪g, v⟫ - B v v / 2) (c * (t - Q z v' v' / 2))
    ((B v v - B v' v') / 2)
  rw [abs_div, abs_two] at h3
  have : (Cw * (M + 3 / 2 * μ⁻¹ * (μ⁻¹ / 2 + M)) + 3 / 2 * Mφ * (μ⁻¹ / 2 + M) + Mφ) * r =
      Mφ * r + Cw * (M + 3 / 2 * μ⁻¹ * (μ⁻¹ / 2 + M)) * r +
        3 * Mφ * (μ⁻¹ / 2 + M) * r / 2 := by ring
  rw [this]
  linarith

theorem shift_upper_bound {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {Ω : Set (E d)} {μ M : ℝ}
    {ν : (E d) → E d} {Q : (E d) → (E d) →L[ℝ] (E d) →L[ℝ] ℝ}
    (h : BoundaryGeometry.UniformBoundaryGeometry α Ω μ M ν Q) {z : E d} (hz : z ∈ frontier Ω)
    {u : (E d) → ℝ} {ps g : E d} {B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ} {Mφ Cw NQu L L₀ P₀ U ρ : ℝ}
    (hB : ‖B‖ ≤ Mφ) (hgp : ‖g - ps‖ ≤ Cw)
    (hps : ∀ y ∈ closure Ω, u z + ⟪ps, y - z⟫ ≤ u y)
    (hexp : ∀ x ∈ frontier Ω,
      |u x - u z - ⟪g, x - z⟫ - B (x - z) (x - z) / 2| ≤ Mφ * ‖x - z‖ ^ (2 + (α : ℝ)))
    (hppn : ‖B + ⟪g - ps, ν z⟫ • Q z‖ ≤ NQu)
    (hLip : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |u y - u x| ≤ L * ‖y - x‖)
    (hzc : z ∈ closure Ω) (hpsn : ‖ps‖ ≤ L₀ + 2 * P₀) (hL : L ≤ L₀)
    (hNU : NQu / 2 + (Cw * (M + 3 / 2 * μ⁻¹ * (μ⁻¹ / 2 + M)) + 3 / 2 * Mφ * (μ⁻¹ / 2 + M) + Mφ)
      ≤ U) (hLU : 2 * L₀ + 2 * P₀ ≤ U) (hρU : U ≤ ρ⁻¹)
    (hM₁0 : 0 ≤ Cw * (M + 3 / 2 * μ⁻¹ * (μ⁻¹ / 2 + M)) + 3 / 2 * Mφ * (μ⁻¹ / 2 + M) + Mφ)
    (hNQu0 : 0 ≤ NQu) :
    ∀ x, z + x ∈ frontier Ω → u (z + x) - u z - ⟪ps, x⟫ ≤ ρ⁻¹ * ‖x‖ ^ 2 := by
  have hν := h.norm_normal z hz
  set M₁ := Cw * (M + 3 / 2 * μ⁻¹ * (μ⁻¹ / 2 + M)) + 3 / 2 * Mφ * (μ⁻¹ / 2 + M) + Mφ with hM₁
  set pp := B + ⟪g - ps, ν z⟫ • Q z with hpp
  intro x hx
  have hx2 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
  have hUρ : U * ‖x‖ ^ 2 ≤ ρ⁻¹ * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hρU hx2
  rcases le_or_gt ‖x‖ 1 with hx1 | hx1
  · have h1 := abs_sub_tang_le hα1 h hz hB hgp hps hexp hx (by simpa using hx1)
    simp only [add_sub_cancel_left] at h1
    rw [← hpp, ← hM₁] at h1
    have h2 : pp (tang (ν z) x) (tang (ν z) x) ≤ NQu * ‖x‖ ^ 2 := by
      have hop := (pp (tang (ν z) x)).le_opNorm (tang (ν z) x)
      have hop2 := pp.le_opNorm (tang (ν z) x)
      have ht := norm_tang_le hν x
      calc pp (tang (ν z) x) (tang (ν z) x)
          ≤ ‖pp‖ * ‖tang (ν z) x‖ * ‖tang (ν z) x‖ :=
            (le_abs_self _).trans (hop.trans (mul_le_mul_of_nonneg_right hop2 (norm_nonneg _)))
        _ ≤ NQu * ‖x‖ * ‖x‖ := by gcongr
        _ = NQu * ‖x‖ ^ 2 := by ring
    have h3 : ‖x‖ ^ (2 + (α : ℝ)) ≤ ‖x‖ ^ 2 :=
      BoundaryGeometry.rpow_two_add_le_sq (norm_nonneg _) hx1 α.coe_nonneg
    have h4 : M₁ * ‖x‖ ^ (2 + (α : ℝ)) ≤ M₁ * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left h3 hM₁0
    have h6 : (NQu / 2 + M₁) * ‖x‖ ^ 2 ≤ U * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hNU hx2
    have e : (NQu / 2 + M₁) * ‖x‖ ^ 2 = NQu * ‖x‖ ^ 2 / 2 + M₁ * ‖x‖ ^ 2 := by ring
    rw [e] at h6
    have h7 := (abs_le.1 h1).2
    linarith
  · have h1 := hLip z hzc (z + x) (frontier_subset_closure hx)
    rw [add_sub_cancel_left] at h1
    have h2 : -⟪ps, x⟫ ≤ ‖ps‖ * ‖x‖ := by
      have := real_inner_le_norm (-ps) x
      rw [inner_neg_left, norm_neg] at this; exact this
    have h3 : L * ‖x‖ ≤ L₀ * ‖x‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
    have h4 : ‖ps‖ * ‖x‖ ≤ (L₀ + 2 * P₀) * ‖x‖ := mul_le_mul_of_nonneg_right hpsn (norm_nonneg _)
    have hL₀ : 0 ≤ L₀ + 2 * P₀ := (norm_nonneg _).trans hpsn
    have hxx : ‖x‖ ≤ ‖x‖ ^ 2 := by nlinarith
    have h5 : (2 * L₀ + 2 * P₀) * ‖x‖ ≤ U * ‖x‖ ^ 2 := by
      have hc0 : 0 ≤ 2 * L₀ + 2 * P₀ := by
        have : 0 ≤ L₀ := by
          have := (abs_nonneg _).trans h1
          by_contra hneg; push Not at hneg
          have : L₀ * ‖x‖ < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
          linarith
        linarith
      calc (2 * L₀ + 2 * P₀) * ‖x‖ ≤ (2 * L₀ + 2 * P₀) * ‖x‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hxx hc0
        _ ≤ U * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hLU hx2
    have e : (2 * L₀ + 2 * P₀) * ‖x‖ = L₀ * ‖x‖ + (L₀ + 2 * P₀) * ‖x‖ := by ring
    rw [e] at h5
    linarith [(abs_le.1 h1).2]

theorem convexOn_sub_affine {s : Set (E d)} {f : (E d) → ℝ} (hf : ConvexOn ℝ s f) (a : ℝ)
    (p : E d) : ConvexOn ℝ s (fun y => f y - a - ⟪p, y⟫) := by
  refine ⟨hf.1, fun x hx y hy a' b' ha hb hab => ?_⟩
  have h1 := hf.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h1 ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have e : a' * (f x - a - ⟪p, x⟫) + b' * (f y - a - ⟪p, y⟫) =
      a' * f x + b' * f y - (a' + b') * a - (a' * ⟪p, x⟫ + b' * ⟪p, y⟫) := by ring
  rw [e, hab]
  linarith

/-- Application of `PointwiseC2AlphaBoundSep` at one boundary point `z` (translation by `z`, inner
normal
`ν z`, boundary slope `ps`). -/
theorem exists_expansion_at_boundary_point {α : ℝ≥0} {Ω : Set (E d)} {μ M : ℝ} {ν : (E d) → E d}
    {Q : (E d) → (E d) →L[ℝ] (E d) →L[ℝ] ℝ} (h :
    BoundaryGeometry.UniformBoundaryGeometry α Ω μ M ν Q)
    {z : E d} (hz : z ∈ frontier Ω) {ρ lam Λ Mt C₁ ϱ : ℝ}
    (hC₁ : PointwiseC2AlphaBoundSep d α ρ lam Λ Mt C₁) (hρ0 : 0 < ρ) (hρμ : ρ ≤ μ / 2) (hρϱ : ρ ≤ ϱ)
    {f u : (E d) → ℝ} (hcvx : ConvexOn ℝ (closure Ω) u) (hcont : ContinuousOn u (closure Ω))
    (hC2 : ContDiffOn ℝ 2 u Ω) (hdet : ∀ x ∈ Ω, (hessianMatrix u x).det = f x)
    (hfb : ∀ x ∈ Ω, lam ≤ f x ∧ f x ≤ Λ) {ps : E d}
    (hps : ∀ y ∈ closure Ω, u z + ⟪ps, y - z⟫ ≤ u y)
    (hpε : ∀ ε : ℝ, 0 < ε → ∃ y ∈ closure Ω, u y < u z + ⟪ps, y - z⟫ + ε * ⟪y - z, ν z⟫)
    (hsep : ∀ y ∈ frontier Ω, ϱ * ‖y - z‖ ^ 2 ≤ u y - u z - ⟪ps, y - z⟫)
    (hup : ∀ x, z + x ∈ frontier Ω → u (z + x) - u z - ⟪ps, x⟫ ≤ ρ⁻¹ * ‖x‖ ^ 2)
    {f₀ : ℝ} (hf₀l : lam ≤ f₀) (hf₀u : f₀ ≤ Λ)
    (hf₀ : ∀ x ∈ Ω, |f x - f₀| ≤ Mt * ‖x - z‖ ^ (α : ℝ))
    {pp : (E d) →L[ℝ] (E d) →L[ℝ] ℝ} (hQn : ‖Q z‖ ≤ Mt) (hppn : ‖pp‖ ≤ Mt)
    (hq : ∀ x, z + x ∈ frontier Ω → ‖x‖ < ρ →
      |⟪x, ν z⟫ - Q z (tang (ν z) x) (tang (ν z) x) / 2| ≤ Mt * ‖x‖ ^ (2 + (α : ℝ)))
    (hpexp : ∀ x, z + x ∈ frontier Ω → ‖x‖ < ρ →
      |u (z + x) - u z - ⟪ps, x⟫ - pp (tang (ν z) x) (tang (ν z) x) / 2| ≤
        Mt * ‖x‖ ^ (2 + (α : ℝ))) :
    ∃ (c : ℝ) (b : E d) (A : (E d) →L[ℝ] E d), (∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) ∧
      A.det = f₀ ∧ ‖A‖ ≤ C₁ ∧ ∀ x ∈ Ω, ‖x - z‖ < ρ →
        |u x - (u z + c + ⟪ps + b, x - z⟫ + ⟪A (x - z), x - z⟫ / 2)| ≤
          C₁ * ‖x - z‖ ^ (2 + (α : ℝ)) := by
  have hμ := h.μ_pos
  have hν := h.norm_normal z hz
  set Ω' : Set (E d) := (fun y => z + y) ⁻¹' Ω with hΩ'
  set u' : (E d) → ℝ := fun y => u (z + y) - u z - ⟪ps, y⟫ with hu'
  have hcl : closure Ω' = (fun y => z + y) ⁻¹' closure Ω :=
    ((Homeomorph.addLeft z).preimage_closure Ω).symm
  have hfr : frontier Ω' = (fun y => z + y) ⁻¹' frontier Ω :=
    ((Homeomorph.addLeft z).preimage_frontier Ω).symm
  have hcontT : Continuous fun y : E d => z + y := continuous_const.add continuous_id
  have H1 : ball (ρ • ν z) ρ ⊆ Ω' := by
    intro x hx
    show z + x ∈ Ω
    apply h.ball_subset z hz
    rw [mem_ball, dist_eq_norm] at hx ⊢
    have e : z + x - (z + μ • ν z) = (x - ρ • ν z) + (ρ - μ) • ν z := by
      rw [sub_smul]; abel
    rw [e]
    calc ‖(x - ρ • ν z) + (ρ - μ) • ν z‖ ≤ ‖x - ρ • ν z‖ + ‖(ρ - μ) • ν z‖ := norm_add_le _ _
      _ < ρ + (μ - ρ) := by
        rw [norm_smul, hν, mul_one, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        linarith
      _ = μ := by ring
  have H2 : Ω' ⊆ {x | 0 < ⟪x, ν z⟫} ∩ ball 0 ρ⁻¹ := by
    intro x hx
    refine ⟨?_, ?_⟩
    · have := h.inner_pos hz (show z + x ∈ Ω from hx)
      simpa using this
    · have := h.norm_sub_le hz (subset_closure (show z + x ∈ Ω from hx))
      rw [add_sub_cancel_left] at this
      rw [mem_ball, dist_zero_right]
      exact this.trans_lt (inv_strictAnti₀ hρ0 (by linarith))
  have H3 : ConvexOn ℝ (closure Ω') u' := by
    rw [hcl]; exact convexOn_sub_affine (hcvx.translate_right z) (u z) ps
  have H4 : ContinuousOn u' (closure Ω') := by
    rw [hcl]
    exact ((hcont.comp hcontT.continuousOn fun y hy => hy).sub continuousOn_const).sub
      (continuous_const.inner continuous_id).continuousOn
  have H5 : ∀ x ∈ Ω', (hessianMatrix u' x).det = f (z + x) := fun x hx => by
    rw [hu', hessianMatrix_shift h.isOpen hC2 z ps hx]; exact hdet _ hx
  have H6 : ∀ x ∈ closure Ω', 0 ≤ u' x := by
    intro x hx
    rw [hcl] at hx
    have := hps (z + x) hx
    rw [add_sub_cancel_left] at this
    show 0 ≤ u (z + x) - u z - ⟪ps, x⟫
    linarith
  have H7 : ∀ ε : ℝ, 0 < ε → ∃ x ∈ closure Ω', u' x < ε * ⟪x, ν z⟫ := by
    intro ε hε
    obtain ⟨y, hy, hlt⟩ := hpε ε hε
    refine ⟨y - z, by rw [hcl]; simpa using hy, ?_⟩
    show u (z + (y - z)) - u z - ⟪ps, y - z⟫ < ε * ⟪y - z, ν z⟫
    rw [add_sub_cancel]
    linarith
  have H8 : ∀ x ∈ frontier Ω', ρ * ‖x‖ ^ 2 ≤ u' x ∧ (⟪x, ν z⟫ ≤ ρ → u' x ≤ ρ⁻¹ * ‖x‖ ^ 2) := by
    intro x hx
    rw [hfr] at hx
    refine ⟨?_, fun _ => hup x hx⟩
    have := hsep (z + x) hx
    rw [add_sub_cancel_left] at this
    show ρ * ‖x‖ ^ 2 ≤ u (z + x) - u z - ⟪ps, x⟫
    have : ρ * ‖x‖ ^ 2 ≤ ϱ * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hρϱ (sq_nonneg _)
    linarith
  have H9 : ∀ x ∈ Ω' ∩ ball 0 ρ, |f (z + x) - f₀| ≤ Mt * ‖x‖ ^ (α : ℝ) := by
    intro x hx
    have := hf₀ (z + x) hx.1
    rwa [add_sub_cancel_left] at this
  have H10 : ∀ x ∈ frontier Ω' ∩ ball 0 ρ,
      |⟪x, ν z⟫ - Q z (tang (ν z) x) (tang (ν z) x) / 2| ≤ Mt * ‖x‖ ^ (2 + (α : ℝ)) := by
    intro x hx
    rw [hfr] at hx
    exact hq x hx.1 (mem_ball_zero_iff.1 hx.2)
  have H11 : ∀ x ∈ frontier Ω' ∩ ball 0 ρ,
      |u' x - pp (tang (ν z) x) (tang (ν z) x) / 2| ≤ Mt * ‖x‖ ^ (2 + (α : ℝ)) := by
    intro x hx
    rw [hfr] at hx
    exact hpexp x hx.1 (mem_ball_zero_iff.1 hx.2)
  obtain ⟨c₀, b₀, A, hAs, hAdet, hAn, hAexp⟩ := hC₁ (ν z) hν Ω' u' (fun y => f (z + y)) f₀
    (Q z) pp (h.isOpen.preimage hcontT) (h.convex.translate_preimage_right z) H1 H2 H3 H4
    (contDiffOn_shift hC2 z ps) H5 (fun x hx => hfb _ hx) H6 (by simp [hu']) H7 H8 hf₀l hf₀u
    H9 hQn hppn H10 H11
  refine ⟨c₀, b₀, A, hAs, hAdet, hAn, fun x hx hxr => ?_⟩
  have h1 := hAexp (x - z) ⟨show z + (x - z) ∈ Ω by rwa [add_sub_cancel],
    by rwa [mem_ball_zero_iff]⟩
  simp only [hu', add_sub_cancel] at h1
  have e : u x - (u z + c₀ + ⟪ps + b₀, x - z⟫ + ⟪A (x - z), x - z⟫ / 2) =
      u x - u z - ⟪ps, x - z⟫ - (c₀ + ⟪b₀, x - z⟫ + ⟪A (x - z), x - z⟫ / 2) := by
    rw [inner_add_left]; ring
  rw [e]
  exact h1

/-- **Savin's Theorem 7.1 at every boundary point**, from the premise `PointwiseC2AlphaSep` (lower
separation on all of `∂Ω`). Constants `r, C` depend only on the data (`Ω, α, M_φ, λ, L, P, ϱ, K`).
-/
theorem exists_boundary_expansion {α : ℝ≥0} (hα0 : 0 < α) (hα1 : (α : ℝ) ≤ 1)
    (h71 : PointwiseC2AlphaSep d α) {Ω : Set (E d)} (hΩ : IsUniformlyConvexDomain 2 α Ω)
    {φ : (E d) → ℝ} {Mφ : ℝ}
    (hφ : ∀ z ∈ frontier Ω, ∃ (g : E d) (B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ), ‖g‖ ≤ Mφ ∧
      ‖B‖ ≤ Mφ ∧ ∀ x ∈ frontier Ω,
        |φ x - φ z - ⟪g, x - z⟫ - B (x - z) (x - z) / 2| ≤ Mφ * ‖x - z‖ ^ (2 + (α : ℝ)))
    {lam L P ϱ : ℝ} (hlam : 0 < lam) (hϱ : 0 < ϱ) (K : ℝ≥0) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ f u : (E d) → ℝ, ConvexOn ℝ (closure Ω) u →
      ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω →
      (∀ x ∈ Ω, (hessianMatrix u x).det = f x) → (∀ x ∈ Ω, lam ≤ f x) →
      HolderNormLE 0 α Ω f K → (∀ x ∈ frontier Ω, u x = φ x) →
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |u y - u x| ≤ L * ‖y - x‖) →
      (∀ z ∈ frontier Ω, ∃ p : E d, ‖p‖ ≤ P ∧ ∀ y ∈ closure Ω, u z + ⟪p, y - z⟫ ≤ u y) →
      (∀ z ∈ frontier Ω, ∀ p : E d, (∀ y ∈ closure Ω, u z + ⟪p, y - z⟫ ≤ u y) →
        ∀ y ∈ frontier Ω, ϱ * ‖y - z‖ ^ 2 ≤ u y - u z - ⟪p, y - z⟫) →
      ∀ z ∈ frontier Ω, ∃ (f₀ c : ℝ) (b : E d) (A : (E d) →L[ℝ] E d),
        (∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) ∧ A.det = f₀ ∧ lam ≤ f₀ ∧ f₀ ≤ K ∧
        (∀ x ∈ Ω, |f x - f₀| ≤ K * ‖x - z‖ ^ (α : ℝ)) ∧ ‖A‖ ≤ C ∧
        ∀ x ∈ Ω, ‖x - z‖ < r →
          |u x - (c + ⟪b, x - z⟫ + ⟪A (x - z), x - z⟫ / 2)| ≤ C * ‖x - z‖ ^ (2 + (α : ℝ)) := by
  obtain ⟨μ, M, ν, Q, h⟩ := hΩ.exists_uniformBoundaryGeometry hα0
  have hμ := h.μ_pos
  have hμi : 0 < μ⁻¹ := inv_pos.2 hμ
  have hM := h.M_nonneg
  set L₀ := max L 0 with hL₀
  set P₀ := max P 0 with hP₀
  set Mφ₀ := max Mφ 0 with hMφ₀
  set Cw := Mφ₀ + 2 * L₀ + 2 * P₀ with hCw
  set Cd := M + 3 / 2 * μ⁻¹ * (μ⁻¹ / 2 + M) with hCd
  set M₁ := Cw * Cd + 3 / 2 * Mφ₀ * (μ⁻¹ / 2 + M) + Mφ₀ with hM₁
  set NQu := Mφ₀ + Cw * μ⁻¹ with hNQu
  set U := NQu / 2 + M₁ + 2 * L₀ + 2 * P₀ + 1 with hU
  have hL₀0 : 0 ≤ L₀ := le_max_right _ _
  have hP₀0 : 0 ≤ P₀ := le_max_right _ _
  have hMφ₀0 : 0 ≤ Mφ₀ := le_max_right _ _
  have hCw0 : 0 ≤ Cw := by positivity
  have hCd0 : 0 ≤ Cd := by positivity
  have hM₁0 : 0 ≤ M₁ := by positivity
  have hNQu0 : 0 ≤ NQu := by positivity
  have hU1 : 1 ≤ U := by rw [hU]; have : 0 ≤ NQu / 2 := by positivity
                         linarith
  have hU0 : 0 < U := by linarith
  set ρ := min (min (μ / 2) ϱ) (min 1 U⁻¹) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min (by linarith) hϱ) (lt_min one_pos (inv_pos.2 hU0))
  have hρμ : ρ ≤ μ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hρϱ : ρ ≤ ϱ := (min_le_left _ _).trans (min_le_right _ _)
  have hρ1 : ρ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hρU : U ≤ ρ⁻¹ := by
    have := inv_anti₀ hρ0 ((min_le_right _ _).trans (min_le_right _ _) : ρ ≤ U⁻¹)
    rwa [inv_inv] at this
  set Mt := max (max μ⁻¹ NQu) (max (max (K : ℝ) M₁) Cd) with hMt
  have hMt0 : 0 ≤ Mt := hμi.le.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hMtμ : μ⁻¹ ≤ Mt := (le_max_left _ _).trans (le_max_left _ _)
  have hMtN : NQu ≤ Mt := (le_max_right _ _).trans (le_max_left _ _)
  have hMtK : (K : ℝ) ≤ Mt := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hMtM₁ : M₁ ≤ Mt := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hMtCd : Cd ≤ Mt := (le_max_right _ _).trans (le_max_right _ _)
  unfold PointwiseC2AlphaSep at h71
  obtain ⟨C₁, hC₁⟩ := h71 ρ lam (max lam K) Mt hρ0 hlam (le_max_left _ _) hMt0
  refine ⟨ρ, max C₁ 0, hρ0, le_max_right _ _, ?_⟩
  intro f u hcvx hcont hC2 hdet hlo hfK hbd hLip hsupp hsep z hz
  have hν := h.norm_normal z hz
  have hzc : z ∈ closure Ω := frontier_subset_closure hz
  obtain ⟨p₀, hp₀n, hp₀⟩ := hsupp z hz
  have hzν : z + μ • ν z ∈ closure Ω :=
    subset_closure (h.ball_subset z hz (mem_ball_self hμ))
  obtain ⟨s, hs0, hsL, hps, hpε⟩ := exists_boundary_slope hμ hν hzν hzc hLip hp₀
  set ps := p₀ + s • ν z with hpsdef
  have hpsn : ‖ps‖ ≤ L₀ + 2 * P₀ := by
    have h1 := norm_add_le p₀ (s • ν z)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0, hν, mul_one] at h1
    have : ‖p₀‖ ≤ P₀ := hp₀n.trans (le_max_left _ _)
    have : L ≤ L₀ := le_max_left _ _
    linarith
  -- the value `f₀`
  have hfhol : ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ (K : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
    intro x hx y hy
    have := Compat.abs_sub_le_of_holderNormLE_zero hfK hx hy
    rwa [dist_eq_norm] at this
  have hfb : ∀ x ∈ Ω, lam ≤ f x ∧ f x ≤ K := fun x hx => ⟨hlo x hx, le_of_holderNormLE_zero hfK hx⟩
  obtain ⟨f₀, hf₀l, hf₀u, hf₀⟩ := exists_holder_limit (by exact_mod_cast hα0) hfhol hfb hzc
  -- boundary data
  obtain ⟨g, B, hg, hB, hexpφ⟩ := hφ z hz
  have hexp : ∀ x ∈ frontier Ω,
      |u x - u z - ⟪g, x - z⟫ - B (x - z) (x - z) / 2| ≤ Mφ₀ * ‖x - z‖ ^ (2 + (α : ℝ)) := by
    intro x hx
    rw [hbd x hx, hbd z hz]
    exact (hexpφ x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hB₀ : ‖B‖ ≤ Mφ₀ := hB.trans (le_max_left _ _)
  have hgp : ‖g - ps‖ ≤ Cw := by
    have := norm_sub_le g ps
    have : ‖g‖ ≤ Mφ₀ := hg.trans (le_max_left _ _)
    rw [hCw]; linarith
  set c := ⟪g - ps, ν z⟫ with hc
  have hc_le : |c| ≤ Cw := by
    have := abs_real_inner_le_norm (g - ps) (ν z)
    rw [hν, mul_one] at this; exact this.trans hgp
  set pp := B + c • Q z with hpp
  have hppn : ‖pp‖ ≤ NQu := by
    have h1 := norm_add_le B (c • Q z)
    have h1' := ContinuousLinearMap.opNorm_smul_le c (Q z)
    rw [Real.norm_eq_abs] at h1'
    have h2 : |c| * ‖Q z‖ ≤ Cw * μ⁻¹ :=
      mul_le_mul hc_le (h.norm_quadForm_le z hz) (norm_nonneg (Q z)) hCw0
    rw [hNQu]; linarith
  have hNU : NQu / 2 + M₁ ≤ U := by rw [hU]; linarith
  have hLU : 2 * L₀ + 2 * P₀ ≤ U := by
    rw [hU]; have : 0 ≤ NQu / 2 := by positivity
    linarith
  have hup : ∀ x, z + x ∈ frontier Ω → u (z + x) - u z - ⟪ps, x⟫ ≤ ρ⁻¹ * ‖x‖ ^ 2 :=
    shift_upper_bound hα1 h hz hB₀ hgp hps hexp hppn hLip hzc hpsn (le_max_left _ _)
      hNU hLU hρU hM₁0 hNQu0
  have hq : ∀ x, z + x ∈ frontier Ω → ‖x‖ < ρ →
      |⟪x, ν z⟫ - Q z (tang (ν z) x) (tang (ν z) x) / 2| ≤ Mt * ‖x‖ ^ (2 + (α : ℝ)) := by
    intro x hx hxρ
    have := h.abs_inner_sub_tangential_le hα1 hz hx (by simpa using hxρ.le.trans hρ1)
    simp only [add_sub_cancel_left] at this
    exact this.trans (mul_le_mul_of_nonneg_right hMtCd (by positivity))
  have hpexp : ∀ x, z + x ∈ frontier Ω → ‖x‖ < ρ →
      |u (z + x) - u z - ⟪ps, x⟫ - pp (tang (ν z) x) (tang (ν z) x) / 2| ≤
        Mt * ‖x‖ ^ (2 + (α : ℝ)) := by
    intro x hx hxρ
    have := abs_sub_tang_le hα1 h hz hB₀ hgp hps hexp hx (by simpa using hxρ.le.trans hρ1)
    simp only [add_sub_cancel_left] at this
    exact this.trans (mul_le_mul_of_nonneg_right hMtM₁ (by positivity))
  obtain ⟨c₀, b₀, A, hAs, hAdet, hAn, hAexp⟩ :=
      exists_expansion_at_boundary_point h hz hC₁ hρ0 hρμ hρϱ hcvx hcont
    hC2 hdet (fun x hx => ⟨hlo x hx, (le_of_holderNormLE_zero hfK hx).trans (le_max_right _ _)⟩)
    hps hpε (hsep z hz ps hps) hup hf₀l (hf₀u.trans (le_max_right _ _))
    (fun x hx => (hf₀ x hx).trans (mul_le_mul_of_nonneg_right hMtK (by positivity)))
    ((h.norm_quadForm_le z hz).trans hMtμ) (hppn.trans hMtN) hq hpexp
  exact ⟨f₀, u z + c₀, ps + b₀, A, hAs, hAdet, hf₀l, hf₀u, hf₀,
    hAn.trans (le_max_left _ _), fun x hx hxr =>
      (hAexp x hx hxr).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩

end MongeAmpere.GlobalRegularity

end
