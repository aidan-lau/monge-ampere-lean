/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorW2p.IsSmoothUniformlyConvexDomain
public import Mathlib.Analysis.Convex.Gauge
import MongeAmpere.Basic.Hessian
import MongeAmpere.Viscosity.Stability
import MongeAmpere.Convex.ConvexGeometry
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Lemma M, Step 1: smooth uniformly convex approximating domains

Step 1 of the proof of Lemma M (`w2p:lemM:step1`): for a normalized domain `Ω` with gauge `g` and
`0 < τ ≤ 1/4`, the sublevel set `Ω^τ = {G_τ < 1 - τ}` of the smooth convex function
`G_τ = g * φ_η + η |x|²` (`η = τ / (1 + n²)`, `φ_η` a mollifier supported in `B_η`) is a smooth
uniformly convex domain in the sense of the public class `MongeAmpere.IsSmoothUniformlyConvexDomain`
(defining function `r = G_τ - (1 - τ)` on `O = ℝⁿ`), with `(1 - 2τ) Ω ⊆ Ω^τ`, `closure Ω^τ ⊆ Ω`,
every boundary point of `Ω^τ` within `2nτ` of `∂Ω`, and `Ω_σ ⊆ Ω^τ` when `τ < σ / (4n)`.

## Main results

* `exists_isApproximatingDomain`: Step 1 (`w2p:lemM:step1`).
* `convexOn_gradient_support`: the first-order inequality for a differentiable convex function.
-/

public section

namespace MongeAmpere

open Set Metric MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff Convolution Pointwise

variable {n : ℕ}

/-- The first-order inequality for a convex function differentiable at `x`:
`u x + ⟪∇u(x), y - x⟫ ≤ u y` for `x, y ∈ D`. -/
theorem convexOn_gradient_support {D : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ConvexOn ℝ D u) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ D) (hy : y ∈ D) (hd : DifferentiableAt ℝ u x) :
    u x + ⟪gradient u x, y - x⟫_ℝ ≤ u y := by
  let L := AffineMap.lineMap (k := ℝ) x y
  have hpre : Icc (0 : ℝ) 1 ⊆ L ⁻¹' D :=
    fun _ ht ↦ hu.1.segment_subset hx hy (lineMap_mem_segment ℝ x y ht)
  have hconvex : ConvexOn ℝ (Icc (0 : ℝ) 1) (u ∘ L) :=
    (hu.comp_affineMap L).subset hpre (convex_Icc _ _)
  have hL : HasDerivAt L (y - x) 0 := AffineMap.hasDerivAt_lineMap
  have hderiv : HasDerivAt (u ∘ L) ⟪gradient u x, y - x⟫_ℝ 0 := by
    rw [inner_gradient_left]
    exact hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hL (by simp [L])
  have hs := hconvex.le_slope_of_hasDerivAt
    (x := 0) (y := 1) (by norm_num) (by norm_num) zero_lt_one hderiv
  simp [Function.comp_apply, slope_def_field, L] at hs
  rw [inner_gradient_left, map_sub]
  linarith

/-! ### The gauge of a normalized domain -/

section Gauge

variable {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- A set containing the unit ball is a neighbourhood of `0`. -/
theorem nhds_zero_of_ball (hB1 : ball 0 1 ⊆ Ω) : Ω ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)) :=
  Filter.mem_of_superset (ball_mem_nhds 0 one_pos) hB1

/-- The gauge of a convex set containing the unit ball is `1`-Lipschitz. -/
theorem gauge_lipschitz (hΩc : Convex ℝ Ω) (hB1 : ball 0 1 ⊆ Ω) :
    LipschitzWith 1 (gauge Ω) := by
  have := hΩc.lipschitzWith_gauge (r := 1) one_pos (by simpa using hB1)
  simpa using this

/-- For `Ω ⊆ B_n`, `|x| ≤ n g(x)` (`w2p:lemM:step1`, gauge facts). -/
theorem norm_le_mul_gauge (hB1 : ball 0 1 ⊆ Ω) (hBn : Ω ⊆ ball 0 n) (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) : ‖x‖ ≤ n * gauge Ω x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := le_gauge_of_subset_closedBall (x := x)
    (absorbent_nhds_zero (nhds_zero_of_ball hB1)) hn'.le (hBn.trans ball_subset_closedBall)
  rw [div_le_iff₀ hn'] at h
  linarith

/-- For `B_1 ⊆ Ω`, `g(x) ≤ |x|`. -/
theorem gauge_le_norm (hB1 : ball 0 1 ⊆ Ω) (x : EuclideanSpace ℝ (Fin n)) :
    gauge Ω x ≤ ‖x‖ := by
  have := mul_gauge_le_norm (r := 1) (x := x) hB1
  simpa using this

/-- An open convex set containing the unit ball is `{g < 1}`. -/
theorem gauge_lt_one_iff (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hB1 : ball 0 1 ⊆ Ω)
    {x : EuclideanSpace ℝ (Fin n)} : gauge Ω x < 1 ↔ x ∈ Ω := by
  rw [gauge_lt_one_iff_mem_interior hΩc (nhds_zero_of_ball hB1), hΩo.interior_eq]

/-- The gauge of a convex set containing the unit ball is convex. -/
theorem gauge_convexOn (hΩc : Convex ℝ Ω) (hB1 : ball 0 1 ⊆ Ω) :
    ConvexOn ℝ univ (gauge Ω) := by
  have hab : Absorbent ℝ Ω := absorbent_nhds_zero (nhds_zero_of_ball hB1)
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  calc gauge Ω (a • x + b • y) ≤ gauge Ω (a • x) + gauge Ω (b • y) := gauge_add_le hΩc hab _ _
    _ = a • gauge Ω x + b • gauge Ω y := by
      rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb]

end Gauge

/-! ### Mollification -/

section Mollify

/-- The convolution of a convex continuous function with a nonnegative continuous compactly
supported kernel is convex. -/
private theorem convexOn_convolution {φ g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφc : Continuous φ) (hφs : HasCompactSupport φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hgc : Continuous g) (hg : ConvexOn ℝ univ g) :
    ConvexOn ℝ univ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) := by
  have hint : ∀ x : EuclideanSpace ℝ (Fin n), Integrable (fun t => φ t * g (x - t)) := by
    intro x
    exact (hφc.mul (hgc.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hφs.mul_right)
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hpt : ∀ t, φ t * g (a • x + b • y - t) ≤ a * (φ t * g (x - t)) + b * (φ t * g (y - t)) := by
    intro t
    have e : a • x + b • y - t = a • (x - t) + b • (y - t) := by
      have ht : t = (a + b) • t := by rw [hab, one_smul]
      conv_lhs => rw [ht]
      module
    have := hg.2 (mem_univ (x - t)) (mem_univ (y - t)) ha hb hab
    rw [e]
    simp only [smul_eq_mul] at this
    nlinarith [hφ0 t]
  refine (integral_mono (hint _) (((hint x).const_mul a).add ((hint y).const_mul b)) hpt).trans
    (le_of_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_add ((hint x).const_mul a) ((hint y).const_mul b), integral_const_mul,
    integral_const_mul]

end Mollify

/-- The mollified gauge: for `η > 0` there is a smooth convex function within `η` of the gauge
of `Ω` (`w2p:lemM:step1`, `g_η = g * φ_η`). -/
private theorem exists_smooth_convex_near_gauge {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩc : Convex ℝ Ω) (hB1 : ball 0 1 ⊆ Ω) {η : ℝ} (hη : 0 < η) :
    ∃ gη : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ gη ∧ ConvexOn ℝ univ gη ∧
      ∀ x, |gη x - gauge Ω x| ≤ η := by
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    ⟨η / 2, η, by positivity, by linarith⟩
  have hlip := gauge_lipschitz hΩc hB1
  have hgc : Continuous (gauge Ω) := hlip.continuous
  refine ⟨φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gauge Ω, ?_, ?_, ?_⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hgc.locallyIntegrable
  · exact convexOn_convolution φ.continuous_normed φ.hasCompactSupport_normed
      φ.nonneg_normed hgc (gauge_convexOn hΩc hB1)
  · intro x
    rw [← Real.dist_eq]
    refine φ.dist_normed_convolution_le hgc.aestronglyMeasurable fun y hy => ?_
    have h1 := hlip.dist_le_mul y x
    simp only [NNReal.coe_one, one_mul] at h1
    exact h1.trans (mem_ball.1 hy).le

/-- The Hessian of `x ↦ f x + c ‖x‖²` for smooth `f`. -/
private theorem hessian_inner_add_sq {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ∞ f)
    (c : ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    ⟪hessian (fun y => f y + c * ‖y‖ ^ 2) x v, v⟫_ℝ = ⟪hessian f x v, v⟫_ℝ + 2 * c * ‖v‖ ^ 2 := by
  obtain ⟨q, hq⟩ : ∃ q : EuclideanSpace ℝ (Fin n) → ℝ,
      q = fun x => (2 * c) / 2 * ‖x - 0‖ ^ 2 + ⟪(0 : EuclideanSpace ℝ (Fin n)), x⟫_ℝ + 0 :=
    ⟨_, rfl⟩
  have hqe : (fun y => f y + c * ‖y‖ ^ 2) = f + q := by
    funext y; simp [hq]
  have hqc : ContDiff ℝ ∞ q := hq ▸ contDiff_quadratic _ _ _ _
  have hd1 : ∀ {h : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ ∞ h →
      Differentiable ℝ (fderiv ℝ h) := fun {h} hh =>
    (hh.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have hfd : fderiv ℝ (f + q) = fderiv ℝ f + fderiv ℝ q := by
    funext y
    exact fderiv_add (hf.differentiable (by simp) y) (hqc.differentiable (by simp) y)
  have hqq : fderiv ℝ (fderiv ℝ q) x v v = 2 * c * ‖v‖ ^ 2 := by
    rw [← hessian_inner, hq, hessian_quadratic]
    simp [real_inner_smul_left]
  rw [hqe, hessian_inner, hessian_inner, hfd, fderiv_add (hd1 hf x) (hd1 hqc x)]
  simp only [add_apply, hqq]

/-- The conclusions of Lemma M, Step 1 (`w2p:lemM:step1`) for a domain `Ωτ` approximating the
normalized domain `Ω` at scale `τ`: `Ωτ` is in the class of (F7)/(F8a),
`(1 - 2τ) Ω ⊆ Ωτ`, `closure Ωτ ⊆ Ω`, every point of `∂Ωτ` is within `2nτ` of a point of `∂Ω`,
and `Ω_σ ⊆ Ωτ` whenever `0 < σ < 1` and `τ < σ / (4n)`. -/
@[expose] def IsApproximatingDomain (Ω : Set (EuclideanSpace ℝ (Fin n))) (τ : ℝ)
    (Ωτ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  MongeAmpere.IsSmoothUniformlyConvexDomain Ωτ ∧ (1 - 2 * τ) • Ω ⊆ Ωτ ∧
    closure Ωτ ⊆ Ω ∧ (∀ x ∈ frontier Ωτ, ∃ z ∈ frontier Ω, dist x z ≤ 2 * n * τ) ∧
    ∀ σ : ℝ, 0 < σ → σ < 1 → τ < σ / (4 * n) →
      {x ∈ Ω | σ < infDist x (frontier Ω)} ⊆ Ωτ

/-- **Lemma M, Step 1** (`w2p:lemM:step1`). Let `n ≥ 2`, `Ω` a normalized domain and
`0 < τ ≤ 1/4`. There is a smooth convex `G` (the source's `G_τ = g * φ_η + η|x|²`) whose
sublevel set `Ω^τ = {G < 1 - τ}` is a bounded convex domain with `C^∞` boundary of positive
principal curvatures (`MongeAmpere.IsSmoothUniformlyConvexDomain`, the class of (F7)/(F8a)),
with `(1 - 2τ) Ω ⊆ Ω^τ`, `closure Ω^τ ⊆ Ω`, every point of `∂Ω^τ` within `2nτ` of a point
of `∂Ω`, and
`Ω_σ ⊆ Ω^τ` whenever `0 < σ < 1` and `τ < σ / (4n)`. -/
theorem exists_isApproximatingDomain (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω)
    (hΩc : Convex ℝ Ω) (hB1 : ball 0 1 ⊆ Ω) (hBn : Ω ⊆ ball 0 n) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ : τ ≤ 1 / 4) :
    ∃ (G : EuclideanSpace ℝ (Fin n) → ℝ) (Ωτ : Set (EuclideanSpace ℝ (Fin n))),
      ContDiff ℝ ∞ G ∧ ConvexOn ℝ univ G ∧ Ωτ = {x | G x < 1 - τ} ∧
          IsApproximatingDomain Ω τ Ωτ := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set η : ℝ := τ / (1 + (n : ℝ) ^ 2) with hη_def
  have hden : (0 : ℝ) < 1 + (n : ℝ) ^ 2 := by positivity
  have hη : 0 < η := div_pos hτ0 hden
  have hηn : η * (1 + (n : ℝ) ^ 2) = τ := by rw [hη_def]; field_simp
  have hητ : η * 5 ≤ τ := by
    have : (5 : ℝ) ≤ 1 + (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  obtain ⟨gη, hgs, hgcv, hgη⟩ := exists_smooth_convex_near_gauge hΩc hB1 hη
  set g := gauge Ω with hg_def
  set G : EuclideanSpace ℝ (Fin n) → ℝ := fun y => gη y + η * ‖y‖ ^ 2 with hG_def
  have hGs : ContDiff ℝ ∞ G := hgs.add (contDiff_const.mul (contDiff_norm_sq ℝ))
  have hGcv : ConvexOn ℝ univ G := by
    refine hgcv.add (ConvexOn.smul hη.le ?_)
    exact (convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2)
  set Ωτ : Set (EuclideanSpace ℝ (Fin n)) := {x | G x < 1 - τ} with hΩτ
  have hΩτo : IsOpen Ωτ := isOpen_lt hGs.continuous continuous_const
  have hgle : ∀ x, g x ≤ gη x + η := fun x => by linarith [(abs_le.1 (hgη x)).1]
  have hgge : ∀ x, gη x ≤ g x + η := fun x => by linarith [(abs_le.1 (hgη x)).2]
  have hnorm : ∀ x, ‖x‖ ≤ n * g x := norm_le_mul_gauge hB1 hBn (by omega)
  have hmemΩ : ∀ {x}, g x < 1 ↔ x ∈ Ω := gauge_lt_one_iff hΩo hΩc hB1
  -- the closure of `Ω^τ` lies in `{g ≤ 1 - τ/2} ⊆ Ω`
  have hcl_le : ∀ x ∈ closure Ωτ, G x ≤ 1 - τ := fun x hx =>
    closure_lt_subset_le hGs.continuous continuous_const hx
  have hcl_g : ∀ x ∈ closure Ωτ, g x < 1 := by
    intro x hx
    have h1 := hcl_le x hx
    have h2 := hgle x
    have h3 : 0 ≤ η * ‖x‖ ^ 2 := by positivity
    simp only [hG_def] at h1
    linarith
  have hclΩ : closure Ωτ ⊆ Ω := fun x hx => hmemΩ.1 (hcl_g x hx)
  -- points with `g < 1 - 2τ` lie in `Ω^τ`
  have hin : ∀ x, g x < 1 - 2 * τ → x ∈ Ωτ := by
    intro x hx
    have hxn : ‖x‖ ≤ n := by
      have := hnorm x
      have : g x ≤ 1 := by linarith
      nlinarith
    have hx2 : ‖x‖ ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxn 2
    change gη x + η * ‖x‖ ^ 2 < 1 - τ
    have := hgge x
    nlinarith
  have hscale : (1 - 2 * τ) • Ω ⊆ Ωτ := by
    rintro _ ⟨x, hx, rfl⟩
    refine hin _ ?_
    rw [hg_def, gauge_smul_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - 2 * τ), smul_eq_mul]
    have := hmemΩ.2 hx
    have h12 : 0 < 1 - 2 * τ := by linarith
    nlinarith
  have hG0 : G 0 < 1 - τ := by
    have := hgge 0
    simp only [hG_def, norm_zero, hg_def, gauge_zero] at this ⊢
    nlinarith
  have hfr : ∀ x ∈ frontier Ωτ, G x = 1 - τ := by
    intro x hx
    rw [hΩτo.frontier_eq] at hx
    exact le_antisymm (hcl_le x hx.1) (not_lt.1 hx.2)
  have hΩτ_ne : Ωτ.Nonempty := ⟨0, hG0⟩
  refine ⟨G, Ωτ, hGs, hGcv, rfl, ?_⟩
  refine ⟨⟨hΩτo, hΩτ_ne, ?_, ?_, ?_⟩, hscale, hclΩ, ?_, ?_⟩
  · exact (isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (r := n)).subset
      (subset_closure.trans (hclΩ.trans hBn))
  · simpa [hΩτ] using hGcv.convex_lt (1 - τ)
  · refine ⟨univ, fun y => G y - (1 - τ), isOpen_univ, subset_univ _,
      (hGs.sub contDiff_const).contDiffOn, ?_, ?_⟩
    · ext y; simp [hΩτ]
    intro x hx
    have hgr : gradient (fun y => G y - (1 - τ)) x = gradient G x := by
      simp only [gradient, fderiv_sub_const]
    have hgr' : gradient (fun y => G y - (1 - τ)) = gradient G := by
      funext y; simp only [gradient, fderiv_sub_const]
    refine ⟨?_, fun v hv _ => ?_⟩
    · rw [hgr]
      intro h0
      have hsup := convexOn_gradient_support hGcv (mem_univ x) (mem_univ 0)
        (hGs.differentiable (by simp) x)
      rw [h0, inner_zero_left, add_zero, hfr x hx] at hsup
      linarith
    · rw [hgr']
      change 0 < ⟪hessian (fun y => gη y + η * ‖y‖ ^ 2) x v, v⟫_ℝ
      rw [hessian_inner_add_sq hgs η x v]
      have h1 : 0 ≤ ⟪hessian gη x v, v⟫_ℝ :=
        hessian_inner_nonneg_of_convexOn (hgs.contDiffAt.of_le (by simp))
          ⟨univ, univ_mem, hgcv⟩ v
      have h2 : 0 < ‖v‖ := norm_pos_iff.2 hv
      positivity
  · -- boundary points of `Ω^τ` are within `2nτ` of `∂Ω`
    intro x hx
    have hxcl : x ∈ closure Ωτ := frontier_subset_closure hx
    have hg1 : g x < 1 := hcl_g x hxcl
    have hg2 : 1 - 2 * τ ≤ g x := by
      by_contra h
      have hxin := hin x (not_le.1 h)
      rw [hΩτo.frontier_eq] at hx
      exact hx.2 hxin
    have hgpos : 0 < g x := by linarith
    set z := (g x)⁻¹ • x with hz
    have hgz : g z = 1 := by
      rw [hz, hg_def, gauge_smul_of_nonneg (inv_nonneg.2 hgpos.le), smul_eq_mul,
        inv_mul_cancel₀ hgpos.ne']
    have hzfr : z ∈ frontier Ω :=
      (gauge_eq_one_iff_mem_frontier hΩc (Filter.mem_of_superset (ball_mem_nhds 0 one_pos)
        hB1)).1 hgz
    have hzn : ‖z‖ ≤ n := by have := hnorm z; rw [hgz] at this; linarith
    have hxz : x - z = (g x - 1) • z := by
      rw [hz, sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hgpos.ne', one_smul]
    refine ⟨z, hzfr, ?_⟩
    calc dist x z = (1 - g x) * ‖z‖ := by
          rw [dist_eq_norm, hxz, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
          ring
      _ ≤ (2 * τ) * n := by
        apply mul_le_mul (by linarith) hzn (norm_nonneg _) (by linarith)
      _ = 2 * n * τ := by ring
  · -- `Ω_σ ⊆ Ω^τ` for `τ < σ / (4n)`
    intro σ hσ0 hσ1 hτσ x ⟨hxΩ, hxσ⟩
    have hne : Ω ≠ univ := by
      have : NeZero n := ⟨by omega⟩
      exact MongeAmpere.ne_univ_of_isBounded (isBounded_ball.subset hBn)
    have hball : ball x σ ⊆ Ω :=
      (ball_subset_ball hxσ.le).trans (MongeAmpere.ball_infDist_frontier_subset hΩo hne hxΩ)
    refine hin x ?_
    rcases eq_or_ne x 0 with rfl | hx0
    · simp only [hg_def, gauge_zero]; linarith
    have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    -- choose `σ' < σ` with `τ < σ' / (4n)`
    obtain ⟨σ', hσ'1, hσ'2⟩ : ∃ σ', σ' < σ ∧ τ < σ' / (4 * n) := by
      refine ⟨(σ + 4 * n * τ) / 2, by
        have : 4 * n * τ < σ := by rwa [lt_div_iff₀ (by positivity), mul_comm] at hτσ
        linarith, ?_⟩
      rw [lt_div_iff₀ (by positivity)]
      have : 4 * n * τ < σ := by rwa [lt_div_iff₀ (by positivity), mul_comm] at hτσ
      nlinarith
    have hσ'0 : 0 < σ' := by
      have : 0 < σ' / (4 * n) := hτ0.trans hσ'2
      exact (div_pos_iff_of_pos_right (by positivity)).1 this
    set y := (1 + σ' / ‖x‖) • x with hy
    have hyΩ : y ∈ Ω := by
      refine hball (mem_ball.2 ?_)
      rw [dist_eq_norm, hy, add_smul, one_smul, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hxpos.ne']
      exact hσ'1
    have hgy : g y = (1 + σ' / ‖x‖) * g x := by
      rw [hy, hg_def, gauge_smul_of_nonneg (by positivity), smul_eq_mul]
    have hgy1 := hmemΩ.2 hyΩ
    rw [hgy] at hgy1
    have hgx0 : 0 < g x := by
      have := hnorm x
      by_contra h
      have h' := not_lt.1 h
      nlinarith
    have hgx1 : g x < 1 := hmemΩ.2 hxΩ
    -- `g x * σ' < ‖x‖ * (1 - g x) ≤ n * g x * (1 - g x)`
    have h1 : g x * σ' < ‖x‖ * (1 - g x) := by
      have := hgy1
      rw [add_mul, one_mul, div_mul_eq_mul_div, add_div' _ _ _ hxpos.ne'] at this
      field_simp at this
      nlinarith
    have h2 : ‖x‖ * (1 - g x) ≤ n * g x * (1 - g x) :=
      mul_le_mul_of_nonneg_right (hnorm x) (by linarith)
    have h3 : σ' < n * (1 - g x) := by
      have := h1.trans_le h2
      have h4 : g x * σ' < g x * (n * (1 - g x)) := by linarith
      exact lt_of_mul_lt_mul_left h4 hgx0.le
    have h5 : 4 * n * τ < σ' := by rwa [lt_div_iff₀ (by positivity), mul_comm] at hσ'2
    have h6 : 2 * τ * n < n * (1 - g x) := by nlinarith
    nlinarith

end MongeAmpere

end
