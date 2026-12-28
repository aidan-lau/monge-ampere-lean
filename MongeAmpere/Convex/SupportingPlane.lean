/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.SpecificLimits.Basic
public import MongeAmpere.Statements.StrictConvexity.IsSupportingAt

/-!
# Supporting planes of convex functions

The parts of the standard fact (F1) (`F:conv`) that Corollary 1 (`cor:1`) uses, for a convex
function `u` on an open set `Ω` of `EuclideanSpace ℝ (Fin n)`, phrased with the public predicate
`IsSupportingAt`.

## Main results

* `MongeAmpere.exists_isSupportingAt`: `∂u(x)` is nonempty at every point of `Ω`.
* `MongeAmpere.IsSupportingAt.mul_norm_le`: the gradient bound of (F2) (`F:lip`).
* `MongeAmpere.exists_isSupportingAt_tendsto_subseq`: if `x k → x₀ ∈ Ω` and
  `p k ∈ ∂u(x k)`, a subsequence of `p` converges to an element of `∂u(x₀)`.
* `MongeAmpere.exists_forall_isSupportingAt_norm_sub_lt`: if `∂u(x₀) = {p}`, supporting slopes
  at nearby points are close to `p`.
* `MongeAmpere.hasFDerivAt_of_unique_isSupportingAt`: `u` is differentiable at `x₀` if
  `∂u(x₀)` is a singleton.
* `MongeAmpere.differentiableOn_and_contDiffOn_one_of_unique_isSupportingAt`: if `∂u(x)` has
  at most one element for every `x ∈ Ω`, then `u` is differentiable and `C¹` on `Ω`.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Subtracting an affine function preserves convexity. -/
theorem convexOn_sub_inner_add_const (hu : ConvexOn ℝ Ω u) (p : EuclideanSpace ℝ (Fin n)) (a : ℝ) :
    ConvexOn ℝ Ω (fun x => u x - (⟪p, x⟫_ℝ + a)) := by
  refine ⟨hu.1, fun x hx y hy α β hα hβ hαβ => ?_⟩
  have h := hu.2 hx hy hα hβ hαβ
  have ha : a = α * a + β * a := by rw [← add_mul, hαβ, one_mul]
  simp only [inner_add_right, real_inner_smul_right, smul_eq_mul] at h ⊢
  linarith

/-- (F1) (`F:conv`): a convex function on an open set has a supporting affine function at every
point. -/
theorem exists_isSupportingAt (hΩ : IsOpen Ω) (hu : ConvexOn ℝ Ω u)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) : ∃ p, IsSupportingAt Ω u x₀ p := by
  have hcont : ContinuousOn u Ω := hu.continuousOn hΩ
  obtain ⟨A, hA⟩ : ∃ A : Set (EuclideanSpace ℝ (Fin n) × ℝ), A = {z | z.1 ∈ Ω ∧ u z.1 < z.2} :=
    ⟨_, rfl⟩
  have hAc : Convex ℝ A := hA ▸ hu.convex_strict_epigraph
  have hAo : IsOpen A := by
    have hc : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ => z.2 - u z.1)
        (Prod.fst ⁻¹' Ω) :=
      continuousOn_snd.sub (hcont.comp continuousOn_fst fun z hz => hz)
    have := hc.isOpen_inter_preimage (hΩ.preimage continuous_fst) (isOpen_Ioi (a := 0))
    convert this using 1
    ext z
    simp [hA, sub_pos]
  have hnot : (x₀, u x₀) ∉ A := fun h => by
    rw [hA] at h
    exact lt_irrefl _ h.2
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hAc hAo hnot
  obtain ⟨c, hc⟩ : ∃ c, c = f (0, 1) := ⟨_, rfl⟩
  have hsplit : ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), f (x, t) = f (x, 0) + t * c := by
    intro x t
    have : (x, t) = (x, (0 : ℝ)) + t • ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) := by simp
    rw [this, map_add, map_smul, smul_eq_mul, hc]
  have hmem : ∀ x ∈ Ω, ∀ δ > 0, (x, u x + δ) ∈ A := fun x hx δ hδ => by
    rw [hA]
    exact ⟨hx, by simp [hδ]⟩
  have hc0 : c < 0 := by
    have := hf _ (hmem x₀ hx₀ 1 one_pos)
    rw [hsplit, hsplit x₀ (u x₀)] at this
    nlinarith
  have key : ∀ x ∈ Ω, f (x, 0) + u x * c ≤ f (x₀, 0) + u x₀ * c := by
    intro x hx
    by_contra hcon
    push Not at hcon
    obtain ⟨gap, hgap⟩ : ∃ gap, gap = f (x, 0) + u x * c - (f (x₀, 0) + u x₀ * c) := ⟨_, rfl⟩
    have hgpos : 0 < gap := by rw [hgap]; linarith
    have hδ : 0 < gap / (2 * -c) := div_pos hgpos (by linarith)
    have := hf _ (hmem x hx _ hδ)
    rw [hsplit, hsplit x₀ (u x₀)] at this
    have e : gap / (2 * -c) * c = -gap / 2 := by
      rw [div_mul_eq_mul_div, div_eq_div_iff (by linarith) two_ne_zero]
      ring
    nlinarith
  obtain ⟨φ, hφ⟩ : ∃ φ : StrongDual ℝ (EuclideanSpace ℝ (Fin n)), ∀ v, φ v = f (v, 0) :=
    ⟨f.comp (ContinuousLinearMap.inl ℝ _ ℝ), fun v => rfl⟩
  refine ⟨(-c)⁻¹ • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm φ, ?_⟩
  intro x hx
  have h1 : f (x - x₀, 0) = f (x, 0) - f (x₀, 0) := by
    rw [← map_sub]
    simp
  rw [real_inner_smul_left, InnerProductSpace.toDual_symm_apply, hφ, h1]
  have h2 := key x hx
  have hc' : 0 < -c := by linarith
  have h3 : (-c)⁻¹ * (f (x, 0) - f (x₀, 0)) ≤ u x - u x₀ := by
    rw [inv_mul_le_iff₀ hc']
    linarith
  linarith

/-- (F2) (`F:lip`): if `u - u x ≤ M` on `closedBall x s ⊆ Ω`, every supporting slope `p` at `x`
satisfies `s * ‖p‖ ≤ M`. -/
theorem IsSupportingAt.mul_norm_le {x p : EuclideanSpace ℝ (Fin n)} {s M : ℝ}
    (hp : IsSupportingAt Ω u x p) (hs : 0 ≤ s) (hball : closedBall x s ⊆ Ω)
    (hM : ∀ y ∈ closedBall x s, u y - u x ≤ M) : s * ‖p‖ ≤ M := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simpa using hM x (mem_closedBall_self hs)
  have hpn : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp0
  have hy : x + (s / ‖p‖) • p ∈ closedBall x s := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_div, norm_norm,
      Real.norm_of_nonneg hs, div_mul_cancel₀ _ hpn]
  have h1 := hp _ (hball hy)
  have h2 := hM _ hy
  rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
  have h3 : s / ‖p‖ * ‖p‖ ^ 2 = s * ‖p‖ := by
    field_simp
  linarith

/-- (F1) (`F:conv`), closedness and local boundedness of the subdifferential: if `x k → x₀ ∈ Ω`
and `p k` is a supporting slope at `x k`, then a subsequence of `p` converges to a supporting
slope at `x₀`. -/
theorem exists_isSupportingAt_tendsto_subseq (hΩ : IsOpen Ω) (hu : ConvexOn ℝ Ω u)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) {x p : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto x atTop (𝓝 x₀)) (hp : ∀ k, IsSupportingAt Ω u (x k) (p k)) :
    ∃ p₀, IsSupportingAt Ω u x₀ p₀ ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (p ∘ φ) atTop (𝓝 p₀) := by
  have hcont : ContinuousOn u Ω := hu.continuousOn hΩ
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hx₀)
  obtain ⟨B, hB⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn (hcont.mono hball)
  have hr2 : 0 < r / 2 := half_pos hr
  have hev : ∀ᶠ k in atTop, p k ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * B / (r / 2)) := by
    filter_upwards [hx.eventually (ball_mem_nhds x₀ hr2)] with k hk
    have hsub : closedBall (x k) (r / 2) ⊆ closedBall x₀ r := by
      apply closedBall_subset_closedBall'
      have := mem_ball.1 hk
      linarith
    have := (hp k).mul_norm_le hr2.le (hsub.trans hball) (M := 2 * B) (fun y hy => by
      have h1 := hB y (hsub hy)
      have h2 := hB (x k) (hsub (mem_closedBall_self hr2.le))
      rw [Real.norm_eq_abs] at h1 h2
      linarith [abs_le.1 h1, abs_le.1 h2])
    rw [mem_closedBall_zero_iff, le_div_iff₀ hr2]
    linarith
  obtain ⟨p₀, -, φ, hφ, hlim⟩ := (isCompact_closedBall _ _).tendsto_subseq' hev.frequently
  refine ⟨p₀, ?_, φ, hφ, hlim⟩
  intro y hy
  have hxφ : Tendsto (x ∘ φ) atTop (𝓝 x₀) := hx.comp hφ.tendsto_atTop
  have hux : Tendsto (fun k => u (x (φ k))) atTop (𝓝 (u x₀)) :=
    (hcont.continuousAt (hΩ.mem_nhds hx₀)).tendsto.comp hxφ
  have hlim2 : Tendsto (fun k => u (x (φ k)) + ⟪p (φ k), y - x (φ k)⟫_ℝ) atTop
      (𝓝 (u x₀ + ⟪p₀, y - x₀⟫_ℝ)) :=
    hux.add (hlim.inner (tendsto_const_nhds.sub hxφ))
  exact le_of_tendsto' hlim2 fun k => hp (φ k) y hy

/-- (F1) (`F:conv`): if `p` is the only supporting slope of `u` at `x₀ ∈ Ω`, the supporting
slopes at points near `x₀` are close to `p`. -/
theorem exists_forall_isSupportingAt_norm_sub_lt (hΩ : IsOpen Ω) (hu : ConvexOn ℝ Ω u)
    {x₀ p : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω)
    (huniq : ∀ p', IsSupportingAt Ω u x₀ p' → p' = p) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y, dist y x₀ < δ → ∀ p', IsSupportingAt Ω u y p' → ‖p' - p‖ < ε := by
  by_contra hcon
  push Not at hcon
  choose y hy p' hp' hε' using fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) (by positivity)
  have hylim : Tendsto y atTop (𝓝 x₀) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun k => (hy k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨p₀, hp₀, φ, hφ, hlim⟩ := exists_isSupportingAt_tendsto_subseq hΩ hu hx₀ hylim hp'
  have hpp := huniq p₀ hp₀
  subst hpp
  have h0 : Tendsto (fun k => ‖p' (φ k) - p₀‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hlim
  exact absurd (ge_of_tendsto' h0 fun k => hε' (φ k)) (not_le.2 hε)

/-- (F1) (`F:conv`): a convex function with a unique supporting plane at `x₀ ∈ Ω` is
differentiable at `x₀`. -/
theorem hasFDerivAt_of_unique_isSupportingAt (hΩ : IsOpen Ω) (hu : ConvexOn ℝ Ω u)
    {x₀ p : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) (hp : IsSupportingAt Ω u x₀ p)
    (huniq : ∀ p', IsSupportingAt Ω u x₀ p' → p' = p) :
    HasFDerivAt u (innerSL ℝ p) x₀ := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, h⟩ := exists_forall_isSupportingAt_norm_sub_lt hΩ hu hx₀ huniq hc
  filter_upwards [hΩ.mem_nhds hx₀, ball_mem_nhds x₀ hδ] with y hyΩ hyδ
  obtain ⟨p', hp'⟩ := exists_isSupportingAt hΩ hu hyΩ
  have h1 := hp y hyΩ
  have h2 := hp' x₀ hx₀
  have h3 : ⟪p' - p, y - x₀⟫_ℝ ≤ ‖p' - p‖ * ‖y - x₀‖ := real_inner_le_norm _ _
  have h4 : ‖p' - p‖ * ‖y - x₀‖ ≤ c * ‖y - x₀‖ :=
    mul_le_mul_of_nonneg_right (h y hyδ p' hp').le (norm_nonneg _)
  have e : ⟪p', x₀ - y⟫_ℝ = -⟪p', y - x₀⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  rw [inner_sub_left] at h3
  rw [innerSL_apply_apply, Real.norm_of_nonneg (by linarith)]
  linarith

/-- (F1) (`F:conv`): a convex function on an open set with at most one supporting plane at
every point is differentiable and `C¹` there. -/
theorem differentiableOn_and_contDiffOn_one_of_unique_isSupportingAt (hΩ : IsOpen Ω)
    (hu : ConvexOn ℝ Ω u)
    (huniq : ∀ x ∈ Ω, ∀ p p', IsSupportingAt Ω u x p → IsSupportingAt Ω u x p' → p = p') :
    DifferentiableOn ℝ u Ω ∧ ContDiffOn ℝ 1 u Ω := by
  have hd : ∀ x ∈ Ω, ∀ p, IsSupportingAt Ω u x p → HasFDerivAt u (innerSL ℝ p) x :=
    fun x hx p hp =>
      hasFDerivAt_of_unique_isSupportingAt hΩ hu hx hp fun p' hp' => huniq x hx p' p hp' hp
  have hdiff : DifferentiableOn ℝ u Ω := fun x hx => by
    obtain ⟨p, hp⟩ := exists_isSupportingAt hΩ hu hx
    exact (hd x hx p hp).differentiableAt.differentiableWithinAt
  refine ⟨hdiff, ?_⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  refine ⟨hdiff, by simp, contDiffOn_zero.2 ?_⟩
  intro x hx
  obtain ⟨p, hp⟩ := exists_isSupportingAt hΩ hu hx
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := exists_forall_isSupportingAt_norm_sub_lt hΩ hu hx
    (fun p' hp' => huniq x hx p' p hp' hp) hε
  refine ⟨δ, hδ, fun y hy hyd => ?_⟩
  obtain ⟨p', hp'⟩ := exists_isSupportingAt hΩ hu hy
  rw [(hd y hy p' hp').fderiv, (hd x hx p hp).fderiv, dist_eq_norm, ← map_sub,
    innerSL_apply_norm]
  exact h y hyd p' hp'

end MongeAmpere

end
