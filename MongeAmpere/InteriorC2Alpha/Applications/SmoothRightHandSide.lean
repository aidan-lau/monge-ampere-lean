/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Defs.HessianMatrix
public import MongeAmpere.Compat.Hessian
public import MongeAmpere.Compat.Convexity
public import MongeAmpere.Compat.Viscosity
public import MongeAmpere.InteriorC2Alpha.Applications.SchauderBootstrap
public import MongeAmpere.Statements.InteriorW2p.ExistsHasW2qBoundAndHasC2AlphaBoundOfStrictConvexAt
public import MongeAmpere.Dirichlet.Smooth.InteriorRegularity.MongeAmpereBootstrap
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Interior smoothness of `C²` solutions of `det D²u = f` (Figalli, Theorem 3.10)

Adapter for `contDiffOn_infty_and_strictConvexOn_of_det_eq`. On the open convex set `Ω`, a positive
definite Hessian gives strict convexity (bridge B6), and `u` is a viscosity solution of
`det D²u = f` (bridge B5). A smooth `f` is `1/2`-Hölder on compact subsets of `Ω`, so Theorem L(b)
of the `MongeAmpere` library (`exists_hasW2qBound_and_hasC2AlphaBound_of_strictConvexAt`) gives
`C^{2,1/2}` bounds on small balls, and the library's Schauder bootstrap
(`contDiffOn_of_det_hessian_eq`) gives `C^∞`. The cases `d = 0` and `Ω = ∅` are trivial.

* `abs_sub_le_mul_rpow_of_lipschitzOnWith`: a bounded Lipschitz function is `α`-Hölder (`α ≤ 1`);
* `exists_holder_of_contDiffOn`: a `C¹` function on an open convex set is `α`-Hölder on compacts;
* `contDiffOn_and_strictConvexOn_of_det_hessianMatrix_eq`: the statement of
  `contDiffOn_infty_and_strictConvexOn_of_det_eq`.
-/

public section

open Set Metric
open scoped NNReal ContDiff

namespace MongeAmpere.InteriorSmoothness

variable {d : ℕ}

/-- A Lipschitz function bounded by `M` on `K` is `α`-Hölder on `K` for `0 ≤ α ≤ 1`, with
constant `L + 2 max M 0`. -/
theorem abs_sub_le_mul_rpow_of_lipschitzOnWith {X : Type*} [PseudoMetricSpace X] {f : X → ℝ}
    {K : Set X} {L : ℝ≥0} {M α : ℝ} (hL : LipschitzOnWith L f K) (hM : ∀ x ∈ K, |f x| ≤ M)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∀ x ∈ K, ∀ y ∈ K, |f x - f y| ≤ (L + 2 * max M 0) * dist x y ^ α := by
  intro x hx y hy
  have hM' : ∀ z ∈ K, |f z| ≤ max M 0 := fun z hz => (hM z hz).trans (le_max_left _ _)
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have hpow0 : 0 ≤ dist x y ^ α := Real.rpow_nonneg dist_nonneg _
  by_cases h : dist x y ≤ 1
  · have h1 : |f x - f y| ≤ L * dist x y := by
      rw [← Real.dist_eq]
      exact hL.dist_le_mul x hx y hy
    have h2 : dist x y ≤ dist x y ^ α := Real.self_le_rpow_of_le_one dist_nonneg h hα1
    calc |f x - f y| ≤ L * dist x y := h1
      _ ≤ L * dist x y ^ α := mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg L)
      _ ≤ (L + 2 * max M 0) * dist x y ^ α := by nlinarith
  · have h1 : |f x - f y| ≤ 2 * max M 0 := by
      calc |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
        _ ≤ 2 * max M 0 := by linarith [hM' x hx, hM' y hy]
    have h2 : 1 ≤ dist x y ^ α := Real.one_le_rpow (le_of_not_ge h) hα0
    nlinarith [mul_le_mul_of_nonneg_left h2 hM0, mul_nonneg (NNReal.coe_nonneg L) hpow0]

/-- A `C¹` function on an open convex set is `α`-Hölder (`0 ≤ α ≤ 1`) on every compact subset. -/
theorem exists_holder_of_contDiffOn {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hΩc : Convex ℝ Ω) (hf : ContDiffOn ℝ 1 f Ω) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∀ K ⊆ Ω, IsCompact K → ∃ F : ℝ, ∀ x ∈ K, ∀ y ∈ K, |f x - f y| ≤ F * dist x y ^ α := by
  intro K hKΩ hK
  obtain ⟨L, hL⟩ := ((hf.locallyLipschitzOn hΩc).mono hKΩ).exists_lipschitzOnWith_of_compact hK
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hf.continuousOn.mono hKΩ)
  exact ⟨_, abs_sub_le_mul_rpow_of_lipschitzOnWith hL (fun x hx => by
    simpa [Real.norm_eq_abs] using hM x hx) hα0 hα1⟩

/-- Figalli, Theorem 3.10 (interior smoothness), the statement of
`contDiffOn_infty_and_strictConvexOn_of_det_eq`. -/
theorem contDiffOn_and_strictConvexOn_of_det_hessianMatrix_eq
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    (hΩ_convex : Convex ℝ Ω) {u f : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (hdet : ∀ x ∈ Ω, (hessianMatrix u x).det = f x)
    (hpos : ∀ x ∈ Ω, (hessianMatrix u x).PosDef) :
    ContDiffOn ℝ ∞ u Ω ∧ StrictConvexOn ℝ Ω u := by
  have hstrict : StrictConvexOn ℝ Ω u :=
    strictConvexOn_of_posDef_hessianMatrix hΩ_open hΩ_convex hu hpos
  refine ⟨?_, hstrict⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact InteriorSmoothness.contDiffOn_of_subsingleton u Ω
  have : NeZero d := ⟨hd.ne'⟩
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · exact contDiffOn_empty
  have hconv : ConvexOn ℝ Ω u := hstrict.convexOn
  have hfpos : ∀ x ∈ Ω, 0 < f x := fun x hx => hdet x hx ▸ (hpos x hx).det_pos
  have hfc : ContinuousOn f Ω := hf.continuousOn
  obtain ⟨hge, hle⟩ := Compat.detHessianFun_of_det_hessianMatrix_eq hΩ_open hΩ_convex hconv hu
    hfc hfpos hdet
  have hL := (MongeAmpere.exists_hasW2qBound_and_hasC2AlphaBound_of_strictConvexAt hΩ_open hne hΩ_convex hfc hfpos hconv
    (Compat.strictConvexAt_of_posDef_hessianMatrix hΩ_open hΩ_convex hu hpos) hge hle).2
    (1 / 2) (by norm_num) (by norm_num)
    (exists_holder_of_contDiffOn hΩ_convex (hf.of_le (by exact_mod_cast le_top)) (by norm_num)
      (by norm_num))
  refine MongeAmpere.contDiffOn_of_det_hessian_eq hΩ_open (α := 1 / 2) (f := f)
    (by norm_num) (by norm_num) hf hfpos (fun x hx => ?_) hconv fun x hx => ?_
  · obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩ_open x hx
    have hsub : closure (ball x (ε / 2)) ⊆ closedBall x (ε / 2) := closure_ball_subset_closedBall
    obtain ⟨C, hC⟩ := hL (ball x (ε / 2)) isOpen_ball
      ((isCompact_closedBall x (ε / 2)).of_isClosed_subset isClosed_closure hsub)
      (hsub.trans ((closedBall_subset_ball (half_lt_self hε)).trans hεΩ))
    exact ⟨ε / 2, half_pos hε, C, hC⟩
  · rw [Compat.det_fderiv_gradient_eq_det_hessianMatrix hΩ_open hu hx]
    exact hdet x hx

end MongeAmpere.InteriorSmoothness

end
