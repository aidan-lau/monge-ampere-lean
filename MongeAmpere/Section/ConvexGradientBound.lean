/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Section.JohnNormalization

/-!
# Gradient estimate for convex functions

[Le] (arXiv:1603.04763) Lemma 2.6, in the form used here: for `u` convex on a convex set `D`,
differentiable at `y ∈ D`, with `u ≤ M` on `D` and `B_r(y) ⊆ D`,

`|Du(y)| r ≤ M - u(y)`   (`norm_fderiv_mul_le_of_convexOn`),

hence `|Du(y)| dist(y, Dᶜ) ≤ M - u(y)` (`norm_fderiv_mul_infDist_le_of_convexOn`). [Le] states it
with `max_{∂D} u` in place of `M = sup_D u`; for `u` convex and continuous on `D̄` the two agree,
and only the `sup_D` form is used downstream.

For the normalized function of a section (`Section/JohnNormalization.lean`), `-1 ≤ Ŵ < 0` gives
`|DŴ(z)| dist(z, ∂Φ⁻¹(S)) ≤ 1` (`norm_fderiv_normalizedFn_mul_infDist_le`).
-/

public section

open Set Metric Filter
open scoped Topology InnerProductSpace

namespace MongeAmpere.SectionGeometry

open MongeAmpere.Compat

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- The supporting-hyperplane inequality in `fderiv` form: `u y + Du(y)(z - y) ≤ u z`. -/
theorem add_fderiv_le_of_convexOn {D : Set E} {u : E → ℝ} (hu : ConvexOn ℝ D u) {y z : E}
    (hy : y ∈ D) (hz : z ∈ D) (huy : DifferentiableAt ℝ u y) :
    u y + fderiv ℝ u y (z - y) ≤ u z := by
  rw [fderiv_apply_eq_inner_gradient]
  exact add_inner_gradient_le_of_convexOn hu hy hz huy

/-- One radius: `|Du(y)| s ≤ M - u(y)` when `closedBall y s ⊆ D`. -/
theorem norm_fderiv_mul_le_of_closedBall {D : Set E} {u : E → ℝ} (hu : ConvexOn ℝ D u) {y : E}
    (hy : y ∈ D) (huy : DifferentiableAt ℝ u y) {s M : ℝ} (hs : 0 < s)
    (hball : closedBall y s ⊆ D) (hM : ∀ z ∈ D, u z ≤ M) : ‖fderiv ℝ u y‖ * s ≤ M - u y := by
  have hM0 : 0 ≤ M - u y := sub_nonneg.2 (hM y hy)
  have hle : ‖fderiv ℝ u y‖ ≤ (M - u y) / s := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hM0 hs.le) fun v hv => ?_
    have hmem : ∀ w : E, ‖w‖ = 1 → y + s • w ∈ D := fun w hw => hball (by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hw, mul_one,
        Real.norm_of_nonneg hs.le])
    have h1 := add_fderiv_le_of_convexOn hu hy (hmem v hv) huy
    have h2 := add_fderiv_le_of_convexOn hu hy (hmem (-v) (by rw [norm_neg, hv])) huy
    have h1' := hM _ (hmem v hv)
    have h2' := hM _ (hmem (-v) (by rw [norm_neg, hv]))
    simp only [add_sub_cancel_left, map_smul, map_neg, smul_eq_mul, smul_neg] at h1 h2 h2'
    rw [le_div_iff₀ hs, Real.norm_eq_abs]
    rcases abs_cases (fderiv ℝ u y v) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith
  calc ‖fderiv ℝ u y‖ * s ≤ (M - u y) / s * s := mul_le_mul_of_nonneg_right hle hs.le
    _ = M - u y := div_mul_cancel₀ _ hs.ne'

/-- **[Le] Lemma 2.6**: `|Du(y)| r ≤ M - u(y)` for `u` convex on `D`, differentiable at `y`,
`u ≤ M` on `D` and `B_r(y) ⊆ D`. -/
theorem norm_fderiv_mul_le_of_convexOn {D : Set E} {u : E → ℝ} (hu : ConvexOn ℝ D u) {y : E}
    (hy : y ∈ D) (huy : DifferentiableAt ℝ u y) {r M : ℝ} (hr : 0 < r) (hball : ball y r ⊆ D)
    (hM : ∀ z ∈ D, u z ≤ M) : ‖fderiv ℝ u y‖ * r ≤ M - u y := by
  have hlim : Tendsto (fun s : ℝ => ‖fderiv ℝ u y‖ * s) (𝓝[<] r) (𝓝 (‖fderiv ℝ u y‖ * r)) :=
    ((continuous_const.mul continuous_id).tendsto r).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hr] with s hs
  exact norm_fderiv_mul_le_of_closedBall hu hy huy hs.1
    ((closedBall_subset_ball hs.2).trans hball) hM

/-- [Le] Lemma 2.6 with the distance to the complement: `|Du(y)| dist(y, Dᶜ) ≤ M - u(y)`. -/
theorem norm_fderiv_mul_infDist_le_of_convexOn {D : Set E} {u : E → ℝ} (hu : ConvexOn ℝ D u)
    {y : E} (hy : y ∈ D) (huy : DifferentiableAt ℝ u y) {M : ℝ} (hM : ∀ z ∈ D, u z ≤ M) :
    ‖fderiv ℝ u y‖ * infDist y Dᶜ ≤ M - u y := by
  rcases (infDist_nonneg (x := y) (s := Dᶜ)).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact sub_nonneg.2 (hM y hy)
  · exact norm_fderiv_mul_le_of_convexOn hu hy huy hpos ball_infDist_compl_subset hM

/-- **Gradient bound for the normalized function**: on `G = Φ⁻¹(S_t(u, x))`,
`|DŴ(z)| dist(z, Gᶜ) ≤ -Ŵ(z) ≤ 1`. -/
theorem norm_fderiv_normalizedFn_mul_infDist_le {Ω : Set E} {u : E → ℝ} (hu : ConvexOn ℝ Ω u)
    {x : E} (hx : x ∈ Ω) (hux : DifferentiableAt ℝ u x) {t : ℝ} (ht : 0 < t) {c : E} {A : Mat}
    {z : E} (hz : z ∈ johnMap c A ⁻¹' mongeAmpereSection Ω u x t)
    (huz : DifferentiableAt ℝ u (johnMap c A z)) :
    ‖fderiv ℝ (normalizedFn u x t c A) z‖ * infDist z (johnMap c A ⁻¹' mongeAmpereSection Ω u x t)ᶜ
      ≤ 1 := by
  set G := johnMap c A ⁻¹' mongeAmpereSection Ω u x t
  have hconv : ConvexOn ℝ G (normalizedFn u x t c A) :=
    (convexOn_normalizedFn hu x ht c A).subset (preimage_mono (mongeAmpereSection_subset _ _ _ _))
      (convex_preimage_section hu x t c A)
  have hdiff : DifferentiableAt ℝ (normalizedFn u x t c A) z := by
    rw [normalizedFn_eq_comp]
    exact ((huz.sub (by fun_prop)).const_mul _).comp z (hasFDerivAt_johnMap c A z).differentiableAt
  have h := norm_fderiv_mul_infDist_le_of_convexOn hconv hz hdiff (M := 0)
    fun w hw => (normalizedFn_neg ht hw).le
  have h1 := neg_one_le_normalizedFn hu hx hux ht (c := c) (A := A) hz.1
  linarith

end MongeAmpere.SectionGeometry

end
