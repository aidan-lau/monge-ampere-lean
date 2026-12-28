/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Smooth.Continuity.NewtonIteration
import MongeAmpere.Elliptic.LinearDirichlet.HalfBallLaplace
import MongeAmpere.Elliptic.LinearDirichlet.C2AlphaComposition
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.Sequences

/-!
# Openness of the continuity set (simplified Newton iteration)

The openness step of the continuity method for (F7).
At a convex solution `w₀` (`C⁴` near `closure U`) of `det D²w₀ = f_{t₀}` along the continuity
path `f_t = (1 - t) d + t Λ`, the Dirichlet problem `det D²w = f_t`, `w = g` on `∂U` has a convex
solution `w = w₀ + v ∈ C(closure U) ∩ C^{2,α}(U)` for all `t ∈ [0, 1]` with `|t - t₀| < ε`,
with a `C^{2,α}` bound `K` independent of `t`.

Proof: the linearization `L = linOp (cofCoeff w₀) 0` satisfies the hypotheses of
`exists_linear_dirichlet_domain` (step L10 of the linear theory,
`Elliptic/LinearDirichlet/DomainExistence.lean`) (`exists_open_coeff`), which gives its solution
operator with the global Schauder estimate (`exists_open_solver`); `exists_newton_limit` solves
`det(D²w₀ + D²v) = det D²w₀ + g_t`, `g_t = (t - t₀)(Λ - d)`, `v = 0` on `∂U`, with
`‖v‖_{C^{2,α}(U)} ≤ r ≤ μ / 2`, `μ` the ellipticity constant of `D²w₀`; so `D²(w₀ + v) ≥ μ / 2 > 0`
and `w₀ + v` is convex.

## Main results

* `exists_open_solver`: solution operator of `linOp a 0` with zero boundary data and estimate.
* `convexOn_closure_of_continuousOn_open`.
* `exists_continuityPath_open`: openness along the continuity path.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology MongeAmpere
open scoped InnerProductSpace ContDiff

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

theorem fderiv_fderiv_add_of_isOpen_open {V : Set E} (hV : IsOpen V) {u w : E → ℝ}
    (hu : ContDiffOn ℝ 2 u V) (hw : ContDiffOn ℝ 2 w V) {x : E} (hx : x ∈ V) :
    fderiv ℝ (fderiv ℝ (fun y => u y + w y)) x =
      fderiv ℝ (fderiv ℝ u) x + fderiv ℝ (fderiv ℝ w) x := by
  have hdu : ∀ y ∈ V, DifferentiableAt ℝ u y := fun y hy =>
    (hu.differentiableOn (by norm_num)).differentiableAt (hV.mem_nhds hy)
  have hdw : ∀ y ∈ V, DifferentiableAt ℝ w y := fun y hy =>
    (hw.differentiableOn (by norm_num)).differentiableAt (hV.mem_nhds hy)
  have h : fderiv ℝ (fun y => u y + w y) =ᶠ[𝓝 x] fun y => fderiv ℝ u y + fderiv ℝ w y := by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact fderiv_add (hdu y hy) (hdw y hy)
  rw [h.fderiv_eq]
  exact fderiv_add
    (((hu.fderiv_of_isOpen hV (m := 1) (by norm_num)).differentiableOn (by norm_num))
      |>.differentiableAt (hV.mem_nhds hx))
    (((hw.fderiv_of_isOpen hV (m := 1) (by norm_num)).differentiableOn (by norm_num))
      |>.differentiableAt (hV.mem_nhds hx))

/-- A function convex on a convex set `U` and continuous on `closure U` is convex on
`closure U`. -/
theorem convexOn_closure_of_continuousOn_open {U : Set E} (hUc : Convex ℝ U) {W : E → ℝ}
    (hW : ConvexOn ℝ U W) (hWc : ContinuousOn W (closure U)) : ConvexOn ℝ (closure U) W := by
  refine ⟨hUc.closure, fun x hx y hy a b ha hb hab => ?_⟩
  obtain ⟨xs, hxs, hxl⟩ := mem_closure_iff_seq_limit.1 hx
  obtain ⟨ys, hys, hyl⟩ := mem_closure_iff_seq_limit.1 hy
  have hz : Tendsto (fun k => a • xs k + b • ys k) atTop (𝓝 (a • x + b • y)) :=
    (hxl.const_smul a).add (hyl.const_smul b)
  have hzU : ∀ k, a • xs k + b • ys k ∈ U := fun k => hUc (hxs k) (hys k) ha hb hab
  have hxy : a • x + b • y ∈ closure U := hUc.closure hx hy ha hb hab
  have lim : ∀ {p : E} {ps : ℕ → E}, p ∈ closure U → (∀ k, ps k ∈ U) →
      Tendsto ps atTop (𝓝 p) → Tendsto (fun k => W (ps k)) atTop (𝓝 (W p)) :=
    fun hp hps hl => (hWc _ hp).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hl, Eventually.of_forall fun k => subset_closure (hps k)⟩)
  have h1 := lim hxy hzU hz
  have h2 := ((lim hx hxs hxl).const_mul a).add ((lim hy hys hyl).const_mul b)
  simp only [smul_eq_mul]
  refine le_of_tendsto_of_tendsto' h1 h2 fun k => ?_
  have := hW.2 (hxs k) (hys k) ha hb hab
  simpa only [smul_eq_mul] using this

/-- **Solution operator of `linOp a 0` with zero boundary data** (from L10): existence for
every `C^α(U)` right-hand side, and the global Schauder estimate for every
`C(closure U) ∩ C²(U)` solution. -/
theorem exists_open_solver [NeZero n] {U : Set E}
    (hU : MongeAmpere.IsSmoothUniformlyConvexDomain U) {α θ : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hθ : 0 < θ) {a : E → Matrix (Fin n) (Fin n) ℝ}
    (hsym : ∀ x ∈ closure U, (a x).IsSymm)
    (hell : ∀ x ∈ closure U, ∀ ξ : E, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (ha : ∀ i j, CAlphaBound (closure U) (fun x => a x i j) α θ⁻¹) :
    ∃ CL : ℝ, 0 ≤ CL ∧
      (∀ (h : E → ℝ) (K : ℝ), CAlphaBound U h α K → ∃ u : E → ℝ,
        ContinuousOn u (closure U) ∧ ContDiffOn ℝ 2 u U ∧
        (∀ x ∈ U, linOp a (fun _ => (0 : E)) u x = h x) ∧ ∀ x ∈ frontier U, u x = 0) ∧
      (∀ (u h : E → ℝ) (K : ℝ), ContinuousOn u (closure U) → ContDiffOn ℝ 2 u U →
        (∀ x ∈ U, linOp a (fun _ => (0 : E)) u x = h x) →
        (∀ x ∈ frontier U, u x = 0) → CAlphaBound U h α K →
        MongeAmpere.HasC2AlphaBound U u α (CL * K)) := by
  obtain ⟨C, hC, hsol⟩ := exists_linear_dirichlet_domain hU hα₀ hα₁ hθ
  have hb : ∀ i, CAlphaBound (closure U) (fun x => (fun _ => (0 : E)) x i) α θ⁻¹ := fun i =>
    CAlphaBound.const (by simp only [PiLp.zero_apply, abs_zero]; positivity)
  obtain ⟨x₀, hx₀⟩ := hU.2.1
  have hφ : ∀ K, 0 ≤ K → ∃ O, IsOpen O ∧ closure U ⊆ O ∧
      MongeAmpere.HasC2AlphaBound O (fun _ => (0 : ℝ)) α K := fun K hK =>
    ⟨univ, isOpen_univ, subset_univ _,
      hasC2AlphaBound_mono_const (hasC2AlphaBound_zero_fun isOpen_univ) hK⟩
  have hexist : ∀ (h : E → ℝ) (K : ℝ), CAlphaBound U h α K → ∃ u : E → ℝ,
      ContinuousOn u (closure U) ∧ ContDiffOn ℝ 2 u U ∧
      (∀ x ∈ U, linOp a (fun _ => (0 : E)) u x = h x) ∧ (∀ x ∈ frontier U, u x = 0) ∧
      MongeAmpere.HasC2AlphaBound U u α (C * K) := fun h K hh => by
    obtain ⟨u, hu1, hu2, hu3, hu4, hu5⟩ := hsol a (fun _ => 0) h (fun _ => 0) K hsym hell ha hb hh
      (hφ K (hh.nonneg hx₀))
    exact ⟨u, hu1, hu2, hu3, hu4, hu5⟩
  refine ⟨C, hC, fun h K hh => ?_, fun u h K huc hu huL hubd hh => ?_⟩
  · obtain ⟨u, hu1, hu2, hu3, hu4, -⟩ := hexist h K hh
    exact ⟨u, hu1, hu2, hu3, hu4⟩
  · obtain ⟨v, hv1, hv2, hv3, hv4, hv5⟩ := hexist h K hh
    have heq := eqOn_linear_dirichlet_domain (φ := fun _ => (0 : ℝ)) hU hθ hell hb hv1 hv2 hv3
      hv4 huc hu huL hubd
    exact hasC2AlphaBound_congr hv5 fun x hx => heq (subset_closure hx)

/-- Scalar choice of the radius `r` and of `ε` in the openness step. -/
theorem exists_open_radius {μ CL CR Gd : ℝ} (hμ : 0 < μ) (hCL : 0 ≤ CL) (hCR : 0 ≤ CR)
    (hGd : 0 ≤ Gd) :
    ∃ r ε : ℝ, 0 < r ∧ r ≤ 1 ∧ r ≤ μ / 2 ∧ CL * CR * r ≤ 1 / 2 ∧ 0 < ε ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ ε → CL * (s * Gd) ≤ r / 2 := by
  set r := min (min 1 (μ / 2)) (1 / (2 * (CL * CR + 1))) with hr
  have hc : 0 < CL * CR + 1 := by positivity
  have hr0 : 0 < r := lt_min (lt_min one_pos (by linarith)) (by positivity)
  have hr1 : r ≤ min 1 (μ / 2) := min_le_left _ _
  have hr2 : r ≤ 1 / (2 * (CL * CR + 1)) := min_le_right _ _
  have hd : 0 < CL * Gd + 1 := by positivity
  refine ⟨r, r / (2 * (CL * Gd + 1)), hr0, hr1.trans (min_le_left _ _),
    hr1.trans (min_le_right _ _), ?_, by positivity, fun s hs hsε => ?_⟩
  · have h1 : CL * CR * r ≤ CL * CR * (1 / (2 * (CL * CR + 1))) :=
      mul_le_mul_of_nonneg_left hr2 (by positivity)
    have h2 : CL * CR * (1 / (2 * (CL * CR + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  · have h1 : CL * (s * Gd) ≤ CL * Gd * (r / (2 * (CL * Gd + 1))) := by
      have := mul_le_mul_of_nonneg_left hsε (mul_nonneg hCL hGd)
      nlinarith
    have h2 : CL * Gd * (r / (2 * (CL * Gd + 1))) ≤ r / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith

/-- **Openness along the continuity path.** If `w₀` (`C⁴` on an open `O ⊇ closure U`)
is a convex solution of `det D²w₀ = f_{t₀}` in `U`, `w₀ = g` on `∂U`, then for `t ∈ [0, 1]`
with `|t - t₀| < ε` there is a convex solution `v ∈ C(closure U) ∩ C^{2,α}(U)` of
`det D²v = f_t`, `v = g` on `∂U`, with a `C^{2,α}(U)` bound `K` independent of `t`. -/
theorem exists_continuityPath_open [NeZero n] {U : Set E}
    (hU : MongeAmpere.IsSmoothUniformlyConvexDomain U) {g : E → ℝ}
    {S : Set E} (hS : IsOpen S) (hUS : closure U ⊆ S) {d : E → ℝ} (hd : ContDiffOn ℝ ∞ d S)
    {Λ Λ₁ Λ₂ : ℝ} (hΛ₁ : 0 < Λ₁)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closure U,
      Λ₁ ≤ (1 - t) * d x + t * Λ ∧ (1 - t) * d x + t * Λ ≤ Λ₂)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) {O : Set E}
    {w₀ : E → ℝ} (hO : IsOpen O) (hUO : closure U ⊆ O) (hw₀ : ContDiffOn ℝ 4 w₀ O)
    (hconv : ConvexOn ℝ (closure U) w₀)
    (hdet : ∀ x ∈ U, (fderiv ℝ (gradient w₀) x).det = (1 - t₀) * d x + t₀ * Λ)
    (hbd : ∀ x ∈ frontier U, w₀ x = g x) :
    ∃ ε > 0, ∃ K : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, |t - t₀| < ε → ∃ v : E → ℝ,
      ContinuousOn v (closure U) ∧ MongeAmpere.HasC2AlphaBound U v α K ∧
      ConvexOn ℝ (closure U) v ∧
      (∀ x ∈ U, (fderiv ℝ (gradient v) x).det = (1 - t) * d x + t * Λ) ∧
      ∀ x ∈ frontier U, v x = g x := by
  have _ := hS
  have hUo : IsOpen U := hU.1
  have hUb : Bornology.IsBounded U := hU.2.2.1
  have hUc : Convex ℝ U := hU.2.2.2.1
  have hdetΛ : ∀ x ∈ U, Λ₁ ≤ (fderiv ℝ (gradient w₀) x).det := fun x hx => by
    rw [hdet x hx]; exact (hf t₀ ht₀ x (subset_closure hx)).1
  obtain ⟨μ, θ, M₀, hμ, hθ, hM₀, hμb, hsym, hell, hcof, hA⟩ :=
    exists_open_coeff hUo hUb hUc hO hUO hw₀ hconv hΛ₁ hdetΛ hα₀ hα₁.le
  obtain ⟨CL, hCL, hex, hest⟩ := exists_open_solver hU hα₀ hα₁ hθ hsym hell hcof
  obtain ⟨Kd, hKd0, hKd⟩ := exists_cAlphaBound_closure_open hUb hUc hUS
    (hd.of_le (by exact_mod_cast le_top)) hα₀ hα₁.le
  set Gd := |Λ| + 2 * Kd with hGd
  have hdA : HolAlg U (fun x => Λ - d x) α Gd :=
    (HolAlg.const le_rfl).sub (HolAlg.of_cAlphaBound (hKd.mono_set subset_closure) hKd0)
  obtain ⟨K₀, hK₀⟩ := exists_hasC2AlphaBound_open_of_contDiffOn hUo hUb hUc hO hUO
    (hw₀.of_le (by norm_num)) hα₁.le
  set CR : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ((n : ℝ) ^ 2 * (M₀ + 3) ^ n * 4)
    with hCRdef
  obtain ⟨r, ε, hr0, hr1, hrμ, hCr, hε, hεG⟩ :=
    exists_open_radius hμ hCL (newtonRemC_nonneg M₀ hM₀) hdA.nonneg
  refine ⟨ε, hε, K₀ + r, fun t ht htε => ?_⟩
  set gt : E → ℝ := fun x => (t - t₀) * (Λ - d x) with hgt
  have hgA : HolAlg U gt α (|t - t₀| * Gd) := hdA.const_mul (t - t₀)
  have hGr : CL * (|t - t₀| * Gd) ≤ r / 2 := hεG _ (abs_nonneg _) htε.le
  obtain ⟨v, hvc, hvb, hveq, hvbd⟩ := exists_newton_limit hUo hUb hUc hα₀ hM₀ hr0.le hr1 hA
    hgA hex hest hGr hCr
  have hw₀U : ContDiffOn ℝ 2 w₀ U := (hw₀.of_le (by norm_num)).mono (subset_closure.trans hUO)
  have hd2 : ∀ x ∈ U, fderiv ℝ (fderiv ℝ (fun y => w₀ y + v y)) x =
      fderiv ℝ (fderiv ℝ w₀) x + fderiv ℝ (fderiv ℝ v) x := fun x hx =>
    fderiv_fderiv_add_of_isOpen_open hUo hw₀U hvb.2.1 hx
  have hWc : ContinuousOn (fun x => w₀ x + v x) (closure U) :=
    (hw₀.continuousOn.mono hUO).add hvc
  refine ⟨fun x => w₀ x + v x, hWc, hasC2AlphaBound_add hK₀ hvb, ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · -- convexity
    refine convexOn_closure_of_continuousOn_open hUc ?_ hWc
    refine convexOn_of_hessian_nonneg hUo hUc (hw₀U.add hvb.2.1) fun x hx ξ => ?_
    rw [hessian_inner, hd2 x hx, add_apply, add_apply]
    have h1 := hμb x (subset_closure hx) ξ
    obtain ⟨-, -, h3, -⟩ := hvb.2.2 x hx x hx
    have h2 := abs_apply_apply_le_opNorm_mul (fderiv ℝ (fderiv ℝ v) x) ξ ξ
    have h4 : ‖fderiv ℝ (fderiv ℝ v) x‖ * ‖ξ‖ * ‖ξ‖ ≤ r * ‖ξ‖ ^ 2 := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
        (norm_nonneg _)
    have h5 : r * ‖ξ‖ ^ 2 ≤ μ * ‖ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have := neg_abs_le (fderiv ℝ (fderiv ℝ v) x ξ ξ)
    linarith
  · -- the equation
    have hmat : d2Mat (fun y => w₀ y + v y) x = d2Mat w₀ x + d2Mat v x := by
      ext i j
      simp only [d2Mat_apply, hd2 x hx, add_apply, Matrix.add_apply]
    rw [det_fderiv_gradient_eq_det_d2Mat, hmat, hveq x hx, ← det_fderiv_gradient_eq_det_d2Mat,
      hdet x hx, hgt]
    ring
  · -- boundary values
    simp only [hbd x hx, hvbd x hx, add_zero]

end MongeAmpere

end
