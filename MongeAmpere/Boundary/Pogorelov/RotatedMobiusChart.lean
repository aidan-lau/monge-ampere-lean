/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pogorelov.MobiusFlattening
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The rotated Möbius chart on a fixed ball

MA's boundary Krylov lemma `exists_boundary_taylor` has constants depending on the domain, so the
model domain must not depend on `e` either. We fix `e₀ = (1, 0, …, 0)`, a reflection `Q_e` with
`Q_e e₀ = e`, and the chart

  `Ĝ(y) = G_δ(Q_e y)`  (`chartMap`),

which maps the **fixed** ball `U₀ = B_{1/2}(e₀/2) = {|y|² < ⟪y, e₀⟫}` near `0` into the half domain
`B^δ`, and `∂U₀` onto the face (`rhoDelta_chartMap`). On `B̄_{1/4}` it is a conformal
diffeomorphism `DĜ(y) = σ(y) O(y)` (`fderiv_chartMap_apply`), `16/25 ≤ σ ≤ 16/9`, with
`9/16 |y - y'| ≤ |Ĝ y - Ĝ y'| ≤ 16/9 |y - y'|` and `|D²Ĝ| ≤ c` uniformly in `δ ≤ 1/2` and `e`
(`exists_norm_fderiv_fderiv_chartMap_le`).
-/

public section

open Set Metric Filter Topology EuclideanGeometry
open scoped InnerProductSpace

namespace MongeAmpere.HalfDomainPogorelov

variable {n : ℕ} [NeZero n]

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The fixed unit vector `e₀ = (1, 0, …, 0)`. -/
@[expose] noncomputable def chartE0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1

theorem norm_chartE0 : ‖(chartE0 : E)‖ = 1 := by simp [chartE0]

/-- The reflection `Q_e` exchanging `e₀` and `e`. -/
@[expose] noncomputable def chartQ (e : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ℝ ∙ (chartE0 - e))ᗮ.reflection

/-- The chart `Ĝ(y) = G_δ(Q_e y)`. -/
@[expose] noncomputable def chartMap (δ : ℝ) (e y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  flatMap δ e (chartQ e y)

/-- Its inverse `Q_e G_δ⁻¹`. -/
@[expose] noncomputable def chartInv (δ : ℝ) (e x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  chartQ e (flatInv δ e x)

/-- `w(y) = t⁻¹ Q_e y - e`. -/
@[expose] noncomputable def chartW (δ : ℝ) (e y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (flatT δ)⁻¹ • chartQ e y - e

/-- The conformal factor of `DĜ`. -/
@[expose] noncomputable def chartSigma (δ : ℝ) (e y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  flatSigma δ e (chartQ e y)

/-- The isometric part of `DĜ`. -/
@[expose] noncomputable def chartO (δ : ℝ) (e y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (chartQ e).trans (flatO δ e (chartQ e y))

variable {δ : ℝ} {e : EuclideanSpace ℝ (Fin n)}

theorem chartQ_e0 (he : ‖e‖ = 1) : chartQ e (chartE0 : E) = e :=
  Submodule.reflection_sub (by rw [norm_chartE0, he])

theorem chartQ_chartQ (x : E) : chartQ e (chartQ e x) = x := Submodule.reflection_reflection _ x

theorem norm_chartQ (x : E) : ‖chartQ e x‖ = ‖x‖ := LinearIsometryEquiv.norm_map _ _

theorem inner_chartQ_e (he : ‖e‖ = 1) (y : E) : ⟪chartQ e y, e⟫_ℝ = ⟪y, chartE0⟫_ℝ := by
  have h := (chartQ e).inner_map_map y chartE0
  rw [chartQ_e0 he] at h
  exact h

theorem norm_chartW_bounds (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {y : E}
    (hy : ‖y‖ ≤ 1 / 4) : 3 / 4 ≤ ‖chartW δ e y‖ ∧ ‖chartW δ e y‖ ≤ 5 / 4 :=
  norm_w_bounds he hδ hδ2 (by rwa [norm_chartQ])

theorem chartW_ne_zero (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {y : E}
    (hy : ‖y‖ ≤ 1 / 4) : chartW δ e y ≠ 0 :=
  w_ne_zero he hδ hδ2 (by rwa [norm_chartQ])

/-- **The face identity** `ρ_δ(Ĝ y) |w|² = |y|² - ⟪y, e₀⟫`. -/
theorem rhoDelta_chartMap (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {y : E}
    (hy : ‖y‖ ≤ 1 / 4) :
    rhoDelta δ e (chartMap δ e y) * ‖chartW δ e y‖ ^ 2 = ‖y‖ ^ 2 - ⟪y, chartE0⟫_ℝ := by
  have h := rhoDelta_flatMap he hδ hδ2 (chartW_ne_zero he hδ hδ2 hy)
  rw [norm_chartQ, inner_chartQ_e he] at h
  exact h

theorem norm_chartMap_le (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {y : E}
    (hy : ‖y‖ ≤ 1 / 4) : ‖chartMap δ e y‖ ≤ 4 / 3 * ‖y‖ := by
  have h := norm_flatMap_le he hδ hδ2 (y := chartQ e y) (by rwa [norm_chartQ])
  rwa [norm_chartQ] at h

theorem chartMap_zero (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) : chartMap δ e 0 = 0 := by
  rw [chartMap, map_zero, flatMap_zero he hδ hδ2]

theorem chartMap_chartInv (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) (x : E) :
    chartMap δ e (chartInv δ e x) = x := by
  rw [chartMap, chartInv, chartQ_chartQ, flatMap_flatInv hδ hδ2]

theorem chartInv_chartMap (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) (y : E) :
    chartInv δ e (chartMap δ e y) = y := by
  rw [chartMap, chartInv, flatInv_flatMap hδ hδ2, chartQ_chartQ]

theorem norm_chartInv_le (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {x : E}
    (hx : ‖x‖ ≤ 1 / 4) : ‖chartInv δ e x‖ ≤ 4 / 3 * ‖x‖ := by
  rw [chartInv, norm_chartQ]; exact norm_flatInv_le he hδ hδ2 hx

theorem dist_chartMap_bounds (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {y y' : E}
    (hy : ‖y‖ ≤ 1 / 4) (hy' : ‖y'‖ ≤ 1 / 4) :
    9 / 16 * dist y y' ≤ dist (chartMap δ e y) (chartMap δ e y') ∧
      dist (chartMap δ e y) (chartMap δ e y') ≤ 16 / 9 * dist y y' := by
  have h := dist_flatMap_bounds he hδ hδ2 (y := chartQ e y) (y' := chartQ e y')
    (by rwa [norm_chartQ]) (by rwa [norm_chartQ])
  rwa [LinearIsometryEquiv.dist_map] at h

/-! ### Derivatives -/

theorem hasFDerivAt_chartMap (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {y : E} (hw : chartW δ e y ≠ 0) :
    HasFDerivAt (chartMap δ e) ((flatD δ e (chartQ e y)).comp (chartQ e : E →L[ℝ] E)) y :=
  (hasFDerivAt_flatMap hδ hδ2 hw).comp y (chartQ e).toContinuousLinearEquiv.hasFDerivAt

/-- **Conformality**: `DĜ(y) v = σ(y) O(y) v`. -/
theorem fderiv_chartMap_apply (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {y : E} (hw : chartW δ e y ≠ 0)
    (v : E) : fderiv ℝ (chartMap δ e) y v = chartSigma δ e y • chartO δ e y v := by
  rw [(hasFDerivAt_chartMap hδ hδ2 hw).fderiv, ContinuousLinearMap.comp_apply, flatD_apply]
  rfl

theorem chartSigma_bounds (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {y : E}
    (hy : ‖y‖ ≤ 1 / 4) : 16 / 25 ≤ chartSigma δ e y ∧ chartSigma δ e y ≤ 16 / 9 :=
  flatSigma_bounds he hδ hδ2 (by rwa [norm_chartQ])

theorem norm_fderiv_chartMap_apply (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {y : E}
    (hy : ‖y‖ ≤ 1 / 4) (v : E) :
    ‖fderiv ℝ (chartMap δ e) y v‖ = chartSigma δ e y * ‖v‖ := by
  rw [fderiv_chartMap_apply hδ hδ2 (chartW_ne_zero he hδ hδ2 hy), norm_smul,
    LinearIsometryEquiv.norm_map, Real.norm_eq_abs,
    abs_of_pos (by linarith [(chartSigma_bounds he hδ hδ2 hy).1])]

theorem norm_fderiv_chartMap_le (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {y : E}
    (hy : ‖y‖ ≤ 1 / 4) : ‖fderiv ℝ (chartMap δ e) y‖ ≤ 16 / 9 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => by
    rw [norm_fderiv_chartMap_apply he hδ hδ2 hy]
    exact mul_le_mul_of_nonneg_right (chartSigma_bounds he hδ hδ2 hy).2 (norm_nonneg _)

theorem contDiffAt_chartMap {y : E} (hw : chartW δ e y ≠ 0) {m : ℕ} :
    ContDiffAt ℝ m (chartMap δ e) y :=
  (contDiffAt_flatMap hw).comp y (chartQ e).toContinuousLinearEquiv.contDiff.contDiffAt

theorem isOpen_chartW_ne : IsOpen {y : E | chartW δ e y ≠ 0} :=
  isOpen_ne_fun (by
    have : Continuous fun y : E => (flatT δ)⁻¹ • chartQ e y - e := by
      have := (chartQ e).continuous; fun_prop
    exact this) continuous_const

/-- **Uniform bound on `D²Ĝ`** over `B̄_{1/4}`. -/
theorem exists_norm_fderiv_fderiv_chartMap_le :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ e : E, ‖e‖ = 1 → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / 2 → ∀ y : E, ‖y‖ ≤ 1 / 4 →
      ‖fderiv ℝ (fderiv ℝ (chartMap δ e)) y‖ ≤ c := by
  obtain ⟨c, hc0, hc⟩ := exists_norm_fderiv_fderiv_flatMap_le (n := n)
  refine ⟨c, hc0, fun e he δ hδ hδ2 y hy => ?_⟩
  set Q : E →L[ℝ] E := (chartQ e : E →L[ℝ] E) with hQ
  have hQy : ‖chartQ e y‖ ≤ 1 / 4 := by rwa [norm_chartQ]
  have hev : fderiv ℝ (chartMap δ e) =ᶠ[𝓝 y]
      fun z => (fderiv ℝ (flatMap δ e) (chartQ e z)).comp Q := by
    filter_upwards [isOpen_chartW_ne.mem_nhds (chartW_ne_zero he hδ hδ2 hy)] with z hz
    rw [(hasFDerivAt_chartMap hδ hδ2 hz).fderiv, fderiv_flatMap hδ hδ2 hz]
  have hD : HasFDerivAt (fderiv ℝ (flatMap δ e))
      (fderiv ℝ (fderiv ℝ (flatMap δ e)) (chartQ e y)) (chartQ e y) := by
    have h2 : ContDiffAt ℝ 2 (flatMap δ e) (chartQ e y) :=
      contDiffAt_flatMap (chartW_ne_zero he hδ hδ2 hy)
    exact ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hcomp : HasFDerivAt (fun z => (fderiv ℝ (flatMap δ e) (chartQ e z)).comp Q)
      ((ContinuousLinearMap.compL ℝ E E E (fderiv ℝ (flatMap δ e) (chartQ e y))).comp 0 +
        ((ContinuousLinearMap.compL ℝ E E E).flip Q).comp
          ((fderiv ℝ (fderiv ℝ (flatMap δ e)) (chartQ e y)).comp Q)) y :=
    (hD.comp y (chartQ e).toContinuousLinearEquiv.hasFDerivAt).clm_comp (hasFDerivAt_const Q y)
  rw [hev.fderiv_eq, hcomp.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ hc0 fun v => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have hval : (((ContinuousLinearMap.compL ℝ E E E (fderiv ℝ (flatMap δ e) (chartQ e y))).comp
      (0 : E →L[ℝ] E →L[ℝ] E)) +
      ((ContinuousLinearMap.compL ℝ E E E).flip Q).comp
        ((fderiv ℝ (fderiv ℝ (flatMap δ e)) (chartQ e y)).comp Q) : E →L[ℝ] E →L[ℝ] E) v w =
      fderiv ℝ (fderiv ℝ (flatMap δ e)) (chartQ e y) (chartQ e v) (chartQ e w) := by
    simp
    rfl
  rw [hval]
  calc ‖fderiv ℝ (fderiv ℝ (flatMap δ e)) (chartQ e y) (chartQ e v) (chartQ e w)‖
      ≤ ‖fderiv ℝ (fderiv ℝ (flatMap δ e)) (chartQ e y) (chartQ e v)‖ * ‖chartQ e w‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖fderiv ℝ (fderiv ℝ (flatMap δ e)) (chartQ e y)‖ * ‖chartQ e v‖ * ‖chartQ e w‖ := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ c * ‖v‖ * ‖w‖ := by
        rw [norm_chartQ, norm_chartQ]; gcongr; exact hc e he δ hδ hδ2 _ hQy

/-- **Second-order Taylor bound for the chart** on `B̄_{1/4}`. -/
theorem norm_chartMap_taylor_le (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {c₂ : ℝ}
    (hc₂ : ∀ y : E, ‖y‖ ≤ 1 / 4 → ‖fderiv ℝ (fderiv ℝ (chartMap δ e)) y‖ ≤ c₂) {y yb : E}
    (hy : ‖y‖ ≤ 1 / 4) (hyb : ‖yb‖ ≤ 1 / 4) :
    ‖chartMap δ e y - chartMap δ e yb - fderiv ℝ (chartMap δ e) yb (y - yb)‖ ≤
      c₂ * ‖y - yb‖ ^ 2 := by
  set s : Set E := closedBall 0 (1 / 4) with hs
  have hmem : ∀ z : E, z ∈ s ↔ ‖z‖ ≤ 1 / 4 := fun z => by rw [hs, mem_closedBall, dist_zero_right]
  have hd1 : ∀ z ∈ s, DifferentiableAt ℝ (chartMap δ e) z := fun z hz =>
    (contDiffAt_chartMap (m := 1) (chartW_ne_zero he hδ hδ2 ((hmem z).1 hz))).differentiableAt
      (by norm_num)
  have hd2 : ∀ z ∈ s, DifferentiableAt ℝ (fderiv ℝ (chartMap δ e)) z := fun z hz =>
    ((contDiffAt_chartMap (m := 2) (chartW_ne_zero he hδ hδ2 ((hmem z).1 hz))).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hlip : ∀ z ∈ s, ‖fderiv ℝ (chartMap δ e) z - fderiv ℝ (chartMap δ e) yb‖ ≤
      c₂ * ‖z - yb‖ := fun z hz =>
    Convex.norm_image_sub_le_of_norm_fderiv_le hd2 (fun w hw => hc₂ w ((hmem w).1 hw))
      (convex_closedBall (0 : E) (1 / 4)) ((hmem yb).2 hyb) hz
  have hseg : segment ℝ yb y ⊆ s :=
    (convex_closedBall (0 : E) (1 / 4)).segment_subset ((hmem yb).2 hyb) ((hmem y).2 hy)
  have hc₂0 : 0 ≤ c₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ (chartMap δ e)) yb)).trans (hc₂ yb hyb)
  have hbound : ∀ z ∈ segment ℝ yb y,
      ‖fderiv ℝ (chartMap δ e) z - fderiv ℝ (chartMap δ e) yb‖ ≤ c₂ * ‖y - yb‖ := by
    intro z hz
    refine (hlip z (hseg hz)).trans ?_
    have := segment_subset_closedBall_left yb y hz
    rw [mem_closedBall, dist_eq_norm, dist_eq_norm, norm_sub_rev yb y] at this
    exact mul_le_mul_of_nonneg_left this hc₂0
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le' (fun z hz => hd1 z (hseg hz)) hbound
    (convex_segment yb y) (left_mem_segment ℝ yb y) (right_mem_segment ℝ yb y)
  calc _ ≤ c₂ * ‖y - yb‖ * ‖y - yb‖ := h
    _ = c₂ * ‖y - yb‖ ^ 2 := by ring

end MongeAmpere.HalfDomainPogorelov

end
