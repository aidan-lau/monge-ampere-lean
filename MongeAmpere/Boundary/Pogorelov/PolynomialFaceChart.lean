/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pogorelov.RotatedMobiusChart
public import MongeAmpere.Elliptic.LinearDirichlet.SphereChart
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A polynomial flattening of the face, uniform in `δ`

For the bootstrap we need a chart onto the **flat** half ball whose second derivative is
constant (so that the pulled-back first-order coefficient is as regular as the coefficients
themselves). We use

  `P(x) = Q_e (x - δ/2 |x|² e)`  (`bootP`),  `⟪P(x), e₀⟫ = -ρ_δ(x)`  (`inner_bootP`),

with `Q_e` the reflection of `Boundary/Pogorelov/RotatedMobiusChart.lean` (`Q_e e₀ = e`), so that
the flat side is the fixed half space `{⟪ζ, e₀⟫ > 0}`. Its derivative is
`DP(x) v = Q_e (v - δ ⟪x, v⟫ e)` and `D²P(x)(v, w) = -δ ⟪v, w⟫ Q_e e` is constant. The inverse is
explicit (`bootG`): with `z = Q_e ζ`, `s = ⟪z, e⟫ + δ/2 (|z|² - ⟪z, e⟫²)` and
`h = 2s / (1 + √(1 - 2δs))`,

  `G(ζ) = z + (h - ⟪z, e⟫) e`,

so `P ∘ G = id` where `2δs ≤ 1` (`bootP_bootG`) and `G ∘ P = id` where `δ ⟪x, e⟫ ≤ 1`
(`bootG_bootP`). On `B_{1/4}` the map `P` is `7/8`-bi-Lipschitz from below, so `G` is
`8/7`-Lipschitz on `B_{1/24}` (`dist_bootG_le`). All constants are uniform in
`0 ≤ δ ≤ 1/2` and in `e`.
-/

public section

open Set Metric Filter Topology
open scoped InnerProductSpace

namespace MongeAmpere.HalfDomainPogorelov



variable {n : ℕ} [NeZero n]

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The flattening `P(x) = Q_e (x - δ/2 |x|² e)`. -/
@[expose] noncomputable def bootP (δ : ℝ) (e x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  chartQ e (x - (δ / 2 * ‖x‖ ^ 2) • e)

/-- `s(z) = ⟪z, e⟫ + δ/2 (|z|² - ⟪z, e⟫²)`. -/
@[expose] noncomputable def bootS (δ : ℝ) (e z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪z, e⟫_ℝ + δ / 2 * (‖z‖ ^ 2 - ⟪z, e⟫_ℝ ^ 2)

/-- `h(z) = 2 s / (1 + √(1 - 2δs))`, the root of `h - δ/2 h² = s` near `0`. -/
@[expose] noncomputable def bootH (δ : ℝ) (e z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  2 * bootS δ e z / (1 + √(1 - 2 * δ * bootS δ e z))

/-- The inverse chart `G(ζ) = z + (h(z) - ⟪z, e⟫) e`, `z = Q_e ζ`. -/
@[expose] noncomputable def bootG (δ : ℝ) (e ζ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  chartQ e ζ + (bootH δ e (chartQ e ζ) - ⟪chartQ e ζ, e⟫_ℝ) • e

/-- `DP(x) = Q_e ∘ (id - δ ⟪x, ·⟫ e)`. -/
@[expose] noncomputable def bootDP (δ : ℝ) (e x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (chartQ e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
    (ContinuousLinearMap.id ℝ _ - δ • bdryLam e x)

variable {δ : ℝ} {e : EuclideanSpace ℝ (Fin n)}

theorem inner_chartQ_e0 (he : ‖e‖ = 1) (y : E) : ⟪chartQ e y, chartE0⟫_ℝ = ⟪y, e⟫_ℝ := by
  have h := inner_chartQ_e he (chartQ e y)
  rw [chartQ_chartQ] at h
  exact h.symm

omit [NeZero n] in
theorem inner_self_e (he : ‖e‖ = 1) : ⟪e, e⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, he]; norm_num

/-- `⟪P(x), e₀⟫ = -ρ_δ(x)`. -/
theorem inner_bootP (he : ‖e‖ = 1) (x : E) :
    ⟪bootP δ e x, chartE0⟫_ℝ = -rhoDelta δ e x := by
  rw [bootP, inner_chartQ_e0 he, inner_sub_left, real_inner_smul_left, inner_self_e he,
    rhoDelta_def]
  ring

/-- The scalar identity behind `P ∘ G = id`: `h - δ/2 h² = s`. -/
theorem bootH_identity {s q : ℝ} (hq0 : 0 ≤ q) (hq : q ^ 2 = 1 - 2 * δ * s) :
    2 * s / (1 + q) - δ / 2 * (2 * s / (1 + q)) ^ 2 = s := by
  have h1 : (1 + q) ≠ 0 := by positivity
  field_simp
  linear_combination (-s) * hq

/-- **`P ∘ G = id`** where `2δ s(Q_e ζ) ≤ 1`. -/
theorem bootP_bootG (he : ‖e‖ = 1) {ζ : E} (hs : 2 * δ * bootS δ e (chartQ e ζ) ≤ 1) :
    bootP δ e (bootG δ e ζ) = ζ := by
  set z := chartQ e ζ with hz
  set s := bootS δ e z with hs'
  set q := √(1 - 2 * δ * s) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = 1 - 2 * δ * s := Real.sq_sqrt (by linarith)
  have hH : bootH δ e z = 2 * s / (1 + q) := rfl
  have hid := bootH_identity hq0 hq2
  set h := 2 * s / (1 + q) with hh
  have hee := inner_self_e he
  have hG : bootG δ e ζ = z + (h - ⟪z, e⟫_ℝ) • e := by rw [bootG, ← hz, hH]
  have hnorm : ‖z + (h - ⟪z, e⟫_ℝ) • e‖ ^ 2 = ‖z‖ ^ 2 - ⟪z, e⟫_ℝ ^ 2 + h ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hee, real_inner_comm z e]
    ring
  have hcoef : h - ⟪z, e⟫_ℝ - δ / 2 * ‖z + (h - ⟪z, e⟫_ℝ) • e‖ ^ 2 = 0 := by
    rw [hnorm]
    have : s = ⟪z, e⟫_ℝ + δ / 2 * (‖z‖ ^ 2 - ⟪z, e⟫_ℝ ^ 2) := rfl
    linarith
  have : z + (h - ⟪z, e⟫_ℝ) • e - (δ / 2 * ‖z + (h - ⟪z, e⟫_ℝ) • e‖ ^ 2) • e = z := by
    rw [add_sub_assoc, ← sub_smul, hcoef, zero_smul, add_zero]
  rw [bootP, hG, this, hz, chartQ_chartQ]

/-- **`G ∘ P = id`** where `δ ⟪x, e⟫ ≤ 1`. -/
theorem bootG_bootP (he : ‖e‖ = 1) {x : E} (hx : δ * ⟪x, e⟫_ℝ ≤ 1) :
    bootG δ e (bootP δ e x) = x := by
  have hee := inner_self_e he
  set c := δ / 2 * ‖x‖ ^ 2 with hc
  set z := x - c • e with hz
  have hQ : chartQ e (bootP δ e x) = z := by rw [bootP, chartQ_chartQ]
  have hzn : ⟪z, e⟫_ℝ = ⟪x, e⟫_ℝ - c := by
    rw [hz, inner_sub_left, real_inner_smul_left, hee, mul_one]
  have hzz : ‖z‖ ^ 2 = ‖x‖ ^ 2 - 2 * c * ⟪x, e⟫_ℝ + c ^ 2 := by
    rw [hz, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hee, real_inner_comm x e]
    ring
  have hs : bootS δ e z = ⟪x, e⟫_ℝ - δ / 2 * ⟪x, e⟫_ℝ ^ 2 := by
    rw [bootS, hzn, hzz, hc]; ring
  have hsq : √(1 - 2 * δ * bootS δ e z) = 1 - δ * ⟪x, e⟫_ℝ := by
    rw [hs, show 1 - 2 * δ * (⟪x, e⟫_ℝ - δ / 2 * ⟪x, e⟫_ℝ ^ 2) = (1 - δ * ⟪x, e⟫_ℝ) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)
  have hH : bootH δ e z = ⟪x, e⟫_ℝ := by
    rw [bootH, hsq, hs, show (1 : ℝ) + (1 - δ * ⟪x, e⟫_ℝ) = 2 - δ * ⟪x, e⟫_ℝ by ring]
    have h2 : 2 - δ * ⟪x, e⟫_ℝ ≠ 0 := by linarith
    rw [div_eq_iff h2]
    ring
  rw [bootG, hQ, hH, hzn, hz, sub_sub_cancel, sub_add_cancel]

/-! ### Norm and Lipschitz bounds -/

omit [NeZero n] in
theorem abs_bootS_le (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {z : E} (hz : ‖z‖ ≤ 1) :
    |bootS δ e z| ≤ 2 * ‖z‖ := by
  have h1 : |⟪z, e⟫_ℝ| ≤ ‖z‖ := (abs_real_inner_le_norm z e).trans (by rw [he, mul_one])
  have h2 : 0 ≤ ‖z‖ ^ 2 - ⟪z, e⟫_ℝ ^ 2 := by
    have : ⟪z, e⟫_ℝ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    linarith
  have h3 : ‖z‖ ^ 2 - ⟪z, e⟫_ℝ ^ 2 ≤ ‖z‖ := by nlinarith [sq_nonneg ⟪z, e⟫_ℝ, norm_nonneg z]
  rw [bootS]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg h2, abs_of_nonneg (by positivity : 0 ≤ δ / 2)]
  have : δ / 2 * (‖z‖ ^ 2 - ⟪z, e⟫_ℝ ^ 2) ≤ ‖z‖ := by nlinarith
  linarith

/-- The square-root condition `2δ s ≤ 1/2` on `B_{1/8}`. -/
theorem two_mul_bootS_le (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {ζ : E}
    (hζ : ‖ζ‖ ≤ 1 / 8) : 2 * δ * bootS δ e (chartQ e ζ) ≤ 1 / 2 := by
  have h := abs_bootS_le he hδ hδ2 (z := chartQ e ζ) (by rw [norm_chartQ]; linarith)
  rw [norm_chartQ] at h
  have := (abs_le.1 h).2
  nlinarith

theorem norm_bootG_le (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {ζ : E}
    (hζ : ‖ζ‖ ≤ 1 / 8) : ‖bootG δ e ζ‖ ≤ 6 * ‖ζ‖ := by
  set z := chartQ e ζ with hz
  have hzn : ‖z‖ = ‖ζ‖ := norm_chartQ ζ
  have hS := abs_bootS_le he hδ hδ2 (z := z) (by rw [hzn]; linarith)
  have hq : 0 ≤ √(1 - 2 * δ * bootS δ e z) := Real.sqrt_nonneg _
  have hH : |bootH δ e z| ≤ 4 * ‖z‖ := by
    rw [bootH, abs_div, abs_mul, abs_two, abs_of_pos (by linarith : (0 : ℝ) < 1 + _),
      div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg z]
  have h1 : |⟪z, e⟫_ℝ| ≤ ‖z‖ := (abs_real_inner_le_norm z e).trans (by rw [he, mul_one])
  rw [bootG, ← hz]
  calc ‖z + (bootH δ e z - ⟪z, e⟫_ℝ) • e‖ ≤ ‖z‖ + |bootH δ e z - ⟪z, e⟫_ℝ| := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, he, mul_one, Real.norm_eq_abs]
    _ ≤ ‖z‖ + (4 * ‖z‖ + ‖z‖) := by gcongr; exact (abs_sub _ _).trans (add_le_add hH h1)
    _ = 6 * ‖ζ‖ := by rw [hzn]; ring

theorem norm_bootP_le (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {x : E} (hx : ‖x‖ ≤ 1) :
    ‖bootP δ e x‖ ≤ 2 * ‖x‖ := by
  rw [bootP, norm_chartQ]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [norm_nonneg x]

/-- `P` is `7/8`-bi-Lipschitz from below on `B̄_{1/4}`. -/
theorem dist_bootP_ge (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {x y : E}
    (hx : ‖x‖ ≤ 1 / 4) (hy : ‖y‖ ≤ 1 / 4) :
    7 / 8 * ‖x - y‖ ≤ ‖bootP δ e x - bootP δ e y‖ := by
  rw [bootP, bootP, ← map_sub, norm_chartQ]
  have hd : x - (δ / 2 * ‖x‖ ^ 2) • e - (y - (δ / 2 * ‖y‖ ^ 2) • e) =
      (x - y) - (δ / 2 * (‖x‖ ^ 2 - ‖y‖ ^ 2)) • e := by
    rw [mul_sub, sub_smul]; abel
  rw [hd]
  have h1 : |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ ‖x - y‖ / 2 := by
    have : ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ - ‖y‖) * (‖x‖ + ‖y‖) := by ring
    rw [this, abs_mul]
    have h2 : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
    have h3 : |‖x‖ + ‖y‖| ≤ 1 / 2 := by
      rw [abs_of_nonneg (by positivity)]; linarith
    calc |‖x‖ - ‖y‖| * |‖x‖ + ‖y‖| ≤ ‖x - y‖ * (1 / 2) :=
          mul_le_mul h2 h3 (abs_nonneg _) (norm_nonneg _)
      _ = ‖x - y‖ / 2 := by ring
  have h4 : ‖(δ / 2 * (‖x‖ ^ 2 - ‖y‖ ^ 2)) • e‖ ≤ ‖x - y‖ / 8 := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    nlinarith [norm_nonneg (x - y), abs_nonneg (‖x‖ ^ 2 - ‖y‖ ^ 2)]
  have := norm_sub_norm_le (x - y) ((δ / 2 * (‖x‖ ^ 2 - ‖y‖ ^ 2)) • e)
  linarith

/-- **`G` is `8/7`-Lipschitz on `B̄_{1/24}`.** -/
theorem dist_bootG_le (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {ζ ζ' : E}
    (hζ : ‖ζ‖ ≤ 1 / 24) (hζ' : ‖ζ'‖ ≤ 1 / 24) :
    dist (bootG δ e ζ) (bootG δ e ζ') ≤ 8 / 7 * dist ζ ζ' := by
  have h1 := norm_bootG_le he hδ hδ2 (ζ := ζ) (by linarith)
  have h2 := norm_bootG_le he hδ hδ2 (ζ := ζ') (by linarith)
  have h := dist_bootP_ge he hδ hδ2 (x := bootG δ e ζ) (y := bootG δ e ζ') (by linarith)
    (by linarith)
  rw [bootP_bootG he ((two_mul_bootS_le he hδ hδ2 (by linarith)).trans (by norm_num)),
    bootP_bootG he ((two_mul_bootS_le he hδ hδ2 (by linarith)).trans (by norm_num))] at h
  rw [dist_eq_norm, dist_eq_norm]
  linarith

/-! ### Smoothness and derivatives -/

omit [NeZero n] in
theorem contDiff_bootS (δ : ℝ) (e : EuclideanSpace ℝ (Fin n)) : ContDiff ℝ ⊤ (bootS δ e) := by
  have h1 : ContDiff ℝ ⊤ fun z : E => ⟪z, e⟫_ℝ := contDiff_id.inner ℝ contDiff_const
  unfold bootS
  exact h1.add (contDiff_const.mul ((contDiff_norm_sq ℝ).sub (h1.pow 2)))

/-- `G` is smooth where `2δ s < 1`. -/
theorem contDiffAt_bootG {ζ : E} (hs : 0 < 1 - 2 * δ * bootS δ e (chartQ e ζ))
    {m : WithTop ℕ∞} :
    ContDiffAt ℝ m (bootG δ e) ζ := by
  have hQ : ContDiff ℝ ⊤ fun ζ : E => chartQ e ζ := (chartQ e).toContinuousLinearEquiv.contDiff
  have hS : ContDiffAt ℝ m (fun ζ => bootS δ e (chartQ e ζ)) ζ :=
    ((contDiff_bootS δ e).comp hQ).contDiffAt.of_le le_top
  have hsq : ContDiffAt ℝ m (fun ζ => √(1 - 2 * δ * bootS δ e (chartQ e ζ))) ζ :=
    (contDiffAt_const.sub (contDiffAt_const.mul hS)).sqrt hs.ne'
  have hden : 1 + √(1 - 2 * δ * bootS δ e (chartQ e ζ)) ≠ 0 := by
    have := Real.sqrt_nonneg (1 - 2 * δ * bootS δ e (chartQ e ζ)); linarith
  have hH : ContDiffAt ℝ m (fun ζ => bootH δ e (chartQ e ζ)) ζ :=
    (contDiffAt_const.mul hS).div (contDiffAt_const.add hsq) hden
  have hI : ContDiffAt ℝ m (fun ζ => ⟪chartQ e ζ, e⟫_ℝ) ζ :=
    ((hQ.inner ℝ contDiff_const).contDiffAt).of_le le_top
  exact (hQ.contDiffAt.of_le le_top).add ((hH.sub hI).smul contDiffAt_const)

theorem bootDP_apply (δ : ℝ) (e x v : E) :
    bootDP δ e x v = chartQ e (v - (δ * ⟪x, v⟫_ℝ) • e) := by
  simp [bootDP, bdryLam_apply, smul_smul]

theorem hasFDerivAt_bootP (x : E) : HasFDerivAt (bootP δ e) (bootDP δ e x) x := by
  have h2 := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (δ / 2)).smul_const e
  have h := (chartQ e : E →L[ℝ] E).hasFDerivAt.comp x ((hasFDerivAt_id x).sub h2)
  have heq : (chartQ e : E →L[ℝ] E).comp (ContinuousLinearMap.id ℝ E -
      ((δ / 2) • 2 • innerSL ℝ x).smulRight e) = bootDP δ e x := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [bootDP_apply]
    simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    congr 2
    ring_nf
  rw [← heq]
  exact h

theorem fderiv_bootP : fderiv ℝ (bootP δ e) = bootDP δ e :=
  funext fun x => (hasFDerivAt_bootP x).fderiv

theorem contDiff_bootP : ContDiff ℝ ⊤ (bootP δ e) := by
  unfold bootP
  exact (chartQ e).toContinuousLinearEquiv.contDiff.comp
    (contDiff_id.sub ((contDiff_const.mul (contDiff_norm_sq ℝ)).smul contDiff_const))

theorem hasFDerivAt_bootDP (x : E) :
    HasFDerivAt (bootDP δ e)
      ((ContinuousLinearMap.compL ℝ E E E (chartQ e : E →L[ℝ] E)).comp (-(δ • bdryLam e))) x := by
  have h := (ContinuousLinearMap.compL ℝ E E E (chartQ e : E →L[ℝ] E)).hasFDerivAt.comp x
    ((hasFDerivAt_const (ContinuousLinearMap.id ℝ E) x).sub ((bdryLam e).hasFDerivAt.const_smul δ))
  have hfun : bootDP δ e = fun x => ContinuousLinearMap.compL ℝ E E E (chartQ e : E →L[ℝ] E)
      (ContinuousLinearMap.id ℝ E - δ • bdryLam e x) := rfl
  rw [hfun]
  refine h.congr_fderiv ?_
  ext v w
  simp

/-- `D²P(x)(v, w) = -δ ⟪v, w⟫ Q_e e`, independent of `x`. -/
theorem fderiv_fderiv_bootP_apply (x v w : E) :
    fderiv ℝ (fderiv ℝ (bootP δ e)) x v w = -(δ * ⟪v, w⟫_ℝ) • chartQ e e := by
  rw [fderiv_bootP, (hasFDerivAt_bootDP x).fderiv]
  simp [bdryLam_apply, smul_smul]

theorem norm_bootDP_apply_le (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {x : E}
    (hx : ‖x‖ ≤ 1) (v : E) : ‖bootDP δ e x v‖ ≤ 2 * ‖v‖ := by
  rw [bootDP_apply, norm_chartQ]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg hδ]
  have := abs_real_inner_le_norm x v
  nlinarith [norm_nonneg v, abs_nonneg ⟪x, v⟫_ℝ, norm_nonneg x]

theorem norm_bootDP_le (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {x : E}
    (hx : ‖x‖ ≤ 1) : ‖bootDP δ e x‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (norm_bootDP_apply_le he hδ hδ2 hx)

theorem norm_bootDP_sub_apply_le (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) (x y v : E) :
    ‖bootDP δ e x v - bootDP δ e y v‖ ≤ ‖x - y‖ * ‖v‖ := by
  rw [bootDP_apply, bootDP_apply, ← map_sub, norm_chartQ,
    show v - (δ * ⟪x, v⟫_ℝ) • e - (v - (δ * ⟪y, v⟫_ℝ) • e) = (δ * ⟪y - x, v⟫_ℝ) • e by
      rw [inner_sub_left, mul_sub, sub_smul]; abel,
    norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg hδ]
  have := abs_real_inner_le_norm (y - x) v
  rw [norm_sub_rev] at this
  nlinarith [abs_nonneg ⟪y - x, v⟫_ℝ, norm_nonneg (y - x), norm_nonneg v]

theorem norm_fderiv_fderiv_bootP_le (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (bootP δ e)) x‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun v w => ?_
  rw [fderiv_fderiv_bootP_apply, norm_smul, norm_chartQ, he, mul_one,
    Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hδ, one_mul]
  have := abs_real_inner_le_norm v w
  nlinarith [abs_nonneg ⟪v, w⟫_ℝ, norm_nonneg v, norm_nonneg w]

/-- The adjoint of `DP(x)`: `⟪DP(x) v, ξ⟫ = ⟪v, Q_e ξ - δ ⟪e, Q_e ξ⟫ x⟫`. -/
theorem inner_bootDP (x v ξ : E) :
    ⟪bootDP δ e x v, ξ⟫_ℝ = ⟪v, chartQ e ξ - (δ * ⟪e, chartQ e ξ⟫_ℝ) • x⟫_ℝ := by
  have hQ : ∀ a : E, ⟪chartQ e a, ξ⟫_ℝ = ⟪a, chartQ e ξ⟫_ℝ := fun a => by
    have := (chartQ e).inner_map_map a (chartQ e ξ)
    rwa [chartQ_chartQ] at this
  rw [bootDP_apply, hQ, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm x v]
  ring

theorem norm_bootDP_adj_ge (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {x : E}
    (hx : ‖x‖ ≤ 1 / 4) (ξ : E) :
    7 / 8 * ‖ξ‖ ≤ ‖chartQ e ξ - (δ * ⟪e, chartQ e ξ⟫_ℝ) • x‖ := by
  have h1 : |⟪e, chartQ e ξ⟫_ℝ| ≤ ‖ξ‖ :=
    (abs_real_inner_le_norm _ _).trans (by rw [he, one_mul, norm_chartQ])
  have h2 : ‖(δ * ⟪e, chartQ e ξ⟫_ℝ) • x‖ ≤ ‖ξ‖ / 8 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hδ]
    have a : δ * |⟪e, chartQ e ξ⟫_ℝ| ≤ 1 / 2 * ‖ξ‖ :=
      mul_le_mul hδ2 h1 (abs_nonneg _) (by norm_num)
    calc δ * |⟪e, chartQ e ξ⟫_ℝ| * ‖x‖ ≤ 1 / 2 * ‖ξ‖ * (1 / 4) :=
          mul_le_mul a hx (norm_nonneg _) (by positivity)
      _ = ‖ξ‖ / 8 := by ring
  have := norm_sub_norm_le (chartQ e ξ) ((δ * ⟪e, chartQ e ξ⟫_ℝ) • x)
  rw [norm_chartQ] at this
  linarith

/-! ### `G` maps the flat half ball into the half domain -/

theorem rhoDelta_bootG (he : ‖e‖ = 1) {ζ : E} (hs : 2 * δ * bootS δ e (chartQ e ζ) ≤ 1) :
    rhoDelta δ e (bootG δ e ζ) = -⟪ζ, chartE0⟫_ℝ := by
  have h := inner_bootP (δ := δ) he (bootG δ e ζ)
  rw [bootP_bootG he hs] at h
  linarith

namespace HalfDomainSetting

variable {k : ℝ} {Ω V : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}

theorem bootG_mem (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2) {ζ : E}
    (hζ : ‖ζ‖ < k / 8) (hpos : 0 < ⟪ζ, chartE0⟫_ℝ) : bootG δ e ζ ∈ Ω := by
  have hk1 := h.k_le_one
  have hk := h.k_pos
  have hζ8 : ‖ζ‖ ≤ 1 / 8 := by linarith
  refine h.mem_of_lt _ ?_ ?_
  · have := norm_bootG_le h.norm_e h.delta_nonneg hδ2 hζ8; linarith
  · rw [rhoDelta_bootG h.norm_e ((two_mul_bootS_le h.norm_e h.delta_nonneg hδ2 hζ8).trans
      (by norm_num))]
    linarith

theorem bootG_mem_closure (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2) {ζ : E}
    (hζ : ‖ζ‖ < k / 8) (hnn : 0 ≤ ⟪ζ, chartE0⟫_ℝ) : bootG δ e ζ ∈ closure Ω := by
  rcases hnn.lt_or_eq with hpos | h0
  · exact subset_closure (h.bootG_mem hδ2 hζ hpos)
  have hk1 := h.k_le_one
  have hk := h.k_pos
  have hζ8 : ‖ζ‖ ≤ 1 / 8 := by linarith
  refine frontier_subset_closure (h.mem_frontier_of_rhoDelta_eq_zero ?_ ?_)
  · have := norm_bootG_le h.norm_e h.delta_nonneg hδ2 hζ8; linarith
  · rw [rhoDelta_bootG h.norm_e ((two_mul_bootS_le h.norm_e h.delta_nonneg hδ2 hζ8).trans
      (by norm_num)), ← h0, neg_zero]

end HalfDomainSetting

end MongeAmpere.HalfDomainPogorelov

end
