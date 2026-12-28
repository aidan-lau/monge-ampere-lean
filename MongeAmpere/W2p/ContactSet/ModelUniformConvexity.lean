/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.W2p.ContactSet.Defs
public import MongeAmpere.Basic.Hessian
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import MongeAmpere.Basic.DetPositive
import MongeAmpere.Viscosity.ClassicalSolution
import MongeAmpere.W2p.InnerParallelSet
import MongeAmpere.Convex.ClosureConvexEnvelope
import MongeAmpere.Viscosity.Stability
import MongeAmpere.Convex.ConvexGeometry
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The uniform convexity of `w_Ω` on `Ω_ρ` and the geometry of `Ω_ρ`

Display (unifconv) (`w2p:eq:unifconv`) and helpers for Lemma 6 and Corollary 1:

* `unifConvConst CP n ρ`: the constant `c_ρ = C_P(n, ρ)^{1-n} / 4`.
* `model_hessian_bounds` (`w2p:eq:unifconv`): `4 c_ρ I ≤ D²w ≤ C_P(n, ρ) I` on `Ω_ρ`.
* `IsModelSolution.add_le_of_mem_innerParallel`: the quadratic lower bound
  `w(y) ≥ w(x) + ∇w(x)·(y - x) + 2 c_ρ |y - x|²` for `x, y ∈ Ω_ρ` (Taylor's formula with
  (unifconv)).
* `volume_innerParallel_add_ge` (`w2p:lem6:step4`): `(1 - 2r) Ω_ρ ⊆ Ω_{ρ+r}` and
  `|Ω_{ρ+r}| ≥ (1 - 2nr) |Ω_ρ|`.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped InnerProductSpace Pointwise

variable {n : ℕ}

/-- The constant `c_ρ = C_P(n, ρ)^{1-n} / 4` of Section 3, written with the natural power
`C_P(n, ρ)^{n-1}`. -/
noncomputable def unifConvConst (CP : ℝ → ℝ) (n : ℕ) (ρ : ℝ) : ℝ := (CP ρ ^ (n - 1))⁻¹ / 4

theorem unifConvConst_pos {CP : ℝ → ℝ} {ρ : ℝ} (hCP : 1 ≤ CP ρ) : 0 < unifConvConst CP n ρ := by
  unfold unifConvConst
  have : 0 < CP ρ := by linarith
  positivity

end MongeAmpere

end

public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped InnerProductSpace Pointwise

variable {n : ℕ}

/-- **Display (unifconv)** (`w2p:eq:unifconv`). Let `Ω` be open, `w = w_Ω` with the bound
`‖D²w‖ ≤ C_P(n, ρ)` on `Ω_ρ` of Lemma M, `C_P(n, ρ) ≥ 1`, and `ρ > 0`. Then on `Ω_ρ`,
`4 c_ρ I ≤ D²w ≤ C_P(n, ρ) I`, `c_ρ = C_P(n, ρ)^{1-n}/4`: the eigenvalues of `D²w` are at most
`C_P(n, ρ)` and their product is `1`. Graph dependency: `w2p:lem:model`. -/
theorem model_hessian_bounds {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : IsModelSolution Ω w) {CP : ℝ → ℝ}
    (hwb : HasModelHessianBound CP Ω w) {ρ : ℝ} (hρ : 0 < ρ) (hCP : 1 ≤ CP ρ) :
    ∀ x ∈ {x ∈ Ω | ρ < infDist x (frontier Ω)}, ∀ v : EuclideanSpace ℝ (Fin n),
      4 * unifConvConst CP n ρ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient w) x v, v⟫_ℝ ∧
        ⟪fderiv ℝ (gradient w) x v, v⟫_ℝ ≤ CP ρ * ‖v‖ ^ 2 := by
  intro x hx v
  have hxΩ : x ∈ Ω := hx.1
  have hx2 : ContDiffAt ℝ 2 w x := (hw.2.1.of_le (by norm_num)).contDiffAt (hΩo.mem_nhds hxΩ)
  have hnhds : closure Ω ∈ 𝓝 x := mem_of_superset (hΩo.mem_nhds hxΩ) subset_closure
  have hpos : (hessian w x).IsPositive :=
    isPositive_of_inner (isSelfAdjoint_hessian hx2)
      (hessian_inner_nonneg_of_convexOn hx2 ⟨closure Ω, hnhds, hw.2.2.1⟩)
  have hnorm : ‖hessian w x‖ ≤ CP ρ := hwb ρ hρ x hx
  constructor
  · have h := inv_pow_mul_le_inner_of_det_eq_one hpos hCP hnorm (hw.2.2.2.1 x hxΩ) v
    unfold unifConvConst
    convert h using 2
    ring
  · calc ⟪fderiv ℝ (gradient w) x v, v⟫_ℝ ≤ ‖fderiv ℝ (gradient w) x v‖ * ‖v‖ :=
          real_inner_le_norm _ _
      _ ≤ ‖fderiv ℝ (gradient w) x‖ * ‖v‖ * ‖v‖ := by
          gcongr; exact (fderiv ℝ (gradient w) x).le_opNorm _
      _ ≤ CP ρ * ‖v‖ ^ 2 := by
          rw [mul_assoc, ← sq]
          exact mul_le_mul_of_nonneg_right hnorm (sq_nonneg _)

/-- The Hessian of the model solution is positive definite at every point of `Ω`. -/
theorem IsModelSolution.inner_hessian_pos {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : IsModelSolution Ω w) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Ω) {h : EuclideanSpace ℝ (Fin n)} (hh : h ≠ 0) :
    0 < ⟪fderiv ℝ (gradient w) x h, h⟫_ℝ := by
  have hx2 : ContDiffAt ℝ 2 w x := (hw.2.1.of_le (by norm_num)).contDiffAt (hΩo.mem_nhds hx)
  have hnhds : closure Ω ∈ 𝓝 x := mem_of_superset (hΩo.mem_nhds hx) subset_closure
  obtain ⟨c, hc, hcv⟩ := exists_pos_mul_le_inner_of_det_ne_zero (hessian_inner_symm hx2)
    (hessian_inner_nonneg_of_convexOn hx2 ⟨closure Ω, hnhds, hw.2.2.1⟩)
    (by rw [det_hessian_def, hw.2.2.2.1 x hx]; exact one_ne_zero)
  have : 0 < ‖h‖ ^ 2 := by positivity
  exact lt_of_lt_of_le (by positivity) (hcv h)

/-- **Taylor's formula with (unifconv)**: for `x, y ∈ Ω_ρ` (`Ω` open convex),
`w(x) + ∇w(x)·(y - x) + 2 c_ρ |y - x|² ≤ w(y)`. -/
theorem IsModelSolution.add_le_of_mem_innerParallel {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : IsModelSolution Ω w) {CP : ℝ → ℝ} (hwb : HasModelHessianBound CP Ω w) {ρ : ℝ}
    (hρ : 0 < ρ) (hCP : 1 ≤ CP ρ) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ {x ∈ Ω | ρ < infDist x (frontier Ω)})
    (hy : y ∈ {x ∈ Ω | ρ < infDist x (frontier Ω)}) :
    w x + ⟪gradient w x, y - x⟫_ℝ + 2 * unifConvConst CP n ρ * ‖y - x‖ ^ 2 ≤ w y := by
  set P := {x ∈ Ω | ρ < infDist x (frontier Ω)} with hP
  set c := unifConvConst CP n ρ
  have hPo : IsOpen P := isOpen_innerParallel hΩo ρ
  have hPc : Convex ℝ P := convex_innerParallel hΩo hΩc ρ
  have hPΩ : P ⊆ Ω := fun z hz => hz.1
  set q : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z => (4 * c) / 2 * ‖z - x‖ ^ 2 + ⟪(0 : EuclideanSpace ℝ (Fin n)), z⟫_ℝ + 0 with hq
  have hqc : ContDiff ℝ 2 q := contDiff_quadratic _ _ _ _
  have hw2 : ContDiffOn ℝ 2 w Ω := hw.2.1.of_le (by norm_num)
  have hconv : ConvexOn ℝ P (w - q) := by
    refine MongeAmpere.convexOn_of_hessian_nonneg hPo hPc
      ((hw2.mono hPΩ).sub hqc.contDiffOn) fun z hz v => ?_
    have hz2 : ContDiffAt ℝ 2 w z := hw2.contDiffAt (hΩo.mem_nhds hz.1)
    rw [hessian_sub hz2 hqc.contDiffAt, hessian_quadratic, sub_apply,
      inner_sub_left]
    have := (model_hessian_bounds hΩo hw hwb hρ hCP z hz v).1
    simp only [smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith
  have hx2 : ContDiffAt ℝ 2 w x := hw2.contDiffAt (hΩo.mem_nhds hx.1)
  have hdw : DifferentiableAt ℝ w x := hx2.differentiableAt (by norm_num)
  have hdq : DifferentiableAt ℝ q x := hqc.differentiable (by norm_num) x
  have hsupp := isSupportingAt_gradient_of_convexOn hconv hx (hdw.sub hdq) y hy
  have hgq : gradient q x = 0 := by
    rw [hq, gradient_quadratic]
    simp
  have hg : gradient (w - q) x = gradient w x - gradient q x := by
    simp only [gradient, fderiv_sub hdw hdq, map_sub]
  rw [hg, hgq, sub_zero] at hsupp
  simp only [Pi.sub_apply, hq, sub_self, norm_zero, inner_zero_left] at hsupp
  have : (4 * c) / 2 * 0 ^ 2 = 0 := by ring
  nlinarith [hsupp]

/-! ### The geometry of `Ω_ρ` -/

/-- A closed ball of radius `s` about a point of `Ω_{ρ+s}` lies in `Ω_ρ` (`Ω` open,
`ρ > 0`). -/
theorem closedBall_subset_innerParallel {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {ρ s : ℝ} (hρ : 0 < ρ) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ {x ∈ Ω | ρ + s < infDist x (frontier Ω)}) :
    closedBall x₀ s ⊆ {x ∈ Ω | ρ < infDist x (frontier Ω)} := by
  intro y hy
  have hy' : dist y x₀ ≤ s := hy
  have hd : infDist x₀ (frontier Ω) ≤ infDist y (frontier Ω) + dist x₀ y :=
    infDist_le_infDist_add_dist
  rw [dist_comm] at hd
  exact ⟨ball_subset_of_isOpen_of_lt_infDist_frontier hΩo hx₀.1 hx₀.2 (mem_ball.2 (by linarith)),
    by linarith [hx₀.2]⟩

/-- **Lemma 6, Step 4** (`w2p:lem6:step4`). Let `Ω` be a normalized domain, `0 < ρ ≤ 1/2` and
`r ≥ 0`. If `t = 2r < 1` then `(1 - 2r) Ω_ρ ⊆ Ω_{ρ+r}`; if `2r ≤ 1` then
`|Ω_{ρ+r}| ≥ (1 - 2nr) |Ω_ρ|`. (The source states the inclusion for `t ≤ 1`; for `t = 1` it can
fail, e.g. `Ω = B₁`, `ρ = r = 1/2`, where `Ω_{ρ+r} = ∅`; the measure bound is trivial then.)
Graph dependency: `w2p:def:normalized`. -/
theorem volume_innerParallel_add_ge (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω)
    (hΩc : Convex ℝ Ω) (hB1 : ball 0 1 ⊆ Ω) (hBn : Ω ⊆ ball 0 n) {ρ r : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1 / 2) (hr0 : 0 ≤ r) :
    (2 * r < 1 → (1 - 2 * r) • {x ∈ Ω | ρ < infDist x (frontier Ω)} ⊆
      {x ∈ Ω | ρ + r < infDist x (frontier Ω)}) ∧
    (2 * r ≤ 1 → ENNReal.ofReal (1 - 2 * n * r) * volume {x ∈ Ω | ρ < infDist x (frontier Ω)} ≤
      volume {x ∈ Ω | ρ + r < infDist x (frontier Ω)}) := by
  have : NeZero n := ⟨by omega⟩
  have hb : Bornology.IsBounded Ω := isBounded_ball.subset hBn
  have hne : Ω ≠ univ := MongeAmpere.ne_univ_of_isBounded hb
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω := hB1 (mem_ball_self one_pos)
  have hfr : (frontier Ω).Nonempty := MongeAmpere.frontier_nonempty_of_ne_univ hne h0
  have hincl : 2 * r < 1 → (1 - 2 * r) • {x ∈ Ω | ρ < infDist x (frontier Ω)} ⊆
      {x ∈ Ω | ρ + r < infDist x (frontier Ω)} := by
    intro ht
    rintro _ ⟨x, hx, rfl⟩
    set t := 2 * r with ht_def
    set d := infDist x (frontier Ω)
    have hd : ρ < d := hx.2
    set R := (1 - t) * d + t with hR
    have hRpos : 0 < R := by nlinarith
    have hballx : ball x d ⊆ Ω := MongeAmpere.ball_infDist_frontier_subset hΩo hne hx.1
    have hsub : ball ((1 - t) • x) R ⊆ Ω := by
      intro y hy
      set z := y - (1 - t) • x with hz
      have hzR : ‖z‖ < R := by rw [mem_ball, dist_eq_norm] at hy; exact hy
      have hy₁ : x + (d / R) • z ∈ Ω := hballx (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (by linarith) hRpos.le)]
        rw [div_mul_eq_mul_div, div_lt_iff₀ hRpos]
        exact mul_lt_mul_of_pos_left hzR (hd.trans' hρ0))
      have hy₂ : (1 / R) • z ∈ Ω := hB1 (by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
          one_div, inv_mul_lt_iff₀ hRpos, mul_one]
        exact hzR)
      have hcomb := hΩc hy₁ hy₂ (by linarith : (0 : ℝ) ≤ 1 - t) (by linarith : (0 : ℝ) ≤ t)
        (by ring)
      convert hcomb using 1
      rw [hz, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
      have : (1 - t) * (d / R) + t * (1 / R) = 1 := by
        field_simp
        rw [hR]
      rw [this, one_smul]
      abel
    have hle := le_infDist_frontier_of_ball_subset hΩo hfr hsub
    refine ⟨hsub (mem_ball_self hRpos), lt_of_lt_of_le ?_ hle⟩
    have h1 : 0 < (1 - t) * (d - ρ) := mul_pos (by linarith) (by linarith)
    nlinarith
  refine ⟨hincl, fun ht => ?_⟩
  rcases eq_or_lt_of_le ht with heq | hlt
  · have : 1 - 2 * (n : ℝ) * r ≤ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    rw [ENNReal.ofReal_of_nonpos this, zero_mul]
    exact bot_le
  · have hsm := Measure.addHaar_smul volume (1 - 2 * r) {x ∈ Ω | ρ < infDist x (frontier Ω)}
    rw [finrank_euclideanSpace_fin] at hsm
    calc ENNReal.ofReal (1 - 2 * n * r) * volume {x ∈ Ω | ρ < infDist x (frontier Ω)}
        ≤ ENNReal.ofReal |(1 - 2 * r) ^ n| * volume {x ∈ Ω | ρ < infDist x (frontier Ω)} := by
          gcongr
          rw [abs_of_pos (pow_pos (by linarith) n)]
          have := one_add_mul_le_pow (a := -(2 * r)) (by linarith) n
          rw [← sub_eq_add_neg] at this
          linarith
      _ = volume ((1 - 2 * r) • {x ∈ Ω | ρ < infDist x (frontier Ω)}) := hsm.symm
      _ ≤ _ := measure_mono (hincl hlt)

end MongeAmpere

end
