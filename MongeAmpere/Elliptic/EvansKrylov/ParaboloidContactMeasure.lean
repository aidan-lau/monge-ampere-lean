/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.EvansKrylov.GlobalContact
public import MongeAmpere.Elliptic.EvansKrylov.MeasureEstimate
public import MongeAmpere.Elliptic.EvansKrylov.LocalMaximumPrinciple
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Evans–Krylov: the measure lemma with contact paraboloids

The basic step of the `W^{2,δ}`
estimate ([CC, Lemmas 7.5 and 7.7], ball version): there are `M₁, μ, η > 0`, depending only on
`n`, `lam`, `Lam`, such that if `u ≥ 0` on a set `Ω ⊇ B̄₂`, `M⁻(D²u) ≤ η` in `B₂` and `u ≤ 1`
somewhere in `B̄₁`, then `|B_{1/8} ∩ G_{M₁}(u, Ω)| ≥ μ`, where `G_t(u, Ω) = paraContact Ω u t` is
the set of points at which `u` is touched from below on `Ω` by a paraboloid of opening `t`.

Proof: ABP with global contact (`abp_pucciSuper_touchSet`) for `w = u + φ` (`φ` the barrier
`exists_barrier`) with right-hand side `C 1_{B_{1/8}} + η`; the `η`-part is absorbed for
`η = lam / 16`. At a contact point `x ∈ B_{1/8}` the plane of slope `∇w(x)` supports `w` on `B̄₂`,
and `φ` is semiconcave (`exists_semiconcave_const`), so `u` is touched by a paraboloid on `B̄₂`;
outside `B̄₂`, `u ≥ 0` dominates the paraboloid since `u(x) ≤ C` and `|∇u(x)| ≤ C / 4 + sup |∇φ|`.

## Main results

* `convexOn_add_inner_gradient_le`, `gradient_const_mul_add_const`.
* `exists_semiconcave_const`: uniform semiconcavity of a `C²` function on a closed ball.
* `paraContact`: the contact set `G_t(u, Ω)`.
* `exists_volume_paraContact_ge`: the measure lemma with contact paraboloids.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory InnerProductSpace
open scoped InnerProductSpace RealInnerProductSpace ENNReal

variable {n : ℕ}

/-- The first-order inequality for a convex function differentiable at `x`:
`u x + ⟪∇u(x), y - x⟫ ≤ u y` for `x, y ∈ D`. -/
theorem convexOn_add_inner_gradient_le {D : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ConvexOn ℝ D u) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ D) (hy : y ∈ D) (hd : DifferentiableAt ℝ u x) :
    u x + ⟪gradient u x, y - x⟫ ≤ u y := by
  let L := AffineMap.lineMap (k := ℝ) x y
  have hpre : Icc (0 : ℝ) 1 ⊆ L ⁻¹' D :=
    fun _ ht ↦ hu.1.segment_subset hx hy (lineMap_mem_segment ℝ x y ht)
  have hconvex : ConvexOn ℝ (Icc (0 : ℝ) 1) (u ∘ L) :=
    (hu.comp_affineMap L).subset hpre (convex_Icc _ _)
  have hL : HasDerivAt L (y - x) 0 := AffineMap.hasDerivAt_lineMap
  have hderiv : HasDerivAt (u ∘ L) ⟪gradient u x, y - x⟫ 0 := by
    rw [inner_gradient_left]
    exact hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hL (by simp [L])
  have hs := hconvex.le_slope_of_hasDerivAt
    (x := 0) (y := 1) (by norm_num) (by norm_num) zero_lt_one hderiv
  simp [Function.comp_apply, slope_def_field, L] at hs
  rw [inner_gradient_left, map_sub]
  linarith

/-- `∇(c u + b) = c ∇u`. -/
theorem gradient_const_mul_add_const {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : DifferentiableAt ℝ u x) (c b : ℝ) :
    gradient (fun y => c * u y + b) x = c • gradient u x := by
  change (toDual ℝ _).symm (fderiv ℝ (fun y => c * u y + b) x) = _
  rw [((hu.hasFDerivAt.const_mul c).add_const b).fderiv, map_smul]
  rfl

/-- A `C²` function is uniformly semiconcave on a closed ball:
`φ y ≤ φ x + ⟪∇φ(x), y - x⟫ + Ch / 2 |y - x|²`. -/
theorem exists_semiconcave_const {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (R : ℝ) : ∃ Ch : ℝ, 0 ≤ Ch ∧ ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        φ y ≤ φ x + ⟪gradient φ x, y - x⟫ + Ch / 2 * ‖y - x‖ ^ 2 := by
  have hcont : Continuous (hessian φ) :=
    continuous_iff_continuousAt.2 fun x => continuousAt_hessian_of_contDiffAt hφ.contDiffAt
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n))
    (R + 1)).exists_bound_of_continuousOn hcont.continuousOn
  set Ch := max C₁ 0 with hChdef
  refine ⟨Ch, le_max_right _ _, fun x hx y hy => ?_⟩
  set q : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z => Ch / 2 * ‖z - 0‖ ^ 2 + ⟪(0 : EuclideanSpace ℝ (Fin n)), z⟫ + 0 with hqdef
  set r : EuclideanSpace ℝ (Fin n) → ℝ := fun z => (-1) * φ z + 0 with hrdef
  have hq : ContDiff ℝ 2 q := contDiff_quadratic _ _ _ _
  have hr : ContDiff ℝ 2 r := (contDiff_const.mul hφ).add contDiff_const
  have hψconv : ConvexOn ℝ (ball 0 (R + 1)) (fun z => q z + r z) := by
    refine convexOn_of_hessian_nonneg isOpen_ball (convex_ball _ _) (hq.add hr).contDiffOn
      fun z hz v => ?_
    rw [hessian_add hq.contDiffAt hr.contDiffAt, hqdef, hessian_quadratic, hrdef,
      hessian_const_mul_add_const hφ.contDiffAt]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.id_apply, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    have h1 : ⟪hessian φ z v, v⟫ ≤ ‖hessian φ z‖ * ‖v‖ ^ 2 := by
      calc ⟪hessian φ z v, v⟫ ≤ ‖hessian φ z v‖ * ‖v‖ := real_inner_le_norm _ _
        _ ≤ ‖hessian φ z‖ * ‖v‖ * ‖v‖ :=
            mul_le_mul_of_nonneg_right ((hessian φ z).le_opNorm v) (norm_nonneg v)
        _ = ‖hessian φ z‖ * ‖v‖ ^ 2 := by ring
    have h2 : ‖hessian φ z‖ ≤ Ch :=
      (hC₁ z (ball_subset_closedBall hz)).trans (le_max_left _ _)
    nlinarith [sq_nonneg ‖v‖]
  have hxb : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (R + 1) :=
    closedBall_subset_ball (by linarith) hx
  have hyb : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (R + 1) :=
    closedBall_subset_ball (by linarith) hy
  have hdq : DifferentiableAt ℝ q x := hq.differentiable (by norm_num) x
  have hdr : DifferentiableAt ℝ r x := hr.differentiable (by norm_num) x
  have h := convexOn_add_inner_gradient_le hψconv hxb hyb (hdq.add hdr)
  have hgrad : gradient (fun z => q z + r z) x = Ch • x - gradient φ x := by
    rw [gradient_add_of_differentiableAt hdq hdr, hqdef, gradient_quadratic, hrdef,
      gradient_const_mul_add_const (hφ.differentiable (by norm_num) x)]
    simp only [add_zero, neg_one_smul, sub_eq_add_neg, neg_zero]
  rw [hgrad] at h
  simp only [hqdef, hrdef, sub_zero, inner_zero_left, add_zero] at h
  rw [inner_sub_left, real_inner_smul_left] at h
  have e : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, x⟫ + ‖x‖ ^ 2 := norm_sub_sq_real y x
  have e2 : ⟪x, y - x⟫ = ⟪y, x⟫ - ‖x‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
  rw [e2] at h
  rw [e]
  nlinarith

/-- The set of points of `Ω` at which `u` is touched from below on `Ω` by a concave paraboloid
of opening `t` (with the slope `∇u(x)`). -/
def paraContact (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x ∈ Ω ∧ ∀ y ∈ Ω, u x + ⟪gradient u x, y - x⟫ - t / 2 * ‖y - x‖ ^ 2 ≤ u y}

/-- **Measure lemma with contact paraboloids** ( [CC, Lemma 7.5/7.7], ball
version): if `u ≥ 0` on `Ω ⊇ B̄₂`, `M⁻(D²u) ≤ η` in `B₂` and `u ≤ 1` somewhere in `B̄₁`, then
`u` is touched from below on `Ω` by paraboloids of opening `M₁` on a subset of `B_{1/8}` of
measure `≥ μ`. -/
theorem exists_volume_paraContact_ge [NeZero n] {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ M₁ μ η : ℝ, 0 < M₁ ∧ 0 < μ ∧ 0 < η ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (Ω : Set (EuclideanSpace ℝ (Fin n))), closedBall 0 2 ⊆ Ω →
      ContDiffOn ℝ 2 u (ball 0 2) → ContinuousOn u (closedBall 0 2) →
      (∀ x ∈ Ω, 0 ≤ u x) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 2, PucciSuper lam Lam (hessian u x) η) →
      (∃ x₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, u x₀ ≤ 1) →
      ENNReal.ofReal μ ≤
        volume {x | x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8) ∧ x ∈ paraContact Ω u M₁} := by
  obtain ⟨φ, C, hφc, hφ2, hφ1, hφC, htrC, htr0⟩ := exists_barrier (n := n) (Lam := Lam) hlam
  have hC0 : 0 < C := by
    have h1 := hφ1 0 (by simp)
    have h2 := hφC 0
    linarith
  have hgc : Continuous (gradient φ) :=
    continuous_iff_continuousAt.2 fun x => continuousAt_gradient_of_contDiffAt hφc.contDiffAt
  obtain ⟨Cg₁, hCg₁⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n))
    2).exists_bound_of_continuousOn hgc.continuousOn
  set Cg := max Cg₁ 0 with hCg
  have hCg0 : 0 ≤ Cg := le_max_right _ _
  obtain ⟨Ch, hCh0, hsc⟩ := exists_semiconcave_const hφc 2
  set η : ℝ := lam / 16 with hη
  have hη0 : 0 < η := by positivity
  set M₁ : ℝ := Ch + 2 * (C + (C / 4 + Cg)) + 1 with hM₁
  set V : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) with hV
  have hV0 : V ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  have hVt : V ≠ ∞ := measure_ball_lt_top.ne
  set B : ℝ := ((C + η) / lam) ^ n with hB
  have hB0 : 0 < B := by positivity
  refine ⟨M₁, (1 / 4) ^ n / 2 * V.toReal / B, η, by positivity, ?_, hη0, ?_⟩
  · exact div_pos (mul_pos (by positivity) (ENNReal.toReal_pos hV0 hVt)) hB0
  intro u Ω hΩ hu hucont hu0 hsuper ⟨x₀, hx₀, hux₀⟩
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun z => u z + φ z with hw
  set f : EuclideanSpace ℝ (Fin n) → ℝ := fun z => if ‖z‖ < 1 / 8 then C + η else η with hf
  have hbΩ : IsOpen (ball (0 : EuclideanSpace ℝ (Fin n)) 2) := isOpen_ball
  have hcl : closure (ball (0 : EuclideanSpace ℝ (Fin n)) 2) = closedBall 0 2 :=
    closure_ball 0 (by norm_num)
  have hwc : ContinuousOn w (closure (ball 0 2)) := by
    rw [hcl]; exact hucont.add hφc.continuous.continuousOn
  have hw2 : ContDiffOn ℝ 2 w (ball 0 2) := ContDiffOn.add hu hφc.contDiffOn
  have hbd : ∀ x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin n)) 2), 0 ≤ w x := by
    intro x hx
    rw [frontier_ball 0 (by norm_num)] at hx
    have hx' : ‖x‖ = 2 := by simpa using hx
    have := hu0 x (hΩ (by simp [hx']))
    have := hφ2 x hx'.ge
    simp only [hw]; linarith
  have hx₀Ω : x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 2 :=
    mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hx₀) (by norm_num))
  have hwx₀ : w x₀ ≤ -1 := by
    have := hφ1 x₀ (by simpa using hx₀)
    simp only [hw]; linarith
  have hwx₀' : -C ≤ w x₀ := by
    have := hu0 x₀ (hΩ (closedBall_subset_closedBall (by norm_num) hx₀))
    have := hφC x₀
    simp only [hw]; linarith
  set T := touchSet (ball (0 : EuclideanSpace ℝ (Fin n)) 2) w (-w x₀ / (2 * 2)) with hT
  have hsup : ∀ x ∈ T, PucciSuper lam Lam (hessian w x) (f x) := by
    intro x hx
    obtain ⟨a, ha, htr⟩ := hsuper x hx.1.1
    refine ⟨a, ha, ?_⟩
    have hux : ContDiffAt ℝ 2 u x := hu.contDiffAt (hbΩ.mem_nhds hx.1.1)
    rw [hessian_add hux hφc.contDiffAt, traceComp_add_right]
    simp only [hf]
    split_ifs with h
    · linarith [htrC x a ha]
    · linarith [htr0 x a (not_lt.1 h) ha]
  have habp := abp_pucciSuper_touchSet hlam hbΩ (c := 0) (R := 2) ball_subset_closedBall hwc hw2
    hbd hx₀Ω (by linarith) hsup
  set S := ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8) ∩ T with hS
  have hTmeas : MeasurableSet T := measurableSet_touchSet hbΩ hw2 _
  -- upper bound of the right side
  have hR : ∫⁻ x in T, ENNReal.ofReal ((f x / lam) ^ n) ≤
      ENNReal.ofReal B * volume S +
        ENNReal.ofReal ((η / lam) ^ n) * (ENNReal.ofReal (2 ^ n) * V) := by
    calc ∫⁻ x in T, ENNReal.ofReal ((f x / lam) ^ n)
        ≤ ∫⁻ x in T, ((ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8)).indicator
              (fun _ => ENNReal.ofReal B) x + ENNReal.ofReal ((η / lam) ^ n)) := by
          refine lintegral_mono fun x => ?_
          simp only [hf, indicator, mem_ball, dist_zero_right]
          split_ifs with h
          · exact le_self_add
          · simp
      _ = ENNReal.ofReal B * volume S + ENNReal.ofReal ((η / lam) ^ n) * volume T := by
          rw [lintegral_add_right _ measurable_const, lintegral_indicator_const measurableSet_ball,
            Measure.restrict_apply measurableSet_ball, setLIntegral_const]
      _ ≤ _ := by
          gcongr
          calc volume T ≤ volume (ball (0 : EuclideanSpace ℝ (Fin n)) 2) :=
                measure_mono fun x hx => hx.1.1
            _ = ENNReal.ofReal (2 ^ n) * V := by
                rw [Measure.addHaar_ball_of_pos volume _ two_pos, finrank_euclideanSpace_fin]
  -- lower bound of the left side
  have hL : ENNReal.ofReal ((1 / 4) ^ n) * V ≤ ENNReal.ofReal ((-w x₀ / (2 * 2)) ^ n) * V := by
    gcongr ?_ * V
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by norm_num) (by linarith) n)
  have hmain := hL.trans (habp.trans hR)
  -- pass to real numbers
  have hSfin : volume S ≠ ∞ :=
    measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne
  have hreal : (1 / 4) ^ n * V.toReal ≤
      B * (volume S).toReal + (η / lam) ^ n * (2 ^ n * V.toReal) := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      hSfin, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      hVt)⟩) hmain
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSfin)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVt)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at this
  have hsmall : (η / lam) ^ n * 2 ^ n ≤ (1 / 4) ^ n / 2 := by
    have h1 : η / lam = 1 / 16 := by rw [hη]; field_simp
    rw [h1, ← mul_pow]
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
    have h2 : (1 / 16 * 2 : ℝ) ^ n = (1 / 4) ^ n * (1 / 2) ^ n := by rw [← mul_pow]; norm_num
    rw [h2]
    have h3 : (1 / 2 : ℝ) ^ n ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
        _ = 1 / 2 := by norm_num
    have h4 : (0 : ℝ) ≤ (1 / 4) ^ n := by positivity
    nlinarith
  have hVr : 0 < V.toReal := ENNReal.toReal_pos hV0 hVt
  have hSlow : (1 / 4) ^ n / 2 * V.toReal / B ≤ (volume S).toReal := by
    rw [div_le_iff₀ hB0]
    have : (η / lam) ^ n * (2 ^ n * V.toReal) ≤ (1 / 4) ^ n / 2 * V.toReal := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hsmall hVr.le
    linarith
  refine (ENNReal.ofReal_le_ofReal hSlow).trans ?_
  rw [ENNReal.ofReal_toReal hSfin]
  refine measure_mono ?_
  -- contact points are touched by paraboloids on `Ω`
  rintro x ⟨hx8, hxT⟩
  have hx8' : ‖x‖ < 1 / 8 := mem_ball_zero_iff.1 hx8
  have hxb2 : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 2 := hxT.1.1
  have hxcb : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 2 := ball_subset_closedBall hxb2
  refine ⟨hx8, hΩ hxcb, fun y hy => ?_⟩
  have hux : DifferentiableAt ℝ u x :=
    (hu.contDiffAt (hbΩ.mem_nhds hxb2)).differentiableAt (by norm_num)
  have hφx : DifferentiableAt ℝ φ x := hφc.differentiable (by norm_num) x
  have hgradw : gradient w x = gradient u x + gradient φ x :=
    gradient_add_of_differentiableAt hux hφx
  have hwx : w x ≤ 0 := hxT.1.2.1
  have hslope : ‖gradient w x‖ < -w x₀ / (2 * 2) := hxT.2.1
  have hsupp := hxT.2.2
  rw [hcl] at hsupp
  have hφx' : ‖gradient φ x‖ ≤ Cg := (hCg₁ x hxcb).trans (le_max_left _ _)
  have hgu : ‖gradient u x‖ ≤ C / 4 + Cg := by
    have : gradient u x = gradient w x - gradient φ x := by rw [hgradw]; abel
    rw [this]
    calc ‖gradient w x - gradient φ x‖ ≤ ‖gradient w x‖ + ‖gradient φ x‖ := norm_sub_le _ _
      _ ≤ C / 4 + Cg := by linarith
  have hux0 : u x ≤ C := by have := hφC x; simp only [hw] at hwx; linarith
  by_cases hy2 : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 2
  · have h1 := hsupp y hy2
    have h2 := hsc x hxcb y hy2
    rw [hgradw, inner_add_left] at h1
    simp only [hw] at h1
    have h3 : 0 ≤ ‖y - x‖ ^ 2 := sq_nonneg _
    have h4 : Ch ≤ M₁ := by rw [hM₁]; linarith
    nlinarith
  · have hy2' : 2 < ‖y‖ := by simpa using hy2
    have hs : 1 ≤ ‖y - x‖ := by
      have := norm_sub_norm_le y x
      linarith
    have h1 : ⟪gradient u x, y - x⟫ ≤ (C / 4 + Cg) * ‖y - x‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hgu (norm_nonneg _))
    have h0 := hu0 y hy
    have hG0 : 0 ≤ C / 4 + Cg := by positivity
    have hsq : ‖y - x‖ ≤ ‖y - x‖ ^ 2 := by nlinarith
    have h5 : C ≤ C * ‖y - x‖ ^ 2 := by nlinarith
    have h6 : (C / 4 + Cg) * ‖y - x‖ ≤ (C / 4 + Cg) * ‖y - x‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hG0
    have h7 : (C + (C / 4 + Cg)) * ‖y - x‖ ^ 2 ≤ M₁ / 2 * ‖y - x‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [hM₁]; linarith
    nlinarith

end MongeAmpere

end
