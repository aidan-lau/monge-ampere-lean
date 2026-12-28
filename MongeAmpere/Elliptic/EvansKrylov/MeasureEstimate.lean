/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.EvansKrylov.AleksandrovBakelmanPucci
public import MongeAmpere.Elliptic.EvansKrylov.GaussianBarrier
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Evans–Krylov: the basic measure estimate

The basic measure estimate ([CC, Lemma 4.5], ball version): there are
`M > 1` and `μ > 0`, depending only on `n`, `lam`, `Lam`, such that every nonnegative classical
supersolution `u` of `M⁻(D²u) ≤ 0` in `B₂` that is `≤ 1` somewhere in `B̄₁` satisfies
`|{u ≤ M} ∩ B_{1/8}| ≥ μ`.

Proof: ABP (`abp_pucciSuper`) for `w = u + φ` on `B₂`, `φ` the barrier (`exists_barrier`), with
right-hand side `C · 1_{B_{1/8}}`; on the contact set `w ≤ 0`, so `u ≤ -φ ≤ C`.

## Main results

* `hessian_add`: `D²(u + φ) = D²u + D²φ` for `C²` functions.
* `exists_volume_sublevel_ge`: the basic measure estimate.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace ENNReal

variable {n : ℕ}

theorem gradient_add_of_differentiableAt {u φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hu : DifferentiableAt ℝ u y) (hφ : DifferentiableAt ℝ φ y) :
    gradient (fun z => u z + φ z) y = gradient u y + gradient φ y := by
  change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (u + φ) y) = _
  rw [(hu.hasFDerivAt.add hφ.hasFDerivAt).fderiv, map_add]
  rfl

/-- `D²(u + φ)(x) = D²u(x) + D²φ(x)` for `u`, `φ` `C²` at `x`. -/
theorem hessian_add {u φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) (hφ : ContDiffAt ℝ 2 φ x) :
    hessian (fun z => u z + φ z) x = hessian u x + hessian φ x := by
  have h1 : gradient (fun z => u z + φ z) =ᶠ[𝓝 x] fun y => gradient u y + gradient φ y := by
    filter_upwards [eventually_differentiableAt hu, eventually_differentiableAt hφ] with y h1 h2
    exact gradient_add_of_differentiableAt h1 h2
  rw [hessian_def, h1.fderiv_eq]
  exact ((differentiableAt_gradient hu).hasFDerivAt.add
    (differentiableAt_gradient hφ).hasFDerivAt).fderiv

/-- **Basic measure estimate** ([CC, Lemma 4.5]). -/
theorem exists_volume_sublevel_ge [NeZero n] {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ M μ : ℝ, 1 < M ∧ 0 < μ ∧ ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 2 u (ball 0 2) → ContinuousOn u (closedBall 0 2) →
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 2, 0 ≤ u x) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 2, PucciSuper lam Lam (hessian u x) 0) →
      (∃ x₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, u x₀ ≤ 1) →
      ENNReal.ofReal μ ≤
        volume {x | x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8) ∧ u x ≤ M} := by
  obtain ⟨φ, C, hφc, hφ2, hφ1, hφC, htrC, htr0⟩ := exists_barrier (n := n) (Lam := Lam) hlam
  have hC0 : 0 < C := by
    have h1 := hφ1 0 (by simp)
    have h2 := hφC 0
    linarith
  set V : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) with hV
  have hV0 : V ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  have hVt : V ≠ ∞ := measure_ball_lt_top.ne
  set B : ℝ := (C / lam) ^ n with hB
  have hB0 : 0 < B := by positivity
  refine ⟨max C 2, (1 / 4) ^ n * V.toReal / B, by simp, ?_, ?_⟩
  · exact div_pos (mul_pos (by positivity) (ENNReal.toReal_pos hV0 hVt)) hB0
  intro u hu hucont hu0 hsuper ⟨x₀, hx₀, hux₀⟩
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun z => u z + φ z with hw
  set f : EuclideanSpace ℝ (Fin n) → ℝ := fun z => if ‖z‖ < 1 / 8 then C else 0 with hf
  have hΩ : IsOpen (ball (0 : EuclideanSpace ℝ (Fin n)) 2) := isOpen_ball
  have hcl : closure (ball (0 : EuclideanSpace ℝ (Fin n)) 2) = closedBall 0 2 :=
    closure_ball 0 (by norm_num)
  have hwc : ContinuousOn w (closure (ball 0 2)) := by
    rw [hcl]; exact hucont.add hφc.continuous.continuousOn
  have hw2 : ContDiffOn ℝ 2 w (ball 0 2) := ContDiffOn.add hu hφc.contDiffOn
  have hbd : ∀ x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin n)) 2), 0 ≤ w x := by
    intro x hx
    rw [frontier_ball 0 (by norm_num)] at hx
    have hx' : ‖x‖ = 2 := by simpa using hx
    have := hu0 x (by simp [hx'])
    have := hφ2 x hx'.ge
    simp only [hw]; linarith
  have hsup : ∀ x ∈ abpSet (ball 0 2) w, PucciSuper lam Lam (hessian w x) (f x) := by
    intro x hx
    obtain ⟨a, ha, htr⟩ := hsuper x hx.1
    refine ⟨a, ha, ?_⟩
    have hux : ContDiffAt ℝ 2 u x := hu.contDiffAt (hΩ.mem_nhds hx.1)
    rw [hessian_add hux hφc.contDiffAt, traceComp_add_right]
    simp only [hf]
    split_ifs with h
    · linarith [htrC x a ha]
    · linarith [htr0 x a (not_lt.1 h) ha]
  have hx₀Ω : x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 2 :=
    mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hx₀) (by norm_num))
  have hwx₀ : w x₀ ≤ -1 := by
    have := hφ1 x₀ (by simpa using hx₀)
    simp only [hw]; linarith
  have habp := abp_pucciSuper hlam hΩ (c := 0) (R := 2) ball_subset_closedBall hwc hw2 hbd hsup
    hx₀Ω (by linarith)
  set S := {x | x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8) ∧ u x ≤ max C 2} with hS
  -- lower bound of the left side
  have hL : ENNReal.ofReal ((1 / 4) ^ n) * V ≤
      ENNReal.ofReal ((-w x₀ / (2 * 2)) ^ n) * V := by
    gcongr ?_ * V
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by norm_num) (by linarith) n)
  -- upper bound of the right side
  have hR : ∫⁻ x in abpSet (ball 0 2) w, ENNReal.ofReal ((f x / lam) ^ n) ≤
      ENNReal.ofReal B * volume S := by
    calc ∫⁻ x in abpSet (ball 0 2) w, ENNReal.ofReal ((f x / lam) ^ n)
        ≤ ∫⁻ x in abpSet (ball 0 2) w,
            (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8)).indicator
              (fun _ => ENNReal.ofReal B) x := by
          refine lintegral_mono fun x => ?_
          simp only [hf, indicator, mem_ball, dist_zero_right]
          split_ifs with h
          · exact le_rfl
          · simp [zero_pow (NeZero.ne n)]
      _ = ENNReal.ofReal B * volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8) ∩
            abpSet (ball 0 2) w) := by
          rw [lintegral_indicator_const measurableSet_ball,
            Measure.restrict_apply measurableSet_ball]
      _ ≤ ENNReal.ofReal B * volume S := by
          gcongr
          rintro x ⟨hx1, hx2⟩
          refine ⟨hx1, ?_⟩
          have h1 := hx2.2.1
          have h2 := hφC x
          simp only [hw] at h1
          exact (by linarith : u x ≤ C).trans (le_max_left _ _)
  have hmain : ENNReal.ofReal ((1 / 4) ^ n) * V ≤ volume S * ENNReal.ofReal B := by
    rw [mul_comm (volume S)]; exact hL.trans (habp.trans hR)
  have hμ : ENNReal.ofReal ((1 / 4) ^ n * V.toReal / B) =
      ENNReal.ofReal ((1 / 4) ^ n) * V / ENNReal.ofReal B := by
    rw [ENNReal.ofReal_div_of_pos hB0, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal hVt]
  rw [hμ]
  exact ENNReal.div_le_of_le_mul hmain

/-! ### Scaling -/

theorem hasFDerivAt_affine_smul (z : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => z + r • y)
      (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y :=
  ((hasFDerivAt_id y).const_smul r).const_add z

theorem gradient_comp_affine_smul {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (z : EuclideanSpace ℝ (Fin n)) (r : ℝ) {y : EuclideanSpace ℝ (Fin n)}
    (hu : DifferentiableAt ℝ u (z + r • y)) :
    gradient (fun y => u (z + r • y)) y = r • gradient u (z + r • y) := by
  have h := hu.hasFDerivAt.comp y (hasFDerivAt_affine_smul z r y)
  refine ext_inner_right ℝ fun p => ?_
  rw [inner_gradient_left, show (fun y => u (z + r • y)) =
    u ∘ (fun y : EuclideanSpace ℝ (Fin n) => z + r • y) from rfl, h.fderiv, real_inner_smul_left,
    inner_gradient_left]
  simp

/-- `D²(u (z + r ·))(y) = r² D²u(z + r y)`. -/
theorem hessian_comp_affine_smul {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (z : EuclideanSpace ℝ (Fin n)) (r : ℝ) {y : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u (z + r • y)) :
    hessian (fun y => u (z + r • y)) y = r ^ 2 • hessian u (z + r • y) := by
  have hT : Tendsto (fun y : EuclideanSpace ℝ (Fin n) => z + r • y) (𝓝 y) (𝓝 (z + r • y)) :=
    (hasFDerivAt_affine_smul z r y).continuousAt.tendsto
  have h1 : gradient (fun y => u (z + r • y)) =ᶠ[𝓝 y]
      fun y => r • gradient u (z + r • y) := by
    filter_upwards [hT.eventually (eventually_differentiableAt hu)] with y' hy'
    exact gradient_comp_affine_smul z r hy'
  have h2 := ((differentiableAt_gradient hu).hasFDerivAt.comp y
    (hasFDerivAt_affine_smul z r y)).const_smul r
  rw [hessian_def, h1.fderiv_eq, show (fun y => r • gradient u (z + r • y)) =
    r • (gradient u ∘ (fun y : EuclideanSpace ℝ (Fin n) => z + r • y)) from rfl,
    h2.fderiv]
  refine ContinuousLinearMap.ext fun p => ?_
  simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_smul, hessian_def]
  rw [sq]

/-- **Basic measure estimate, scaled**: the measure estimate in `B_{2r}(z)`. -/
theorem exists_volume_sublevel_ge_scaled [NeZero n] {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ M μ : ℝ, 1 < M ∧ 0 < μ ∧ ∀ (z : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 2 u (ball z (2 * r)) → ContinuousOn u (closedBall z (2 * r)) →
      (∀ x ∈ closedBall z (2 * r), 0 ≤ u x) →
      (∀ x ∈ ball z (2 * r), PucciSuper lam Lam (hessian u x) 0) →
      (∃ x₀ ∈ closedBall z r, u x₀ ≤ 1) →
      ENNReal.ofReal (μ * r ^ n) ≤ volume {x | x ∈ ball z (r / 8) ∧ u x ≤ M} := by
  obtain ⟨M, μ, hM, hμ, hmain⟩ := exists_volume_sublevel_ge (n := n) (Lam := Lam) hlam
  refine ⟨M, μ, hM, hμ, fun z r hr u hu hucont hu0 hsuper hx₀ => ?_⟩
  set T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y => z + r • y with hTdef
  have hTc : ContDiff ℝ 2 T := contDiff_const.add (contDiff_id.const_smul r)
  have hTdist : ∀ y, dist (T y) z = r * ‖y‖ := fun y => by
    simp [hTdef, dist_eq_norm, norm_smul, abs_of_pos hr]
  have hTball : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 2, T y ∈ ball z (2 * r) := fun y hy => by
    rw [mem_ball, hTdist]; rw [mem_ball_zero_iff] at hy; nlinarith
  have hTcball : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 2, T y ∈ closedBall z (2 * r) :=
    fun y hy => by
      rw [mem_closedBall, hTdist]; rw [mem_closedBall_zero_iff] at hy; nlinarith
  set ũ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => u (T y) with hũ
  have h1 : ContDiffOn ℝ 2 ũ (ball 0 2) := hu.comp hTc.contDiffOn hTball
  have h2 : ContinuousOn ũ (closedBall 0 2) := hucont.comp hTc.continuous.continuousOn hTcball
  have h3 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 2, 0 ≤ ũ y := fun y hy =>
    hu0 _ (hTcball y hy)
  have h4 : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 2, PucciSuper lam Lam (hessian ũ y) 0 := by
    intro y hy
    obtain ⟨a, ha, htr⟩ := hsuper _ (hTball y hy)
    refine ⟨a, ha, ?_⟩
    have hux : ContDiffAt ℝ 2 u (z + r • y) :=
      hu.contDiffAt (isOpen_ball.mem_nhds (hTball y hy))
    rw [hũ, hessian_comp_affine_smul z r hux, traceComp_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) htr
  have h5 : ∃ y₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ũ y₀ ≤ 1 := by
    obtain ⟨x₀, hx₀, hux₀⟩ := hx₀
    refine ⟨r⁻¹ • (x₀ - z), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
        ← dist_eq_norm]
      rw [mem_closedBall] at hx₀
      rw [inv_mul_le_iff₀ hr]; linarith
    · simp only [hũ, hTdef, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
      exact hux₀
  have hS := hmain ũ h1 h2 h3 h4 h5
  set S := {y | y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8) ∧ ũ y ≤ M} with hSdef
  have himg : T '' S ⊆ {x | x ∈ ball z (r / 8) ∧ u x ≤ M} := by
    rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
    refine ⟨?_, hy2⟩
    rw [mem_ball, hTdist]; rw [mem_ball_zero_iff] at hy1; nlinarith
  have hT' : T '' S = AffineMap.homothety z r '' ((fun y => y + z) '' S) := by
    rw [image_image]
    congr 1
    funext y
    simp [hTdef, AffineMap.homothety_apply, add_comm]
  have hvol : volume (T '' S) = ENNReal.ofReal (r ^ n) * volume S := by
    rw [hT', Measure.addHaar_image_homothety, image_add_right, measure_preimage_add_right,
      finrank_euclideanSpace_fin, abs_of_pos (by positivity)]
  calc ENNReal.ofReal (μ * r ^ n) = ENNReal.ofReal (r ^ n) * ENNReal.ofReal μ := by
        rw [mul_comm, ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (r ^ n) * volume S := by gcongr
    _ = volume (T '' S) := hvol.symm
    _ ≤ _ := measure_mono himg

end MongeAmpere

end
