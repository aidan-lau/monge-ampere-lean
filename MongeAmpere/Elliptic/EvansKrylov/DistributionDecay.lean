/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.EvansKrylov.MeasureEstimate
public import MongeAmpere.Elliptic.EvansKrylov.InkSpots
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Evans–Krylov: decay of the distribution function

Decay of the distribution function ([CC, Lemma 4.6], ball version): there are
`M > 1` and `c > 0`, depending only on `n`, `lam`, `Lam`, such that every nonnegative classical
supersolution `u` of `M⁻(D²u) ≤ 0` in `B₉` with `u ≤ 1` somewhere in `B̄₁` satisfies
`(1 + c)ᵏ |{u > Mᵏ} ∩ B₁| ≤ |B₁|` for all `k`.

Proof: induction on `k` with the covering lemma (`ink_spots_volume`) for
`A = {u > Mᵏ⁺¹} ∩ B₁ ⊆ B = {u > Mᵏ} ∩ B₁`. If a ball `B̄_r(x)`, `x ∈ B₁`, `r ≤ 1`, is `δ`-dense for
`A` and `u(y) ≤ Mᵏ` at some `y ∈ B̄_{2r}(x) ∩ B₁`, then the scaled measure lemma
(`exists_volume_sublevel_ge_scaled`) for `u / Mᵏ` in `B_{8r}(z)`, `z = (1 - r/2) x`, puts a set of
measure `≥ μ (4r)ⁿ` of `{u ≤ Mᵏ⁺¹}` into `B_{r/2}(z) ⊆ B̄_r(x) ∩ B₁`, a contradiction for
`δ = μ / (2ⁿ |B̄₁|)`. The same lemma at scale `1` gives the base condition of the covering lemma.

## Main results

* `hessian_const_mul`, `volume_closedBall_eq_ofReal`, `measurableSet_superlevel_ball`.
* `volume_superlevel_decay`: decay of the distribution function.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped ENNReal

variable {n : ℕ}

/-- `D²(c u) = c D²u`. -/
theorem hessian_const_mul {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) (c : ℝ) :
    hessian (fun y => c * u y) x = c • hessian u x := by
  have hev : gradient (fun y => c * u y) =ᶠ[𝓝 x] fun y => c • gradient u y := by
    filter_upwards [eventually_differentiableAt hu] with y hy
    have h1 : fderiv ℝ (fun y => c * u y) y = c • fderiv ℝ u y :=
      (hy.hasFDerivAt.const_mul c).fderiv
    simp only [gradient, h1, map_smul]
  rw [hessian_def, hev.fderiv_eq]
  exact ((differentiableAt_gradient hu).hasFDerivAt.const_smul c).fderiv

/-- The volume of a closed ball, `|B̄_r(x)| = rⁿ ω`, `ω = |B̄₁|`. -/
theorem volume_closedBall_eq_ofReal (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall x r) =
      ENNReal.ofReal (r ^ n * (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal) := by
  rw [Measure.addHaar_closedBall' volume x hr, finrank_euclideanSpace_fin,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]

/-- `|B̄₁| > 0`, as a real number. -/
theorem volume_closedBall_one_toReal_pos :
    0 < (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
  ENNReal.toReal_pos (measure_closedBall_pos volume _ one_pos).ne' measure_closedBall_lt_top.ne

/-- Superlevel sets in `B₁` of a function continuous on `B₁` are measurable. -/
theorem measurableSet_superlevel_ball {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContinuousOn u (ball 0 1)) (t : ℝ) :
    MeasurableSet {x | x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∧ t < u x} :=
  (hu.isOpen_inter_preimage isOpen_ball isOpen_Ioi).measurableSet

/-- **Decay of the distribution function** ( [CC, Lemma 4.6], ball version):
`(1 + c)ᵏ |{u > Mᵏ} ∩ B₁| ≤ |B₁|`. -/
theorem volume_superlevel_decay [NeZero n] {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ M : ℝ, ∃ c : ℝ≥0∞, 1 < M ∧ 0 < c ∧ ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 2 u (ball 0 9) → ContinuousOn u (closedBall 0 9) →
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 9, 0 ≤ u x) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 9, PucciSuper lam Lam (hessian u x) 0) →
      (∃ x₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, u x₀ ≤ 1) →
      ∀ k : ℕ, (1 + c) ^ k * volume {x | x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∧ M ^ k < u x}
        ≤ volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  obtain ⟨M, μ, hM, hμ, hB2⟩ := exists_volume_sublevel_ge_scaled (n := n) (Lam := Lam) hlam
  set ω := (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal with hω
  have hω0 : 0 < ω := volume_closedBall_one_toReal_pos
  set δ : ℝ := μ / (2 ^ n * ω) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨M, ENNReal.ofReal δ / 4 ^ n, hM, ENNReal.div_pos (by simpa using hδ0)
    (ENNReal.pow_ne_top (by norm_num)), fun u hu hucont hu0 hsuper hx₀ => ?_⟩
  have hM0 : 0 < M := by linarith
  set S : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k => {x | x ∈ ball 0 1 ∧ M ^ k < u x}
    with hS
  have hcont1 : ContinuousOn u (ball 0 1) :=
    hucont.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
  have hSmeas : ∀ k, MeasurableSet (S k) := fun k => measurableSet_superlevel_ball hcont1 _
  -- the base estimate
  have hbase : ∀ k, ENNReal.ofReal δ * volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 2) ≤
      volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ S (k + 1)) := by
    intro k
    have h := hB2 0 1 one_pos u
      (hu.mono (ball_subset_ball (by norm_num)))
      (hucont.mono (closedBall_subset_closedBall (by norm_num)))
      (fun x hx => hu0 x (closedBall_subset_closedBall (by norm_num) hx))
      (fun x hx => hsuper x (ball_subset_ball (by norm_num) hx)) hx₀
    rw [one_pow, mul_one] at h
    rw [volume_closedBall_eq_ofReal _ (by norm_num), ← ENNReal.ofReal_mul hδ0.le]
    have hδe : δ * (2 ^ n * ω) = μ := by rw [hδ]; field_simp
    rw [hδe]
    refine h.trans (measure_mono ?_)
    rintro x ⟨hx1, hx2⟩
    refine ⟨ball_subset_ball (by norm_num) hx1, fun hx => ?_⟩
    have : M ^ 1 ≤ M ^ (k + 1) := pow_le_pow_right₀ hM.le (by omega)
    rw [pow_one] at this
    exact absurd hx.2 (not_lt.2 (hx2.trans this))
  -- the dense-ball step
  have hdense : ∀ k, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ r : ℝ, 0 < r → r ≤ 1 →
      volume ((closedBall x r ∩ ball 0 1) \ S (k + 1)) <
        ENNReal.ofReal δ * volume (closedBall x r) →
      closedBall x (2 * r) ∩ ball 0 1 ⊆ S k := by
    intro k x hx r hr hr1 hlt y ⟨hy, hy1⟩
    refine ⟨hy1, ?_⟩
    by_contra hyk
    push Not at hyk
    have hx' : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
    set z : EuclideanSpace ℝ (Fin n) := (1 - r / 2) • x with hz
    have hzx : ‖z - x‖ ≤ r / 2 * ‖x‖ := by
      rw [hz, sub_smul, one_smul, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
    have hz1 : ‖z‖ ≤ (1 - r / 2) * ‖x‖ := by
      rw [hz, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have hnx : 0 ≤ ‖x‖ := norm_nonneg x
    set ũ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => (M ^ k)⁻¹ * u y with hũ
    have hMk : 0 < M ^ k := pow_pos hM0 k
    have hball : ball z (2 * (4 * r)) ⊆ ball 0 9 := by
      intro w hw
      rw [mem_ball, dist_eq_norm] at hw
      rw [mem_ball_zero_iff]
      calc ‖w‖ ≤ ‖w - z‖ + ‖z‖ := norm_le_norm_sub_add w z
        _ < 9 := by nlinarith
    have hcball : closedBall z (2 * (4 * r)) ⊆ closedBall 0 9 := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_closedBall_zero_iff]
      calc ‖w‖ ≤ ‖w - z‖ + ‖z‖ := norm_le_norm_sub_add w z
        _ ≤ 9 := by nlinarith
    have h := hB2 z (4 * r) (by positivity) ũ
      ((contDiffOn_const.mul hu).mono hball)
      ((continuousOn_const.mul hucont).mono hcball)
      (fun w hw => mul_nonneg (inv_nonneg.2 hMk.le) (hu0 w (hcball hw)))
      (fun w hw => by
        obtain ⟨a, ha, htr⟩ := hsuper w (hball hw)
        refine ⟨a, ha, ?_⟩
        rw [hũ, hessian_const_mul (hu.contDiffAt (isOpen_ball.mem_nhds (hball hw))),
          traceComp_smul_right]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hMk.le) htr)
      ⟨y, by
        rw [mem_closedBall, dist_eq_norm]
        rw [mem_closedBall, dist_eq_norm] at hy
        calc ‖y - z‖ ≤ ‖y - x‖ + ‖x - z‖ := norm_sub_le_norm_sub_add_norm_sub y x z
          _ ≤ 4 * r := by rw [norm_sub_rev x z]; nlinarith,
        by rw [hũ, inv_mul_le_iff₀ hMk, mul_one]; exact hyk⟩
    have hsub : {w | w ∈ ball z (4 * r / 8) ∧ ũ w ≤ M} ⊆
        (closedBall x r ∩ ball 0 1) \ S (k + 1) := by
      rintro w ⟨hw, hwM⟩
      rw [mem_ball, dist_eq_norm] at hw
      refine ⟨⟨?_, ?_⟩, fun hwS => ?_⟩
      · rw [mem_closedBall, dist_eq_norm]
        calc ‖w - x‖ ≤ ‖w - z‖ + ‖z - x‖ := norm_sub_le_norm_sub_add_norm_sub w z x
          _ ≤ r := by nlinarith
      · rw [mem_ball_zero_iff]
        calc ‖w‖ ≤ ‖w - z‖ + ‖z‖ := norm_le_norm_sub_add w z
          _ < 1 := by nlinarith
      · have h1 : u w ≤ M ^ (k + 1) := by
          rw [hũ, inv_mul_le_iff₀ hMk] at hwM
          rw [pow_succ]; linarith
        exact absurd hwS.2 (not_lt.2 h1)
    have h2 := h.trans (measure_mono hsub)
    have h3 := h2.trans_lt hlt
    rw [volume_closedBall_eq_ofReal _ hr.le, ← ENNReal.ofReal_mul hδ0.le,
      ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h3
    have h4 : δ * (r ^ n * ω) ≤ μ * (4 * r) ^ n := by
      have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have h4n : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
      have hrn : 0 < r ^ n := pow_pos hr n
      rw [mul_pow, hδ]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : μ * (r ^ n * ω) ≤ μ * (4 ^ n * r ^ n) * (2 ^ n * ω) := by
        have : r ^ n * ω ≤ 4 ^ n * r ^ n * (2 ^ n * ω) := by
          have hp : 0 < r ^ n * ω := by positivity
          nlinarith [mul_le_mul h4n h2n zero_le_one (by positivity : (0:ℝ) ≤ 4 ^ n)]
        nlinarith
      linarith
    linarith
  intro k
  induction k with
  | zero =>
    simp only [pow_zero, one_mul]
    exact measure_mono fun x hx => hx.1
  | succ k ih =>
    have hAB : S (k + 1) ⊆ S k := fun x hx =>
      ⟨hx.1, lt_trans (pow_lt_pow_right₀ hM (Nat.lt_succ_self k)) hx.2⟩
    have hstep := ink_spots_volume hδ0 (hSmeas (k + 1)) (hSmeas k) hAB (fun x hx => hx.1)
      (hbase k) (hdense k)
    calc (1 + ENNReal.ofReal δ / 4 ^ n) ^ (k + 1) * volume (S (k + 1))
        = (1 + ENNReal.ofReal δ / 4 ^ n) ^ k *
            ((1 + ENNReal.ofReal δ / 4 ^ n) * volume (S (k + 1))) := by
          rw [pow_succ, mul_assoc]
      _ ≤ (1 + ENNReal.ofReal δ / 4 ^ n) ^ k * volume (S k) := by gcongr
      _ ≤ _ := ih

end MongeAmpere

end
