/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.EvansKrylov.WeakHarnack
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Evans–Krylov: the local maximum principle

The local maximum principle ([CC, Thm 4.8 (2)]): for every `p > 0`
there is `C = C(n, lam, Lam, p)` such that every classical subsolution `M⁺(D²w) ≥ 0` in `B₁`
(`∀ x, PucciSub lam Lam (hessian w x) 0`), continuous on `B̄₁`, satisfies
`(w⁺(x))^p ≤ C ∫_{B₁} (w⁺)^p` for `x ∈ B_{1/2}`.

Proof (the classical argument, simplified by continuity on `B̄₁`): with `γ = n / p`, let `x₀`
maximize `g = w (1 - |y|)^γ` on `B̄₁`, `ν = w(x₀)`, `2r = 1 - |x₀|`. On `B̄_{δr}(x₀)`, `w ≤ ν K`
with `K = (1 - δ/2)^{-γ}`, so `v = ν K - w` is a nonnegative supersolution with `v(x₀) = ν (K - 1)`;
the scaled `L^ε` estimate (`lintegral_rpow_le_of_super_scaled`) with `δ` small shows that
`w > ν / 2` on half of `B_{δr/9}(x₀)`, so `∫ (w⁺)^p ≥ c (ν/2)^p (δ r)ⁿ = c' g(x₀)^p`.

## Main results

* `hessian_const_mul_add_const`: `D²(c u + b) = c D²u`.
* `lmp_step`: the measure step.
* `local_maximum_principle`: the local maximum principle.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped ENNReal

variable {n : ℕ}

/-- `D²(c u + b) = c D²u`. -/
theorem hessian_const_mul_add_const {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (c b : ℝ) :
    hessian (fun y => c * u y + b) x = c • hessian u x := by
  have hev : gradient (fun y => c * u y + b) =ᶠ[𝓝 x] fun y => c • gradient u y := by
    filter_upwards [eventually_differentiableAt hu] with y hy
    have h1 : fderiv ℝ (fun y => c * u y + b) y = c • fderiv ℝ u y :=
      ((hy.hasFDerivAt.const_mul c).add_const b).fderiv
    simp only [gradient, h1, map_smul]
  rw [hessian_def, hev.fderiv_eq]
  exact ((differentiableAt_gradient hu).hasFDerivAt.const_smul c).fderiv

/-- Choice of the small parameter `δ` in the local maximum principle. -/
theorem exists_delta_lmp {A ε γ ω : ℝ} (hε : 0 < ε) (hω : 0 < ω) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ A * (2 * (((1 - δ / 2) ^ γ)⁻¹ - 1)) ^ ε < ω := by
  have hcont : ContinuousAt (fun δ : ℝ => A * (2 * (((1 - δ / 2) ^ γ)⁻¹ - 1)) ^ ε) 0 := by
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.rpow_const _ (Or.inr hε.le)
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.sub _ continuousAt_const
    apply ContinuousAt.inv₀ _ (by simp)
    apply ContinuousAt.rpow_const _ (Or.inl (by norm_num))
    fun_prop
  have h0 : (fun δ : ℝ => A * (2 * (((1 - δ / 2) ^ γ)⁻¹ - 1)) ^ ε) 0 = 0 := by
    simp [Real.zero_rpow hε.ne']
  have hev := hcont.tendsto.eventually (gt_mem_nhds (h0 ▸ hω))
  obtain ⟨δ, hδ, hδ'⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))).exists
  exact ⟨δ, hδ'.1, hδ'.2, hδ⟩

/-- The measure step of the local maximum principle: if a subsolution `w` is `≤ ν K` on
`B̄_{9R}(x₀) ⊆ B₁` and `w(x₀) = ν > 0`, with `K - 1` small, then `w > ν / 2` on half of
`B_R(x₀)`, so `∫_{B₁} (w⁺)^p ≥ (ν/2)^p Rⁿ |B₁| / 2`. -/
theorem lmp_step {lam Lam ε : ℝ} {C₀ : ℝ≥0∞} (hε : 0 < ε) (hC₀ : C₀ ≠ ∞)
    (hWH : ∀ (z : EuclideanSpace ℝ (Fin n)) (ρ : ℝ), 0 < ρ →
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 2 u (ball z (9 * ρ)) → ContinuousOn u (closedBall z (9 * ρ)) →
      (∀ x ∈ closedBall z (9 * ρ), 0 ≤ u x) →
      (∀ x ∈ ball z (9 * ρ), PucciSuper lam Lam (hessian u x) 0) →
      ∀ m : ℝ, 0 < m → (∃ x₀ ∈ closedBall z ρ, u x₀ ≤ m) →
      ∫⁻ x in ball z ρ, ENNReal.ofReal (u x ^ ε) ≤ C₀ * ENNReal.ofReal (ρ ^ n * m ^ ε))
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiffOn ℝ 2 w (ball 0 1))
    (hwcont : ContinuousOn w (closedBall 0 1))
    (hsub : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, PucciSub lam Lam (hessian w x) 0)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R K ν p : ℝ} (hR : 0 < R)
    (hsub1 : closedBall x₀ (9 * R) ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) 1) (hν0 : 0 < ν)
    (hK1 : 1 < K) (hp : 0 < p) (hwle : ∀ y ∈ closedBall x₀ (9 * R), w y ≤ ν * K)
    (hwx₀ : w x₀ = ν)
    (hδA : C₀.toReal * (2 * (K - 1)) ^ ε <
      (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal / 2) :
    ENNReal.ofReal ((ν / 2) ^ p) *
        ENNReal.ofReal (R ^ n * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal / 2) ≤
      ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ENNReal.ofReal (max (w y) 0 ^ p) := by
  set ω := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal with hω
  set v : EuclideanSpace ℝ (Fin n) → ℝ := fun y => (-1) * w y + ν * K with hv
  have hv1 : ContDiffOn ℝ 2 v (ball x₀ (9 * R)) :=
    ((contDiffOn_const.mul hw).add contDiffOn_const).mono (ball_subset_closedBall.trans hsub1)
  have hv2 : ContinuousOn v (closedBall x₀ (9 * R)) :=
    ((continuousOn_const.mul hwcont).add continuousOn_const).mono
      (hsub1.trans ball_subset_closedBall)
  have hv3 : ∀ y ∈ closedBall x₀ (9 * R), 0 ≤ v y := by
    intro y hy
    have := hwle y hy
    simp only [hv]; linarith
  have hv4 : ∀ y ∈ ball x₀ (9 * R), PucciSuper lam Lam (hessian v y) 0 := by
    intro y hy
    have hy1 := hsub1 (ball_subset_closedBall hy)
    obtain ⟨a, ha, htr⟩ := hsub y hy1
    refine ⟨a, ha, ?_⟩
    rw [hv, hessian_const_mul_add_const (hw.contDiffAt (isOpen_ball.mem_nhds hy1)),
      traceComp_smul_right]
    linarith
  have hm0 : 0 < ν * (K - 1) := mul_pos hν0 (by linarith)
  have hv5 : ∃ x₁ ∈ closedBall x₀ R, v x₁ ≤ ν * (K - 1) :=
    ⟨x₀, mem_closedBall_self hR.le, by simp only [hv, hwx₀]; linarith⟩
  have hWHv := hWH x₀ R hR v hv1 hv2 hv3 hv4 (ν * (K - 1)) hm0 hv5
  set S := ball x₀ R ∩ w ⁻¹' Ioi (ν / 2) with hS
  have hballsub : ball x₀ R ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hsub1
  have hSmeas : MeasurableSet S :=
    ((hwcont.mono (hballsub.trans ball_subset_closedBall)).isOpen_inter_preimage isOpen_ball
      isOpen_Ioi).measurableSet
  have hlow : ENNReal.ofReal ((ν / 2) ^ ε) * volume (ball x₀ R \ S) ≤
      C₀ * ENNReal.ofReal (R ^ n * (ν * (K - 1)) ^ ε) := by
    calc ENNReal.ofReal ((ν / 2) ^ ε) * volume (ball x₀ R \ S)
        = ∫⁻ _ in ball x₀ R \ S, ENNReal.ofReal ((ν / 2) ^ ε) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in ball x₀ R \ S, ENNReal.ofReal (v y ^ ε) := by
          refine setLIntegral_mono' (measurableSet_ball.diff hSmeas) fun y hy => ?_
          refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hε.le)
          have hy' : ¬ (ν / 2 < w y) := fun h => hy.2 ⟨hy.1, h⟩
          push Not at hy'
          simp only [hv]; nlinarith
      _ ≤ ∫⁻ y in ball x₀ R, ENNReal.ofReal (v y ^ ε) := lintegral_mono_set sdiff_subset
      _ ≤ _ := hWHv
  have hIS : ENNReal.ofReal ((ν / 2) ^ p) * volume S ≤
      ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ENNReal.ofReal (max (w y) 0 ^ p) := by
    calc ENNReal.ofReal ((ν / 2) ^ p) * volume S
        = ∫⁻ _ in S, ENNReal.ofReal ((ν / 2) ^ p) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in S, ENNReal.ofReal (max (w y) 0 ^ p) := by
          refine setLIntegral_mono' hSmeas fun y hy => ?_
          refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hp.le)
          exact (le_of_lt hy.2).trans (le_max_left _ _)
      _ ≤ _ := lintegral_mono_set (inter_subset_left.trans hballsub)
  refine le_trans ?_ hIS
  gcongr
  -- `|S| ≥ Rⁿ ω / 2`
  have hfin1 : volume (ball x₀ R \ S) ≠ ∞ :=
    measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne
  have hfin2 : volume S ≠ ∞ := measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne
  have hvolball : (volume (ball x₀ R)).toReal = R ^ n * ω := by
    rw [Measure.addHaar_ball_of_pos volume x₀ hR, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  set a := (volume (ball x₀ R \ S)).toReal with ha
  set b := (volume S).toReal with hb
  have hab : R ^ n * ω ≤ a + b := by
    rw [← hvolball, ha, hb, ← ENNReal.toReal_add hfin1 hfin2]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin1, hfin2⟩) ?_
    calc volume (ball x₀ R) ≤ volume (S ∪ (ball x₀ R \ S)) :=
          measure_mono fun y hy => by
            by_cases h : y ∈ S
            · exact Or.inl h
            · exact Or.inr ⟨hy, h⟩
      _ ≤ volume S + volume (ball x₀ R \ S) := measure_union_le _ _
      _ = volume (ball x₀ R \ S) + volume S := add_comm _ _
  have hlowr : (ν / 2) ^ ε * a ≤ C₀.toReal * (R ^ n * (ν * (K - 1)) ^ ε) := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top hC₀ ENNReal.ofReal_ne_top) hlow
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at this
  have hν2 : 0 < (ν / 2) ^ ε := Real.rpow_pos_of_pos (by positivity) ε
  have hsplit : (ν * (K - 1)) ^ ε = (ν / 2) ^ ε * (2 * (K - 1)) ^ ε := by
    rw [← Real.mul_rpow (by positivity) (by linarith)]
    congr 1; ring
  rw [hsplit] at hlowr
  have h1 : a ≤ C₀.toReal * (2 * (K - 1)) ^ ε * R ^ n := by
    have : (ν / 2) ^ ε * a ≤ (ν / 2) ^ ε * (C₀.toReal * (2 * (K - 1)) ^ ε * R ^ n) := by
      calc (ν / 2) ^ ε * a ≤ C₀.toReal * (R ^ n * ((ν / 2) ^ ε * (2 * (K - 1)) ^ ε)) := hlowr
        _ = (ν / 2) ^ ε * (C₀.toReal * (2 * (K - 1)) ^ ε * R ^ n) := by ring
    exact le_of_mul_le_mul_left this hν2
  have h2 : C₀.toReal * (2 * (K - 1)) ^ ε * R ^ n ≤ ω / 2 * R ^ n :=
    mul_le_mul_of_nonneg_right hδA.le (by positivity)
  rw [← ENNReal.ofReal_toReal hfin2]
  exact ENNReal.ofReal_le_ofReal (by linarith only [h1, h2, hab])

/-- **Local maximum principle** ( [CC, Thm 4.8 (2)]): for every `p > 0`, a classical
subsolution `M⁺(D²w) ≥ 0` in `B₁`, continuous on `B̄₁`, satisfies
`(w⁺(x))^p ≤ C ∫_{B₁} (w⁺)^p` for `x ∈ B_{1/2}`. -/
theorem local_maximum_principle [NeZero n] {lam Lam : ℝ} (hlam : 0 < lam) {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ w : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 2 w (ball 0 1) → ContinuousOn w (closedBall 0 1) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, PucciSub lam Lam (hessian w x) 0) →
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
        ENNReal.ofReal (max (w x) 0 ^ p) ≤
          C * ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ENNReal.ofReal (max (w y) 0 ^ p) := by
  obtain ⟨ε, C₀, hε, hC₀, hWH⟩ := lintegral_rpow_le_of_super_scaled (n := n) (Lam := Lam) hlam
  set ω := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal with hω
  have hω0 : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  set γ : ℝ := n / p with hγ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hγ0 : 0 < γ := div_pos hn0 hp
  have hγp : γ * p = n := by rw [hγ]; field_simp
  obtain ⟨δ, hδ0, hδ1, hδA⟩ := exists_delta_lmp (A := C₀.toReal) (γ := γ) hε (half_pos hω0)
  set K : ℝ := ((1 - δ / 2) ^ γ)⁻¹ with hK
  have hbase0 : 0 < 1 - δ / 2 := by linarith
  have hpowlt : (1 - δ / 2) ^ γ < 1 := Real.rpow_lt_one hbase0.le (by linarith) hγ0
  have hpowpos : 0 < (1 - δ / 2) ^ γ := Real.rpow_pos_of_pos hbase0 γ
  have hK1 : 1 < K := by rw [hK]; exact one_lt_inv_iff₀.2 ⟨hpowpos, hpowlt⟩
  set Cr : ℝ := 2 ^ n * (2 * 2 ^ p * (18 / δ) ^ n / ω) with hCr
  refine ⟨ENNReal.ofReal Cr, ENNReal.ofReal_ne_top, fun w hw hwcont hsub x hx => ?_⟩
  set I := ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ENNReal.ofReal (max (w y) 0 ^ p)
    with hI
  by_cases hwx : w x ≤ 0
  · rw [max_eq_right hwx, Real.zero_rpow hp.ne', ENNReal.ofReal_zero]
    exact zero_le
  push Not at hwx
  by_cases hItop : I = ∞
  · rw [hItop, ENNReal.mul_top]
    · exact le_top
    · rw [Ne, ENNReal.ofReal_eq_zero, not_le, hCr]; positivity
  have hx1 : ‖x‖ < 1 / 2 := mem_ball_zero_iff.1 hx
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun y => w y * (1 - ‖y‖) ^ γ with hg
  have hgcont : ContinuousOn g (closedBall 0 1) :=
    hwcont.mul ((continuous_const.sub continuous_norm).continuousOn.rpow_const
      fun _ _ => Or.inr hγ0.le)
  obtain ⟨x₀, hx₀mem, hx₀max⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMaxOn
      ⟨0, mem_closedBall_self zero_le_one⟩ hgcont
  have hxcb : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ball_subset_closedBall (ball_subset_ball (by norm_num) hx)
  have hgx : 0 < g x := mul_pos hwx (Real.rpow_pos_of_pos (by linarith) γ)
  have hgxt : g x ≤ g x₀ := hx₀max hxcb
  have hx₀1 : ‖x₀‖ < 1 := by
    rcases (mem_closedBall_zero_iff.1 hx₀mem).lt_or_eq with h | h
    · exact h
    · exfalso
      have : g x₀ = 0 := by simp only [hg, h, sub_self, Real.zero_rpow hγ0.ne', mul_zero]
      linarith
  set r := (1 - ‖x₀‖) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  set s₀ := (1 - ‖x₀‖) ^ γ with hs₀
  have hs₀pos : 0 < s₀ := Real.rpow_pos_of_pos (by linarith) γ
  set ν := w x₀ with hν
  have htν : g x₀ = ν * s₀ := rfl
  have hν0 : 0 < ν := by
    by_contra h; push Not at h
    have : g x₀ ≤ 0 := by rw [htν]; exact mul_nonpos_of_nonpos_of_nonneg h hs₀pos.le
    linarith
  set R := δ * r / 9 with hRdef
  have hR0 : 0 < R := by positivity
  have h9R : 9 * R = δ * r := by rw [hRdef]; ring
  have hsub1 : closedBall x₀ (9 * R) ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    intro y hy
    rw [h9R, mem_closedBall, dist_eq_norm] at hy
    rw [mem_ball_zero_iff]
    have := norm_le_norm_sub_add y x₀
    nlinarith
  have hwle : ∀ y ∈ closedBall x₀ (9 * R), w y ≤ ν * K := by
    intro y hy
    by_cases hy0 : w y ≤ 0
    · exact hy0.trans (by positivity)
    push Not at hy0
    have hycb : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ball_subset_closedBall (hsub1 hy)
    have hgy : g y ≤ g x₀ := hx₀max hycb
    rw [h9R, mem_closedBall, dist_eq_norm] at hy
    have hny : (1 - ‖x₀‖) * (1 - δ / 2) ≤ 1 - ‖y‖ := by
      have := norm_le_norm_sub_add y x₀
      rw [hr] at hy
      nlinarith
    have hsy : s₀ * (1 - δ / 2) ^ γ ≤ (1 - ‖y‖) ^ γ := by
      rw [hs₀, ← Real.mul_rpow (by linarith) hbase0.le]
      exact Real.rpow_le_rpow (by positivity) hny hγ0.le
    have h1 : w y * (s₀ * (1 - δ / 2) ^ γ) ≤ ν * s₀ :=
      calc w y * (s₀ * (1 - δ / 2) ^ γ) ≤ w y * (1 - ‖y‖) ^ γ :=
            mul_le_mul_of_nonneg_left hsy hy0.le
        _ = g y := rfl
        _ ≤ g x₀ := hgy
        _ = ν * s₀ := htν
    rw [hK, ← div_eq_mul_inv, le_div_iff₀ hpowpos]
    nlinarith
  have hstep := lmp_step hε hC₀ hWH hw hwcont hsub hR0 hsub1 hν0 hK1 hp hwle rfl hδA
  rw [← hI, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_toReal hItop] at hstep
  have hItoReal := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hstep
  -- `g(x₀)^p = ν^p (2 r)^n`
  have htp : g x₀ ^ p = ν ^ p * (2 * r) ^ n := by
    rw [htν, Real.mul_rpow hν0.le hs₀pos.le, hs₀, ← Real.rpow_mul (by linarith), hγp,
      Real.rpow_natCast]
    congr 2; rw [hr]; ring
  -- `w(x)^p ≤ 2ⁿ g(x₀)^p`
  have hwxp : w x ^ p ≤ 2 ^ n * g x₀ ^ p := by
    have h1 : (w x * (1 - ‖x‖) ^ γ) ^ p ≤ g x₀ ^ p :=
      Real.rpow_le_rpow hgx.le hgxt hp.le
    rw [Real.mul_rpow hwx.le (Real.rpow_nonneg (by linarith) _), ← Real.rpow_mul (by linarith),
      hγp, Real.rpow_natCast] at h1
    have h2 : (1 / 2 : ℝ) ^ n ≤ (1 - ‖x‖) ^ n := pow_le_pow_left₀ (by norm_num) (by linarith) n
    have h3 : w x ^ p * (1 / 2) ^ n ≤ g x₀ ^ p :=
      (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1
    have h4 : (2 : ℝ) ^ n * (1 / 2) ^ n = 1 := by rw [← mul_pow]; norm_num
    have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 ^ n)
    calc w x ^ p = 2 ^ n * (w x ^ p * (1 / 2) ^ n) := by rw [mul_left_comm, h4, mul_one]
      _ ≤ 2 ^ n * g x₀ ^ p := h5
  -- `g(x₀)^p ≤ 4 · 2^p (18/δ)ⁿ / ω · I`
  have hkey : g x₀ ^ p * ((δ / 18) ^ n * ω / (2 * 2 ^ p)) ≤ I.toReal := by
    have hνp : (ν / 2) ^ p = ν ^ p / 2 ^ p := Real.div_rpow hν0.le (by norm_num) p
    have hRn : R ^ n = (δ / 18) ^ n * (2 * r) ^ n := by
      rw [← mul_pow]; congr 1; rw [hRdef]; ring
    calc g x₀ ^ p * ((δ / 18) ^ n * ω / (2 * 2 ^ p)) = (ν / 2) ^ p * (R ^ n * ω / 2) := by
          rw [htp, hνp, hRn]; ring
      _ ≤ I.toReal := hItoReal
  have hc : 0 < (δ / 18) ^ n * ω / (2 * 2 ^ p) := by positivity
  have hinv : ((δ / 18) ^ n * ω / (2 * 2 ^ p))⁻¹ = 2 * 2 ^ p * (18 / δ) ^ n / ω := by
    rw [inv_div, div_pow, div_pow]; field_simp
  have hgp : g x₀ ^ p ≤ 2 * 2 ^ p * (18 / δ) ^ n / ω * I.toReal := by
    rw [← hinv, inv_mul_eq_div, le_div_iff₀ hc]
    exact hkey
  rw [max_eq_left hwx.le, ← ENNReal.ofReal_toReal hItop, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (hwxp.trans ?_)
  rw [hCr, mul_assoc]
  exact mul_le_mul_of_nonneg_left hgp (by positivity)

end MongeAmpere

end
