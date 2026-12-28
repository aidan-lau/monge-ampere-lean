/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Smooth.BoundaryRegularity.LinearBootstrap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# The first tangential derivative of a Monge–Ampère solution in a flat chart

Step S4 of the outline in `MongeAmpere/Dirichlet/Smooth/BoundaryRegularity/HolderClassAt.lean`. In a boundary chart
`X` the solution `v` of `det D²v = f` becomes `w = v ∘ X` and `D²v ∘ X` becomes, after conjugation
by `DX`, the operator `Q(y) = D²u(y) - ∑ₖ ∂ₖu(y) Gₖ(y) + P(y)` (`u = w - φ`, `φ` the boundary data
in the chart, `Gₖ`, `P` smooth operator fields), with `log det Q = L` smooth. Tangential difference
quotients of `u` solve `linOp a b (dq u τ s) = F_s` with `a = regCoeff (Q(y), Q(y + sτ))`
(`regCoeff_sum_mul_eq`), `b_k = -∑ aᵢⱼ Γₖᵢⱼ(y + sτ)`, and R2 applies uniformly in `s`.

## Main results

* `qOpBreg u G P y = hessian u y - ∑ₖ ∂ₖu(y) • G k y + P y`, `inner_qOpBreg`.
* `norm_clm_le_entries_breg`: `‖A‖ ≤ ∑ᵢⱼ |⟪A eᵢ, eⱼ⟫|`.
* `ma_dq_alg_breg`: the algebra of the difference-quotient equation.
* `tangential_deriv_holAt_two_of_det_eq`: `u ∈ HolAt 2`, `u → 0` at the flat boundary, `Q` uniformly
  elliptic and `log det Q = L` near a boundary point give `∂_τ u ∈ HolAt 2` and `∂_τ u → 0` there.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology InnerProductSpace
open scoped ContDiff RealInnerProductSpace

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- The operator `Q = D²u - ∑ₖ ∂ₖu Gₖ + P` of a Monge–Ampère equation in a chart. -/
noncomputable def qOpBreg (u : (E n) → ℝ) (G : Fin n → (E n) → (E n) →L[ℝ] (E n))
    (P : (E n) → (E n) →L[ℝ] (E n)) (y : E n) : (E n) →L[ℝ] (E n) :=
  hessian u y - ∑ k, fderiv ℝ u y (stdE k) • G k y + P y

theorem inner_qOpBreg (u : (E n) → ℝ) (G : Fin n → (E n) → (E n) →L[ℝ] (E n))
    (P : (E n) → (E n) →L[ℝ] (E n)) (y v w : E n) :
    ⟪qOpBreg u G P y v, w⟫ = fderiv ℝ (fderiv ℝ u) y v w -
      ∑ k, fderiv ℝ u y (stdE k) * ⟪G k y v, w⟫ + ⟪P y v, w⟫ := by
  simp only [qOpBreg, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, inner_add_left,
    inner_sub_left, sum_inner, real_inner_smul_left, hessian_inner]

theorem norm_clm_le_entries_breg (A : (E n) →L[ℝ] (E n)) :
    ‖A‖ ≤ ∑ i, ∑ j, |⟪A (stdE i), stdE j⟫| := by
  set B : (E n) →L[ℝ] (E n) →L[ℝ] ℝ := (innerSL ℝ).comp A with hB
  have hBn : ‖B‖ ≤ ∑ i, ∑ j, |⟪A (stdE i), stdE j⟫| :=
    norm_bilin_le_sum fun i j => by simp [hB]
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hBn) fun x => ?_
  calc ‖A x‖ = ‖B x‖ := by simp [hB, innerSL_apply_norm]
    _ ≤ ‖B‖ * ‖x‖ := B.le_opNorm x
    _ ≤ _ := mul_le_mul_of_nonneg_right hBn (norm_nonneg _)

theorem ma_dq_alg_ij_breg (D1 D0 P1 P0 : ℝ) (g1 g0 Γ1 Γ0 : Fin n → ℝ) (s : ℝ) :
    s⁻¹ * (D1 - D0) + -∑ k, Γ1 k * (s⁻¹ * (g1 k - g0 k)) =
    s⁻¹ * ((D1 - ∑ k, g1 k * Γ1 k + P1) - (D0 - ∑ k, g0 k * Γ0 k + P0)) +
      (∑ k, g0 k * (s⁻¹ * (Γ1 k - Γ0 k)) - s⁻¹ * (P1 - P0)) := by
  have h : ∑ k, Γ1 k * (s⁻¹ * (g1 k - g0 k)) =
      s⁻¹ * ∑ k, g1 k * Γ1 k - s⁻¹ * ∑ k, g0 k * Γ0 k - ∑ k, g0 k * (s⁻¹ * (Γ1 k - Γ0 k)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h]; ring

theorem ma_dq_alg_breg (a D1 D0 P1 P0 : Fin n → Fin n → ℝ) (g1 g0 : Fin n → ℝ)
    (Γ1 Γ0 : Fin n → Fin n → Fin n → ℝ) (s : ℝ) :
    ∑ i, ∑ j, a i j * (s⁻¹ * (D1 i j - D0 i j)) +
      ∑ k, (-∑ i, ∑ j, a i j * Γ1 k i j) * (s⁻¹ * (g1 k - g0 k)) =
    s⁻¹ * ∑ i, ∑ j, a i j * ((D1 i j - ∑ k, g1 k * Γ1 k i j + P1 i j) -
      (D0 i j - ∑ k, g0 k * Γ0 k i j + P0 i j)) +
    ∑ i, ∑ j, a i j * (∑ k, g0 k * (s⁻¹ * (Γ1 k i j - Γ0 k i j)) - s⁻¹ * (P1 i j - P0 i j)) := by
  have h2 : ∑ k, (-∑ i, ∑ j, a i j * Γ1 k i j) * (s⁻¹ * (g1 k - g0 k)) =
      ∑ i, ∑ j, a i j * -∑ k, Γ1 k i j * (s⁻¹ * (g1 k - g0 k)) := by
    simp only [neg_mul, Finset.sum_neg_distrib, mul_neg, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [h2, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_add, ma_dq_alg_ij_breg]; ring

/-- **The first tangential step for the Monge–Ampère equation in a chart (S4).** -/
theorem tangential_deriv_holAt_two_of_det_eq [NeZero n] {e τ x₀ : E n} (he : ‖e‖ = 1)
    (hx₀ : inner ℝ x₀ e = (0 : ℝ)) (hτ : inner ℝ τ e = (0 : ℝ)) {α μ : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hμ : 0 < μ) {u L : (E n) → ℝ} {G : Fin n → (E n) → (E n) →L[ℝ] (E n)}
    {P : (E n) → (E n) →L[ℝ] (E n)} (hu : HolAt e α 2 u x₀)
    (hu0 : ∀ᶠ y in 𝓝 x₀, inner ℝ y e = (0 : ℝ) → Tendsto u (𝓝[upperH e] y) (𝓝 0))
    (hG : ∀ k i j, HolAt e α 1 (fun y => ⟪G k y (stdE i), stdE j⟫) x₀)
    (hP : ∀ i j, HolAt e α 1 (fun y => ⟪P y (stdE i), stdE j⟫) x₀) (hL : HolAt e α 1 L x₀)
    (hell : ∀ᶠ y in 𝓝[upperH e] x₀, IsEllipticOp μ (qOpBreg u G P y))
    (hdet : ∀ᶠ y in 𝓝[upperH e] x₀, Real.log (qOpBreg u G P y).det = L y) :
    HolAt e α 2 (fun y => fderiv ℝ u y τ) x₀ ∧
      ∀ᶠ y in 𝓝 x₀, inner ℝ y e = (0 : ℝ) →
        Tendsto (fun y => fderiv ℝ u y τ) (𝓝[upperH e] y) (𝓝 0) := by
  have hα₁' : α ≤ 1 := hα₁.le
  set H : Set (E n) := upperH e with hH
  set Γ : Fin n → (E n) → Fin n → Fin n → ℝ := fun k y i j => ⟪G k y (stdE i), stdE j⟫ with hΓ
  set Pf : (E n) → Fin n → Fin n → ℝ := fun y i j => ⟪P y (stdE i), stdE j⟫ with hPf
  set Q : (E n) → (E n) →L[ℝ] (E n) := qOpBreg u G P with hQ
  have hdiff : ∀ᶠ y in 𝓝[H] x₀, (∀ kij : Fin n × Fin n × Fin n,
      DifferentiableAt ℝ (fun z => Γ kij.1 z kij.2.1 kij.2.2) y) ∧
      (∀ ij : Fin n × Fin n, DifferentiableAt ℝ (fun z => Pf z ij.1 ij.2) y) ∧
      DifferentiableAt ℝ L y :=
    (eventually_all.2 fun kij : Fin n × Fin n × Fin n => (hG kij.1 kij.2.1 kij.2.2).1).and
      ((eventually_all.2 fun ij : Fin n × Fin n => (hP ij.1 ij.2).1).and hL.1)
  have E1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ kij : Fin n × Fin n × Fin n, ∃ K,
      CAlphaBound (ball x₀ ρ ∩ H) (fun y => Γ kij.1 y kij.2.1 kij.2.2) α K :=
    eventually_all.2 fun kij => (hG kij.1 kij.2.1 kij.2.2).zero_of_one hα₀ hα₁'
  have E2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ kij : Fin n × Fin n × Fin n, ∃ K,
      CAlphaBound (ball x₀ ρ ∩ H)
        (fun y => fderiv ℝ (fun z => Γ kij.1 z kij.2.1 kij.2.2) y τ) α K :=
    eventually_all.2 fun kij => (hG kij.1 kij.2.1 kij.2.2).2 τ
  have E3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ ij : Fin n × Fin n, ∃ K,
      CAlphaBound (ball x₀ ρ ∩ H) (fun y => Pf y ij.1 ij.2) α K :=
    eventually_all.2 fun ij => (hP ij.1 ij.2).zero_of_one hα₀ hα₁'
  have E4 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ ij : Fin n × Fin n, ∃ K,
      CAlphaBound (ball x₀ ρ ∩ H) (fun y => fderiv ℝ (fun z => Pf z ij.1 ij.2) y τ) α K :=
    eventually_all.2 fun ij => (hP ij.1 ij.2).2 τ
  have E5 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, ∃ K,
      CAlphaBound (ball x₀ ρ ∩ H) (fun y => fderiv ℝ u y (stdE i)) α K :=
    eventually_all.2 fun i => (hu.2 (stdE i)).zero_of_one hα₀ hα₁'
  have E6 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have Eall := (eventually_ball_inter_breg hell).and ((eventually_ball_inter_breg hdet).and
    ((hu.eventually_hasC2AlphaBound hα₀ hα₁').and (E1.and (E2.and (E3.and (E4.and (E5.and
    ((hL.2 τ).and ((eventually_ball_inter_breg hdiff).and
    ((eventually_ball_of_eventually hu0).and (E6.and eventually_pos)))))))))))
  obtain ⟨R, hell', hdet', ⟨Cu, hCu⟩, hKΓ, hKdΓ, hKP, hKdP, hK1, ⟨KdL, hKdL⟩, hdR, hu0R, hR1,
      hR0⟩ := Eall.exists
  choose KΓ hKΓ using hKΓ
  choose KdΓ hKdΓ using hKdΓ
  choose KP hKP using hKP
  choose KdP hKdP using hKdP
  choose K1 hK1 using hK1
  set B' : Set (E n) := ball x₀ R ∩ H with hB'
  have hB'o : IsOpen B' := isOpen_ball_inter_upperH_breg x₀ e R
  have hc2 : ∀ z ∈ B', ContDiffAt ℝ 2 u z := fun z hz => hCu.2.1.contDiffAt (hB'o.mem_nhds hz)
  have hdu : ∀ z ∈ B', DifferentiableAt ℝ u z := fun z hz =>
    (hc2 z hz).differentiableAt (by norm_num)
  have hd2u : ∀ z ∈ B', DifferentiableAt ℝ (fderiv ℝ u) z := fun z hz =>
    ((hc2 z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  -- Hölder continuity of `Q`
  set KQ : Fin n → Fin n → ℝ := fun i j =>
    Cu + ∑ k, 2 * (K1 k * KΓ (k, i, j)) + KP (i, j) with hKQ
  have hQe : ∀ i j, CAlphaBound B' (fun y => ⟪Q y (stdE i), stdE j⟫) α (KQ i j) := by
    intro i j
    have h := ((cAlphaBound_hess_entry hCu i j).sub (CAlphaBound.finset_sum Finset.univ
      fun k _ => (hK1 k).mul (hKΓ (k, i, j)))).add (hKP (i, j))
    intro y hy z hz
    simp only [hQ, inner_qOpBreg]
    exact h y hy z hz
  set CQ : ℝ := ∑ i, ∑ j, |KQ i j| with hCQ
  have hQH : ∀ y ∈ B', ∀ z ∈ B', ‖Q y - Q z‖ ≤ CQ * dist y z ^ α := fun y hy z hz => by
    refine (norm_clm_le_entries_breg _).trans ?_
    rw [hCQ, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [ContinuousLinearMap.sub_apply, inner_sub_left]
    exact ((hQe i j y hy z hz).2).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (Real.rpow_nonneg dist_nonneg _))
  -- parameters
  set r : ℝ := R / 2 with hr
  set s₀ : ℝ := R / (8 * (‖τ‖ + 1)) with hs₀
  have hs₀0 : 0 < s₀ := by positivity
  have hse : ∀ s ∈ Ioo 0 s₀, r + s * ‖τ‖ ≤ R := fun s hs => by
    have h1 : s * ‖τ‖ ≤ s₀ * (‖τ‖ + 1) :=
      mul_le_mul hs.2.le (by linarith) (norm_nonneg _) hs₀0.le
    have h2 : s₀ * (‖τ‖ + 1) = R / 8 := by rw [hs₀]; field_simp
    rw [hr]; linarith
  set B : Set (E n) := ball x₀ r ∩ H with hB
  have hBo : IsOpen B := isOpen_ball_inter_upperH_breg x₀ e r
  have hseg : ∀ s ∈ Ioo 0 s₀, ∀ z ∈ B, ∀ t ∈ Icc 0 s, z + t • τ ∈ B' := fun s hs z hz t ht =>
    mem_halfBall_of_dir_breg hτ hz ht (hse s hs)
  have hm0 : ∀ s ∈ Ioo 0 s₀, ∀ z ∈ B, z ∈ B' := fun s hs z hz => by
    simpa using hseg s hs z hz 0 (left_mem_Icc.2 hs.1.le)
  have hms : ∀ s ∈ Ioo 0 s₀, ∀ z ∈ B, z + s • τ ∈ B' := fun s hs z hz =>
    hseg s hs z hz s (right_mem_Icc.2 hs.1.le)
  -- coefficients
  set a : ℝ → (E n) → Matrix (Fin n) (Fin n) ℝ := fun s y => regCoeff (Q y) (Q (y + s • τ))
    with ha
  set b : ℝ → (E n) → E n := fun s y =>
    WithLp.toLp 2 (fun k => -∑ i, ∑ j, a s y i j * Γ k (y + s • τ) i j) with hb
  set Ka : ℝ := μ⁻¹ + μ⁻¹ * μ⁻¹ * (2 * CQ) with hKa
  have haH : ∀ s ∈ Ioo 0 s₀, ∀ i j, CAlphaBound B (fun y => a s y i j) α Ka := by
    intro s hs i j y hy z hz
    have hy' := hm0 s hs y hy
    have hz' := hm0 s hs z hz
    have h1 := abs_regCoeff_le (hell' y hy') (hell' _ (hms s hs y hy)) hμ i j
    have h2 := abs_regCoeff_sub_le (hell' y hy') (hell' _ (hms s hs y hy))
      (hell' z hz') (hell' _ (hms s hs z hz)) hμ i j
    have h3 := hQH y hy' z hz'
    have h4 := hQH _ (hms s hs y hy) _ (hms s hs z hz)
    rw [show dist (y + s • τ) (z + s • τ) = dist y z by
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub]] at h4
    have hd := Real.rpow_nonneg (dist_nonneg (x := y) (y := z)) α
    have hCQ0 : 0 ≤ CQ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hμi : 0 ≤ μ⁻¹ := inv_nonneg.2 hμ.le
    constructor
    · exact h1.trans (by rw [hKa]; nlinarith [mul_nonneg hμi hμi])
    · refine h2.trans ?_
      have h5 : μ⁻¹ * μ⁻¹ * (‖Q y - Q z‖ + ‖Q (y + s • τ) - Q (z + s • τ)‖) ≤
          μ⁻¹ * μ⁻¹ * (2 * CQ) * dist y z ^ α := by
        have := mul_le_mul_of_nonneg_left (add_le_add h3 h4) (mul_nonneg hμi hμi)
        linarith
      refine h5.trans (mul_le_mul_of_nonneg_right ?_ hd)
      rw [hKa]; linarith
  set Kb : Fin n → ℝ := fun k => ∑ i, ∑ j, 2 * (Ka * KΓ (k, i, j)) with hKb
  have hbH : ∀ s ∈ Ioo 0 s₀, ∀ k, CAlphaBound B (fun y => b s y k) α (Kb k) := by
    intro s hs k
    have h := (CAlphaBound.finset_sum Finset.univ fun i _ => CAlphaBound.finset_sum
      Finset.univ fun j _ => (haH s hs i j).mul (cAlphaBound_translate_breg (s • τ)
        (hKΓ (k, i, j)) fun y hy => hms s hs y hy)).neg
    intro y hy z hz
    simpa [hb] using h y hy z hz
  -- the right-hand sides
  set F : ℝ → (E n) → ℝ := fun s y => dq L τ s y + ∑ i, ∑ j, a s y i j *
    (∑ k, fderiv ℝ u y (stdE k) * dq (fun z => Γ k z i j) τ s y -
      dq (fun z => Pf z i j) τ s y) with hF
  set KF : ℝ := KdL + ∑ i, ∑ j, 2 * (Ka * (∑ k, 2 * (K1 k * KdΓ (k, i, j)) + KdP (i, j)))
    with hKF
  have hFb : ∀ s ∈ Ioo 0 s₀, CAlphaBound B (F s) α KF := by
    intro s hs
    have hsub : B ⊆ B' := fun z hz => hm0 s hs z hz
    have h1 := cAlphaBound_dq_set_breg hs.1 (hseg s hs) (fun y hy => (hdR y hy).2.2) hKdL
    have h2 := CAlphaBound.finset_sum Finset.univ fun i _ => CAlphaBound.finset_sum
      Finset.univ fun j _ => (haH s hs i j).mul ((CAlphaBound.finset_sum Finset.univ
        fun k _ => ((hK1 k).mono_set hsub).mul (cAlphaBound_dq_set_breg hs.1 (hseg s hs)
          (fun y hy => (hdR y hy).1 (k, i, j)) (hKdΓ (k, i, j)))).sub
        (cAlphaBound_dq_set_breg hs.1 (hseg s hs) (fun y hy => (hdR y hy).2.1 (i, j))
          (hKdP (i, j))))
    exact h1.add h2
  -- the equation of the difference quotients
  have heqdq : ∀ s ∈ Ioo 0 s₀, ∀ y ∈ B, linOp (a s) (b s) (dq u τ s) y = F s y := by
    intro s hs y hy
    have hy0 := hm0 s hs y hy
    have hys := hms s hs y hy
    have key := regCoeff_sum_mul_eq (hell' y hy0) (hell' _ hys) hμ
    rw [hdet' _ hys, hdet' _ hy0] at key
    have hQd : ∀ i j, ⟪(Q (y + s • τ) - Q y) (stdE i), stdE j⟫ =
        (fderiv ℝ (fderiv ℝ u) (y + s • τ) (stdE i) (stdE j) -
          ∑ k, fderiv ℝ u (y + s • τ) (stdE k) * Γ k (y + s • τ) i j + Pf (y + s • τ) i j) -
        (fderiv ℝ (fderiv ℝ u) y (stdE i) (stdE j) -
          ∑ k, fderiv ℝ u y (stdE k) * Γ k y i j + Pf y i j) := fun i j => by
      rw [ContinuousLinearMap.sub_apply, inner_sub_left, hQ, inner_qOpBreg, inner_qOpBreg]
    have hL1 : linOp (a s) (b s) (dq u τ s) y =
        ∑ i, ∑ j, a s y i j * (s⁻¹ * (fderiv ℝ (fderiv ℝ u) (y + s • τ) (stdE i) (stdE j) -
          fderiv ℝ (fderiv ℝ u) y (stdE i) (stdE j))) +
        ∑ k, (-∑ i, ∑ j, a s y i j * Γ k (y + s • τ) i j) *
          (s⁻¹ * (fderiv ℝ u (y + s • τ) (stdE k) - fderiv ℝ u y (stdE k))) := by
      simp only [linOp]
      rw [fderiv_fderiv_dq_set_breg hBo (hm0 s hs) (hms s hs) hdu hd2u hy,
        fderiv_dq_set_breg (hdu _ hys) (hdu _ hy0)]
      simp [hb, stdE]
    have key' : ∑ i, ∑ j, a s y i j *
        ((fderiv ℝ (fderiv ℝ u) (y + s • τ) (stdE i) (stdE j) -
          ∑ k, fderiv ℝ u (y + s • τ) (stdE k) * Γ k (y + s • τ) i j + Pf (y + s • τ) i j) -
        (fderiv ℝ (fderiv ℝ u) y (stdE i) (stdE j) -
          ∑ k, fderiv ℝ u y (stdE k) * Γ k y i j + Pf y i j)) = L (y + s • τ) - L y := by
      rw [← key]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hQd]
    rw [hL1]
    refine (ma_dq_alg_breg (fun i j => a s y i j)
      (fun i j => fderiv ℝ (fderiv ℝ u) (y + s • τ) (stdE i) (stdE j))
      (fun i j => fderiv ℝ (fderiv ℝ u) y (stdE i) (stdE j)) (fun i j => Pf (y + s • τ) i j)
      (fun i j => Pf y i j) (fun k => fderiv ℝ u (y + s • τ) (stdE k))
      (fun k => fderiv ℝ u y (stdE k)) (fun k i j => Γ k (y + s • τ) i j)
      (fun k i j => Γ k y i j) s).trans ?_
    beta_reduce
    rw [key']
    rfl
  -- the ellipticity constant
  set KA : ℝ := Ka + ∑ k, |Kb k| with hKA
  have hKA0 : 0 ≤ KA := add_nonneg (by rw [hKa]; positivity)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  set θ' : ℝ := min μ (KA + 1)⁻¹ with hθ'
  have hθ'0 : 0 < θ' := lt_min hμ (by positivity)
  have hKAθ : KA ≤ θ'⁻¹ := by
    have : KA + 1 ≤ θ'⁻¹ := by
      rw [le_inv_comm₀ (by positivity) hθ'0]; exact min_le_right _ _
    linarith
  have hKaθ : Ka ≤ θ'⁻¹ := by
    have : 0 ≤ ∑ k, |Kb k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hKbθ : ∀ k, Kb k ≤ θ'⁻¹ := fun k => by
    have h1 := le_sum_abs_breg Finset.univ Kb (Finset.mem_univ k)
    have h2 : 0 ≤ Ka := by rw [hKa]; positivity
    linarith
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by rw [hr]; linarith [hR1.2]
  obtain ⟨ρ, hρ, ⟨C, hC⟩, htend⟩ := exists_dir_of_dq_bdry (u := u) (τ := τ) (a := a) (b := b)
    (F := F) (M := Cu * ‖τ‖) (Ff := KF) he hx₀ hα₀ hα₁ hθ'0 hr0 hr1 hs₀0
    (fun y hy => hdu y (hm0 (s₀ / 2) ⟨by positivity, by linarith⟩ y hy))
    (fun s hs y hy => regCoeff_isSymm (hell' _ (hm0 s hs y hy)) (hell' _ (hms s hs y hy)) hμ)
    (fun s hs y hy ξ => le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      (regCoeff_elliptic (hell' _ (hm0 s hs y hy)) (hell' _ (hms s hs y hy)) hμ ξ).1)
    (fun s hs i j => (haH s hs i j).mono hKaθ)
    (fun s hs k => (hbH s hs k).mono (hKbθ k))
    (fun s hs => ⟨_, hasC2AlphaBound_dq_set_breg hBo hs.1 (hm0 s hs) (hms s hs) hCu⟩)
    (fun s hs y hy hye => by
      have hy' : y + s • τ ∈ ball x₀ R := mem_ball_of_dir hy (right_mem_Icc.2 hs.1.le) (hse s hs)
      have hyR : y ∈ ball x₀ R := ball_subset_ball (by rw [hr]; linarith) hy
      refine tendsto_dq_zero_breg hτ (hu0R _ hy' ?_) (hu0R _ hyR hye)
      rw [inner_add_left, real_inner_smul_left, hτ, mul_zero, add_zero, hye])
    heqdq hFb
    (fun s hs y hy => by
      have h1 := abs_sub_le_of_dir hs.1.le (fun t ht => hdu _ (hseg s hs y hy t ht))
        (fun t ht => by
          have := (hCu.2.2 _ (hseg s hs y hy t ht) _ (hseg s hs y hy t ht)).2.1
          calc |fderiv ℝ u (y + t • τ) τ| ≤ ‖fderiv ℝ u (y + t • τ)‖ * ‖τ‖ := by
                rw [← Real.norm_eq_abs]; exact (fderiv ℝ u _).le_opNorm τ
            _ ≤ Cu * ‖τ‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _))
      rw [dq, abs_mul, abs_inv, abs_of_pos hs.1, inv_mul_le_iff₀ hs.1]
      linarith)
  exact ⟨holAt_two_of_hasC2AlphaBound hρ hC,
    Filter.mem_of_superset (ball_mem_nhds x₀ hρ) fun y hy hye => htend y hy hye⟩

end MongeAmpere

end
