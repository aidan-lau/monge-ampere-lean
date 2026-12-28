/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.EvansKrylov.HessianIntegralBound
public import MongeAmpere.Elliptic.EvansKrylov.LocalMaximumPrinciple
public import MongeAmpere.Elliptic.EvansKrylov.Linearization
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Evans–Krylov: the interior `C^{1,1}` bound

Following [CC, Prop. 7.4 + Thm 4.8 (2)]: if `F` is
concave and uniformly elliptic, `v ∈ C⁴(B₁)`, `F(D²v) = 0` and `|v| ≤ M` in `B₁`, then
`‖D²v(x)‖ ≤ C (M + |F 0|)` on `B_{3/4}`, with `C = C(n, lam, Lam)`.

Upper bound for `D_ee v(x₀)`: with `ρ = 1/36`, `u(ξ) = -c v(x₀ + ρ ξ)` (`c = min(1, η)/(M + |F 0|)`)
satisfies the hypotheses of `lintegral_rpow_neg_hessian_le`, so
`∫_{B₁} ((cρ² D_ee v(x₀ + ρ ·))⁺)^ε ≤ C`; since `D_ee v` is a subsolution, the local maximum
principle `local_maximum_principle` bounds `D_ee v(x₀)`. Lower bound: from `M⁺(D²v) ≥ -F 0` and the
upper bound (`inner_ge_of_traceComp_ge`). The operator norm of a self-adjoint operator is controlled
by its quadratic form (`norm_le_of_abs_inner_le`).

## Main results

* `inner_le_mul_norm_sq_of_unit`, `norm_le_of_abs_inner_le`, `inner_ge_of_traceComp_ge`.
* `contDiffOn_inner_hessian`: `y ↦ ⟪D²v(y) e, e⟫` is `C²` for `v ∈ C⁴`.
* `inner_hessian_le_of_concave`: the upper bound.
* `norm_hessian_le_of_concave`: the interior `C^{1,1}` bound.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory InnerProductSpace
open scoped InnerProductSpace RealInnerProductSpace ENNReal

variable {n : ℕ}

local notation "Eu" => EuclideanSpace ℝ (Fin n)

/-- A quadratic-form bound on unit vectors extends homogeneously. -/
theorem inner_le_mul_norm_sq_of_unit {H : Eu →L[ℝ] Eu} {c : ℝ}
    (h : ∀ e : Eu, ‖e‖ = 1 → ⟪H e, e⟫ ≤ c) (e : Eu) : ⟪H e, e⟫ ≤ c * ‖e‖ ^ 2 := by
  rcases eq_or_ne e 0 with rfl | he
  · simp
  have hn : 0 < ‖e‖ := norm_pos_iff.2 he
  have h1 := h (‖e‖⁻¹ • e) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
  rw [map_smul, real_inner_smul_left, real_inner_smul_right] at h1
  have heq : ⟪H e, e⟫ = ‖e‖ ^ 2 * (‖e‖⁻¹ * (‖e‖⁻¹ * ⟪H e, e⟫)) := by
    field_simp
  rw [heq, mul_comm c]
  exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)

/-- An absolute quadratic-form bound on unit vectors extends homogeneously. -/
theorem abs_inner_le_mul_norm_sq_of_unit {H : Eu →L[ℝ] Eu} {c : ℝ}
    (h : ∀ e : Eu, ‖e‖ = 1 → |⟪H e, e⟫| ≤ c) (e : Eu) : |⟪H e, e⟫| ≤ c * ‖e‖ ^ 2 := by
  refine abs_le.2 ⟨?_, inner_le_mul_norm_sq_of_unit (fun e he => (abs_le.1 (h e he)).2) e⟩
  have := inner_le_mul_norm_sq_of_unit (H := -H) (fun e he => by
    rw [neg_apply, inner_neg_left]
    linarith [(abs_le.1 (h e he)).1]) e
  rw [neg_apply, inner_neg_left] at this
  linarith

/-- The operator norm of a self-adjoint operator is bounded by its quadratic form. -/
theorem norm_le_of_abs_inner_le {H : Eu →L[ℝ] Eu} (hH : IsSelfAdjoint H) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ e : Eu, |⟪H e, e⟫| ≤ c * ‖e‖ ^ 2) : ‖H‖ ≤ c := by
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient H
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hH)]
  refine ciSup_le fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hc]
  have hn : 0 < ‖x‖ ^ 2 := by positivity
  simp only [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    RCLike.re_to_real, abs_div, abs_of_pos hn]
  rw [div_le_iff₀ hn]
  exact h x

/-- **Lower bound from the subsolution inequality.** If `H` is self-adjoint with
`⟪H e, e⟫ ≤ U |e|²` (`U ≥ 0`) and `f ≤ tr (a H)` for an elliptic `a`, then
`⟪H e, e⟫ ≥ U - (n Lam U - f) / lam` for unit `e`. -/
theorem inner_ge_of_traceComp_ge {lam Lam : ℝ} (hlam : 0 < lam) {a H : Eu →L[ℝ] Eu}
    (ha : EllipticCoeff lam Lam a) (hH : IsSelfAdjoint H) {f U : ℝ} (hU0 : 0 ≤ U)
    (hU : ∀ e : Eu, ⟪H e, e⟫ ≤ U * ‖e‖ ^ 2) (hf : f ≤ traceComp a H) (e : Eu) (he : ‖e‖ = 1) :
    U - (n * Lam * U - f) / lam ≤ ⟪H e, e⟫ := by
  set H' : Eu →L[ℝ] Eu := U • (1 : Eu →L[ℝ] Eu) - H with hH'
  have hHs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hH
  have hT : (H' : Eu →ₗ[ℝ] Eu).IsSymmetric := by
    intro x y
    simp only [hH', ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_smul,
      LinearMap.sub_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      one_apply_eq_self, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right]
    rw [show ⟪H x, y⟫ = ⟪x, H y⟫ from hHs x y]
  have hn : Module.finrank ℝ Eu = n := finrank_euclideanSpace_fin
  set b := hT.eigenvectorBasis hn with hb
  set μ := hT.eigenvalues hn with hμ
  have hHb : ∀ i, H' (b i) = μ i • b i := fun i => by
    have := hT.apply_eigenvectorBasis hn i
    convert this using 2
  have hH'x : ∀ x : Eu, ⟪H' x, x⟫ = U * ‖x‖ ^ 2 - ⟪H x, x⟫ := fun x => by
    simp [hH', inner_sub_left, real_inner_smul_left]
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => by
    have h1 := hH'x (b i)
    rw [hHb i, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i] at h1
    have h2 := hU (b i)
    rw [b.orthonormal.1 i] at h2
    nlinarith
  -- `tr (a H') ≥ lam Σ μ`
  have htr : lam * ∑ i, μ i ≤ traceComp a H' := by
    rw [traceComp_eq_sum_inner a H' b, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hHb i, map_smul, real_inner_smul_right, real_inner_comm]
    have h1 := (ha (b i)).1
    rw [b.orthonormal.1 i] at h1
    nlinarith [hμ0 i]
  -- `tr (a H') ≤ n Lam U - f`
  have htra : traceComp a (1 : Eu →L[ℝ] Eu) ≤ n * Lam := by
    rw [traceComp_eq_sum_inner a 1 b]
    calc ∑ i, ⟪b i, a ((1 : Eu →L[ℝ] Eu) (b i))⟫ ≤ ∑ _i : Fin n, Lam := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [one_apply_eq_self, real_inner_comm]
          have h1 := (ha (b i)).2
          rw [b.orthonormal.1 i] at h1
          linarith
      _ = n * Lam := by simp
  have htr2 : traceComp a H' ≤ n * Lam * U - f := by
    rw [hH', traceComp_sub_right, traceComp_smul_right]
    nlinarith
  -- `⟪H' e, e⟫ ≤ Σ μ`
  have hle : ⟪H' e, e⟫ ≤ ∑ i, μ i := by
    rw [← b.sum_inner_mul_inner (H' e) e]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : ⟪H' e, b i⟫ = μ i * ⟪e, b i⟫ := by
      have h0 := hT e (b i)
      simp only [ContinuousLinearMap.coe_coe] at h0
      rw [h0, hHb i, real_inner_smul_right]
    rw [h1, real_inner_comm (b i) e]
    have h2 : ⟪b i, e⟫ * ⟪b i, e⟫ ≤ 1 := by
      have := abs_real_inner_le_norm (b i) e
      rw [he, b.orthonormal.1 i, one_mul] at this
      nlinarith [abs_nonneg ⟪b i, e⟫, sq_abs ⟪b i, e⟫]
    nlinarith [hμ0 i, mul_le_mul_of_nonneg_left h2 (hμ0 i)]
  have h3 := hH'x e
  rw [he, one_pow, mul_one] at h3
  have h4 : U - ⟪H e, e⟫ ≤ (n * Lam * U - f) / lam := by
    rw [le_div_iff₀ hlam]; nlinarith
  linarith

/-- The Hessian of `v ∈ C⁴(U)` is `C²` on `U`. -/
theorem contDiffOn_hessian_of_four {v : Eu → ℝ} {U : Set Eu} (hU : IsOpen U)
    (hv : ContDiffOn ℝ 4 v U) : ContDiffOn ℝ 2 (hessian v) U := by
  let Φ : StrongDual ℝ Eu ≃ₗᵢ[ℝ] Eu := (toDual ℝ Eu).symm
  have h1 : ContDiffOn ℝ 3 (fderiv ℝ v) U := hv.fderiv_of_isOpen hU (by norm_num)
  exact (Φ.contDiff.comp_contDiffOn h1).fderiv_of_isOpen hU (by norm_num)

/-- `y ↦ ⟪D²v(y) e, e⟫` is `C²` on `U` for `v ∈ C⁴(U)`. -/
theorem contDiffOn_inner_hessian {v : Eu → ℝ} {U : Set Eu} (hU : IsOpen U)
    (hv : ContDiffOn ℝ 4 v U) (e : Eu) :
    ContDiffOn ℝ 2 (fun y => ⟪hessian v y e, e⟫) U :=
  ContDiffOn.inner ℝ ((contDiffOn_hessian_of_four hU hv).clm_apply contDiffOn_const)
    contDiffOn_const

theorem contDiff_affine_smul (z : Eu) (r : ℝ) : ContDiff ℝ ⊤ fun ξ : Eu => z + r • ξ :=
  by fun_prop

section Concave

variable {lam Lam : ℝ} {F : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → ℝ}

/-- **Interior `C^{1,1}` bound, upper half**: `D_ee v(x₀) ≤ C (M + |F 0|)` on `B_{3/4}` for
unit `e`, if `M > 0`. -/
theorem inner_hessian_le_of_concave [NeZero n] (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : (Eu →L[ℝ] Eu) → ℝ) (v : Eu → ℝ) (M : ℝ),
      ConcaveOn ℝ {A | IsSelfAdjoint A} F →
      (∀ A P : Eu →L[ℝ] Eu, IsSelfAdjoint A → P.IsPositive →
        lam * ‖P‖ ≤ F (A + P) - F A ∧ F (A + P) - F A ≤ Lam * ‖P‖) →
      ContDiffOn ℝ 4 v (ball 0 1) → (∀ x ∈ ball (0 : Eu) 1, F (hessian v x) = 0) →
      (∀ x ∈ ball (0 : Eu) 1, |v x| ≤ M) → 0 < M →
      ∀ x₀ ∈ ball (0 : Eu) (3 / 4), ∀ e : Eu, ‖e‖ = 1 →
        ⟪hessian v x₀ e, e⟫ ≤ C * (M + |F 0|) := by
  obtain ⟨ε, CW, η, hε, hCW, hη, hB6⟩ := lintegral_rpow_neg_hessian_le (n := n) (Lam := Lam) hlam
  obtain ⟨CL, hCL, hlmp⟩ := local_maximum_principle (n := n) (Lam := Lam) hlam hε
  set K : ℝ := (CL * CW).toReal with hK
  set ρ : ℝ := 1 / 36 with hρ
  set m : ℝ := min 1 η with hm
  have hm0 : 0 < m := lt_min one_pos hη
  have hm1 : m ≤ 1 := min_le_left _ _
  have hmη : m ≤ η := min_le_right _ _
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
  refine ⟨K ^ (1 / ε) / (m * ρ ^ 2), by positivity, ?_⟩
  intro F v M hconc hell hv hF hvM hM x₀ hx₀ e he
  have hLam0 : 0 ≤ Lam := hlam.le.trans hLam
  set D : ℝ := M + |F 0| with hD
  have hD0 : 0 < D := by positivity
  set c : ℝ := m / D with hc
  have hc0 : 0 < c := div_pos hm0 hD0
  have hA : ∀ ξ ∈ ball (0 : Eu) 9, x₀ + ρ • ξ ∈ ball (0 : Eu) 1 := by
    intro ξ hξ
    rw [mem_ball_zero_iff] at hξ hx₀ ⊢
    calc ‖x₀ + ρ • ξ‖ ≤ ‖x₀‖ + ρ * ‖ξ‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ < 3 / 4 + ρ * 9 := by gcongr
      _ = 1 := by norm_num
  have hv2 : ContDiffOn ℝ 2 v (ball 0 1) := hv.of_le (by norm_num)
  have hvA : ∀ ξ ∈ ball (0 : Eu) 9, ContDiffAt ℝ 2 v (x₀ + ρ • ξ) := fun ξ hξ =>
    hv2.contDiffAt (isOpen_ball.mem_nhds (hA ξ hξ))
  have hgA : ∀ ξ ∈ ball (0 : Eu) 9, ContDiffAt ℝ 2 (fun ξ => v (x₀ + ρ • ξ)) ξ := fun ξ hξ =>
    (hvA ξ hξ).comp ξ ((contDiff_affine_smul x₀ ρ).contDiffAt.of_le le_top)
  set u : Eu → ℝ := fun ξ => (-c) * v (x₀ + ρ • ξ) with hu
  have hHu : ∀ ξ ∈ ball (0 : Eu) 9,
      hessian u ξ = (-c * ρ ^ 2) • hessian v (x₀ + ρ • ξ) := fun ξ hξ => by
    rw [hu, hessian_const_mul (hgA ξ hξ) (-c), hessian_comp_affine_smul x₀ ρ (hvA ξ hξ),
      smul_smul]
  have hu1 : ContDiffOn ℝ 2 u (ball 0 9) := fun ξ hξ =>
    (contDiffAt_const.mul (hgA ξ hξ)).contDiffWithinAt
  have hu2 : ∀ ξ ∈ ball (0 : Eu) 9, |u ξ| ≤ 1 := by
    intro ξ hξ
    have h1 := hvM _ (hA ξ hξ)
    have h2 : c * M ≤ 1 := by
      rw [hc, div_mul_eq_mul_div, div_le_one hD0]
      have : M ≤ D := by rw [hD]; linarith [abs_nonneg (F 0)]
      nlinarith
    rw [hu, abs_mul, abs_neg, abs_of_pos hc0]
    nlinarith [mul_le_mul_of_nonneg_left h1 hc0.le]
  have hu3 : ∀ ξ ∈ ball (0 : Eu) 9, PucciSuper lam Lam (hessian u ξ) η := by
    intro ξ hξ
    obtain ⟨a, ha, hle⟩ := pucciSub_of_concave hlam.le hLam0 hconc hell
      (isSelfAdjoint_hessian (hvA ξ hξ))
    rw [hF _ (hA ξ hξ), zero_sub] at hle
    refine ⟨a, ha, ?_⟩
    rw [hHu ξ hξ, traceComp_smul_right]
    have h1 : c * |F 0| ≤ m := by
      rw [hc, div_mul_eq_mul_div, div_le_iff₀ hD0]
      have : |F 0| ≤ D := by rw [hD]; linarith
      nlinarith
    have h2 : -F 0 ≤ |F 0| := neg_le_abs _
    have hρ2 : ρ ^ 2 ≤ 1 := by norm_num [hρ]
    have h3 : 0 ≤ c * ρ ^ 2 := by positivity
    have h4 := mul_le_mul_of_nonneg_left hle h3
    have h5 := mul_le_mul_of_nonneg_left (le_abs_self (F 0)) h3
    have h6 := mul_le_mul_of_nonneg_left hρ2 (by positivity : (0 : ℝ) ≤ c * |F 0|)
    have h7 : -c * ρ ^ 2 * traceComp a (hessian v (x₀ + ρ • ξ)) =
        -(c * ρ ^ 2 * traceComp a (hessian v (x₀ + ρ • ξ))) := by ring
    rw [h7]
    nlinarith
  have hint := hB6 u hu1 hu2 hu3 e he
  -- the subsolution `w`
  set we : Eu → ℝ := fun y => ⟪hessian v y e, e⟫ with hwe
  have hwec : ContDiffOn ℝ 2 we (ball 0 1) := contDiffOn_inner_hessian isOpen_ball hv e
  have hweA : ∀ ξ ∈ ball (0 : Eu) 9, ContDiffAt ℝ 2 we (x₀ + ρ • ξ) := fun ξ hξ =>
    hwec.contDiffAt (isOpen_ball.mem_nhds (hA ξ hξ))
  set w : Eu → ℝ := fun ξ => (c * ρ ^ 2) * we (x₀ + ρ • ξ) with hw
  have hgw : ∀ ξ ∈ ball (0 : Eu) 9, ContDiffAt ℝ 2 (fun ξ => we (x₀ + ρ • ξ)) ξ :=
    fun ξ hξ => ContDiffAt.comp (g := we) (f := fun ξ => x₀ + ρ • ξ) ξ (hweA ξ hξ)
      ((contDiff_affine_smul x₀ ρ).contDiffAt.of_le le_top)
  have hwA : ∀ ξ ∈ ball (0 : Eu) 9, ContDiffAt ℝ 2 w ξ := fun ξ hξ =>
    contDiffAt_const.mul (hgw ξ hξ)
  have hb19 : ball (0 : Eu) 1 ⊆ ball 0 9 := ball_subset_ball (by norm_num)
  have hcb19 : closedBall (0 : Eu) 1 ⊆ ball 0 9 :=
    closedBall_subset_ball (by norm_num)
  have hw1 : ContDiffOn ℝ 2 w (ball 0 1) := fun ξ hξ => (hwA ξ (hb19 hξ)).contDiffWithinAt
  have hw2 : ContinuousOn w (closedBall 0 1) := fun ξ hξ =>
    (hwA ξ (hcb19 hξ)).continuousAt.continuousWithinAt
  have hw3 : ∀ ξ ∈ ball (0 : Eu) 1, PucciSub lam Lam (hessian w ξ) 0 := by
    intro ξ hξ
    have hξ9 := hb19 hξ
    have hgc : ContDiffAt ℝ 2 (fun ξ => we (x₀ + ρ • ξ)) ξ := hgw ξ hξ9
    obtain ⟨a, ha, -, hsub⟩ := exists_coeff_linearized hlam.le hLam0 hconc hell isOpen_ball hv hF
      (hA ξ hξ9)
    refine ⟨a, ha, ?_⟩
    rw [hw, hessian_const_mul hgc, hessian_comp_affine_smul x₀ ρ (hweA ξ hξ9),
      traceComp_smul_right, traceComp_smul_right]
    have := hsub e
    positivity
  have hl := hlmp w hw1 hw2 hw3 0 (mem_ball_self (by norm_num))
  have hcongr : ∫⁻ y in ball (0 : Eu) 1, ENNReal.ofReal (max (w y) 0 ^ ε) =
      ∫⁻ y in ball (0 : Eu) 1, ENNReal.ofReal (max (-⟪hessian u y e, e⟫) 0 ^ ε) := by
    refine setLIntegral_congr_fun measurableSet_ball fun y hy => ?_
    rw [hHu y (hb19 hy), smul_apply, real_inner_smul_left]
    congr 3
    rw [hw, hwe]
    ring
  rw [hcongr] at hl
  have hfin : ENNReal.ofReal (max (w 0) 0 ^ ε) ≤ CL * CW :=
    hl.trans (by gcongr)
  have hKb : max (w 0) 0 ^ ε ≤ K :=
    (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top hCL hCW)).1 hfin
  have hw0 : w 0 = c * ρ ^ 2 * ⟪hessian v x₀ e, e⟫ := by
    simp [hw, hwe]
  have hmax0 : 0 ≤ max (w 0) 0 := le_max_right _ _
  have hwle : w 0 ≤ K ^ (1 / ε) := by
    calc w 0 ≤ max (w 0) 0 := le_max_left _ _
      _ = (max (w 0) 0 ^ ε) ^ (1 / ε) := by
          rw [← Real.rpow_mul hmax0, mul_one_div_cancel hε.ne', Real.rpow_one]
      _ ≤ K ^ (1 / ε) := Real.rpow_le_rpow (by positivity) hKb (by positivity)
  rw [hw0] at hwle
  have hcρ : 0 < c * ρ ^ 2 := by positivity
  have hgoal : ⟪hessian v x₀ e, e⟫ ≤ K ^ (1 / ε) / (c * ρ ^ 2) := by
    rw [le_div_iff₀ hcρ]; linarith
  refine hgoal.trans_eq ?_
  rw [hc]
  field_simp

/-- **Interior `C^{1,1}` bound**: `‖D²v(x)‖ ≤ C (M + |F 0|)` on `B_{3/4}`. -/
theorem norm_hessian_le_of_concave [NeZero n] (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : (Eu →L[ℝ] Eu) → ℝ) (v : Eu → ℝ) (M : ℝ),
      ConcaveOn ℝ {A | IsSelfAdjoint A} F →
      (∀ A P : Eu →L[ℝ] Eu, IsSelfAdjoint A → P.IsPositive →
        lam * ‖P‖ ≤ F (A + P) - F A ∧ F (A + P) - F A ≤ Lam * ‖P‖) →
      ContDiffOn ℝ 4 v (ball 0 1) → (∀ x ∈ ball (0 : Eu) 1, F (hessian v x) = 0) →
      (∀ x ∈ ball (0 : Eu) 1, |v x| ≤ M) →
      ∀ x ∈ ball (0 : Eu) (3 / 4), ‖hessian v x‖ ≤ C * (M + |F 0|) := by
  obtain ⟨CU, hCU, hup⟩ := inner_hessian_le_of_concave (n := n) hlam hLam
  have hLam0 : 0 ≤ Lam := hlam.le.trans hLam
  set C : ℝ := CU * (1 + n * Lam / lam) + 1 / lam with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun F v M hconc hell hv hF hvM x hx => ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hvM 0 (mem_ball_self one_pos))
  have hx1 : x ∈ ball (0 : Eu) 1 := ball_subset_ball (by norm_num) hx
  have hvx : ContDiffAt ℝ 2 v x :=
    (hv.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds hx1)
  have hHs : IsSelfAdjoint (hessian v x) := isSelfAdjoint_hessian hvx
  obtain ⟨a, ha, hle⟩ := pucciSub_of_concave hlam.le hLam0 hconc hell hHs
  rw [hF x hx1, zero_sub] at hle
  have key : ∀ δ : ℝ, 0 < δ → ‖hessian v x‖ ≤ C * (M + δ + |F 0|) := by
    intro δ hδ
    have hvM' : ∀ y ∈ ball (0 : Eu) 1, |v y| ≤ M + δ := fun y hy => by
      linarith [hvM y hy]
    have hU := hup F v (M + δ) hconc hell hv hF hvM' (by linarith) x hx
    set U : ℝ := CU * (M + δ + |F 0|) with hUdef
    have hD0 : 0 ≤ M + δ + |F 0| := by positivity
    have hU0 : 0 ≤ U := by positivity
    have hUall := inner_le_mul_norm_sq_of_unit hU
    have hCD : C * (M + δ + |F 0|) = U + n * Lam * U / lam + (M + δ + |F 0|) / lam := by
      rw [hC, hUdef]; field_simp
    refine norm_le_of_abs_inner_le hHs (by positivity)
      (abs_inner_le_mul_norm_sq_of_unit fun e he => ?_)
    have h1 := hU e he
    have h2 := inner_ge_of_traceComp_ge hlam ha hHs hU0 hUall hle e he
    have h3 : (n * Lam * U - -F 0) / lam ≤ n * Lam * U / lam + (M + δ + |F 0|) / lam := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hlam.le
      linarith [le_abs_self (F 0)]
    have h4 : 0 ≤ n * Lam * U / lam := by positivity
    have h5 : 0 ≤ (M + δ + |F 0|) / lam := by positivity
    rw [hCD, abs_le]
    constructor <;> linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h := key (ε / (C + 1)) (by positivity)
  have h2 : C * (ε / (C + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith

end Concave

end MongeAmpere

end
