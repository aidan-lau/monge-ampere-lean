/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.Perron.MaximumPrincipleNonposZeroOrder
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The exterior-sphere barrier (`existsUnique_dirichlet_of_elliptic#barrier`)

Part of the proof of `existsUnique_dirichlet_of_elliptic`. For a frontier point `y` of `Ω` with
exterior ball `B̄_R(z)` (`B̄_R(z) ∩ Ω̄ = {y}`) the function `w(x) = τ (R^{2p} - ‖x - z‖^{2p})`,
`p < 0` (GT's `τ (R^{-σ} - |x - z|^{-σ})`, `σ = -2p`, [GT, §6.3, proof of Lemma 6.12]) satisfies
`w(y) = 0`, `w > 0` on `Ω̄ \ {y}` and `L w ≤ -1` in `Ω` for `p = p(d, λ, K, D)` and `τ` large, where
`‖x - z‖ ≤ D` on `Ω`.

The Hessian is computed directly: with `q = ‖x - z‖²`, `∂ⱼ w = -2τp q^{p-1} (x - z)ⱼ` and
`∂ᵢⱼ w = -2τp (2(p - 1) q^{p-2} (x - z)ᵢ (x - z)ⱼ + q^{p-1} δᵢⱼ)`.

## Main results

* `extBarrier`, `hasFDerivAt_extBarrier`, `hessianMatrix_extBarrier`, `contDiffAt_extBarrier`.
* `norm_sub_eq_of_exterior`: the exterior ball touches `Ω̄` on its sphere.
* `exists_exterior_barrier`: the barrier.
* `barrier_of_exterior`: the barrier at every frontier point, under the hypotheses of the public
  statement.
-/

@[expose] public section

open Set Metric Matrix Filter
open scoped NNReal ContDiff Topology RealInnerProductSpace

namespace MongeAmpere.LinearDirichlet

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- The exterior-sphere barrier `w(x) = τ ((R²)^p - (‖x - z‖²)^p)`. -/
noncomputable def extBarrier (z : E d) (R p τ : ℝ) (x : E d) : ℝ :=
  τ * ((R ^ 2) ^ p - (‖x - z‖ ^ 2) ^ p)

theorem normSq_sub_ne_zero {x z : E d} (hx : x ≠ z) : ‖x - z‖ ^ 2 ≠ 0 :=
  pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hx))

/-- Derivative of `y ↦ (‖y - z‖²)^p` away from `z`. -/
theorem hasFDerivAt_rpow_normSq (z : E d) (p : ℝ) {x : E d} (hx : x ≠ z) :
    HasFDerivAt (fun y : E d => (‖y - z‖ ^ 2) ^ p)
      ((p * (‖x - z‖ ^ 2) ^ (p - 1) * 2) • innerSL ℝ (x - z)) x := by
  have h1 : HasFDerivAt (fun y : E d => y - z) (ContinuousLinearMap.id ℝ (E d)) x :=
    (hasFDerivAt_id x).sub_const z
  have h2 := (h1.norm_sq).rpow_const (p := p) (Or.inl (normSq_sub_ne_zero hx))
  convert h2 using 1
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  ring

/-- Derivative of the barrier away from `z`. -/
theorem hasFDerivAt_extBarrier (z : E d) (R p τ : ℝ) {x : E d} (hx : x ≠ z) :
    HasFDerivAt (extBarrier z R p τ)
      ((-(τ * (p * (‖x - z‖ ^ 2) ^ (p - 1) * 2))) • innerSL ℝ (x - z)) x := by
  have h := ((hasFDerivAt_rpow_normSq z p hx).const_sub ((R ^ 2) ^ p)).const_mul τ
  unfold extBarrier
  convert h using 1
  ext v
  simp only [smul_apply, neg_apply, smul_eq_mul]
  ring

/-- `∂ₕ w(x) = -2τp q^{p-1} ⟪x - z, h⟫`. -/
theorem fderiv_extBarrier_apply (z : E d) (R p τ : ℝ) {x : E d} (hx : x ≠ z) (h : E d) :
    fderiv ℝ (extBarrier z R p τ) x h =
      -(τ * (p * (‖x - z‖ ^ 2) ^ (p - 1) * 2)) * ⟪x - z, h⟫ := by
  rw [(hasFDerivAt_extBarrier z R p τ hx).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]

/-- The barrier is `C^∞` away from `z`. -/
theorem contDiffAt_extBarrier (z : E d) (R p τ : ℝ) {x : E d} (hx : x ≠ z) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (extBarrier z R p τ) x := by
  have hq : ContDiffAt ℝ n (fun y : E d => ‖y - z‖ ^ 2) x :=
    (contDiffAt_id.sub contDiffAt_const).norm_sq ℝ
  exact contDiffAt_const.mul (contDiffAt_const.sub (hq.rpow_const_of_ne (normSq_sub_ne_zero hx)))

theorem fderiv_fderiv_apply_single {h : (E d) → ℝ} {x : E d}
    (hh : DifferentiableAt ℝ (fderiv ℝ h) x) (i j : Fin d) :
    fderiv ℝ (fun y => fderiv ℝ h y (EuclideanSpace.single i 1)) x (EuclideanSpace.single j 1)
      = hessianMatrix h x j i := by
  rw [fderiv_clm_apply hh (differentiableAt_const _)]
  simp [hessianMatrix]

/-- The Hessian matrix of the barrier away from `z`. -/
theorem hessianMatrix_extBarrier (z : E d) (R p τ : ℝ) {x : E d} (hx : x ≠ z) (i j : Fin d) :
    hessianMatrix (extBarrier z R p τ) x i j =
      -(τ * p * 2) * (2 * (p - 1) * (‖x - z‖ ^ 2) ^ (p - 2) * ((x - z) i * (x - z) j) +
        (‖x - z‖ ^ 2) ^ (p - 1) * (if i = j then 1 else 0)) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (extBarrier z R p τ)) x :=
    ((contDiffAt_extBarrier z R p τ hx (n := 2)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)
  rw [← fderiv_fderiv_apply_single hd j i]
  have hev : (fun y => fderiv ℝ (extBarrier z R p τ) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
      fun y => -(τ * p * 2) * ((‖y - z‖ ^ 2) ^ (p - 1) * (y - z) j) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [fderiv_extBarrier_apply z R p τ hy, EuclideanSpace.inner_single_right]
    simp only [conj_trivial, one_mul]
    ring
  rw [hev.fderiv_eq]
  have hp : HasFDerivAt (fun y : E d => (y - z) j)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j) x := by
    have := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j).hasFDerivAt (x := x)).sub_const
      (z j)
    simpa using this
  have hD : HasFDerivAt (fun y : E d => -(τ * p * 2) * ((‖y - z‖ ^ 2) ^ (p - 1) * (y - z) j))
      _ x := ((hasFDerivAt_rpow_normSq z (p - 1) hx).mul hp).const_mul (-(τ * p * 2))
  rw [hD.fderiv]
  have e : p - 1 - 1 = p - 2 := by ring
  by_cases h : i = j
  · subst h
    simp [EuclideanSpace.inner_single_right, e]
    ring
  · simp [EuclideanSpace.inner_single_right, h, e]
    left; ring

/-- `∑ᵢⱼ aᵢⱼ ∂ᵢⱼ w = -2τp (2(p-1) q^{p-2} ∑ᵢⱼ aᵢⱼ vᵢ vⱼ + q^{p-1} ∑ᵢ aᵢᵢ)`, `v = x - z`. -/
theorem sum_mul_hessianMatrix_extBarrier (z : E d) (R p τ : ℝ) {x : E d} (hx : x ≠ z)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    ∑ i, ∑ j, A i j * hessianMatrix (extBarrier z R p τ) x i j =
      -(τ * p * 2) * (2 * (p - 1) * (‖x - z‖ ^ 2) ^ (p - 2) *
          ∑ i, ∑ j, A i j * (x - z) i * (x - z) j +
        (‖x - z‖ ^ 2) ^ (p - 1) * ∑ i, A i i) := by
  simp only [hessianMatrix_extBarrier z R p τ hx, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · refine Finset.sum_congr rfl fun i _ => by ring

/-- `∑ᵢ bᵢ ∂ᵢ w = -2τp q^{p-1} ∑ᵢ bᵢ vᵢ`. -/
theorem sum_mul_fderiv_extBarrier (z : E d) (R p τ : ℝ) {x : E d} (hx : x ≠ z) (B : E d) :
    ∑ i, B i * fderiv ℝ (extBarrier z R p τ) x (EuclideanSpace.single i 1) =
      -(τ * p * 2) * (‖x - z‖ ^ 2) ^ (p - 1) * ∑ i, B i * (x - z) i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_extBarrier_apply z R p τ hx, EuclideanSpace.inner_single_right]
  simp only [conj_trivial, one_mul]
  ring

/-- The exterior ball touches `Ω̄` on its sphere: `‖y - z‖ = R`, and `‖x - z‖ > R` for the
other points `x` of `Ω̄`. -/
theorem norm_sub_eq_of_exterior {Ω : Set (E d)} (hΩo : IsOpen Ω) {y z : E d} {R : ℝ}
    (hy : y ∈ frontier Ω) (hext : closedBall z R ∩ closure Ω = {y}) :
    ‖y - z‖ = R ∧ ∀ x ∈ closure Ω, x ≠ y → R < ‖x - z‖ := by
  have hy' : y ∈ closedBall z R ∩ closure Ω := by rw [hext]; exact mem_singleton y
  have hyB : ‖y - z‖ ≤ R := by have := hy'.1; rwa [mem_closedBall, dist_eq_norm] at this
  refine ⟨le_antisymm hyB (not_lt.1 fun hlt => ?_), fun x hx hxy => not_le.1 fun hle => ?_⟩
  · have hyb : y ∈ ball z R := by rw [mem_ball, dist_eq_norm]; exact hlt
    obtain ⟨x, hxb, hxΩ⟩ := mem_closure_iff.1 hy'.2 (ball z R) isOpen_ball hyb
    have hx : x ∈ closedBall z R ∩ closure Ω := ⟨ball_subset_closedBall hxb, subset_closure hxΩ⟩
    rw [hext, mem_singleton_iff] at hx
    rw [hΩo.frontier_eq] at hy
    exact hy.2 (hx ▸ hxΩ)
  · have hx' : x ∈ closedBall z R ∩ closure Ω :=
      ⟨by rw [mem_closedBall, dist_eq_norm]; exact hle, hx⟩
    rw [hext, mem_singleton_iff] at hx'
    exact hxy hx'

/-- **The exterior-sphere barrier** (`existsUnique_linear_dirichlet#barrier`, [GT, §6.3]): at a
frontier point
`y` of a bounded open `Ω` with exterior ball `B̄_R(z)`, `‖x - z‖ ≤ D` on `Ω`, for a
`λ`-elliptic `L` with `|aᵢⱼ|, |bᵢ| ≤ K` and `c ≤ 0` there is `w`, `C²` away from `z`, with
`w(y) = 0`, `w > 0` on `Ω̄ \ {y}` and `L w ≤ -1` in `Ω`. -/
theorem exists_exterior_barrier {Ω : Set (E d)} (hΩo : IsOpen Ω)
    {a : (E d) → Matrix (Fin d) (Fin d) ℝ} {b : (E d) → E d} {c : (E d) → ℝ}
    {lam K D R : ℝ} {y z : E d} (hlam : 0 < lam) (hK : 0 ≤ K) (hR : 0 < R)
    (hell : ∀ x ∈ Ω, ∀ ξ : E d, lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (ha : ∀ x ∈ Ω, ∀ i j, |a x i j| ≤ K) (hb : ∀ x ∈ Ω, ∀ i, |b x i| ≤ K)
    (hc : ∀ x ∈ Ω, c x ≤ 0) (hD : ∀ x ∈ Ω, ‖x - z‖ ≤ D)
    (hy : y ∈ frontier Ω) (hext : closedBall z R ∩ closure Ω = {y}) :
    ∃ w : (E d) → ℝ, (∀ x, x ≠ z → ContDiffAt ℝ 2 w x) ∧ ContDiffOn ℝ 2 w Ω ∧
      ContinuousOn w (closure Ω) ∧ w y = 0 ∧ (∀ x ∈ closure Ω, x ≠ y → 0 < w x) ∧
      ∀ x ∈ Ω, ellOp a b c w x ≤ -1 := by
  obtain ⟨hyR, hfar⟩ := norm_sub_eq_of_exterior hΩo hy hext
  have hyΩ : y ∉ Ω := by rw [hΩo.frontier_eq] at hy; exact hy.2
  -- points of `Ω̄` are away from `z`
  have hne : ∀ x ∈ closure Ω, x ≠ z := by
    intro x hx hxz
    by_cases hxy : x = y
    · rw [← hxy, hxz, sub_self, norm_zero] at hyR; exact hR.ne hyR
    · have := hfar x hx hxy; rw [hxz, sub_self, norm_zero] at this; linarith
  have hRx : ∀ x ∈ closure Ω, R ≤ ‖x - z‖ := by
    intro x hx
    by_cases hxy : x = y
    · rw [hxy, hyR]
    · exact (hfar x hx hxy).le
  -- `R < D`
  obtain ⟨x₁, -, hx₁⟩ := mem_closure_iff.1 (frontier_subset_closure hy) univ isOpen_univ trivial
  have hRD : R < D :=
    (hfar x₁ (subset_closure hx₁) fun h => hyΩ (h ▸ hx₁)).trans_le (hD x₁ hx₁)
  have hD0 : 0 < D := hR.trans hRD
  -- the parameters
  set P : ℝ := d * K + d * K * D + 1 with hP
  have hP0 : 0 < P := by positivity
  set p : ℝ := -(P / (2 * lam)) with hp
  have hp0 : p < 0 := by rw [hp]; exact neg_neg_of_pos (by positivity)
  have hpP : 2 * (p - 1) * lam = -P - 2 * lam := by
    rw [hp]; field_simp
  set Dp : ℝ := (D ^ 2) ^ (p - 1) with hDp
  have hDp0 : 0 < Dp := Real.rpow_pos_of_pos (by positivity) _
  set τ : ℝ := 1 / (-(p * 2) * Dp) with hτ
  have hτ0 : 0 < τ := by
    rw [hτ]; exact one_div_pos.2 (mul_pos (by linarith) hDp0)
  have hsD : -(τ * p * 2) * Dp = 1 := by
    have hne : -(p * 2) * Dp ≠ 0 := (mul_pos (by linarith) hDp0).ne'
    calc -(τ * p * 2) * Dp = τ * (-(p * 2) * Dp) := by ring
      _ = 1 := by rw [hτ]; exact one_div_mul_cancel hne
  refine ⟨extBarrier z R p τ, fun x hx => contDiffAt_extBarrier z R p τ hx,
    fun x hx => (contDiffAt_extBarrier z R p τ (hne x (subset_closure hx))).contDiffWithinAt,
    fun x hx => (contDiffAt_extBarrier z R p τ (hne x hx) (n := 0)).continuousAt.continuousWithinAt,
    ?_, ?_, ?_⟩
  · simp only [extBarrier, hyR, sub_self, mul_zero]
  · have hpos : ∀ x ∈ closure Ω, x ≠ y → 0 < extBarrier z R p τ x := by
      intro x hx hxy
      have h1 : R ^ 2 < ‖x - z‖ ^ 2 := pow_lt_pow_left₀ (hfar x hx hxy) hR.le two_ne_zero
      have h2 := Real.rpow_lt_rpow_of_neg (by positivity) h1 hp0
      exact mul_pos hτ0 (sub_pos.2 h2)
    exact hpos
  · intro x hx
    have hxz := hne x (subset_closure hx)
    have hxy : x ≠ y := fun h => hyΩ (h ▸ hx)
    set v : E d := x - z with hv
    set q : ℝ := ‖v‖ ^ 2 with hq
    have hq0 : 0 < q := by
      rw [hq]; exact pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hxz)) 2
    have hqD : q ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hD x hx) 2
    set A : ℝ := q ^ (p - 2) with hA
    have hA0 : 0 < A := Real.rpow_pos_of_pos hq0 _
    have hBq : q ^ (p - 1) = A * q := by
      rw [hA, ← Real.rpow_add_one hq0.ne']; ring_nf
    have hBD : Dp ≤ q ^ (p - 1) := Real.rpow_le_rpow_of_nonpos hq0 hqD (by linarith)
    set s : ℝ := -(τ * p * 2) with hs
    have hs0 : 0 < s := by rw [hs]; nlinarith
    -- the three terms
    have hQa : lam * q ≤ ∑ i, ∑ j, a x i j * v i * v j := hell x hx v
    have htr : ∑ i, a x i i ≤ d * K := by
      calc ∑ i, a x i i ≤ ∑ _i : Fin d, K :=
            Finset.sum_le_sum fun i _ => (le_abs_self _).trans (ha x hx i i)
        _ = d * K := by simp
    have hbv : ∑ i, b x i * v i ≤ d * K * D := by
      calc ∑ i, b x i * v i ≤ ∑ _i : Fin d, K * D := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 : |v i| ≤ ‖v‖ := by
              have := PiLp.norm_apply_le v i; rwa [Real.norm_eq_abs] at this
            calc b x i * v i ≤ |b x i * v i| := le_abs_self _
              _ = |b x i| * |v i| := abs_mul _ _
              _ ≤ K * D := mul_le_mul (hb x hx i) (h1.trans (hD x hx)) (abs_nonneg _) hK
        _ = d * K * D := by simp; ring
    have hcw : c x * extBarrier z R p τ x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (hc x hx) ((by
        have h1 : R ^ 2 ≤ ‖x - z‖ ^ 2 := pow_le_pow_left₀ hR.le (hRx x (subset_closure hx)) 2
        have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) h1 hp0.le
        exact mul_nonneg hτ0.le (sub_nonneg.2 h2)))
    have hT1 : ∑ i, ∑ j, a x i j * hessianMatrix (extBarrier z R p τ) x i j ≤
        s * q ^ (p - 1) * (2 * (p - 1) * lam + d * K) := by
      rw [sum_mul_hessianMatrix_extBarrier z R p τ hxz]
      have h1 : 2 * (p - 1) * A * ∑ i, ∑ j, a x i j * v i * v j ≤ 2 * (p - 1) * A * (lam * q) :=
        mul_le_mul_of_nonpos_left hQa (by nlinarith)
      have h2 : q ^ (p - 1) * ∑ i, a x i i ≤ q ^ (p - 1) * (d * K) :=
        mul_le_mul_of_nonneg_left htr (by rw [hBq]; positivity)
      have h3 : 2 * (p - 1) * A * (lam * q) = q ^ (p - 1) * (2 * (p - 1) * lam) := by
        rw [hBq]; ring
      calc s * (2 * (p - 1) * A * ∑ i, ∑ j, a x i j * v i * v j +
            q ^ (p - 1) * ∑ i, a x i i) ≤
            s * (q ^ (p - 1) * (2 * (p - 1) * lam) + q ^ (p - 1) * (d * K)) :=
            mul_le_mul_of_nonneg_left (by linarith) hs0.le
        _ = s * q ^ (p - 1) * (2 * (p - 1) * lam + d * K) := by ring
    have hT2 : ∑ i, b x i * fderiv ℝ (extBarrier z R p τ) x (EuclideanSpace.single i 1) ≤
        s * q ^ (p - 1) * (d * K * D) := by
      rw [sum_mul_fderiv_extBarrier z R p τ hxz]
      exact mul_le_mul_of_nonneg_left hbv (by rw [hBq]; positivity)
    have hsq : 1 ≤ s * q ^ (p - 1) := by
      calc (1 : ℝ) = s * Dp := hsD.symm
        _ ≤ s * q ^ (p - 1) := mul_le_mul_of_nonneg_left hBD hs0.le
    have hfin : s * q ^ (p - 1) * (2 * (p - 1) * lam + d * K) + s * q ^ (p - 1) * (d * K * D) ≤
        -1 := by
      have e : s * q ^ (p - 1) * (2 * (p - 1) * lam + d * K) + s * q ^ (p - 1) * (d * K * D) =
          s * q ^ (p - 1) * (-1 - 2 * lam) := by rw [hpP, hP]; ring
      rw [e]
      nlinarith
    unfold ellOp
    linarith

/-- **`existsUnique_linear_dirichlet#barrier` under the hypotheses of the public statement**: at
every frontier point there is `w ∈ C(Ω̄) ∩ C²(Ω)` with `w(y) = 0`, `w > 0` on `Ω̄ \ {y}` and
`L w ≤ -1` in `Ω` (the form of the premise `PerronBarrier`). -/
theorem barrier_of_exterior {Ω : Set (E d)} {a : (E d) → Matrix (Fin d) (Fin d) ℝ}
    {b : (E d) → E d} {c f : (E d) → ℝ} {lam : ℝ} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω)
    (hext : ∀ y ∈ frontier Ω, ∃ z, ∃ R > 0, closedBall z R ∩ closure Ω = {y})
    (hlam : 0 < lam) (hell : ∀ x ∈ Ω, ∀ ξ : Fin d → ℝ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (a x *ᵥ ξ))
    (hc : ∀ x ∈ Ω, c x ≤ 0)
    (hbdd : ∃ K : ℝ, ∀ x ∈ Ω,
      (∀ i j, |a x i j| ≤ K) ∧ (∀ i, |b x i| ≤ K) ∧ |c x| ≤ K ∧ |f x| ≤ K) :
    ∀ y ∈ frontier Ω, ∃ w : (E d) → ℝ, ContinuousOn w (closure Ω) ∧ ContDiffOn ℝ 2 w Ω ∧
      w y = 0 ∧ (∀ x ∈ closure Ω, x ≠ y → 0 < w x) ∧ ∀ x ∈ Ω, ellOp a b c w x ≤ -1 := by
  intro y hy
  obtain ⟨z, R, hR, hzR⟩ := hext y hy
  obtain ⟨K, hK⟩ := hbdd
  obtain ⟨D, hD⟩ := hΩb.subset_closedBall z
  obtain ⟨w, -, hw2, hwc, hw0, hwpos, hwL⟩ := exists_exterior_barrier (K := max K 0) (D := D)
    hΩo hlam (le_max_right _ _) hR (fun x hx => sum_mul_mul_of_dotProduct (hell x hx))
    (fun x hx i j => ((hK x hx).1 i j).trans (le_max_left _ _))
    (fun x hx i => ((hK x hx).2.1 i).trans (le_max_left _ _)) hc
    (fun x hx => by have := hD hx; rwa [mem_closedBall, dist_eq_norm] at this) hy hzR
  exact ⟨w, hwc, hw2, hw0, hwpos, hwL⟩

end MongeAmpere.LinearDirichlet

end
