/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Basic.Hessian
import MongeAmpere.Viscosity.VariableDensity
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import MongeAmpere.Pogorelov.Eigenbasis

/-!
# Maximum principle and `C⁰` bound for `aᵢⱼ Dᵢⱼ u + bᵢ Dᵢ u`

Step L1 of the linear Schauder theory used in the continuity method for (F7),
[GT, Thm 3.1, Thm 3.7]. `linOp a b u x = ∑ᵢⱼ aᵢⱼ(x) D²u(x)(eᵢ, eⱼ) + ∑ᵢ bᵢ(x) Du(x) eᵢ`.

## Main results

* `linOp`, `linOp_add`, `linOp_const_mul`, `linOp_sub`, `linOp_neg`.
* `sum_mul_inner_le_zero`: `∑ᵢⱼ aᵢⱼ ⟪T eᵢ, eⱼ⟫ ≤ 0` for `a ≥ 0` and symmetric `T ≤ 0`.
* `linOp_nonpos_of_isLocalMax`: `L u ≤ 0` at an interior local maximum.
* `linOp_expBarrier`: `L (K e^{γ (x₀ + s)}) = K e^{γ (x₀ + s)} (a₀₀ γ² + b₀ γ)`.
* `le_of_linOp_nonneg`: weak maximum principle (`L u ≥ 0` in `U`, `u ≤ M` on `∂U` ⇒ `u ≤ M`).
* `le_of_linOp_ge`, `abs_le_of_abs_linOp_le`: the `C⁰` bound
  `|u| ≤ M + (F / θ) e^{2 (|B|/θ + 1) R}` when `|L u| ≤ F`, `|u| ≤ M` on `∂U`, `U ⊆ B̄_R(c)`.
* `eqOn_of_linOp_eq`: uniqueness for the Dirichlet problem.
-/

@[expose] public section

namespace MongeAmpere

open Set Filter Topology
open scoped InnerProductSpace

variable {n : ℕ}

/-- Trace inequality: `∑ᵢⱼ aᵢⱼ ⟪T eᵢ, eⱼ⟫ ≤ 0` for `a ≥ 0` and `T` symmetric with
`⟪T v, v⟫ ≤ 0` (expand `T` in an orthonormal eigenbasis). -/
theorem sum_mul_inner_le_zero {a : Matrix (Fin n) (Fin n) ℝ}
    (ha : ∀ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ ∑ i, ∑ j, a i j * ξ i * ξ j)
    {T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hT : ∀ u w, ⟪T u, w⟫_ℝ = ⟪u, T w⟫_ℝ) (hneg : ∀ v, ⟪T v, v⟫_ℝ ≤ 0) :
    ∑ i, ∑ j, a i j * ⟪T (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ ≤ 0 := by
  obtain ⟨b, μ, -, hb, -⟩ := exists_eigenbasis (finrank_euclideanSpace_fin) hT
  have hμ : ∀ k, μ k ≤ 0 := fun k => by rw [← inner_apply_eigen hb k]; exact hneg _
  have hexp : ∀ i j, ⟪T (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
      ∑ k, μ k * (b k i * b k j) := by
    intro i j
    rw [← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hT, hb k, inner_smul_right, EuclideanSpace.inner_single_left,
      real_inner_comm, EuclideanSpace.inner_single_left]
    simp
    ring
  calc ∑ i, ∑ j, a i j * ⟪T (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ
      = ∑ k, μ k * ∑ i, ∑ j, a i j * b k i * b k j := by
        simp_rw [hexp, Finset.mul_sum]
        rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring
    _ ≤ 0 := Finset.sum_nonpos fun k _ => mul_nonpos_of_nonpos_of_nonneg (hμ k) (ha _)


local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- The linear operator `L u = ∑ᵢⱼ aᵢⱼ Dᵢⱼ u + ∑ᵢ bᵢ Dᵢ u` (no zeroth-order term). -/
noncomputable def linOp (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (b : (E n) → E n)
    (u : (E n) → ℝ) (x : E n) : ℝ :=
  ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) +
    ∑ i, b x i * fderiv ℝ u x (EuclideanSpace.single i 1)

/-- Additivity of `linOp` for functions that are `C²` at `x`. -/
theorem linOp_add (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (b : (E n) → E n) {u v : (E n) → ℝ}
    {x : E n} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    linOp a b (fun y => u y + v y) x = linOp a b u x + linOp a b v x := by
  have hev : fderiv ℝ (fun y => u y + v y) =ᶠ[𝓝 x] fun y => fderiv ℝ u y + fderiv ℝ v y := by
    filter_upwards [MongeAmpere.eventually_differentiableAt hu,
      MongeAmpere.eventually_differentiableAt hv] with y h1 h2
    exact fderiv_add h1 h2
  have h1 : fderiv ℝ (fun y => u y + v y) x = fderiv ℝ u x + fderiv ℝ v x :=
    fderiv_add (hu.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num))
  have h2 : fderiv ℝ (fderiv ℝ (fun y => u y + v y)) x =
      fderiv ℝ (fderiv ℝ u) x + fderiv ℝ (fderiv ℝ v) x := by
    rw [hev.fderiv_eq]
    exact fderiv_add (MongeAmpere.differentiableAt_fderiv hu)
      (MongeAmpere.differentiableAt_fderiv hv)
  simp only [linOp, h1, h2, add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- Homogeneity of `linOp`. -/
theorem linOp_const_mul (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (b : (E n) → E n)
    {u : (E n) → ℝ} {x : E n} (hu : ContDiffAt ℝ 2 u x) (c : ℝ) :
    linOp a b (fun y => c * u y) x = c * linOp a b u x := by
  have hev : fderiv ℝ (fun y => c * u y) =ᶠ[𝓝 x] fun y => c • fderiv ℝ u y := by
    filter_upwards [MongeAmpere.eventually_differentiableAt hu] with y h1
    exact fderiv_const_mul h1 c
  have h1 : fderiv ℝ (fun y => c * u y) x = c • fderiv ℝ u x :=
    fderiv_const_mul (hu.differentiableAt (by norm_num)) c
  have h2 : fderiv ℝ (fderiv ℝ (fun y => c * u y)) x = c • fderiv ℝ (fderiv ℝ u) x := by
    rw [hev.fderiv_eq]
    exact fderiv_const_smul (MongeAmpere.differentiableAt_fderiv hu) c
  simp only [linOp, h1, h2, smul_apply, smul_eq_mul, mul_add,
    Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun i _ => by ring

/-- `linOp` of a difference. -/
theorem linOp_sub (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (b : (E n) → E n) {u v : (E n) → ℝ}
    {x : E n} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    linOp a b (fun y => u y - v y) x = linOp a b u x - linOp a b v x := by
  have e : (fun y => u y - v y) = fun y => u y + (-1) * v y := by
    funext y; ring
  rw [e, linOp_add a b hu (contDiffAt_const.mul hv), linOp_const_mul a b hv]
  ring

/-- `linOp` of a negation. -/
theorem linOp_neg (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (b : (E n) → E n) {u : (E n) → ℝ}
    {x : E n} (hu : ContDiffAt ℝ 2 u x) :
    linOp a b (fun y => -u y) x = -linOp a b u x := by
  have e : (fun y => -u y) = fun y => (-1) * u y := by funext y; ring
  rw [e, linOp_const_mul a b hu]
  ring

/-- At an interior local maximum of a `C²` function, `L u ≤ 0` for `a ≥ 0`. -/
theorem linOp_nonpos_of_isLocalMax {a : (E n) → Matrix (Fin n) (Fin n) ℝ} {b : (E n) → E n}
    {u : (E n) → ℝ} {x : E n} (ha : ∀ ξ : E n, 0 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hu : ContDiffAt ℝ 2 u x) (hmax : IsLocalMax u x) : linOp a b u x ≤ 0 := by
  have h1 : fderiv ℝ u x = 0 := IsLocalMax.fderiv_eq_zero hmax
  have hc : ContDiffAt ℝ 2 (fun _ : E n => u x) x := contDiffAt_const
  have hloc : IsLocalMax (u - fun _ : E n => u x) x := by
    filter_upwards [hmax] with y hy
    simp only [Pi.sub_apply, sub_self]
    linarith
  have hneg : ∀ v, ⟪MongeAmpere.hessian u x v, v⟫_ℝ ≤ 0 := by
    intro v
    have := inner_hessian_le_of_isLocalMax hu hc hloc v
    rw [MongeAmpere.hessian_inner, MongeAmpere.hessian_inner] at this
    rw [MongeAmpere.hessian_inner]
    simpa using this
  have key := sum_mul_inner_le_zero ha (MongeAmpere.hessian_inner_symm hu) hneg
  simp only [MongeAmpere.hessian_inner] at key
  simp only [linOp, h1, zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero]
  exact key


/-- Derivative of the exponential barrier. -/
theorem hasFDerivAt_expBarrier [NeZero n] (K γ s : ℝ) (y : E n) :
    HasFDerivAt (fun y : E n => K * Real.exp (γ * (y 0 + s)))
      ((K * γ * Real.exp (γ * (y 0 + s))) • (EuclideanSpace.proj (0 : Fin n) : (E n) →L[ℝ] ℝ))
      y := by
  have h1 : HasFDerivAt (fun y : E n => γ * (y 0 + s))
      (γ • (EuclideanSpace.proj (0 : Fin n) : (E n) →L[ℝ] ℝ)) y :=
    ((EuclideanSpace.proj (0 : Fin n) : (E n) →L[ℝ] ℝ).hasFDerivAt.add_const s).const_mul γ
  have h2 := (h1.exp).const_mul K
  refine h2.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul]
  ring

/-- The operator on the exponential barrier. -/
theorem linOp_expBarrier [NeZero n] (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (b : (E n) → E n)
    (K γ s : ℝ) (x : E n) :
    linOp a b (fun y => K * Real.exp (γ * (y 0 + s))) x =
      K * Real.exp (γ * (x 0 + s)) * (a x 0 0 * γ ^ 2 + b x 0 * γ) := by
  set ℓ : (E n) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin n)
  have hd : fderiv ℝ (fun y : E n => K * Real.exp (γ * (y 0 + s))) =
      fun y => (K * γ * Real.exp (γ * (y 0 + s))) • ℓ := by
    funext y; exact (hasFDerivAt_expBarrier K γ s y).fderiv
  have h2 : HasFDerivAt (fun y : E n => (K * γ * Real.exp (γ * (y 0 + s))) • ℓ)
      ((((K * γ) * γ * Real.exp (γ * (x 0 + s))) • ℓ).smulRight ℓ) x :=
    (hasFDerivAt_expBarrier (K * γ) γ s x).smul_const ℓ
  have hℓ : ∀ i : Fin n, ℓ (EuclideanSpace.single i 1) = if i = 0 then 1 else 0 := by
    intro i
    simp only [ℓ, EuclideanSpace.proj, PiLp.proj_apply, PiLp.single_apply]
    by_cases h : i = 0 <;> simp [h, eq_comm]
  simp only [linOp, hd, h2.fderiv, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul, hℓ]
  simp
  ring


/-- The coefficient of the exponential barrier: `θ ≤ A γ² + b₀ γ` for `γ = |B|/θ + 1`. -/
theorem barrier_coeff_ge {θ B A b₀ : ℝ} (hθ : 0 < θ) (hA : θ ≤ A) (hb : |b₀| ≤ B) :
    θ ≤ A * (|B| / θ + 1) ^ 2 + b₀ * (|B| / θ + 1) := by
  set γ := |B| / θ + 1 with hγ
  have hB0 : 0 ≤ |B| := abs_nonneg B
  have hγ1 : 1 ≤ γ := by rw [hγ]; have : 0 ≤ |B| / θ := div_nonneg hB0 hθ.le; linarith
  have hθγ : θ * γ = |B| + θ := by
    have e : θ * (|B| / θ + 1) = |B| + θ := by
      rw [mul_add, mul_div_cancel₀ _ hθ.ne', mul_one]
    exact e
  have hb' : -|B| ≤ b₀ := by
    have := neg_abs_le b₀; have := le_abs_self B; linarith
  have h1 : θ * γ ^ 2 ≤ A * γ ^ 2 := mul_le_mul_of_nonneg_right hA (by positivity)
  have h2 : -|B| * γ ≤ b₀ * γ := mul_le_mul_of_nonneg_right hb' (by linarith)
  have h3 : θ * γ ^ 2 - |B| * γ = θ * γ := by
    linear_combination γ * hθγ
  have h4 : θ ≤ θ * γ := le_mul_of_one_le_right hθ.le hγ1
  nlinarith

/-- Ellipticity gives `θ ≤ A₀₀`. -/
theorem le_coeff_of_elliptic [NeZero n] {θ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ ξ : E n, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j) : θ ≤ A 0 0 := by
  have := h (EuclideanSpace.single 0 1)
  simpa [PiLp.single_apply] using this

/-- The barrier is smooth. -/
theorem contDiff_expBarrier [NeZero n] (K γ s : ℝ) :
    ContDiff ℝ 2 (fun y : E n => K * Real.exp (γ * (y 0 + s))) :=
  contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul
    ((EuclideanSpace.proj (0 : Fin n) : (E n) →L[ℝ] ℝ).contDiff.add contDiff_const)))

/-- A coordinate is bounded by the norm. -/
theorem abs_apply_le_norm (y : E n) (i : Fin n) : |y i| ≤ ‖y‖ := by
  have := PiLp.norm_apply_le y i
  rwa [Real.norm_eq_abs] at this

/-- **Weak maximum principle** [GT, Thm 3.1]: barrier `u + δ e^{γ x₀}` with `γ = |B|/θ + 1`. -/
theorem le_of_linOp_nonneg [NeZero n] {U : Set (E n)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) {θ B M : ℝ} (hθ : 0 < θ)
    {a : (E n) → Matrix (Fin n) (Fin n) ℝ} {b : (E n) → E n} {u : (E n) → ℝ}
    (hell : ∀ x ∈ U, ∀ ξ : E n, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ B) (huc : ContinuousOn u (closure U))
    (hu : ContDiffOn ℝ 2 u U) (hL : ∀ x ∈ U, 0 ≤ linOp a b u x)
    (hM : ∀ x ∈ frontier U, u x ≤ M) : ∀ x ∈ closure U, u x ≤ M := by
  intro x hx
  obtain ⟨R, hR⟩ := hUb.subset_closedBall 0
  have hcl : closure U ⊆ Metric.closedBall 0 R := closure_minimal hR Metric.isClosed_closedBall
  set γ := |B| / θ + 1 with hγdef
  have hγ : 0 < γ := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := ε / Real.exp (γ * R) with hδdef
  have hδ : 0 < δ := div_pos hε (Real.exp_pos _)
  set g : (E n) → ℝ := fun y => δ * Real.exp (γ * (y 0 + 0)) with hg
  set φ : (E n) → ℝ := fun y => u y + g y with hφ
  have hgc : ContDiff ℝ 2 g := contDiff_expBarrier δ γ 0
  have hφc : ContinuousOn φ (closure U) := huc.add hgc.continuous.continuousOn
  obtain ⟨x₀, hx₀, hmax⟩ := hUb.isCompact_closure.exists_isMaxOn ⟨x, hx⟩ hφc
  have hfr : x₀ ∈ frontier U := by
    by_contra hnf
    have hx₀U : x₀ ∈ U := by
      rw [closure_eq_self_union_frontier] at hx₀
      exact hx₀.resolve_right hnf
    have hloc : IsLocalMax φ x₀ :=
      hmax.isLocalMax (Filter.mem_of_superset (hUo.mem_nhds hx₀U) subset_closure)
    have hua : ContDiffAt ℝ 2 u x₀ := hu.contDiffAt (hUo.mem_nhds hx₀U)
    have hga : ContDiffAt ℝ 2 g x₀ := hgc.contDiffAt
    have hpsd : ∀ ξ : E n, 0 ≤ ∑ i, ∑ j, a x₀ i j * ξ i * ξ j := fun ξ =>
      le_trans (by positivity) (hell x₀ hx₀U ξ)
    have h1 := linOp_nonpos_of_isLocalMax (b := b) hpsd (hua.add hga) hloc
    rw [linOp_add a b hua hga, linOp_expBarrier] at h1
    have h2 := hL x₀ hx₀U
    have h3 := barrier_coeff_ge hθ (le_coeff_of_elliptic (hell x₀ hx₀U)) (hb x₀ hx₀U 0)
    have h4 : 0 < δ * Real.exp (γ * (x₀ 0 + 0)) * (a x₀ 0 0 * γ ^ 2 + b x₀ 0 * γ) :=
      mul_pos (mul_pos hδ (Real.exp_pos _)) (lt_of_lt_of_le hθ h3)
    linarith
  have hx0R : x₀ 0 ≤ R := by
    have h1 := abs_apply_le_norm x₀ 0
    have h2 : ‖x₀‖ ≤ R := by simpa using hcl hx₀
    have := le_abs_self (x₀ 0)
    linarith
  have hgx₀ : g x₀ ≤ ε := by
    have : Real.exp (γ * (x₀ 0 + 0)) ≤ Real.exp (γ * R) :=
      Real.exp_le_exp.2 (by rw [add_zero]; exact mul_le_mul_of_nonneg_left hx0R hγ.le)
    calc g x₀ ≤ δ * Real.exp (γ * R) := mul_le_mul_of_nonneg_left this hδ.le
      _ = ε := by rw [hδdef]; field_simp
  have hgx : 0 ≤ g x := by positivity
  have := isMaxOn_iff.mp hmax x hx
  have := hM x₀ hfr
  simp only [hφ] at *
  linarith

/-- **`C⁰` bound for subsolutions** [GT, Thm 3.7]: if `L u ≥ -F` in `U ⊆ B̄_R(c)` and
`u ≤ M` on `∂U` then `u ≤ M + (F / θ) e^{2 (|B|/θ + 1) R}`. -/
theorem le_of_linOp_ge [NeZero n] {U : Set (E n)} (hUo : IsOpen U)
    {θ B M F R : ℝ} {c : E n} (hθ : 0 < θ) (hF : 0 ≤ F) (hUR : U ⊆ Metric.closedBall c R)
    {a : (E n) → Matrix (Fin n) (Fin n) ℝ} {b : (E n) → E n} {u : (E n) → ℝ}
    (hell : ∀ x ∈ U, ∀ ξ : E n, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ B) (huc : ContinuousOn u (closure U))
    (hu : ContDiffOn ℝ 2 u U) (hL : ∀ x ∈ U, -F ≤ linOp a b u x)
    (hM : ∀ x ∈ frontier U, u x ≤ M) :
    ∀ x ∈ closure U, u x ≤ M + F / θ * Real.exp (2 * (|B| / θ + 1) * R) := by
  have hUb : Bornology.IsBounded U := Metric.isBounded_closedBall.subset hUR
  have hcl : closure U ⊆ Metric.closedBall c R := closure_minimal hUR Metric.isClosed_closedBall
  set γ := |B| / θ + 1 with hγdef
  have hγ : 0 < γ := by positivity
  have hcoord : ∀ y ∈ closure U, -R ≤ y 0 - c 0 ∧ y 0 - c 0 ≤ R := by
    intro y hy
    have h1 := abs_apply_le_norm (y - c) 0
    have h2 : ‖y - c‖ ≤ R := by have := hcl hy; rwa [Metric.mem_closedBall, dist_eq_norm] at this
    simp only [PiLp.sub_apply] at h1
    constructor <;> [have := neg_abs_le (y 0 - c 0); have := le_abs_self (y 0 - c 0)] <;> linarith
  set g : (E n) → ℝ := fun y => F / θ * Real.exp (γ * (y 0 + (R - c 0))) with hg
  have hgc : ContDiff ℝ 2 g := contDiff_expBarrier (F / θ) γ (R - c 0)
  have hw := le_of_linOp_nonneg (u := fun y => u y + g y) hUo hUb hθ hell hb
    (huc.add hgc.continuous.continuousOn) (hu.add hgc.contDiffOn) (fun x hx => by
      have hua : ContDiffAt ℝ 2 u x := hu.contDiffAt (hUo.mem_nhds hx)
      rw [linOp_add a b hua hgc.contDiffAt, linOp_expBarrier]
      have h3 := barrier_coeff_ge hθ (le_coeff_of_elliptic (hell x hx)) (hb x hx 0)
      have he : 1 ≤ Real.exp (γ * (x 0 + (R - c 0))) := by
        have := (hcoord x (subset_closure hx)).1
        exact Real.one_le_exp (mul_nonneg hγ.le (by linarith))
      have hFθ : 0 ≤ F / θ := div_nonneg hF hθ.le
      have h5 : F / θ * θ ≤ F / θ * Real.exp (γ * (x 0 + (R - c 0))) *
          (a x 0 0 * γ ^ 2 + b x 0 * γ) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hFθ
        calc θ = 1 * θ := (one_mul θ).symm
          _ ≤ _ := mul_le_mul he h3 hθ.le (by positivity)
      have h6 : F / θ * θ = F := by field_simp
      have := hL x hx
      linarith)
    (M := M + F / θ * Real.exp (2 * γ * R)) (fun x hx => by
      have h1 := hM x hx
      have := (hcoord x (frontier_subset_closure hx)).2
      have : g x ≤ F / θ * Real.exp (2 * γ * R) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith))
          (div_nonneg hF hθ.le)
      linarith)
  intro x hx
  have h1 := hw x hx
  have h2 : 0 ≤ g x := by positivity
  linarith

/-- **`C⁰` bound.** `|u| ≤ max_{∂U} |u| + (F / θ) e^{2 (|B|/θ + 1) R}` for `|L u| ≤ F`. -/
theorem abs_le_of_abs_linOp_le [NeZero n] {U : Set (E n)} (hUo : IsOpen U)
    {θ B M F R : ℝ} {c : E n} (hθ : 0 < θ) (hF : 0 ≤ F) (hUR : U ⊆ Metric.closedBall c R)
    {a : (E n) → Matrix (Fin n) (Fin n) ℝ} {b : (E n) → E n} {u : (E n) → ℝ}
    (hell : ∀ x ∈ U, ∀ ξ : E n, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ B) (huc : ContinuousOn u (closure U))
    (hu : ContDiffOn ℝ 2 u U) (hL : ∀ x ∈ U, |linOp a b u x| ≤ F)
    (hM : ∀ x ∈ frontier U, |u x| ≤ M) :
    ∀ x ∈ closure U, |u x| ≤ M + F / θ * Real.exp (2 * (|B| / θ + 1) * R) := by
  intro x hx
  have h1 := le_of_linOp_ge hUo hθ hF hUR hell hb huc hu
    (fun y hy => (abs_le.1 (hL y hy)).1) (fun y hy => (abs_le.1 (hM y hy)).2) x hx
  have h2 := le_of_linOp_ge (u := fun y => -u y) (M := M) hUo hθ hF hUR hell hb huc.neg hu.neg
    (fun y hy => by
      rw [linOp_neg a b (hu.contDiffAt (hUo.mem_nhds hy))]
      have := (abs_le.1 (hL y hy)).2; linarith)
    (fun y hy => by have := (abs_le.1 (hM y hy)).1; linarith) x hx
  exact abs_le.2 ⟨by linarith, h1⟩

/-- **Uniqueness** for the Dirichlet problem `L u = h` in `U`, `u = φ` on `∂U`. -/
theorem eqOn_of_linOp_eq [NeZero n] {U : Set (E n)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) {θ B : ℝ} (hθ : 0 < θ)
    {a : (E n) → Matrix (Fin n) (Fin n) ℝ} {b : (E n) → E n} {u v : (E n) → ℝ}
    (hell : ∀ x ∈ U, ∀ ξ : E n, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ B) (huc : ContinuousOn u (closure U))
    (hu : ContDiffOn ℝ 2 u U) (hvc : ContinuousOn v (closure U)) (hv : ContDiffOn ℝ 2 v U)
    (hL : ∀ x ∈ U, linOp a b u x = linOp a b v x) (hbd : ∀ x ∈ frontier U, u x = v x) :
    Set.EqOn u v (closure U) := by
  intro x hx
  have h1 := le_of_linOp_nonneg (u := fun y => u y - v y) (M := 0) hUo hUb hθ hell hb
    (huc.sub hvc) (hu.sub hv) (fun y hy => by
      rw [linOp_sub a b (hu.contDiffAt (hUo.mem_nhds hy)) (hv.contDiffAt (hUo.mem_nhds hy)),
        hL y hy, sub_self])
    (fun y hy => by simp only [hbd y hy, sub_self, le_refl]) x hx
  have h2 := le_of_linOp_nonneg (u := fun y => v y - u y) (M := 0) hUo hUb hθ hell hb
    (hvc.sub huc) (hv.sub hu) (fun y hy => by
      rw [linOp_sub a b (hv.contDiffAt (hUo.mem_nhds hy)) (hu.contDiffAt (hUo.mem_nhds hy)),
        hL y hy, sub_self])
    (fun y hy => by simp only [hbd y hy, sub_self, le_refl]) x hx
  linarith

end MongeAmpere

end
