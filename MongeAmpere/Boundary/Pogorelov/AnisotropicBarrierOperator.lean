/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Basic.Hessian
public import Mathlib.Analysis.InnerProductSpace.PiL2
import MongeAmpere.Pogorelov.Eigenbasis
import MongeAmpere.Dirichlet.Smooth.Estimate.LinearizedOperatorField
import MongeAmpere.Dirichlet.Smooth.Domain.ConvexDefiningFunction
import MongeAmpere.Viscosity.VariableDensity
import MongeAmpere.Viscosity.ClassicalSolution
import MongeAmpere.Convex.ClosureConvexEnvelope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# The linearized operator on anisotropic quadratics ([S] Prop. 6.1)

Savin's barriers in [S] Prop. 6.1 (O. Savin, JAMS 2013, arXiv 1101.5436, §6, Steps 1–2) have
Hessian `ε I + A ν ⊗ ν` with `A ≫ ε^{1-n}`: small in the tangential directions and large in the
normal direction `ν`. Savin uses `det D²w > 1` (Step 1) and `L P ≥ n (det D²P)^{1/n}` (Step 2,
`L = u^{ij} ∂_{ij}` the linearized operator of `det D²u = 1`). We use one elementary inequality
instead of the matrix AM–GM inequality:

* `lt_mul_sum_inv_add`: if `λᵢ > 0`, `∏ λᵢ = 1`, `∑ cᵢ² = 1`, then
  `Γ < ε ∑ λᵢ⁻¹ + A ∑ λᵢ⁻¹ cᵢ²` once `A ≥ 2Γ((Γ/ε)^{n-1} + 1)` (Cauchy–Schwarz
  `1 ≤ (∑ λᵢcᵢ²)(∑ λᵢ⁻¹cᵢ²)`, and `∑ λᵢ⁻¹ ≥ (max λ)^{1/(n-1)}`).

In the eigenbasis `bᵢ` of `D²u(x)` (eigenvalues `λᵢ`, `cᵢ = ⟪bᵢ, ν⟫`), `L q = ∑ λᵢ⁻¹ D²q[bᵢ, bᵢ]`,
so the inequality says `L q > Γ` for `D²q = ε I + A ν ⊗ ν`.

Main results:

* `exists_eigen_of_det_eq_one`: the eigenbasis of a positive semidefinite Hessian with
  determinant `1` (library `exists_eigenbasis`, `eigenvalues_pos`);
* `inner_hessian_nonneg_of_convexOn`: convex `C²` functions have positive semidefinite Hessian;
* `inner_hessian_aniso`: `D²q[v, v] = k |v|² + 2A ⟪ν, v⟫²` for
  `q = k/2 |y - x₁|² + ⟪p, y⟫ + a + A (⟪ν, y⟫ + c)²`;
* `le_of_frontier_le_aniso`: the comparison `w ≤ u` in `Ω̄` for `det D²u = 1` and
  `D²w = ε I + A ν ⊗ ν` with `A` large, if `w ≤ u` on `∂Ω` (replaces `det D²w > 1` in Step 1).
-/

public section

open Set Filter Topology Finset
open scoped InnerProductSpace

namespace MongeAmpere.HalfDomainPogorelov

open MongeAmpere ContinuousLinearMap

/-- **The anisotropic eigenvalue inequality.** For `λᵢ > 0` with `∏ λᵢ = 1` and `∑ cᵢ² = 1`,
`Γ < ε ∑ λᵢ⁻¹ + A ∑ λᵢ⁻¹ cᵢ²` as soon as `A ≥ 2Γ((Γ/ε)^{n-1} + 1)`. -/
theorem lt_mul_sum_inv_add {n : ℕ} {lam c : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    (hprod : ∏ i, lam i = 1) (hc : ∑ i, c i ^ 2 = 1) {ε Γ A : ℝ} (hε : 0 < ε) (hΓ : 0 < Γ)
    (hA : 2 * Γ * ((Γ / ε) ^ (n - 1) + 1) ≤ A) :
    Γ < ε * ∑ i, (lam i)⁻¹ + A * ∑ i, (lam i)⁻¹ * c i ^ 2 := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hc
    · exact h
  set h := ∑ i, lam i * c i ^ 2 with hh
  set s := ∑ i, (lam i)⁻¹ * c i ^ 2 with hs
  set S := ∑ i, (lam i)⁻¹ with hS
  have hS0 : 0 ≤ S := sum_nonneg fun i _ => (inv_pos.2 (hlam i)).le
  have hs0 : 0 ≤ s := sum_nonneg fun i _ => mul_nonneg (inv_pos.2 (hlam i)).le (sq_nonneg _)
  have hcs : 1 ≤ h * s := by
    have key := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (lam i) * c i)
      (fun i => c i / Real.sqrt (lam i))
    have e1 : ∀ i, Real.sqrt (lam i) * c i * (c i / Real.sqrt (lam i)) = c i ^ 2 := by
      intro i
      have := Real.sqrt_pos.2 (hlam i)
      field_simp
    have e2 : ∀ i, (Real.sqrt (lam i) * c i) ^ 2 = lam i * c i ^ 2 := by
      intro i; rw [mul_pow, Real.sq_sqrt (hlam i).le]
    have e3 : ∀ i, (c i / Real.sqrt (lam i)) ^ 2 = (lam i)⁻¹ * c i ^ 2 := by
      intro i; rw [div_pow, Real.sq_sqrt (hlam i).le]; ring
    simp only [e1, e2, e3, hc, one_pow] at key
    exact key
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hεS : 0 ≤ ε * S := mul_nonneg hε.le hS0
  have hAs : 0 ≤ A * s := mul_nonneg hA0.le hs0
  by_cases hcase : h ≤ A / (2 * Γ)
  · have h1 : 2 * Γ * h ≤ A := by
      rw [le_div_iff₀ (by positivity)] at hcase; linarith
    have h2 : 2 * Γ ≤ A * s := by
      have := mul_le_mul_of_nonneg_right h1 hs0
      nlinarith
    linarith
  · push Not at hcase
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ lam ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ lam ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hm := hlam i₀
    have hhj : h ≤ lam j := by
      calc h ≤ ∑ i, lam j * c i ^ 2 :=
            sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hj i (mem_univ _)) (sq_nonneg _)
        _ = lam j := by rw [← Finset.mul_sum, hc, mul_one]
    have hprod' : lam j * lam i₀ ^ (n - 1) ≤ 1 := by
      rw [← hprod, ← Finset.mul_prod_erase Finset.univ lam (Finset.mem_univ j)]
      refine mul_le_mul_of_nonneg_left ?_ (hlam j).le
      have hcard : (Finset.univ.erase j).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      rw [← hcard, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => hm.le) fun i _ => hi₀ i (mem_univ _)
    have hmj : lam j ≤ (lam i₀)⁻¹ ^ (n - 1) := by
      rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos hm _)]
      exact hprod'
    have h0 : (Γ / ε) ^ (n - 1) + 1 ≤ A / (2 * Γ) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h1 : (Γ / ε) ^ (n - 1) < (lam i₀)⁻¹ ^ (n - 1) := by linarith
    have h2 : Γ / ε < (lam i₀)⁻¹ := lt_of_pow_lt_pow_left₀ (n - 1) (inv_nonneg.2 hm.le) h1
    have h3 : (lam i₀)⁻¹ ≤ S :=
      Finset.single_le_sum (f := fun i => (lam i)⁻¹) (fun i _ => (inv_pos.2 (hlam i)).le)
        (mem_univ i₀)
    have h4 : Γ < ε * S := by
      rw [div_lt_iff₀ hε] at h2
      nlinarith
    linarith

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The eigenbasis of a positive semidefinite Hessian with determinant `1`: all eigenvalues are
positive and their product is `1`. -/
theorem exists_eigen_of_det_eq_one {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x)
    (hpsd : ∀ v, 0 ≤ ⟪hessian u x v, v⟫_ℝ) (hdet : (hessian u x).det = 1) :
    ∃ (b : OrthonormalBasis (Fin n) ℝ E) (lam : Fin n → ℝ), (∀ i, 0 < lam i) ∧
      ∏ i, lam i = 1 ∧ ∀ i, hessian u x (b i) = lam i • b i := by
  obtain ⟨b, lam, -, hb, hdetp⟩ := exists_eigenbasis finrank_euclideanSpace_fin
    (hessian_inner_symm hu)
  have hp : ∏ i, lam i = 1 := by rw [← hdetp, hdet]
  exact ⟨b, lam, eigenvalues_pos hb hpsd hp, hp, hb⟩

/-- `∑ ⟪bᵢ, ν⟫² = 1` for an orthonormal basis and a unit vector. -/
theorem sum_inner_sq_eq_one (b : OrthonormalBasis (Fin n) ℝ E) {ν : E} (hν : ‖ν‖ = 1) :
    ∑ i, ⟪b i, ν⟫_ℝ ^ 2 = 1 := by
  rw [← norm_sq_eq_sum_inner_sq (b := b) ν, hν, one_pow]

/-- A convex function that is `C²` at an interior point has a positive semidefinite Hessian
there. -/
theorem inner_hessian_nonneg_of_convexOn {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hc : ConvexOn ℝ Ω u) {x : E} (hx : x ∈ Ω) (hu : ContDiffAt ℝ 2 u x) (v : E) :
    0 ≤ ⟪hessian u x v, v⟫_ℝ := by
  set ℓ : E → ℝ := fun y => ⟪gradient u x, y⟫_ℝ + (u x - ⟪gradient u x, x⟫_ℝ) with hℓ
  have hsupp := isSupportingAt_gradient_of_convexOn hc hx (hu.differentiableAt (by simp))
  have hmin : IsLocalMin (u - ℓ) x := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    have := hsupp y hy
    simp only [Pi.sub_apply, hℓ, inner_sub_right] at this ⊢
    linarith
  have hℓc : ContDiffAt ℝ 2 ℓ x :=
    ((contDiff_const.inner ℝ contDiff_id).add contDiff_const).contDiffAt
  have h := inner_hessian_nonneg_of_isLocalMin (g := u - ℓ) (hu.sub hℓc) hmin v
  rwa [hessian_sub hu hℓc, hessian_affine, sub_zero] at h

/-- The Hessian form of `y ↦ (⟪ν, y⟫ + c)²`. -/
theorem inner_hessian_sq_inner_add (ν : E) (c : ℝ) (x v : E) :
    ⟪hessian (fun y => (⟪ν, y⟫_ℝ + c) ^ 2) x v, v⟫_ℝ = 2 * ⟪ν, v⟫_ℝ ^ 2 := by
  have hd : ∀ y, HasFDerivAt (fun y : E => (⟪ν, y⟫_ℝ + c) ^ 2)
      ((2 * (⟪ν, y⟫_ℝ + c)) • innerSL ℝ ν) y := by
    intro y
    have h1 : HasFDerivAt (fun y : E => ⟪ν, y⟫_ℝ + c) (innerSL ℝ ν) y :=
      (innerSL ℝ ν).hasFDerivAt.add_const c
    have h2 := h1.mul h1
    convert h2 using 1
    · funext z; simp only [Pi.mul_apply]; ring
    · ext w
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, add_apply]
      ring
  have hfd : fderiv ℝ (fun y : E => (⟪ν, y⟫_ℝ + c) ^ 2) =
      fun y => (2 * (⟪ν, y⟫_ℝ + c)) • innerSL ℝ ν := funext fun y => (hd y).fderiv
  have hdd : HasFDerivAt (fun y : E => (2 * (⟪ν, y⟫_ℝ + c)) • innerSL ℝ ν)
      (((2 : ℝ) • innerSL ℝ ν).smulRight (innerSL ℝ ν)) x := by
    have h1 : HasFDerivAt (fun y : E => 2 * (⟪ν, y⟫_ℝ + c)) ((2 : ℝ) • innerSL ℝ ν) x := by
      have := ((innerSL ℝ ν).hasFDerivAt (x := x)).add_const c
      convert this.const_mul 2 using 1
      · funext z; simp
    exact h1.smul_const (innerSL ℝ ν)
  rw [hessian_inner, hfd, hdd.fderiv]
  simp
  ring

/-- **The anisotropic quadratic.** `D²q[v, v] = k |v|² + 2A ⟪ν, v⟫²` for
`q y = k/2 |y - x₁|² + ⟪p, y⟫ + a + A (⟪ν, y⟫ + c)²`. -/
theorem inner_hessian_aniso (k a A c : ℝ) (p x₁ ν x v : E) :
    ⟪hessian (fun y => (k / 2 * ‖y - x₁‖ ^ 2 + ⟪p, y⟫_ℝ + a) +
        A * (⟪ν, y⟫_ℝ + c) ^ 2) x v, v⟫_ℝ = k * ‖v‖ ^ 2 + 2 * A * ⟪ν, v⟫_ℝ ^ 2 := by
  have hq : ContDiffAt ℝ 2 (fun y : E => (⟪ν, y⟫_ℝ + c) ^ 2) x :=
    (((contDiff_const.inner ℝ contDiff_id).add contDiff_const).pow 2).contDiffAt
  have hq' : ContDiffAt ℝ 2 (fun y : E => A * (⟪ν, y⟫_ℝ + c) ^ 2 + 0) x :=
    (contDiffAt_const.mul hq).add contDiffAt_const
  have h1 := hessian_add_of_contDiffAt (u := fun y : E => k / 2 * ‖y - x₁‖ ^ 2 + ⟪p, y⟫_ℝ + a)
    (φ := fun y : E => A * (⟪ν, y⟫_ℝ + c) ^ 2 + 0) (x := x)
    (contDiff_quadratic k a p x₁).contDiffAt hq'
  simp only [add_zero] at h1
  rw [h1, hessian_quadratic]
  have h2 := hessian_const_mul_add hq A 0
  simp only [add_zero] at h2
  rw [h2]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.id_apply, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, inner_hessian_sq_inner_add]
  ring

/-- **Comparison with an anisotropic barrier** (replaces `det D²w > 1` in [S] Prop. 6.1,
Step 1). Let `U` be bounded and open, `u` continuous on `Ū`, `C²`, convex with
`det D²u = 1` in `U`, and `w` a `C²` function with `D²w[v, v] = ε |v|² + A ⟪ν, v⟫²` (`|ν| = 1`)
where `A ≥ 2n((n/ε)^{n-1} + 1)`. If `w ≤ u` on `∂U`, then `w ≤ u` on `Ū`. -/
theorem le_of_frontier_le_aniso {U : Set E} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {u w : E → ℝ} (huc : ContinuousOn u (closure U)) (hu : ContDiffOn ℝ 2 u U)
    (hconv : ConvexOn ℝ U u) (hdet : ∀ x ∈ U, (hessian u x).det = 1) (hw : ContDiff ℝ 2 w)
    {ε A : ℝ} {ν : E} (hν : ‖ν‖ = 1) (hε : 0 < ε)
    (hA : 2 * (n : ℝ) * (((n : ℝ) / ε) ^ (n - 1) + 1) ≤ A)
    (hwH : ∀ x v, ⟪hessian w x v, v⟫_ℝ = ε * ‖v‖ ^ 2 + A * ⟪ν, v⟫_ℝ ^ 2)
    (hbd : ∀ x ∈ frontier U, w x ≤ u x) : ∀ x ∈ closure U, w x ≤ u x := by
  have hψ := nonneg_of_frontier_nonneg (ψ := u - w) hUo hUb (huc.sub hw.continuous.continuousOn)
    (fun x hx => (hu.contDiffAt (hUo.mem_nhds hx)).sub hw.contDiffAt) ?_
    (fun x hx => by simp only [Pi.sub_apply]; linarith [hbd x hx])
  · intro x hx
    have := hψ x hx
    simp only [Pi.sub_apply] at this
    linarith
  intro x hx
  have hux : ContDiffAt ℝ 2 u x := hu.contDiffAt (hUo.mem_nhds hx)
  obtain ⟨b, lam, hlam, hprod, hb⟩ := exists_eigen_of_det_eq_one hux
    (inner_hessian_nonneg_of_convexOn hUo hconv hx hux) (hdet x hx)
  refine ⟨fun i => b i, fun i => (lam i)⁻¹, fun i => (inv_pos.2 (hlam i)).le, ?_⟩
  have hn : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      have : ‖ν‖ = 0 := by
        rw [Subsingleton.elim ν 0, norm_zero]
      rw [this] at hν; exact absurd hν zero_ne_one
    · exact_mod_cast h
  have hc := sum_inner_sq_eq_one b hν
  have key := lt_mul_sum_inv_add hlam hprod hc hε hn hA
  have hterm : ∀ i, (lam i)⁻¹ * ⟪hessian (u - w) x (b i), b i⟫_ℝ =
      1 - (ε * (lam i)⁻¹ + A * ((lam i)⁻¹ * ⟪b i, ν⟫_ℝ ^ 2)) := by
    intro i
    rw [hessian_sub hux hw.contDiffAt, sub_apply, inner_sub_left,
      inner_apply_eigen hb i, hwH, b.norm_eq_one i, real_inner_comm]
    have := (hlam i).ne'
    field_simp
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  linarith

end MongeAmpere.HalfDomainPogorelov

end
