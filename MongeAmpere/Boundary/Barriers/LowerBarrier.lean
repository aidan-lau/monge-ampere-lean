/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Geometry.UniformBoundaryGeometry
public import MongeAmpere.Compat.Hessian
public import MongeAmpere.Dirichlet.Smooth.Estimate.Comparison
import MongeAmpere.Dirichlet.Smooth.Domain.ConvexDefiningFunction
import MongeAmpere.Basic.Hessian
import MongeAmpere.Convex.ConvexGeometry

/-!
# Lower barrier and boundary Lipschitz bound

Setting: `Ω` bounded and open, boundary data `φ` continuous on `Ω̄`, `C²` in `Ω` with `D²φ ≥ -M`,
and `u` continuous on `Ω̄`, `C²` in `Ω`, with `det D²u ≤ Λ` in `Ω` and `u = φ` on `∂Ω`.

At a boundary point `z` where `Ω̄` separates quadratically from the tangent plane,
`μ ‖x - z‖² ≤ ⟪x - z, ν⟫` (this is `UniformBoundaryGeometry.separation`, i.e. `Ω` lies in the
ball of radius `1/(2μ)` tangent to `∂Ω` at `z`), the function
`b = φ + A (μ ‖x - z‖² - ⟪x - z, ν⟫)`, `A = (M + Λ + 1) / (2μ)`, has `D²b ≥ (Λ + 1) Id`, so
`det D²b > Λ ≥ det D²u`, and `b ≤ φ = u` on `∂Ω`. The strict classical comparison of the
`MongeAmpere` library (`le_of_det_hessian_lt_of_frontier_le`, CNS `Comparison.lean`; `u` need
not be convex) gives `b ≤ u` on `Ω̄` (`lowerBarrier_le`). This is the lower barrier `φ + K ρ̃` of
`exists_C1_bound` (CNS `Dirichlet/Smooth/Estimate/GradientBound.lean`), with the global defining
function replaced by the tangent ball at `z`, so that only the uniform convexity of `Ω̄` at `z` is
used (no smoothness of `ρ` beyond what `UniformBoundaryGeometry` records).

Consequences:

* `sub_le_of_lowerBarrier`: `u(z) - u(x) ≤ (L_φ + A) ‖z - x‖` for `z ∈ ∂Ω`, `x ∈ Ω̄`;
* `abs_sub_le_of_lowerBarrier`: if moreover `u` is convex on `Ω̄`, `|u(y) - u(x)| ≤ L ‖y - x‖`
  on `Ω̄` with `L = L_φ + A` (convexity along the ray from `x` through `y` to `∂Ω`; this
  replaces MA's `exists_frontier_norm_gradient_ge`, which needs `u` differentiable on `∂Ω`);
* `supporting_of_lowerBarrier`: if `φ(y) ≥ φ(z) + ⟪g, y - z⟫ - M/2 ‖y - z‖²` on `Ω̄`, then
  `u(z) + ⟪g - A ν, y - z⟫ ≤ u(y)` on `Ω̄`: a supporting plane of `u` at `z` with slope bounded
  by `‖g‖ + A ‖ν‖` (the slope bound needed for Savin's (3.3));
* (in `Boundary/Barriers/UniformBarrierConstants.lean`) `IsUniformlyConvexDomain.exists_lipschitz`:
  the bound with `L` depending only on `Ω, M, L_φ, Λ` (through `UniformBoundaryGeometry`), uniform
  in `u`.

Source: the standard boundary barrier argument for the `C¹` estimate, as in MA's
`exists_C1_bound` (CNS `Dirichlet/Smooth/Estimate/GradientBound.lean`), from which it is adapted.
-/

public section

open Set Metric
open scoped NNReal RealInnerProductSpace Gradient

namespace MongeAmpere.BoundaryGeometry

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- The quadratic part of the lower barrier at `z`, in the normal form of
`MongeAmpere.hessian_quadratic`. -/
theorem barrierQuad_eq (A μ : ℝ) (z ν x : E d) :
    A * (μ * ‖x - z‖ ^ 2 - ⟪x - z, ν⟫) =
      (2 * A * μ) / 2 * ‖x - z‖ ^ 2 + ⟪-(A • ν), x⟫ + A * ⟪z, ν⟫ := by
  rw [inner_sub_left, inner_neg_left, real_inner_smul_left, real_inner_comm ν x]
  ring

/-- **Lower barrier.** Let `Ω` be bounded and open, `φ` continuous on `Ω̄` and `C²` in `Ω` with
`D²φ ≥ -M`, `u` continuous on `Ω̄` and `C²` in `Ω` with `det D²u ≤ Λ` in `Ω` and `u = φ` on
`∂Ω`. If `μ ‖x - z‖² ≤ ⟪x - z, ν⟫` on `∂Ω`, then
`φ + A (μ ‖· - z‖² - ⟪· - z, ν⟫) ≤ u` on `Ω̄`, `A = (M + Λ + 1) / (2μ)`. -/
theorem lowerBarrier_le (hd : 1 ≤ d) {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {φ u : (E d) → ℝ} {M Λ μ : ℝ} (hM : 0 ≤ M) (hΛ : 0 ≤ Λ)
    (hμ : 0 < μ) (hφc : ContinuousOn φ (closure Ω)) (hφ2 : ContDiffOn ℝ 2 φ Ω)
    (hφH : ∀ x ∈ Ω, ∀ v : E d, -M * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ φ) x v v)
    (huc : ContinuousOn u (closure Ω)) (hu2 : ContDiffOn ℝ 2 u Ω)
    (hudet : ∀ x ∈ Ω, (hessianMatrix u x).det ≤ Λ) (hbd : ∀ x ∈ frontier Ω, u x = φ x)
    {z ν : E d} (hsep : ∀ x ∈ frontier Ω, μ * ‖x - z‖ ^ 2 ≤ ⟪x - z, ν⟫) :
    ∀ x ∈ closure Ω,
      φ x + (M + Λ + 1) / (2 * μ) * (μ * ‖x - z‖ ^ 2 - ⟪x - z, ν⟫) ≤ u x := by
  set A := (M + Λ + 1) / (2 * μ) with hA
  have hA0 : 0 ≤ A := by positivity
  have hk : 2 * A * μ = M + Λ + 1 := by rw [hA]; field_simp
  set q : (E d) → ℝ := fun x => (2 * A * μ) / 2 * ‖x - z‖ ^ 2 + ⟪-(A • ν), x⟫ + A * ⟪z, ν⟫
    with hq
  set b : (E d) → ℝ := fun x => φ x + q x with hb
  have hbeq : ∀ x, b x = φ x + A * (μ * ‖x - z‖ ^ 2 - ⟪x - z, ν⟫) := fun x => by
    simp only [hb, hq, barrierQuad_eq]
  have hqC : ContDiff ℝ 2 q := MongeAmpere.contDiff_quadratic _ _ _ _
  have hbH : ∀ x ∈ Ω, ∀ v : E d, (Λ + 1) * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ b) x v, v⟫ := by
    intro x hx v
    have hφx : ContDiffAt ℝ 2 φ x := hφ2.contDiffAt (hΩo.mem_nhds hx)
    have hqH : MongeAmpere.hessian q x =
        (2 * A * μ) • ContinuousLinearMap.id ℝ (E d) :=
      MongeAmpere.hessian_quadratic _ _ _ _ _
    have h1 : fderiv ℝ (∇ b) x =
        MongeAmpere.hessian φ x + (2 * A * μ) • ContinuousLinearMap.id ℝ (E d) := by
      rw [← hqH]
      exact MongeAmpere.hessian_add_of_contDiffAt hφx hqC.contDiffAt
    rw [h1, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, MongeAmpere.hessian_def,
      Compat.inner_fderiv_gradient_apply hφx, hk]
    nlinarith [hφH x hx v]
  have hbC2 : ContDiffOn ℝ 2 b Ω := hφ2.add hqC.contDiffOn
  have hbc : ContinuousOn b (closure Ω) := hφc.add hqC.continuous.continuousOn
  have key := MongeAmpere.le_of_det_hessian_lt_of_frontier_le hΩo hΩb hbc hbC2
    (fun x hx v => le_trans (by positivity) (hbH x hx v)) huc hu2 (fun x hx => ?_)
    (fun x hx => ?_)
  · intro x hx
    rw [← hbeq]
    exact key x hx
  · have hbx : ContDiffAt ℝ 2 b x := hbC2.contDiffAt (hΩo.mem_nhds hx)
    rw [Compat.det_fderiv_gradient_eq_det_hessianMatrix hΩo hu2 hx]
    have h1 : Λ + 1 ≤ (Λ + 1) ^ d := le_self_pow₀ (by linarith) (by omega)
    have h2 := MongeAmpere.pow_le_det_of_inner_ge
      (MongeAmpere.hessian_inner_symm hbx) (by linarith) (hbH x hx)
    linarith [hudet x hx]
  · rw [hbeq, hbd x hx]
    have := hsep x hx
    have : A * (μ * ‖x - z‖ ^ 2 - ⟪x - z, ν⟫) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hA0 (by linarith)
    linarith

/-- The lower barrier in Lipschitz form: `φ(x) - A ‖x - z‖ ≤ u(x)` on `Ω̄` when `‖ν‖ ≤ 1`,
`A = (M + Λ + 1) / (2μ)`. -/
theorem le_of_lowerBarrier (hd : 1 ≤ d) {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {φ u : (E d) → ℝ} {M Λ μ : ℝ} (hM : 0 ≤ M) (hΛ : 0 ≤ Λ)
    (hμ : 0 < μ) (hφc : ContinuousOn φ (closure Ω)) (hφ2 : ContDiffOn ℝ 2 φ Ω)
    (hφH : ∀ x ∈ Ω, ∀ v : E d, -M * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ φ) x v v)
    (huc : ContinuousOn u (closure Ω)) (hu2 : ContDiffOn ℝ 2 u Ω)
    (hudet : ∀ x ∈ Ω, (hessianMatrix u x).det ≤ Λ) (hbd : ∀ x ∈ frontier Ω, u x = φ x)
    {z ν : E d} (hν : ‖ν‖ ≤ 1) (hsep : ∀ x ∈ frontier Ω, μ * ‖x - z‖ ^ 2 ≤ ⟪x - z, ν⟫) :
    ∀ x ∈ closure Ω, φ x - (M + Λ + 1) / (2 * μ) * ‖x - z‖ ≤ u x := by
  intro x hx
  have h1 := lowerBarrier_le hd hΩo hΩb hM hΛ hμ hφc hφ2 hφH huc hu2 hudet hbd hsep x hx
  have h2 : ⟪x - z, ν⟫ ≤ ‖x - z‖ :=
    (real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hν)
  have hA0 : 0 ≤ (M + Λ + 1) / (2 * μ) := by positivity
  have h3 : -‖x - z‖ ≤ μ * ‖x - z‖ ^ 2 - ⟪x - z, ν⟫ := by
    have : 0 ≤ μ * ‖x - z‖ ^ 2 := by positivity
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 hA0
  linarith

/-- **Growth from the boundary.** Under the hypotheses of `lowerBarrier_le` at every boundary
point (unit normals `ν z`, uniform `μ`), with `φ` `L_φ`-Lipschitz on `Ω̄`:
`u(z) - u(x) ≤ (L_φ + A) ‖z - x‖` for `z ∈ ∂Ω`, `x ∈ Ω̄`. -/
theorem sub_le_of_lowerBarrier (hd : 1 ≤ d) {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {φ u : (E d) → ℝ} {M Λ μ Lφ : ℝ} (hM : 0 ≤ M) (hΛ : 0 ≤ Λ)
    (hμ : 0 < μ) (hφc : ContinuousOn φ (closure Ω)) (hφ2 : ContDiffOn ℝ 2 φ Ω)
    (hφH : ∀ x ∈ Ω, ∀ v : E d, -M * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ φ) x v v)
    (hφL : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |φ y - φ x| ≤ Lφ * ‖y - x‖)
    (huc : ContinuousOn u (closure Ω)) (hu2 : ContDiffOn ℝ 2 u Ω)
    (hudet : ∀ x ∈ Ω, (hessianMatrix u x).det ≤ Λ) (hbd : ∀ x ∈ frontier Ω, u x = φ x)
    {ν : (E d) → E d} (hν : ∀ z ∈ frontier Ω, ‖ν z‖ ≤ 1)
    (hsep : ∀ z ∈ frontier Ω, ∀ x ∈ frontier Ω, μ * ‖x - z‖ ^ 2 ≤ ⟪x - z, ν z⟫) :
    ∀ z ∈ frontier Ω, ∀ x ∈ closure Ω,
      u z - u x ≤ (Lφ + (M + Λ + 1) / (2 * μ)) * ‖z - x‖ := by
  intro z hz x hx
  have h1 := le_of_lowerBarrier hd hΩo hΩb hM hΛ hμ hφc hφ2 hφH huc hu2 hudet hbd (hν z hz)
    (hsep z hz) x hx
  have h2 := hφL x hx z (frontier_subset_closure hz)
  rw [norm_sub_rev x z] at h1
  rw [hbd z hz]
  linarith [le_abs_self (φ z - φ x)]

/-- A function convex on a compact set `K` with `u(z) - u(x) ≤ L ‖z - x‖` for `z ∈ ∂K`,
`x ∈ K` satisfies `u(y) - u(x) ≤ L ‖y - x‖` on `K`: convexity along the ray from `x` through
`y`, which leaves `K` at a point of `∂K` beyond `y`. -/
theorem sub_le_of_convexOn_of_frontier {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set F} (hK : IsCompact K) {u : F → ℝ} (hu : ConvexOn ℝ K u) {L : ℝ}
    (hbd : ∀ z ∈ frontier K, ∀ x ∈ K, u z - u x ≤ L * ‖z - x‖) :
    ∀ x ∈ K, ∀ y ∈ K, u y - u x ≤ L * ‖y - x‖ := by
  intro x hx y hy
  rcases eq_or_ne (y - x) 0 with h0 | h0
  · rw [sub_eq_zero.1 h0, sub_self, sub_self, norm_zero, mul_zero]
  obtain ⟨s, hs, hzf⟩ := MongeAmpere.exists_nonneg_add_smul_mem_frontier hK hy h0
  set z := y + s • (y - x) with hzdef
  have hzK : z ∈ K := hK.isClosed.frontier_subset hzf
  have hs1 : 0 < 1 + s := by linarith
  set b := (1 + s)⁻¹ with hbdef
  have hb0 : 0 ≤ b := inv_nonneg.2 hs1.le
  have hb1 : b * (1 + s) = 1 := inv_mul_cancel₀ hs1.ne'
  have hb1' : 0 ≤ 1 - b := by
    have : b ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have hc : (1 - b) • x + b • z = y := by
    have e : (1 - b) • x + b • z - y = (b * (1 + s) - 1) • (y - x) := by
      rw [hzdef]; module
    rw [hb1, sub_self, zero_smul, sub_eq_zero] at e
    exact e
  have hconv := hu.2 hx hzK hb1' hb0 (by ring)
  rw [hc, smul_eq_mul, smul_eq_mul] at hconv
  have hzx : z - x = (1 + s) • (y - x) := by rw [hzdef]; module
  have hnorm : ‖z - x‖ = (1 + s) * ‖y - x‖ := by
    rw [hzx, norm_smul, Real.norm_of_nonneg hs1.le]
  have h1 := mul_le_mul_of_nonneg_left (hbd z hzf x hx) hb0
  have h2 : b * (L * ‖z - x‖) = L * ‖y - x‖ := by
    rw [hnorm, ← mul_assoc, mul_comm b, mul_assoc, ← mul_assoc b, hb1, one_mul]
  have h3 : (1 - b) * u x + b * u z - u x = b * (u z - u x) := by ring
  linarith

/-- **Boundary Lipschitz bound** ([S] §3, `#lipschitz`). Under the hypotheses of
`sub_le_of_lowerBarrier` and `u` convex on `Ω̄`: `|u(y) - u(x)| ≤ (L_φ + A) ‖y - x‖` on `Ω̄`,
`A = (M + Λ + 1) / (2μ)`. -/
theorem abs_sub_le_of_lowerBarrier (hd : 1 ≤ d) {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {φ u : (E d) → ℝ} {M Λ μ Lφ : ℝ} (hM : 0 ≤ M) (hΛ : 0 ≤ Λ)
    (hμ : 0 < μ) (hφc : ContinuousOn φ (closure Ω)) (hφ2 : ContDiffOn ℝ 2 φ Ω)
    (hφH : ∀ x ∈ Ω, ∀ v : E d, -M * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ φ) x v v)
    (hφL : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |φ y - φ x| ≤ Lφ * ‖y - x‖)
    (hucv : ConvexOn ℝ (closure Ω) u) (huc : ContinuousOn u (closure Ω))
    (hu2 : ContDiffOn ℝ 2 u Ω) (hudet : ∀ x ∈ Ω, (hessianMatrix u x).det ≤ Λ)
    (hbd : ∀ x ∈ frontier Ω, u x = φ x) {ν : (E d) → E d}
    (hν : ∀ z ∈ frontier Ω, ‖ν z‖ ≤ 1)
    (hsep : ∀ z ∈ frontier Ω, ∀ x ∈ frontier Ω, μ * ‖x - z‖ ^ 2 ≤ ⟪x - z, ν z⟫) :
    ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |u y - u x| ≤ (Lφ + (M + Λ + 1) / (2 * μ)) * ‖y - x‖ := by
  have hfr := sub_le_of_lowerBarrier hd hΩo hΩb hM hΛ hμ hφc hφ2 hφH hφL huc hu2 hudet hbd hν
    hsep
  have key := sub_le_of_convexOn_of_frontier hΩb.isCompact_closure hucv
    (fun z hz x hx => hfr z (frontier_closure_subset hz) x hx)
  intro x hx y hy
  rw [abs_le]
  constructor
  · have := key y hy x hx
    rw [norm_sub_rev] at this
    linarith
  · exact key x hx y hy

/-- **Supporting plane at a boundary point** (slope bound for [S] (3.3)). Under the hypotheses
of `lowerBarrier_le` at `z ∈ ∂Ω`, if `φ` lies above its tangent paraboloid at `z`,
`φ(z) + ⟪g, y - z⟫ - M/2 ‖y - z‖² ≤ φ(y)` on `Ω̄`, then `u(z) + ⟪g - A ν, y - z⟫ ≤ u(y)` on
`Ω̄`, `A = (M + Λ + 1) / (2μ)`. -/
theorem supporting_of_lowerBarrier (hd : 1 ≤ d) {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {φ u : (E d) → ℝ} {M Λ μ : ℝ} (hM : 0 ≤ M) (hΛ : 0 ≤ Λ)
    (hμ : 0 < μ) (hφc : ContinuousOn φ (closure Ω)) (hφ2 : ContDiffOn ℝ 2 φ Ω)
    (hφH : ∀ x ∈ Ω, ∀ v : E d, -M * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ φ) x v v)
    (huc : ContinuousOn u (closure Ω)) (hu2 : ContDiffOn ℝ 2 u Ω)
    (hudet : ∀ x ∈ Ω, (hessianMatrix u x).det ≤ Λ) (hbd : ∀ x ∈ frontier Ω, u x = φ x)
    {z ν : E d} (hz : z ∈ frontier Ω) (hsep : ∀ x ∈ frontier Ω, μ * ‖x - z‖ ^ 2 ≤ ⟪x - z, ν⟫)
    {g : E d} (hg : ∀ y ∈ closure Ω, φ z + ⟪g, y - z⟫ - M / 2 * ‖y - z‖ ^ 2 ≤ φ y) :
    ∀ y ∈ closure Ω, u z + ⟪g - ((M + Λ + 1) / (2 * μ)) • ν, y - z⟫ ≤ u y := by
  intro y hy
  have h1 := lowerBarrier_le hd hΩo hΩb hM hΛ hμ hφc hφ2 hφH huc hu2 hudet hbd hsep y hy
  have h2 := hg y hy
  set A := (M + Λ + 1) / (2 * μ) with hA
  have hAμ : A * μ = (M + Λ + 1) / 2 := by rw [hA]; field_simp
  have h3 : 0 ≤ (A * μ - M / 2) * ‖y - z‖ ^ 2 := by
    rw [hAμ]; have : 0 ≤ (Λ + 1) / 2 := by positivity
    nlinarith [sq_nonneg ‖y - z‖]
  rw [inner_sub_left, real_inner_smul_left, hbd z hz]
  rw [real_inner_comm ν (y - z)] at h1
  nlinarith

end MongeAmpere.BoundaryGeometry

end
