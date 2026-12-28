/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Defs.IsMongeAmpereMeasure
public import MongeAmpere.Defs.HessianMatrix
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.PosDef

/-!
# The Monge–Ampère measure of a convex `C²` function

If `Ω ⊆ ℝ^d` is open and convex and `u` is convex and
`C²` on `Ω`, then

* (i) for every Borel `A ⊆ Ω` the set `∂u(A)` is Lebesgue measurable and
  `|∂u(A)| = ∫_A det D²u`, with `det D²u ≥ 0` on `Ω`; that is, the Monge–Ampère measure of `u` on
  `Ω` is `det D²u dx` (`isMongeAmpereMeasure_of_contDiffOn`);
* (ii) for `f ≥ 0` continuous on `Ω`, the Monge–Ampère measure of `u` on `Ω` is `f dx` if and
  only if `det D²u = f` pointwise on `Ω` (`isMongeAmpereMeasure_withDensity_iff`).

Proof: on the open convex set `Ω` the subdifferential of `u` at `x` is `{∇u(x)}`, so
`∂u(A) = ∇u(A)`. The Hessian is symmetric and positive semidefinite, so `det D²u ≥ 0`;
`∇u` is injective on `{det D²u > 0}` (a slope attained at two points forces a degenerate Hessian),
so the area formula applies there, while `∇u({det D²u = 0})` is null by Sard's lemma.
-/

public section

open MeasureTheory Set Filter InnerProductSpace
open scoped ENNReal Topology InnerProductSpace Gradient

namespace MongeAmpere

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The real-linear Riesz map `StrongDual ℝ (ℝ^d) → ℝ^d`, `φ ↦ (toDual ℝ _).symm φ`. -/
noncomputable def dualToEuclidean :
    StrongDual ℝ (EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun φ => (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm φ
      map_add' := by intro φ ψ; simp
      map_smul' := by intro c φ; simp }

theorem inner_dualToEuclidean_apply (φ : StrongDual ℝ (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d)) : ⟪dualToEuclidean φ, w⟫_ℝ = φ w := by
  simp [dualToEuclidean, toDual_symm_apply]

/-- The Hessian of `u` at `x` as an endomorphism of `ℝ^d`: `v ↦ ∇(D²u(x) v)`, the derivative of
`∇u` at `x` when `u` is `C²` near `x`. -/
noncomputable def hessianCLM (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  dualToEuclidean.comp (fderiv ℝ (fderiv ℝ u) x)

theorem inner_hessianCLM_apply (x v w : EuclideanSpace ℝ (Fin d)) :
    ⟪hessianCLM u x v, w⟫_ℝ = fderiv ℝ (fderiv ℝ u) x v w := by
  simp [hessianCLM, inner_dualToEuclidean_apply]

theorem gradient_eq_dualToEuclidean (x : EuclideanSpace ℝ (Fin d)) :
    ∇ u x = dualToEuclidean (fderiv ℝ u x) := by
  simp [gradient, dualToEuclidean]

theorem inner_gradient_eq_fderiv (x v : EuclideanSpace ℝ (Fin d)) :
    ⟪∇ u x, v⟫_ℝ = fderiv ℝ u x v := by
  rw [gradient_eq_dualToEuclidean, inner_dualToEuclidean_apply]

/-- If `u` is `C²` at `x`, then `hessianCLM u x` is the derivative of `∇u` at `x`. -/
theorem hasFDerivAt_gradient_of_contDiffAt {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ 2 u x) : HasFDerivAt (∇ u) (hessianCLM u x) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h : ∇ u = fun y => dualToEuclidean (fderiv ℝ u y) := funext gradient_eq_dualToEuclidean
  rw [h]
  exact dualToEuclidean.hasFDerivAt.comp x hd.hasFDerivAt

/-- Derivative of `s ↦ ⟪v, ∇u(x + s v)⟫` at `t`, for `u` `C²` at `x + t v`. -/
theorem hasDerivAt_inner_gradient_line {x v : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hu : ContDiffAt ℝ 2 u (x + t • v)) :
    HasDerivAt (fun s : ℝ => ⟪v, ∇ u (x + s • v)⟫_ℝ) (fderiv ℝ (fderiv ℝ u) (x + t • v) v v) t := by
  have hL : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have h := ((innerSL ℝ v).hasFDerivAt.comp _
    (hasFDerivAt_gradient_of_contDiffAt hu)).comp_hasDerivAt
    t hL
  refine h.congr_deriv ?_
  rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm, inner_hessianCLM_apply]

/-- **First-order convexity.** For `u` convex on `Ω` and differentiable at `x ∈ Ω`, `∇u(x)` is a
subgradient: `u x + ⟪∇u(x), y - x⟫ ≤ u y` for `y ∈ Ω`. -/
theorem add_inner_gradient_le_of_convexOn (hu : ConvexOn ℝ Ω u) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Ω) (hy : y ∈ Ω) (hdiff : DifferentiableAt ℝ u x) :
    u x + ⟪∇ u x, y - x⟫_ℝ ≤ u y := by
  set v := y - x
  have hL : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hφ : HasDerivAt (fun t : ℝ => u (x + t • v)) (fderiv ℝ u x v) 0 := by
    have := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hL (by simp)
    exact this
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.1 hφ).mono_left
    (nhdsWithin_mono _ (fun t (ht : t ∈ Ioi (0 : ℝ)) => ne_of_gt ht))
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t⁻¹ • (u (x + (0 + t) • v) - u (x + (0 : ℝ) • v)) ≤ u y - u x := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have hc := hu.2 hx hy (show (0 : ℝ) ≤ 1 - t by linarith [ht.2]) ht.1.le
      (show 1 - t + t = 1 by ring)
    have hxy : (1 - t) • x + t • y = x + t • v := by
      simp only [v, smul_sub, sub_smul, one_smul]; abel
    rw [hxy] at hc
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    rw [inv_mul_le_iff₀ ht.1]
    simp only [smul_eq_mul] at hc
    nlinarith
  rw [inner_gradient_eq_fderiv]
  have := le_of_tendsto hslope hle
  linarith

/-- At a point of differentiability interior to `Ω`, every subgradient equals the gradient. -/
theorem eq_gradient_of_mem_subdifferential (hΩo : IsOpen Ω) {x p : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Ω) (hdiff : DifferentiableAt ℝ u x) (hp : p ∈ subdifferential Ω u x) :
    p = ∇ u x := by
  have hmin : IsLocalMin (fun y => u y - ⟪p, y - x⟫_ℝ) x := by
    filter_upwards [hΩo.mem_nhds hx] with y hy
    have := hp y hy
    simp only [sub_self, inner_zero_right, sub_zero]
    linarith
  have hd : HasFDerivAt (fun y => u y - ⟪p, y - x⟫_ℝ)
      (fderiv ℝ u x - (innerSL ℝ p).comp (ContinuousLinearMap.id ℝ _)) x :=
    hdiff.hasFDerivAt.sub ((innerSL ℝ p).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x))
  have h0 := hmin.hasFDerivAt_eq_zero hd
  refine ext_inner_right ℝ fun v => ?_
  have := congrArg (fun L => L v) h0
  simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, zero_apply] at this
  rw [inner_gradient_eq_fderiv]
  linarith

/-- On an open set, the subdifferential of a convex function differentiable at `x ∈ Ω` is
`{∇u(x)}`. -/
theorem subdifferential_eq_singleton_gradient (hΩo : IsOpen Ω) (hu : ConvexOn ℝ Ω u)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (hdiff : DifferentiableAt ℝ u x) :
    subdifferential Ω u x = {∇ u x} := by
  ext p
  refine ⟨fun hp => eq_gradient_of_mem_subdifferential hΩo hx hdiff hp, ?_⟩
  rintro rfl y hy
  exact add_inner_gradient_le_of_convexOn hu hx hy hdiff

/-- On an open set, `∂u(A) = ∇u(A)` for a convex function differentiable on `Ω` and `A ⊆ Ω`. -/
theorem subdifferentialImage_eq_image_gradient (hΩo : IsOpen Ω) (hu : ConvexOn ℝ Ω u)
    (hdiff : DifferentiableOn ℝ u Ω) {A : Set (EuclideanSpace ℝ (Fin d))} (hA : A ⊆ Ω) :
    subdifferentialImage Ω u A = ∇ u '' A := by
  ext p
  simp only [subdifferentialImage, mem_iUnion, mem_image, exists_prop]
  refine exists_congr fun x => and_congr_right fun hx => ?_
  rw [subdifferential_eq_singleton_gradient hΩo hu (hA hx)
    (hdiff.differentiableAt (hΩo.mem_nhds (hA hx))), mem_singleton_iff, eq_comm]

/-- Monotonicity of the gradient of a convex function. -/
theorem inner_gradient_sub_nonneg (hu : ConvexOn ℝ Ω u) (hdiff : DifferentiableOn ℝ u Ω)
    (hΩo : IsOpen Ω) {a b : EuclideanSpace ℝ (Fin d)} (ha : a ∈ Ω) (hb : b ∈ Ω) :
    0 ≤ ⟪∇ u b - ∇ u a, b - a⟫_ℝ := by
  have h1 := add_inner_gradient_le_of_convexOn hu ha hb
    (hdiff.differentiableAt (hΩo.mem_nhds ha))
  have h2 := add_inner_gradient_le_of_convexOn hu hb ha
    (hdiff.differentiableAt (hΩo.mem_nhds hb))
  have : ⟪∇ u b, a - b⟫_ℝ = -⟪∇ u b, b - a⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  rw [inner_sub_left]
  linarith

/-- Symmetry of the second derivative of a `C²` function on an open set. -/
theorem fderiv_fderiv_comm_of_contDiffOn (hΩo : IsOpen Ω) (hu2 : ContDiffOn ℝ 2 u Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (v w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ u) x v w = fderiv ℝ (fderiv ℝ u) x w v :=
  (hu2.contDiffAt (hΩo.mem_nhds hx)).isSymmSndFDerivAt (by simp) v w

/-- The second derivative of a convex `C²` function on an open set is positive semidefinite. -/
theorem fderiv_fderiv_apply_self_nonneg (hΩo : IsOpen Ω) (hu : ConvexOn ℝ Ω u)
    (hu2 : ContDiffOn ℝ 2 u Ω) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω)
    (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ fderiv ℝ (fderiv ℝ u) x v v := by
  have hdiff : DifferentiableOn ℝ u Ω := hu2.differentiableOn (by norm_num)
  have hg := hasDerivAt_inner_gradient_line (x := x) (v := v) (t := 0)
    (by simpa using hu2.contDiffAt (hΩo.mem_nhds hx))
  simp only [zero_smul, add_zero] at hg
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.1 hg).mono_left
    (nhdsWithin_mono _ (fun t (ht : t ∈ Ioi (0 : ℝ)) => ne_of_gt ht))
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • v ∈ Ω := by
    have hc : Continuous fun t : ℝ => x + t • v := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds (by simpa using hΩo.mem_nhds hx)
  refine ge_of_tendsto hslope ?_
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with t ht htpos
  have hmono := inner_gradient_sub_nonneg hu hdiff hΩo hx ht
  rw [add_sub_cancel_left, inner_smul_right, inner_sub_left] at hmono
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
  rw [real_inner_comm v, real_inner_comm v] at hmono
  have htpos' : (0 : ℝ) < t := htpos
  exact mul_nonneg (inv_nonneg.2 htpos'.le) (by nlinarith)

/-- The Hessian matrix is the matrix of `hessianCLM` in the standard basis. -/
theorem toMatrix_hessianCLM (hΩo : IsOpen Ω) (hu2 : ContDiffOn ℝ 2 u Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (hessianCLM u x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      hessianMatrix u x := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe]
  have h : (hessianCLM u x (EuclideanSpace.single j 1)) i =
      ⟪EuclideanSpace.single i 1, hessianCLM u x (EuclideanSpace.single j 1)⟫_ℝ := by
    simp [EuclideanSpace.inner_single_left]
  rw [h, real_inner_comm, inner_hessianCLM_apply, fderiv_fderiv_comm_of_contDiffOn hΩo hu2 hx]
  rfl

theorem det_hessianCLM (hΩo : IsOpen Ω) (hu2 : ContDiffOn ℝ 2 u Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    (hessianCLM u x).det = (hessianMatrix u x).det := by
  rw [← toMatrix_hessianCLM hΩo hu2 hx, LinearMap.det_toMatrix]

/-- The Hessian of a convex `C²` function on an open set is a positive operator. -/
theorem isPositive_hessianCLM (hΩo : IsOpen Ω) (hu : ConvexOn ℝ Ω u) (hu2 : ContDiffOn ℝ 2 u Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    (hessianCLM u x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsPositive := by
  refine ⟨fun v w => ?_, fun v => ?_⟩
  · simp only [ContinuousLinearMap.coe_coe]
    rw [inner_hessianCLM_apply, real_inner_comm (hessianCLM u x w) v, inner_hessianCLM_apply,
      fderiv_fderiv_comm_of_contDiffOn hΩo hu2 hx]
  · simp only [ContinuousLinearMap.coe_coe, RCLike.re_to_real]
    rw [inner_hessianCLM_apply]
    exact fderiv_fderiv_apply_self_nonneg hΩo hu hu2 hx v

/-- `det D²u ≥ 0` for a convex `C²` function on an open set. -/
theorem det_hessianMatrix_nonneg (hΩo : IsOpen Ω) (hu : ConvexOn ℝ Ω u)
    (hu2 : ContDiffOn ℝ 2 u Ω) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    0 ≤ (hessianMatrix u x).det := by
  rw [← toMatrix_hessianCLM hΩo hu2 hx]
  exact ((LinearMap.posSemidef_toMatrix_iff _).2 (isPositive_hessianCLM hΩo hu hu2 hx)).det_nonneg

private theorem eq_zero_of_forall_quadratic_nonneg {b c : ℝ} (hc : 0 ≤ c)
    (h : ∀ s : ℝ, 0 ≤ 2 * s * b + s ^ 2 * c) : b = 0 := by
  have hk : 0 < c + 1 := by linarith
  set s := -b / (c + 1) with hs
  have hsk : s * (c + 1) = -b := div_mul_cancel₀ _ hk.ne'
  have hb : b = -(s * (c + 1)) := by linarith
  have h1 := h s
  rw [hb] at h1
  have hs0 : s ^ 2 * (c + 2) ≤ 0 := by nlinarith
  have hs2 : s ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg s]) (sq_nonneg s)
  have : s = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hs2
  rw [hb, this, zero_mul, neg_zero]

/-- **A slope attained twice forces a degenerate Hessian.** If `∇u(x) = ∇u(y)` for `x, y ∈ Ω`
and `det D²u(x) > 0`, then `x = y`. -/
theorem eq_of_gradient_eq_of_det_pos (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hu : ConvexOn ℝ Ω u)
    (hu2 : ContDiffOn ℝ 2 u Ω) {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hxy : ∇ u x = ∇ u y) (hdet : 0 < (hessianMatrix u x).det) : x = y := by
  by_contra hne
  set v := y - x with hv
  have hv0 : v ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hdiff : DifferentiableOn ℝ u Ω := hu2.differentiableOn (by norm_num)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ Ω := fun t ht => by
    have := hΩc hx hy (show (0 : ℝ) ≤ 1 - t by linarith [ht.2]) ht.1 (show 1 - t + t = 1 by ring)
    convert this using 1
    simp only [v, smul_sub, sub_smul, one_smul]
    abel
  set g : ℝ → ℝ := fun s => ⟪v, ∇ u (x + s • v)⟫_ℝ with hg
  have hmono : MonotoneOn g (Icc 0 1) := by
    intro s hs t ht hst
    have h := inner_gradient_sub_nonneg hu hdiff hΩo (hseg s hs) (hseg t ht)
    have : x + t • v - (x + s • v) = (t - s) • v := by rw [sub_smul]; abel
    rw [this, inner_smul_right, inner_sub_left, real_inner_comm v, real_inner_comm v] at h
    simp only [g]
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    · nlinarith
  have hg01 : g 0 = g 1 := by
    simp only [g, zero_smul, add_zero, one_smul, v, add_sub_cancel, hxy]
  have hconst : ∀ t ∈ Icc (0 : ℝ) 1, g t = g 0 := fun t ht =>
    le_antisymm (hg01 ▸ hmono ht ⟨zero_le_one, le_rfl⟩ ht.2)
      (hmono ⟨le_rfl, zero_le_one⟩ ht ht.1)
  have hderiv := hasDerivAt_inner_gradient_line (x := x) (v := v) (t := 0)
    (by simpa using hu2.contDiffAt (hΩo.mem_nhds hx))
  simp only [zero_smul, add_zero] at hderiv
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.1 hderiv).mono_left
    (nhdsWithin_mono _ (fun t (ht : t ∈ Ioi (0 : ℝ)) => ne_of_gt ht))
  have hzero : Tendsto (fun t : ℝ => t⁻¹ • (g (0 + t) - g 0)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    rw [zero_add, hconst t ⟨ht.1.le, ht.2.le⟩, sub_self, smul_zero]
  have hvv : fderiv ℝ (fderiv ℝ u) x v v = 0 := tendsto_nhds_unique hslope hzero
  have hvw : ∀ w, fderiv ℝ (fderiv ℝ u) x v w = 0 := by
    intro w
    refine eq_zero_of_forall_quadratic_nonneg (fderiv_fderiv_apply_self_nonneg hΩo hu hu2 hx w)
      fun s => ?_
    have := fderiv_fderiv_apply_self_nonneg hΩo hu hu2 hx (v + s • w)
    simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul] at this
    rw [fderiv_fderiv_comm_of_contDiffOn hΩo hu2 hx w v, hvv] at this
    nlinarith
  have hT : hessianCLM u x v = 0 :=
    ext_inner_right ℝ fun w => by rw [inner_hessianCLM_apply, inner_zero_left, hvw]
  have hunit : IsUnit (hessianCLM u x :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
    rw [LinearMap.isUnit_iff_isUnit_det]
    have : LinearMap.det (hessianCLM u x :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
        (hessianMatrix u x).det :=
      det_hessianCLM hΩo hu2 hx
    rw [this]
    exact hdet.ne'.isUnit
  have hinj := (Module.End.isUnit_iff _).1 hunit |>.1
  exact hv0 (hinj (by simpa using hT))

/-- The Hessian `x ↦ hessianCLM u x` of a `C²` function is continuous on the open set `Ω`. -/
theorem continuousOn_hessianCLM (hΩo : IsOpen Ω) (hu2 : ContDiffOn ℝ 2 u Ω) :
    ContinuousOn (hessianCLM u) Ω := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu2.fderiv_of_isOpen hΩo (by norm_num)
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) Ω := h1.continuousOn_fderiv_of_isOpen hΩo le_rfl
  exact continuousOn_const.clm_comp h2

/-- `det D²u` is continuous on `Ω` for `u` `C²` on the open set `Ω`. -/
theorem continuousOn_det_hessianMatrix (hΩo : IsOpen Ω) (hu2 : ContDiffOn ℝ 2 u Ω) :
    ContinuousOn (fun x => (hessianMatrix u x).det) Ω :=
  (ContinuousLinearMap.continuous_det.comp_continuousOn (continuousOn_hessianCLM hΩo hu2)).congr
    fun _ hx => (det_hessianCLM hΩo hu2 hx).symm

/-- Core of (i): for Borel `A ⊆ Ω`, `∇u(A)` is null measurable and `|∇u(A)| = ∫_A det D²u`. -/
theorem nullMeasurableSet_image_gradient_and_volume_eq (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hu : ConvexOn ℝ Ω u) (hu2 : ContDiffOn ℝ 2 u Ω) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hAΩ : A ⊆ Ω) (hA : MeasurableSet A) :
    NullMeasurableSet (∇ u '' A) volume ∧
      volume (∇ u '' A) = ∫⁻ x in A, ENNReal.ofReal (hessianMatrix u x).det := by
  set U := Ω ∩ (fun x => (hessianMatrix u x).det) ⁻¹' Ioi 0 with hU
  have hUo : IsOpen U :=
    (continuousOn_det_hessianMatrix hΩo hu2).isOpen_inter_preimage hΩo isOpen_Ioi
  have hS1 : MeasurableSet (A ∩ U) := hA.inter hUo.measurableSet
  have hS0 : MeasurableSet (A \ U) := hA.diff hUo.measurableSet
  have hderiv : ∀ x ∈ Ω, HasFDerivAt (∇ u) (hessianCLM u x) x := fun x hx =>
    hasFDerivAt_gradient_of_contDiffAt (hu2.contDiffAt (hΩo.mem_nhds hx))
  have hinj : InjOn (∇ u) (A ∩ U) := fun x hx y hy hxy =>
    eq_of_gradient_eq_of_det_pos hΩo hΩc hu hu2 (hAΩ hx.1) (hAΩ hy.1) hxy hx.2.2
  have hdet0 : ∀ x ∈ A \ U, (hessianMatrix u x).det = 0 := fun x hx =>
    le_antisymm (not_lt.1 fun h => hx.2 ⟨hAΩ hx.1, h⟩)
      (det_hessianMatrix_nonneg hΩo hu hu2 (hAΩ hx.1))
  have hmeas1 : MeasurableSet (∇ u '' (A ∩ U)) :=
    measurable_image_of_fderivWithin hS1 (fun x hx => (hderiv x (hAΩ hx.1)).hasFDerivWithinAt)
      hinj
  have hvol1 : volume (∇ u '' (A ∩ U)) =
      ∫⁻ x in A ∩ U, ENNReal.ofReal (hessianMatrix u x).det := by
    rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hS1
      (fun x hx => (hderiv x (hAΩ hx.1)).hasFDerivWithinAt) hinj]
    refine setLIntegral_congr_fun hS1 fun x hx => ?_
    rw [det_hessianCLM hΩo hu2 (hAΩ hx.1), abs_of_nonneg (det_hessianMatrix_nonneg hΩo hu hu2
      (hAΩ hx.1))]
  have hvol0 : volume (∇ u '' (A \ U)) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x hx => (hderiv x (hAΩ hx.1)).hasFDerivWithinAt)
      fun x hx => by rw [det_hessianCLM hΩo hu2 (hAΩ hx.1), hdet0 x hx]
  have himg : ∇ u '' A = ∇ u '' (A ∩ U) ∪ ∇ u '' (A \ U) := by
    rw [← image_union, inter_union_sdiff]
  refine ⟨himg ▸ hmeas1.nullMeasurableSet.union (NullMeasurableSet.of_null hvol0), ?_⟩
  have hint0 : ∫⁻ x in A \ U, ENNReal.ofReal (hessianMatrix u x).det = 0 := by
    rw [setLIntegral_congr_fun hS0 (g := fun _ => 0) fun x hx => by simp [hdet0 x hx]]
    simp
  rw [← lintegral_inter_add_sdiff _ A hUo.measurableSet, hint0, add_zero, ← hvol1, himg]
  exact le_antisymm ((measure_union_le _ _).trans (by rw [hvol0, add_zero]))
    (measure_mono subset_union_left)

/-- Part (i), measurability: for `Ω` open and convex, `u` convex and `C²`
on `Ω`, and Borel `A ⊆ Ω`, the set `∂u(A)` is Lebesgue measurable. -/
theorem nullMeasurableSet_subdifferentialImage (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hu : ConvexOn ℝ Ω u) (hu2 : ContDiffOn ℝ 2 u Ω) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hAΩ : A ⊆ Ω) (hA : MeasurableSet A) :
    NullMeasurableSet (subdifferentialImage Ω u A) volume := by
  rw [subdifferentialImage_eq_image_gradient hΩo hu (hu2.differentiableOn (by norm_num)) hAΩ]
  exact (nullMeasurableSet_image_gradient_and_volume_eq hΩo hΩc hu hu2 hAΩ hA).1

/-- Part (i): for `Ω` open and convex, `u` convex and `C²` on `Ω`, and
Borel `A ⊆ Ω`, `|∂u(A)| = ∫_A det D²u`. -/
theorem volume_subdifferentialImage (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hu : ConvexOn ℝ Ω u) (hu2 : ContDiffOn ℝ 2 u Ω) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hAΩ : A ⊆ Ω) (hA : MeasurableSet A) :
    volume (subdifferentialImage Ω u A) = ∫⁻ x in A, ENNReal.ofReal (hessianMatrix u x).det := by
  rw [subdifferentialImage_eq_image_gradient hΩo hu (hu2.differentiableOn (by norm_num)) hAΩ]
  exact (nullMeasurableSet_image_gradient_and_volume_eq hΩo hΩc hu hu2 hAΩ hA).2

/-- Part (i): the Monge–Ampère measure of a convex `C²` function on an
open convex set `Ω` is `det D²u dx`. -/
theorem isMongeAmpereMeasure_of_contDiffOn (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hu : ConvexOn ℝ Ω u) (hu2 : ContDiffOn ℝ 2 u Ω) :
    IsMongeAmpereMeasure Ω u
      (volume.withDensity fun x => ENNReal.ofReal (hessianMatrix u x).det) := by
  intro A hAΩ hA
  rw [withDensity_apply _ hA]
  exact volume_subdifferentialImage hΩo hΩc hu hu2 hAΩ hA

/-- Part (ii): for `f ≥ 0` continuous on `Ω`, the Monge–Ampère measure of a
convex `C²` function `u` on the open convex set `Ω` is `f dx` if and only if `det D²u = f` on
`Ω`. -/
theorem isMongeAmpereMeasure_withDensity_iff (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hu : ConvexOn ℝ Ω u) (hu2 : ContDiffOn ℝ 2 u Ω) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f Ω) (hf0 : ∀ x ∈ Ω, 0 ≤ f x) :
    IsMongeAmpereMeasure Ω u (volume.withDensity fun x => ENNReal.ofReal (f x)) ↔
      ∀ x ∈ Ω, (hessianMatrix u x).det = f x := by
  have hMA := isMongeAmpereMeasure_of_contDiffOn hΩo hΩc hu hu2
  constructor
  · intro h
    have hae : (fun x => ENNReal.ofReal (hessianMatrix u x).det) =ᵐ[volume.restrict Ω]
        fun x => ENNReal.ofReal (f x) := by
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
        ((continuousOn_det_hessianMatrix hΩo hu2).aemeasurable hΩo.measurableSet).ennreal_ofReal
        ((hf.aemeasurable hΩo.measurableSet).ennreal_ofReal) fun s hs _ => ?_
      rw [Measure.restrict_restrict hs, ← withDensity_apply _ (hs.inter hΩo.measurableSet),
        ← withDensity_apply _ (hs.inter hΩo.measurableSet),
        ← hMA _ inter_subset_right (hs.inter hΩo.measurableSet),
        h _ inter_subset_right (hs.inter hΩo.measurableSet)]
    have heq := Measure.eqOn_open_of_ae_eq hae hΩo
      (ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_det_hessianMatrix hΩo hu2))
      (ENNReal.continuous_ofReal.comp_continuousOn hf)
    intro x hx
    exact (ENNReal.ofReal_eq_ofReal_iff (det_hessianMatrix_nonneg hΩo hu hu2 hx) (hf0 x hx)).1
      (heq hx)
  · intro h A hAΩ hA
    rw [hMA A hAΩ hA, withDensity_apply _ hA, withDensity_apply _ hA]
    exact setLIntegral_congr_fun hA fun x hx => by rw [h x (hAΩ hx)]

end MongeAmpere

end
