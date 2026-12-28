/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Global.PointwiseEstimateStatements
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Convex.Function

/-!
# Second derivatives under rescaling and subtraction of a quadratic

Calculus lemmas for the perturbative interior estimate (`InteriorPerturbativeC2Alpha`):

* `fderiv_fderiv_rescale`: for `G x = c F(y + t x) - (κ + ⟪β, x⟫)`,
  `D²G(x) = (c t²) D²F(y + t x)`;
* `fderiv_fderiv_sub_quad`: `D²(F - ⟪A ·, ·⟫/2) = D²F - opForm A` for symmetric `A`;
* `quad_rescale`: `t⁻² Q(y + t x) = κ + ⟪β, x⟫ + ⟪A x, x⟫/2` for
  `Q X = c + ⟪b, X - z⟫ + ⟪A (X - z), X - z⟫/2`, with explicit `κ, β`;
* `convexOn_rescale`: `x ↦ c F(y + t x) - (κ + ⟪β, x⟫)` is convex on `B₁` if `F` is convex on
  `B_t(y)` and `c ≥ 0`.
-/

public section

open Set Metric Filter
open scoped RealInnerProductSpace Topology

namespace MongeAmpere.GlobalRegularity

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- `y + t x ∈ B_t(y)` iff `x ∈ B₁`, for `t > 0`. -/
theorem add_smul_mem_ball_iff {y x : E d} {t r : ℝ} (ht : 0 < t) :
    y + t • x ∈ ball y (t * r) ↔ x ∈ ball (0 : E d) r := by
  rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, add_sub_cancel_left, sub_zero, norm_smul,
    Real.norm_of_nonneg ht.le]
  exact mul_lt_mul_iff_right₀ ht

/-- **Hessian under rescaling**: `D²(c F(y + t ·) - (κ + ⟪β, ·⟫))(x) = (c t²) D²F(y + t x)`. -/
theorem fderiv_fderiv_rescale {U : Set (E d)} (hU : IsOpen U) {F : (E d) → ℝ}
    (hF : ContDiffOn ℝ 2 F U) (y : E d) (t c κ : ℝ) (β : E d) {x : E d} (hx : y + t • x ∈ U) :
    fderiv ℝ (fderiv ℝ (fun x => c * F (y + t • x) - (κ + ⟪β, x⟫))) x =
      (c * t ^ 2) • fderiv ℝ (fderiv ℝ F) (y + t • x) := by
  have hφ : ∀ z : E d, HasFDerivAt (fun x : E d => y + t • x)
      (t • ContinuousLinearMap.id ℝ (E d)) z := fun z =>
    ((hasFDerivAt_id z).const_smul t).const_add y
  have hV : IsOpen ((fun x : E d => y + t • x) ⁻¹' U) := hU.preimage (by fun_prop)
  have h1 : ∀ z ∈ (fun x : E d => y + t • x) ⁻¹' U,
      fderiv ℝ (fun x => c * F (y + t • x) - (κ + ⟪β, x⟫)) z =
        (c * t) • fderiv ℝ F (y + t • z) - innerSL ℝ β := by
    intro z hz
    have hFd : DifferentiableAt ℝ F (y + t • z) :=
      (hF.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)
    have h : HasFDerivAt (fun x => c * F (y + t • x) - (κ + ⟪β, x⟫))
        (c • ((fderiv ℝ F (y + t • z)).comp (t • ContinuousLinearMap.id ℝ (E d))) -
          innerSL ℝ β) z :=
      ((hFd.hasFDerivAt.comp z (hφ z)).const_mul c).sub ((innerSL ℝ β).hasFDerivAt.const_add κ)
    rw [h.fderiv]
    ext v
    simp only [_root_.sub_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    ring
  have hev : fderiv ℝ (fun x => c * F (y + t • x) - (κ + ⟪β, x⟫)) =ᶠ[𝓝 x]
      fun z => (c * t) • fderiv ℝ F (y + t • z) - innerSL ℝ β := by
    filter_upwards [hV.mem_nhds hx] with z hz using h1 z hz
  rw [hev.fderiv_eq]
  have hDF : DifferentiableAt ℝ (fderiv ℝ F) (y + t • x) :=
    ((hF.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  have h2 : HasFDerivAt (fun z => (c * t) • fderiv ℝ F (y + t • z) - innerSL ℝ β)
      ((c * t) • ((fderiv ℝ (fderiv ℝ F) (y + t • x)).comp
        (t • ContinuousLinearMap.id ℝ (E d)))) x :=
    ((hDF.hasFDerivAt.comp x (hφ x)).const_smul (c * t)).sub_const (innerSL ℝ β)
  rw [h2.fderiv]
  ext v w
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  ring

/-- The derivative of `x ↦ ⟪A x, x⟫/2` for symmetric `A` is `opForm A x`. -/
theorem hasFDerivAt_quad {A : (E d) →L[ℝ] E d} (hAs : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) (z : E d) :
    HasFDerivAt (fun x : E d => ⟪A x, x⟫ / 2) (opForm A z) z := by
  have h := (innerSL ℝ : (E d) →L[ℝ] (E d) →L[ℝ] ℝ).hasFDerivAt_of_bilinear
    (A.hasFDerivAt (x := z)) (hasFDerivAt_id z)
  have h2 := h.const_mul (1 / 2 : ℝ)
  have e : (fun x : E d => ⟪A x, x⟫ / 2) = fun y => 1 / 2 * (innerSL ℝ (A y)) (id y) := by
    funext x
    rw [div_eq_mul_one_div, mul_comm]
    rfl
  rw [e]
  convert h2 using 1
  ext v
  change ⟪A z, v⟫ = 1 / 2 * (⟪A z, v⟫ + ⟪A v, z⟫)
  rw [hAs v z, real_inner_comm (A z) v]
  ring

/-- **Subtracting a quadratic**: `D²(F - ⟪A ·, ·⟫/2)(x) = D²F(x) - opForm A` on an open set
where `F` is `C²`. -/
theorem fderiv_fderiv_sub_quad {U : Set (E d)} (hU : IsOpen U) {F : (E d) → ℝ}
    (hF : ContDiffOn ℝ 2 F U) {A : (E d) →L[ℝ] E d} (hAs : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫)
    {x : E d} (hx : x ∈ U) :
    fderiv ℝ (fderiv ℝ (fun x => F x - ⟪A x, x⟫ / 2)) x =
      fderiv ℝ (fderiv ℝ F) x - opForm A := by
  have hev : fderiv ℝ (fun x => F x - ⟪A x, x⟫ / 2) =ᶠ[𝓝 x]
      fun z => fderiv ℝ F z - opForm A z := by
    filter_upwards [hU.mem_nhds hx] with z hz
    have hFd : DifferentiableAt ℝ F z :=
      (hF.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)
    exact (hFd.hasFDerivAt.sub (hasFDerivAt_quad hAs z)).fderiv
  rw [hev.fderiv_eq]
  have hDF : DifferentiableAt ℝ (fderiv ℝ F) x :=
    ((hF.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  exact (hDF.hasFDerivAt.sub (opForm A).hasFDerivAt).fderiv

/-- **The rescaled quadratic**: `t⁻² Q(y + t x) = κ + ⟪β, x⟫ + ⟪A x, x⟫/2` with
`κ = t⁻² (c + ⟪b, y - z⟫ + ⟪A (y - z), y - z⟫/2)` and `β = t⁻¹ (b + A (y - z))`. -/
theorem quad_rescale {A : (E d) →L[ℝ] E d} (hAs : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) {t : ℝ}
    (ht : t ≠ 0) (c : ℝ) (b z y x : E d) :
    (t ^ 2)⁻¹ * (c + ⟪b, y + t • x - z⟫ + ⟪A (y + t • x - z), y + t • x - z⟫ / 2) =
      (t ^ 2)⁻¹ * (c + ⟪b, y - z⟫ + ⟪A (y - z), y - z⟫ / 2) + ⟪t⁻¹ • (b + A (y - z)), x⟫ +
        ⟪A x, x⟫ / 2 := by
  have e1 : y + t • x - z = (y - z) + t • x := by abel
  rw [e1]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  have hs : ⟪A x, y - z⟫ = ⟪A (y - z), x⟫ := by rw [hAs, real_inner_comm]
  rw [hs]
  field_simp
  ring

/-- **Convexity under rescaling**: `x ↦ c F(y + t x) - (κ + ⟪β, x⟫)` is convex on `B₁` if `F`
is convex on `B_t(y)`, `t > 0`, `c ≥ 0`. -/
theorem convexOn_rescale {F : (E d) → ℝ} {y : E d} {t : ℝ} (ht : 0 < t)
    (hF : ConvexOn ℝ (ball y t) F) {c : ℝ} (hc : 0 ≤ c) (κ : ℝ) (β : E d) :
    ConvexOn ℝ (ball (0 : E d) 1) (fun x => c * F (y + t • x) - (κ + ⟪β, x⟫)) := by
  have hmem : ∀ x ∈ ball (0 : E d) 1, y + t • x ∈ ball y t := fun x hx => by
    have := (add_smul_mem_ball_iff (y := y) (x := x) (r := 1) ht).2 hx
    rwa [mul_one] at this
  refine ⟨convex_ball 0 1, fun x hx x' hx' a b ha hb hab => ?_⟩
  have key := hF.2 (hmem x hx) (hmem x' hx') ha hb hab
  have harg : y + t • (a • x + b • x') = a • (y + t • x) + b • (y + t • x') := by
    have hy : y = (a + b) • y := by rw [hab, one_smul]
    conv_lhs => rw [hy]
    module
  simp only [smul_eq_mul] at key ⊢
  rw [harg, inner_add_right, inner_smul_right, inner_smul_right]
  have hk := mul_le_mul_of_nonneg_left key hc
  have hκ : κ = a * κ + b * κ := by rw [← add_mul, hab, one_mul]
  nlinarith

end MongeAmpere.GlobalRegularity

end
