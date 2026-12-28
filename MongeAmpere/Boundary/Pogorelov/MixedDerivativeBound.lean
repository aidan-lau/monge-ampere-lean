/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pogorelov.GradientBoundNearFace
public import MongeAmpere.Boundary.Pogorelov.TangentialCalculus
import MongeAmpere.Boundary.Pogorelov.AnisotropicBarrierOperator
import MongeAmpere.Dirichlet.Smooth.Estimate.LinearizedOperatorField
import MongeAmpere.Dirichlet.Smooth.Estimate.TangentialDerivative
import MongeAmpere.Dirichlet.Smooth.Estimate.Comparison
import MongeAmpere.Dirichlet.Smooth.Domain.ConvexDefiningFunction
import MongeAmpere.Viscosity.ClassicalSolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# [S] Prop. 6.1, Step 2: the mixed derivatives

Source: O. Savin, JAMS 2013 (arXiv 1101.5436), §6, Prop. 6.1, Step 2, with Rem. 6.3's fields
`T_τ = (1 - δ x_n) ∂_τ + δ x_τ ∂_n` (`τ ⊥ e`). At a face point `x₀` (`ρ_δ(x₀) = 0`,
`|x₀| ≤ k/4`) the function `φ = T_τ u - T_τ g` (`tangentPhi`) satisfies
`|∂_ν φ(x₀)| ≤ C(n, k)` (`abs_fderiv_tangentPhi_le`).

Proof ([S]: "`L u_i = 0` ... compare with the barrier `v_{x₀}`"): on `G = Ω ∩ B_{k/4}(x₀)`
compare `±φ` with
`h = B (u - u(x₀) - Dg(x₀)(y - x₀)) - ε |y - x₀|² + M (k/2 d - d²)`, `d = ⟪y - x₀, ν₀⟫`
(`mixBarrier`):

* `h ≥ ε |y - x₀|²` on `Ω̄ ∩ B̄_{k/4}(x₀)`, from the Step 1 consequence `faceTangent_sub_le`
  (`mixBarrier_ge`);
* `φ = 0` on the face and `|φ| ≤ Φ = 2C + 2` (`abs_tangentPhi_le`), so `h ± φ ≥ 0` on `∂G`;
* `L(h ± φ) < 0` in `G`: `L u = n`, `L(Du · T_τ) = 0`, `|L(T_τ g)| ≤ 2δ ∑ λᵢ⁻¹`, and the
  eigenvalue inequality `lt_mul_sum_inv_add` (instead of AM-GM);
* the library minimum principle `nonneg_of_frontier_nonneg` and the boundary-minimum lemma
  `fderiv_nonneg_of_min_on_sublevel` give `∂_ν (h ± φ)(x₀) ≥ 0`.

Explicit constants: `ε = Φ/(k/4)² + 1`, `B = 2ε/ε₁` (`ε₁ = k⁴/8` of Step 1),
`M = B n ((2n/ε₁)^(n-1) + 1) + B A K/(k/4)`, and `C_mix = B (C + 1) + M k/2`.
-/

public section

open Set Metric Filter Topology
open scoped InnerProductSpace

namespace MongeAmpere.HalfDomainPogorelov

open MongeAmpere ContinuousLinearMap

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The bound `Φ = 2C + 2` on `|φ|` near the face centre. -/
@[expose] noncomputable def phiBound (n : ℕ) (k : ℝ) : ℝ := 2 * lipConst n k + 2

/-- The coefficient `ε = Φ/(k/4)² + 1` of `-|y - x₀|²` in the Step 2 barrier. -/
@[expose] noncomputable def mixEps (n : ℕ) (k : ℝ) : ℝ := phiBound n k / (k / 4) ^ 2 + 1

/-- The coefficient `B = 2ε/ε₁` of `u - ℓ` in the Step 2 barrier. -/
@[expose] noncomputable def mixB (n : ℕ) (k : ℝ) : ℝ := 2 * mixEps n k / barrierEps k

/-- The coefficient `M` of `k/2 d - d²` in the Step 2 barrier. -/
@[expose] noncomputable def mixM (n : ℕ) (k : ℝ) : ℝ :=
  mixB n k * n * ((2 * n / barrierEps k) ^ (n - 1) + 1) +
    mixB n k * (barrierA n k * barrierK k) / (k / 4)

/-- The bound `C_mix = B (C + 1) + M k/2` on `|∂_ν φ(x₀)|`. -/
@[expose] noncomputable def mixConst (n : ℕ) (k : ℝ) : ℝ :=
  mixB n k * (lipConst n k + 1) + mixM n k * (k / 2)

/-- The Step 2 barrier at the face point `x₀`. -/
@[expose] noncomputable def mixBarrier (n : ℕ) (δ k : ℝ) (e x₀ : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  mixB n k * (u y - u x₀ - fderiv ℝ (faceQuad e) x₀ (y - x₀)) - mixEps n k * ‖y - x₀‖ ^ 2 +
    mixM n k * (k / 2 * ⟪y - x₀, faceNormal δ e x₀⟫_ℝ - ⟪y - x₀, faceNormal δ e x₀⟫_ℝ ^ 2)

/-- `φ = T_τ u - T_τ g = Du · T_τ - q_τ`. -/
@[expose] noncomputable def tangentPhi (δ : ℝ) (e τ : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ u y (tangentField δ e τ y) - tangentData δ e τ y

/-! ### Elementary bounds -/

theorem abs_one_sub_le {δ : ℝ} (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {e y : E} (he : ‖e‖ = 1)
    (hy : ‖y‖ ≤ 1) : |1 - δ * ⟪y, e⟫_ℝ| ≤ 3 / 2 := by
  have h1 : |⟪y, e⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm y e).trans (by rw [he, mul_one]; exact hy)
  have h2 : |δ * ⟪y, e⟫_ℝ| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hδ]
    calc δ * |⟪y, e⟫_ℝ| ≤ 1 / 2 * 1 := mul_le_mul hδ2 h1 (abs_nonneg _) (by norm_num)
      _ = 1 / 2 := by norm_num
  rw [abs_le] at h2 ⊢
  constructor <;> linarith [h2.1, h2.2]

theorem norm_tangentField_le {δ : ℝ} (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {e τ y : E} (he : ‖e‖ = 1)
    (hτ : ‖τ‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖tangentField δ e τ y‖ ≤ 2 := by
  rw [tangentField_def]
  have h1 := abs_one_sub_le hδ hδ2 he hy
  have h2 : |⟪y, τ⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm y τ).trans
    (by calc ‖y‖ * ‖τ‖ ≤ 1 * 1 := mul_le_mul hy hτ (norm_nonneg _) (by norm_num)
          _ = 1 := by norm_num)
  have h3 : |δ * ⟪y, τ⟫_ℝ| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hδ]
    calc δ * |⟪y, τ⟫_ℝ| ≤ 1 / 2 * 1 := mul_le_mul hδ2 h2 (abs_nonneg _) (by norm_num)
      _ = 1 / 2 := by norm_num
  have h4 : |1 - δ * ⟪y, e⟫_ℝ| * ‖τ‖ ≤ 3 / 2 * 1 := mul_le_mul h1 hτ (norm_nonneg _) (by norm_num)
  calc ‖(1 - δ * ⟪y, e⟫_ℝ) • τ + (δ * ⟪y, τ⟫_ℝ) • e‖
      ≤ ‖(1 - δ * ⟪y, e⟫_ℝ) • τ‖ + ‖(δ * ⟪y, τ⟫_ℝ) • e‖ := norm_add_le _ _
    _ = |1 - δ * ⟪y, e⟫_ℝ| * ‖τ‖ + |δ * ⟪y, τ⟫_ℝ| := by
        rw [norm_smul, norm_smul, he, Real.norm_eq_abs, Real.norm_eq_abs, mul_one]
    _ ≤ 2 := by linarith

theorem abs_tangentData_le {δ : ℝ} (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {e τ y : E} (he : ‖e‖ = 1)
    (hτ : ‖τ‖ ≤ 1) (hy : ‖y‖ ≤ 1) : |tangentData δ e τ y| ≤ 2 := by
  rw [tangentData_def, abs_mul]
  have h1 := abs_one_sub_le hδ hδ2 he hy
  have h2 : |⟪y, τ⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm y τ).trans
    (by calc ‖y‖ * ‖τ‖ ≤ 1 * 1 := mul_le_mul hy hτ (norm_nonneg _) (by norm_num)
          _ = 1 := by norm_num)
  calc |⟪y, τ⟫_ℝ| * |1 - δ * ⟪y, e⟫_ℝ| ≤ 1 * (3 / 2) :=
        mul_le_mul h2 h1 (abs_nonneg _) (by norm_num)
    _ ≤ 2 := by norm_num

theorem norm_le_of_sub_le {x₀ y : E} {r : ℝ} (h : ‖y - x₀‖ ≤ r) : ‖y‖ ≤ ‖x₀‖ + r := by
  calc ‖y‖ = ‖x₀ + (y - x₀)‖ := by rw [add_sub_cancel]
    _ ≤ ‖x₀‖ + ‖y - x₀‖ := norm_add_le _ _
    _ ≤ ‖x₀‖ + r := by linarith

/-- The derivative of the barrier at `x₀` in the direction `ν₀`. -/
theorem fderiv_mixBarrier_apply {δ k : ℝ} {e x₀ : E} {u : E → ℝ} (hu : DifferentiableAt ℝ u x₀)
    (hν : ‖faceNormal δ e x₀‖ = 1) :
    fderiv ℝ (mixBarrier n δ k e x₀ u) x₀ (faceNormal δ e x₀) =
      mixB n k * (fderiv ℝ u x₀ (faceNormal δ e x₀) -
        fderiv ℝ (faceQuad e) x₀ (faceNormal δ e x₀)) + mixM n k * (k / 2) := by
  set ν := faceNormal δ e x₀
  set L := fderiv ℝ (faceQuad e) x₀
  have h0 : HasFDerivAt (fun y : E => y - x₀) (ContinuousLinearMap.id ℝ E) x₀ :=
    (hasFDerivAt_id x₀).sub_const x₀
  have h1 : HasFDerivAt (fun y => u y - u x₀ - L (y - x₀)) (fderiv ℝ u x₀ - L.comp
      (ContinuousLinearMap.id ℝ E)) x₀ :=
    (hu.hasFDerivAt.sub_const (u x₀)).sub (L.hasFDerivAt.comp x₀ h0)
  have h2 := h0.norm_sq
  have h3 : HasFDerivAt (fun y : E => ⟪ν, y - x₀⟫_ℝ) ((innerSL ℝ ν).comp
      (ContinuousLinearMap.id ℝ E)) x₀ := (innerSL ℝ ν).hasFDerivAt.comp x₀ h0
  have h4 := (((h1.const_mul (mixB n k)).sub (h2.const_mul (mixEps n k))).add
    (((h3.const_mul (k / 2)).sub (h3.mul h3)).const_mul (mixM n k)))
  have hf : mixBarrier n δ k e x₀ u = fun y => mixB n k * (u y - u x₀ - L (y - x₀)) -
      mixEps n k * ‖y - x₀‖ ^ 2 + mixM n k * (k / 2 * ⟪ν, y - x₀⟫_ℝ -
        ⟪ν, y - x₀⟫_ℝ * ⟪ν, y - x₀⟫_ℝ) := by
    funext y
    rw [mixBarrier, real_inner_comm ν (y - x₀)]
    ring
  have h5 := h4.congr_of_eventuallyEq (f₁ := mixBarrier n δ k e x₀ u)
    (Filter.Eventually.of_forall fun y => by rw [hf]; rfl)
  rw [h5.fderiv]
  simp only [add_apply, sub_apply, smul_apply, comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, smul_eq_mul, sub_self, inner_zero_left, inner_zero_right,
    zero_mul, add_zero, sub_zero, real_inner_self_eq_norm_sq, hν]
  ring

namespace HalfDomainSetting

variable {δ k : ℝ} {e : EuclideanSpace ℝ (Fin n)} {Ω V : Set (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → ℝ}

theorem lipConst_nonneg (h : HalfDomainSetting δ k e Ω V u) : 0 ≤ lipConst n k := by
  have hk := h.k_pos
  have h1 := h.lowerBound_nonneg (n := n)
  have h2 := one_le_barrierA n hk
  have h3 := h.barrierK_pos
  have h4 : 0 ≤ 8 * (2 + lowerBound n k) / k := div_nonneg (by linarith) hk.le
  have h5 : 0 ≤ barrierA n k * barrierK k := mul_nonneg (by linarith) h3.le
  rw [lipConst]
  linarith

theorem mixEps_ge_one (h : HalfDomainSetting δ k e Ω V u) : 1 ≤ mixEps n k := by
  have hk := h.k_pos
  have : 0 ≤ phiBound n k := by rw [phiBound]; linarith [h.lipConst_nonneg (n := n)]
  rw [mixEps]
  have : 0 ≤ phiBound n k / (k / 4) ^ 2 := by positivity
  linarith

theorem mixB_pos (h : HalfDomainSetting δ k e Ω V u) : 0 < mixB n k := by
  have := h.mixEps_ge_one (n := n)
  have := barrierEps_pos h.k_pos
  rw [mixB]
  positivity

theorem mixB_mul_barrierEps (h : HalfDomainSetting δ k e Ω V u) :
    mixB n k * barrierEps k = 2 * mixEps n k := by
  have := barrierEps_pos h.k_pos
  rw [mixB]
  field_simp

theorem barrierA_mul_barrierK_nonneg (h : HalfDomainSetting δ k e Ω V u) :
    0 ≤ barrierA n k * barrierK k :=
  mul_nonneg (by linarith [one_le_barrierA n h.k_pos]) h.barrierK_pos.le

theorem mixM_first_le (h : HalfDomainSetting δ k e Ω V u) :
    mixB n k * n * ((2 * n / barrierEps k) ^ (n - 1) + 1) ≤ mixM n k := by
  have := h.mixB_pos (n := n)
  have := h.barrierA_mul_barrierK_nonneg (n := n)
  have hk := h.k_pos
  rw [mixM]
  have : 0 ≤ mixB n k * (barrierA n k * barrierK k) / (k / 4) := by positivity
  linarith

theorem mixB_mul_le (h : HalfDomainSetting δ k e Ω V u) :
    mixB n k * (barrierA n k * barrierK k) ≤ mixM n k * (k / 4) := by
  have := h.mixB_pos (n := n)
  have hk := h.k_pos
  have := barrierEps_pos hk
  have h1 : 0 ≤ mixB n k * n * ((2 * n / barrierEps k) ^ (n - 1) + 1) := by positivity
  rw [mixM, add_mul, div_mul_cancel₀ _ (by positivity : k / 4 ≠ 0)]
  have : 0 ≤ mixB n k * n * ((2 * n / barrierEps k) ^ (n - 1) + 1) * (k / 4) := by positivity
  linarith

theorem mixM_nonneg (h : HalfDomainSetting δ k e Ω V u) : 0 ≤ mixM n k := by
  have := h.mixB_pos (n := n)
  have := barrierEps_pos h.k_pos
  have h1 : 0 ≤ mixB n k * n * ((2 * n / barrierEps k) ^ (n - 1) + 1) := by positivity
  linarith [h.mixM_first_le (n := n)]

/-- Step 1 at the face point `x₀`: `u - u(x₀) - Dg(x₀)(y - x₀) ≥ ε₁|y - x₀|² - A K d`. -/
theorem le_sub_facePlane (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2) {x₀ : E}
    (hx₀ : rhoDelta δ e x₀ = 0) (hx₀k : ‖x₀‖ < k) {y : E} (hy : y ∈ closure Ω) :
    barrierEps k * ‖y - x₀‖ ^ 2 - barrierA n k * barrierK k * ⟪y - x₀, faceNormal δ e x₀⟫_ℝ ≤
      u y - u x₀ - fderiv ℝ (faceQuad e) x₀ (y - x₀) := by
  have h1 := faceTangent_sub_le (n := n) h hδ2 hx₀ hx₀k.le hy
  have h2 : u x₀ = faceQuad e x₀ :=
    h.face_of_lt (h.mem_frontier_of_rhoDelta_eq_zero hx₀k hx₀) hx₀k
  rw [faceTangent_def, real_inner_comm e (y - x₀)] at h1
  rw [fderiv_faceQuad_apply, h2]
  linarith

/-- **The barrier dominates `ε |y - x₀|²`** on `Ω̄ ∩ B̄_{k/4}(x₀)`. -/
theorem mixBarrier_ge (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2) {x₀ : E}
    (hx₀ : rhoDelta δ e x₀ = 0) (hx₀k : ‖x₀‖ ≤ k / 4) {y : E} (hy : y ∈ closure Ω)
    (hys : ‖y - x₀‖ ≤ k / 4) : mixEps n k * ‖y - x₀‖ ^ 2 ≤ mixBarrier n δ k e x₀ u y := by
  have hk := h.k_pos
  have hA := le_sub_facePlane (n := n) h hδ2 hx₀ (by linarith) hy
  have hν := norm_faceNormal h.norm_e hx₀
  have hd0 : 0 ≤ ⟪y - x₀, faceNormal δ e x₀⟫_ℝ := by
    rw [inner_faceNormal_eq, hx₀]
    have := h.rhoDelta_nonpos_of_mem_closure hy
    have := h.delta_nonneg
    have : 0 ≤ δ / 2 * ‖y - x₀‖ ^ 2 := by positivity
    linarith
  have hdr : ⟪y - x₀, faceNormal δ e x₀⟫_ℝ ≤ ‖y - x₀‖ := by
    have := real_inner_le_norm (y - x₀) (faceNormal δ e x₀); rwa [hν, mul_one] at this
  have hBε := h.mixB_mul_barrierEps (n := n)
  have hB := h.mixB_pos (n := n)
  have hM := h.mixB_mul_le (n := n)
  have hM0 := h.mixM_nonneg (n := n)
  rw [mixBarrier]
  set d := ⟪y - x₀, faceNormal δ e x₀⟫_ℝ
  set r := ‖y - x₀‖
  set B := mixB n k
  set M := mixM n k
  set Cb := barrierA n k * barrierK k
  have e1 := mul_le_mul_of_nonneg_left hA hB.le
  have e2 : B * (barrierEps k * r ^ 2) = 2 * mixEps n k * r ^ 2 := by rw [← mul_assoc, hBε]
  have e3 : M * d * (k / 4) ≤ M * d * (k / 2 - d) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hM0 hd0)
  have e4 := mul_le_mul_of_nonneg_right hM hd0
  have e5 : B * (barrierEps k * r ^ 2 - Cb * d) = B * (barrierEps k * r ^ 2) - B * Cb * d := by
    ring
  nlinarith

/-- `|φ| ≤ Φ` on `Ω̄ ∩ B̄_{k/2}`. -/
theorem abs_tangentPhi_le (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2) {τ : E}
    (hτ : ‖τ‖ ≤ 1) {y : E} (hy : y ∈ closure Ω) (hyk : ‖y‖ ≤ k / 2) :
    |tangentPhi δ e τ u y| ≤ phiBound n k := by
  have hy1 : ‖y‖ ≤ 1 := by linarith [h.k_pos, h.k_le_one]
  have hT := norm_tangentField_le h.delta_nonneg hδ2 h.norm_e hτ hy1
  have hq := abs_tangentData_le h.delta_nonneg hδ2 h.norm_e hτ hy1
  have hg := h.norm_gradient_le hδ2 hy hyk
  rw [norm_gradient_eq_norm_fderiv] at hg
  have h1 : |fderiv ℝ u y (tangentField δ e τ y)| ≤ lipConst n k * 2 := by
    calc |fderiv ℝ u y (tangentField δ e τ y)| = ‖fderiv ℝ u y (tangentField δ e τ y)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ u y‖ * ‖tangentField δ e τ y‖ := le_opNorm _ _
      _ ≤ lipConst n k * 2 := mul_le_mul hg hT (norm_nonneg _) h.lipConst_nonneg
  rw [tangentPhi, phiBound]
  rw [abs_le] at h1 hq ⊢
  constructor <;> linarith [h1.1, h1.2, hq.1, hq.2]

/-- `φ = 0` on the face `|y| < k`. -/
theorem tangentPhi_eq_zero (h : HalfDomainSetting δ k e Ω V u) {y : E} (hyk : ‖y‖ < k)
    (hy0 : rhoDelta δ e y = 0) {τ : E} (hτe : ⟪τ, e⟫_ℝ = 0) : tangentPhi δ e τ u y = 0 := by
  rw [tangentPhi, h.fderiv_tangentField_eq hyk hy0 hτe, sub_self]

theorem contDiffAt_tangentPhi (h : HalfDomainSetting δ k e Ω V u) (τ : E) {x : E}
    (hx : x ∈ closure Ω) : ContDiffAt ℝ 2 (tangentPhi δ e τ u) x := by
  have hF : ContDiffAt ℝ 3 (fun z => fderiv ℝ u z (tangentField δ e τ z)) x :=
    ((h.contDiffAt hx).fderiv_right (m := 3) (by norm_num)).clm_apply
      (contDiff_tangentField δ e τ).contDiffAt
  exact (hF.of_le (by norm_num)).sub (contDiff_tangentData δ e τ).contDiffAt

theorem contDiffAt_mixBarrier (h : HalfDomainSetting δ k e Ω V u) (x₀ : E) {x : E}
    (hx : x ∈ closure Ω) : ContDiffAt ℝ 2 (mixBarrier n δ k e x₀ u) x := by
  have hu : ContDiffAt ℝ 2 u x := (h.contDiffAt hx).of_le (by norm_num)
  have hs : ContDiff ℝ 2 (fun y : E => y - x₀) := contDiff_id.sub contDiff_const
  have hL : ContDiff ℝ 2 (fun y : E => fderiv ℝ (faceQuad e) x₀ (y - x₀)) :=
    (fderiv ℝ (faceQuad e) x₀).contDiff.comp hs
  have hd : ContDiff ℝ 2 (fun y : E => ⟪y - x₀, faceNormal δ e x₀⟫_ℝ) :=
    hs.inner ℝ contDiff_const
  change ContDiffAt ℝ 2 (fun y => mixB n k * (u y - u x₀ - fderiv ℝ (faceQuad e) x₀ (y - x₀)) -
    mixEps n k * ‖y - x₀‖ ^ 2 + mixM n k * (k / 2 * ⟪y - x₀, faceNormal δ e x₀⟫_ℝ -
      ⟪y - x₀, faceNormal δ e x₀⟫_ℝ ^ 2)) x
  exact ((contDiffAt_const.mul ((hu.sub contDiffAt_const).sub hL.contDiffAt)).sub
    (contDiffAt_const.mul (hs.norm_sq ℝ).contDiffAt)).add
    (contDiffAt_const.mul ((contDiffAt_const.mul hd.contDiffAt).sub (hd.pow 2).contDiffAt))

/-- On `∂(Ω ∩ B_{k/4}(x₀))`: `h ± φ ≥ 0`. -/
theorem mixPsi_nonneg_of_frontier (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2)
    {x₀ : E} (hx₀ : rhoDelta δ e x₀ = 0) (hx₀k : ‖x₀‖ ≤ k / 4) {τ : E} (hτe : ⟪τ, e⟫_ℝ = 0)
    (hτ : ‖τ‖ ≤ 1) {σ : ℝ} (hσ : |σ| ≤ 1) {y : E} (hy : y ∈ frontier (Ω ∩ ball x₀ (k / 4))) :
    0 ≤ mixBarrier n δ k e x₀ u y + σ * tangentPhi δ e τ u y := by
  have hk := h.k_pos
  have hcb : closure (ball x₀ (k / 4)) ⊆ closedBall x₀ (k / 4) := closure_ball_subset_closedBall
  have hεm := h.mixEps_ge_one (n := n)
  rcases frontier_inter_subset Ω (ball x₀ (k / 4)) hy with ⟨hyΩ, hyb⟩ | ⟨hyΩ, hyb⟩
  · have hys : ‖y - x₀‖ ≤ k / 4 := by
      have := hcb hyb; rwa [mem_closedBall, dist_eq_norm] at this
    have hyk : ‖y‖ < k := by have := norm_le_of_sub_le hys; linarith
    rw [h.tangentPhi_eq_zero hyk (h.rhoDelta_eq_zero_of_frontier hyΩ hyk) hτe, mul_zero,
      add_zero]
    exact (mul_nonneg (by linarith) (sq_nonneg _)).trans
      (h.mixBarrier_ge hδ2 hx₀ hx₀k (frontier_subset_closure hyΩ) hys)
  · rw [isOpen_ball.frontier_eq] at hyb
    have hys : ‖y - x₀‖ = k / 4 := by
      have h1 := hcb hyb.1
      have h2 := hyb.2
      rw [mem_closedBall, dist_eq_norm] at h1
      rw [mem_ball, dist_eq_norm] at h2
      linarith [not_lt.1 h2]
    have hyk : ‖y‖ ≤ k / 2 := by have := norm_le_of_sub_le hys.le; linarith
    have h1 := h.mixBarrier_ge hδ2 hx₀ hx₀k hyΩ hys.le
    have h2 := h.abs_tangentPhi_le hδ2 hτ hyΩ hyk
    have h3 : mixEps n k * (k / 4) ^ 2 = phiBound n k + (k / 4) ^ 2 := by
      rw [mixEps]; field_simp
    have h4 : |σ * tangentPhi δ e τ u y| ≤ 1 * phiBound n k := by
      rw [abs_mul]; exact mul_le_mul hσ h2 (abs_nonneg _) zero_le_one
    rw [hys, h3] at h1
    have := neg_abs_le (σ * tangentPhi δ e τ u y)
    nlinarith

/-- **`L(h ± φ) < 0` in `Ω`** (eigenbasis of `D²u`, weights `λᵢ⁻¹`). -/
theorem exists_neg_mixPsi (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2) (x₀ : E)
    {τ : E} (hτ : ‖τ‖ ≤ 1) {σ : ℝ} (hσ : |σ| ≤ 1) (hν : ‖faceNormal δ e x₀‖ = 1) {x : E}
    (hx : x ∈ Ω) : ∃ (b : Fin n → E) (κ : Fin n → ℝ), (∀ i, 0 ≤ κ i) ∧
      ∑ i, κ i * ⟪hessian (fun y => mixBarrier n δ k e x₀ u y + σ * tangentPhi δ e τ u y) x
        (b i), b i⟫_ℝ < 0 := by
  have hk := h.k_pos
  have hu4 : ContDiffAt ℝ 4 u x := h.contDiffAt (subset_closure hx)
  have hu2 : ContDiffAt ℝ 2 u x := hu4.of_le (by norm_num)
  have hpsd := inner_hessian_nonneg_of_convexOn h.isOpen h.convexOn_Ω hx hu2
  obtain ⟨bb, lam, hlam, hprod, hb⟩ := exists_eigen_of_det_eq_one hu2 hpsd (h.det_eq x hx)
  refine ⟨⇑bb, fun i => (lam i)⁻¹, fun i => (inv_pos.2 (hlam i)).le, ?_⟩
  obtain ⟨Qf, hQf⟩ : ∃ Qf : E → ℝ, Qf = fun y =>
      ((-2 * mixEps n k) / 2 * ‖y - x₀‖ ^ 2 +
        ⟪(mixB n k * ⟪x₀, e⟫_ℝ) • e - mixB n k • x₀, y⟫_ℝ +
        (-mixB n k * u x₀ + mixB n k * ⟪x₀, x₀⟫_ℝ - mixB n k * ⟪x₀, e⟫_ℝ * ⟪e, x₀⟫_ℝ +
          mixM n k * k ^ 2 / 16)) +
      (-mixM n k) * (⟪faceNormal δ e x₀, y⟫_ℝ + (-⟪x₀, faceNormal δ e x₀⟫_ℝ - k / 4)) ^ 2 :=
    ⟨_, rfl⟩
  have hfun : (fun y => mixBarrier n δ k e x₀ u y + σ * tangentPhi δ e τ u y) =
      fun z => mixB n k * u z + 1 * Qf z + σ * fderiv ℝ u z (tangentField δ e τ z) +
        (-σ) * tangentData δ e τ z + (⟪(0 : E), z⟫_ℝ + 0) := by
    funext y
    rw [hQf]
    simp only [mixBarrier, tangentPhi, fderiv_faceQuad_apply, inner_sub_left, inner_sub_right,
      real_inner_smul_left, inner_zero_left, real_inner_comm (faceNormal δ e x₀) y]
    ring
  have hQc : ContDiffAt ℝ 2 Qf x := by
    rw [hQf]
    exact ((contDiff_quadratic _ _ _ _).add (contDiff_const.mul
      (((contDiff_const.inner ℝ contDiff_id).add contDiff_const).pow 2))).contDiffAt
  have hQ : ∀ v, ⟪hessian Qf x v, v⟫_ℝ =
      (-2 * mixEps n k) * ‖v‖ ^ 2 + 2 * (-mixM n k) * ⟪faceNormal δ e x₀, v⟫_ℝ ^ 2 := by
    intro v; rw [hQf]; exact inner_hessian_aniso _ _ _ _ _ _ _ _ _
  have hFc : ContDiffAt ℝ 2 (fun z => fderiv ℝ u z (tangentField δ e τ z)) x :=
    ((hu4.fderiv_right (m := 3) (by norm_num)).clm_apply
      (contDiff_tangentField δ e τ).contDiffAt).of_le (by norm_num)
  have hqc : ContDiffAt ℝ 2 (tangentData δ e τ) x := (contDiff_tangentData δ e τ).contDiffAt
  have hεm := h.mixEps_ge_one (n := n)
  have hδ := h.delta_nonneg
  rw [hfun]
  set c : Fin n → ℝ := fun i => ⟪bb i, faceNormal δ e x₀⟫_ℝ with hc
  set Fi : Fin n → ℝ := fun i =>
    ⟪hessian (fun z => fderiv ℝ u z (tangentField δ e τ z)) x (bb i), bb i⟫_ℝ with hFi
  have hterm : ∀ i, (lam i)⁻¹ * ⟪hessian (fun z => mixB n k * u z + 1 * Qf z +
      σ * fderiv ℝ u z (tangentField δ e τ z) + (-σ) * tangentData δ e τ z +
        (⟪(0 : E), z⟫_ℝ + 0)) x (bb i), bb i⟫_ℝ ≤
      mixB n k - mixEps n k * (lam i)⁻¹ - 2 * mixM n k * ((lam i)⁻¹ * c i ^ 2) +
        σ * ((lam i)⁻¹ * Fi i) := by
    intro i
    have hbi : ‖bb i‖ = 1 := bb.orthonormal.1 i
    rw [inner_hessian_lin4 hu2 hQc hFc hqc, hQ, hb i, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hbi, inner_hessian_tangentData, real_inner_comm]
    have hli : (lam i)⁻¹ * lam i = 1 := inv_mul_cancel₀ (hlam i).ne'
    have hl0 : 0 < (lam i)⁻¹ := inv_pos.2 (hlam i)
    have ht : |⟪τ, bb i⟫_ℝ| ≤ 1 :=
      (abs_real_inner_le_norm _ _).trans (by rw [hbi, mul_one]; exact hτ)
    have he : |⟪e, bb i⟫_ℝ| ≤ 1 :=
      (abs_real_inner_le_norm _ _).trans (by rw [hbi, h.norm_e]; norm_num)
    have hste : σ * (⟪τ, bb i⟫_ℝ * ⟪e, bb i⟫_ℝ) ≤ 1 := (le_abs_self _).trans (by
      rw [abs_mul, abs_mul]
      calc |σ| * (|⟪τ, bb i⟫_ℝ| * |⟪e, bb i⟫_ℝ|) ≤ 1 * (1 * 1) :=
            mul_le_mul hσ (mul_le_mul ht he (abs_nonneg _) zero_le_one) (by positivity)
              zero_le_one
        _ = 1 := by norm_num)
    have h2δ := mul_le_mul_of_nonneg_left hste (by positivity : (0 : ℝ) ≤ 2 * δ)
    have hX' : -σ * (-2 * δ * ⟪τ, bb i⟫_ℝ * ⟪e, bb i⟫_ℝ) ≤ 1 := by
      calc -σ * (-2 * δ * ⟪τ, bb i⟫_ℝ * ⟪e, bb i⟫_ℝ) = 2 * δ * (σ * (⟪τ, bb i⟫_ℝ *
            ⟪e, bb i⟫_ℝ)) := by ring
        _ ≤ 2 * δ * 1 := h2δ
        _ ≤ 1 := by linarith
    have hq : (lam i)⁻¹ * (-σ * (-2 * δ * ⟪τ, bb i⟫_ℝ * ⟪e, bb i⟫_ℝ)) ≤ (lam i)⁻¹ * mixEps n k :=
      mul_le_mul_of_nonneg_left (by linarith) hl0.le
    simp only [hc, hFi]
    have hBl : mixB n k * ((lam i)⁻¹ * lam i) = mixB n k := by rw [hli, mul_one]
    linarith [hq, hBl]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  have hF0 : ∑ i, (lam i)⁻¹ * Fi i = 0 :=
    h.sum_inv_mul_hessian_tangentField hx τ hb hlam
  have hcs : ∑ i, c i ^ 2 = 1 := sum_inner_sq_eq_one bb hν
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp at hcs
    · exact h0
  have hB := h.mixB_pos (n := n)
  have hΓ : 0 < mixB n k * n := mul_pos hB (by exact_mod_cast hn)
  have hratio : mixB n k * n / mixEps n k = 2 * n / barrierEps k := by
    have := barrierEps_pos hk
    have : 0 < mixEps n k := by linarith
    rw [mixB]; field_simp
  have hA : 2 * (mixB n k * n) * ((mixB n k * n / mixEps n k) ^ (n - 1) + 1) ≤
      2 * mixM n k := by
    rw [hratio]; have := h.mixM_first_le (n := n); nlinarith
  have hlt := lt_mul_sum_inv_add hlam hprod hcs (by linarith) hΓ hA
  have hrhs : ∑ i, (mixB n k - mixEps n k * (lam i)⁻¹ - 2 * mixM n k * ((lam i)⁻¹ * c i ^ 2) +
      σ * ((lam i)⁻¹ * Fi i)) = mixB n k * n - (mixEps n k * ∑ i, (lam i)⁻¹ +
        2 * mixM n k * ∑ i, (lam i)⁻¹ * c i ^ 2) + σ * ∑ i, (lam i)⁻¹ * Fi i := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hrhs, hF0] at hsum
  linarith

/-- One side of the comparison: `0 ≤ ∂_ν (h + σ φ)(x₀)`. -/
theorem mix_one_sided (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2) {x₀ : E}
    (hx₀ : rhoDelta δ e x₀ = 0) (hx₀k : ‖x₀‖ ≤ k / 4) {τ : E} (hτe : ⟪τ, e⟫_ℝ = 0)
    (hτ : ‖τ‖ ≤ 1) {σ : ℝ} (hσ : |σ| ≤ 1) :
    0 ≤ mixB n k * (fderiv ℝ u x₀ (faceNormal δ e x₀) -
        fderiv ℝ (faceQuad e) x₀ (faceNormal δ e x₀)) + mixM n k * (k / 2) +
      σ * fderiv ℝ (tangentPhi δ e τ u) x₀ (faceNormal δ e x₀) := by
  have hk := h.k_pos
  have hs : (0 : ℝ) < k / 4 := by positivity
  have hν := norm_faceNormal h.norm_e hx₀
  have hx₀k' : ‖x₀‖ < k := by linarith [norm_nonneg x₀]
  have hx₀c : x₀ ∈ closure Ω :=
    frontier_subset_closure (h.mem_frontier_of_rhoDelta_eq_zero hx₀k' hx₀)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : E → ℝ,
      ψ = fun y => mixBarrier n δ k e x₀ u y + σ * tangentPhi δ e τ u y := ⟨_, rfl⟩
  have hψ2 : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 ψ x := fun x hx => by
    rw [hψ]
    exact (h.contDiffAt_mixBarrier x₀ hx).add (contDiffAt_const.mul (h.contDiffAt_tangentPhi τ hx))
  have hG : closure (Ω ∩ ball x₀ (k / 4)) ⊆ closure Ω := closure_mono inter_subset_left
  have hnn := nonneg_of_frontier_nonneg (h.isOpen.inter isOpen_ball)
    (h.isBounded.subset inter_subset_left) (ψ := ψ)
    (fun x hx => (hψ2 x (hG hx)).continuousAt.continuousWithinAt)
    (fun x hx => hψ2 x (subset_closure hx.1))
    (fun x hx => by rw [hψ]; exact h.exists_neg_mixPsi hδ2 x₀ hτ hσ hν hx.1)
    (fun y hy => by rw [hψ]; exact h.mixPsi_nonneg_of_frontier hδ2 hx₀ hx₀k hτe hτ hσ hy)
  have hψx₀ : ψ x₀ = 0 := by
    rw [hψ]
    simp only [mixBarrier, h.tangentPhi_eq_zero hx₀k' hx₀ hτe, sub_self, map_zero, norm_zero,
      inner_zero_left]
    ring
  have hgrad : gradient (rhoDelta δ e) x₀ ≠ 0 := by
    rw [gradient_rhoDelta, neg_ne_zero]
    intro h0; rw [h0, norm_zero] at hν; exact zero_ne_one hν
  have hmin := fderiv_nonneg_of_min_on_sublevel (O := ball x₀ (k / 4)) isOpen_ball
    (mem_ball_self hs) hx₀ ((contDiff_rhoDelta δ e (m := 1)).differentiable (by norm_num) x₀) hgrad
    ((hψ2 x₀ hx₀c).differentiableAt (by norm_num))
    (fun y hy hρy => by
      rw [hψx₀]
      have hyx : ‖y - x₀‖ < k / 4 := by rwa [mem_ball, dist_eq_norm] at hy
      have hyk : ‖y‖ < k := by have := norm_le_of_sub_le hyx.le; linarith
      exact hnn y (subset_closure ⟨h.mem_of_lt y hyk hρy, hy⟩))
    (e := faceNormal δ e x₀)
    (by rw [gradient_rhoDelta, inner_neg_left, real_inner_self_eq_norm_sq, hν]; norm_num)
  have hdm := ((h.contDiffAt_mixBarrier x₀ hx₀c).differentiableAt (by norm_num)).hasFDerivAt
  have hdφ := ((h.contDiffAt_tangentPhi τ hx₀c).differentiableAt (by norm_num)).hasFDerivAt
  have hd := (hdm.add (hdφ.const_mul σ)).congr_of_eventuallyEq (f₁ := ψ)
    (Filter.Eventually.of_forall fun y => by rw [hψ]; rfl)
  rw [hd.fderiv, add_apply, smul_apply, smul_eq_mul,
    fderiv_mixBarrier_apply ((h.contDiffAt hx₀c).differentiableAt (by norm_num)) hν] at hmin
  exact hmin

/-- The normal slope `μ = ∂_ν (u - g)(x₀)` at a face point: `|μ| ≤ C + 1`. -/
theorem abs_faceSlope_le (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2) {x₀ : E}
    (hx₀ : rhoDelta δ e x₀ = 0) (hx₀k : ‖x₀‖ ≤ k / 4) :
    |fderiv ℝ u x₀ (faceNormal δ e x₀) - fderiv ℝ (faceQuad e) x₀ (faceNormal δ e x₀)| ≤
      lipConst n k + 1 := by
  have hk := h.k_pos
  have hν := norm_faceNormal h.norm_e hx₀
  have hx₀k' : ‖x₀‖ < k := by linarith [norm_nonneg x₀]
  have hx₀c : x₀ ∈ closure Ω :=
    frontier_subset_closure (h.mem_frontier_of_rhoDelta_eq_zero hx₀k' hx₀)
  have hg := h.norm_gradient_le hδ2 hx₀c (by linarith)
  rw [norm_gradient_eq_norm_fderiv] at hg
  have hDu : |fderiv ℝ u x₀ (faceNormal δ e x₀)| ≤ lipConst n k := by
    calc |fderiv ℝ u x₀ (faceNormal δ e x₀)| = ‖fderiv ℝ u x₀ (faceNormal δ e x₀)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ u x₀‖ * ‖faceNormal δ e x₀‖ := le_opNorm _ _
      _ ≤ lipConst n k := by rw [hν, mul_one]; exact hg
  have hDg : |fderiv ℝ (faceQuad e) x₀ (faceNormal δ e x₀)| ≤ 1 := by
    rw [fderiv_faceQuad_apply]
    have a1 := abs_real_inner_le_norm x₀ (faceNormal δ e x₀)
    have a2 := abs_real_inner_le_norm x₀ e
    have a3 := abs_real_inner_le_norm e (faceNormal δ e x₀)
    rw [hν, mul_one] at a1 a3
    rw [h.norm_e, mul_one] at a2
    rw [h.norm_e] at a3
    have a4 : |⟪x₀, e⟫_ℝ * ⟪e, faceNormal δ e x₀⟫_ℝ| ≤ ‖x₀‖ := by
      rw [abs_mul]
      calc |⟪x₀, e⟫_ℝ| * |⟪e, faceNormal δ e x₀⟫_ℝ| ≤ ‖x₀‖ * 1 :=
            mul_le_mul a2 a3 (abs_nonneg _) (norm_nonneg _)
        _ = ‖x₀‖ := mul_one _
    have hk1 := h.k_le_one
    rw [abs_le] at a1 a4 ⊢
    constructor <;> linarith [a1.1, a1.2, a4.1, a4.2]
  rw [abs_le] at hDu hDg ⊢
  constructor <;> linarith [hDu.1, hDu.2, hDg.1, hDg.2]

/-- **[S] Prop. 6.1, Step 2: the mixed derivatives.** At a face point `x₀` with
`|x₀| ≤ k/4` and `0 ≤ δ ≤ 1/2`, for `τ ⊥ e`, `|τ| ≤ 1`:
`|∂_ν (T_τ u - T_τ g)(x₀)| ≤ C_mix(n, k)`. -/
theorem abs_fderiv_tangentPhi_le (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2)
    {x₀ : E} (hx₀ : rhoDelta δ e x₀ = 0) (hx₀k : ‖x₀‖ ≤ k / 4) {τ : E} (hτe : ⟪τ, e⟫_ℝ = 0)
    (hτ : ‖τ‖ ≤ 1) :
    |fderiv ℝ (tangentPhi δ e τ u) x₀ (faceNormal δ e x₀)| ≤ mixConst n k := by
  have h1 := h.mix_one_sided hδ2 hx₀ hx₀k hτe hτ (σ := 1) (by norm_num)
  have h2 := h.mix_one_sided hδ2 hx₀ hx₀k hτe hτ (σ := -1) (by norm_num)
  have hμ0 := h.abs_faceSlope_le hδ2 hx₀ hx₀k
  have hB := h.mixB_pos (n := n)
  have hμ : mixB n k * (fderiv ℝ u x₀ (faceNormal δ e x₀) -
      fderiv ℝ (faceQuad e) x₀ (faceNormal δ e x₀)) ≤ mixB n k * (lipConst n k + 1) := by
    apply mul_le_mul_of_nonneg_left _ hB.le
    linarith [(abs_le.1 hμ0).2]
  rw [mixConst, abs_le]
  constructor <;> linarith

end HalfDomainSetting

end MongeAmpere.HalfDomainPogorelov

end
