/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorW2p.IsSmoothUniformlyConvexDomain
public import MongeAmpere.Basic.Hessian
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
import MongeAmpere.Dirichlet.Smooth.Estimate.LogDensityLowerBound
import MongeAmpere.Dirichlet.Smooth.Estimate.BoundaryHessianBound
import MongeAmpere.Dirichlet.Smooth.Estimate.BoundaryLinearAlgebra
import MongeAmpere.Dirichlet.Smooth.Estimate.GradientBound
import MongeAmpere.Elliptic.EvansKrylov.InteriorC11
import MongeAmpere.Viscosity.Stability
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Global `C²` bound along the continuity path

Chains the `C¹` estimate `exists_C1_bound`, the boundary `C²` estimate
`exists_boundary_C2_bound` and the reduction `exists_continuityPath_C2_reduction` of the global
`C²` bound to the boundary:

* `norm_fderiv_log_path_le`: `‖∇ log f_t‖ ≤ K₁ / Λ₁` for `f_t = (1 - t) d + t Λ ≥ Λ₁`,
  `‖∇d‖ ≤ K₁`, `t ∈ [0, 1]`;
* `inner_ge_of_det_ge`: a symmetric `0 ≤ H ≤ K` with `det H ≥ Λ₁` satisfies
  `H ≥ Λ₁ / (2ⁿ K^{n-1})`;
* `exists_continuityPath_C2_bound`: along the continuity path every convex `C⁴` solution `w`
  of `det D²w = f_t` in `U`, `w = g` on `∂U` satisfies `‖D²w‖ ≤ K₂` and
  `D²w ≥ Λ₁ / (2ⁿ K₂^{n-1})` on `closure U`, with `K₂` independent of `t` and `w`.
-/

public section

namespace MongeAmpere

open Set Filter Topology Metric
open scoped InnerProductSpace ContDiff

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Lower eigenvalue bound from a determinant lower bound and an upper bound. -/
theorem inner_ge_of_det_ge [NeZero n] {H : E →L[ℝ] E}
    (hH : ∀ u v, ⟪H u, v⟫_ℝ = ⟪u, H v⟫_ℝ) (hpsd : ∀ v, 0 ≤ ⟪H v, v⟫_ℝ) {K Λ₁ : ℝ}
    (hK : 0 < K) (hle : ∀ v, ⟪H v, v⟫_ℝ ≤ K * ‖v‖ ^ 2) (hdet : Λ₁ ≤ H.det) (v : E) :
    Λ₁ / (2 ^ n * K ^ (n - 1)) * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ := by
  have hc : 0 < 2 ^ n * K ^ (n - 1) := by positivity
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  set u := ‖v‖⁻¹ • v with hu
  have hu1 : ‖u‖ = 1 := by rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h1 := det_le_of_inner_le hH hpsd hK hle hu1
  have h2 : ⟪H u, u⟫_ℝ = ‖v‖⁻¹ ^ 2 * ⟪H v, v⟫_ℝ := by
    rw [hu, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
  have h3 : Λ₁ / (2 ^ n * K ^ (n - 1)) ≤ ⟪H u, u⟫_ℝ := by
    rw [div_le_iff₀ hc]; nlinarith
  rw [h2] at h3
  have h4 : ‖v‖ ^ 2 * ‖v‖⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hn.ne', one_pow]
  calc Λ₁ / (2 ^ n * K ^ (n - 1)) * ‖v‖ ^ 2
      ≤ ‖v‖⁻¹ ^ 2 * ⟪H v, v⟫_ℝ * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    _ = ⟪H v, v⟫_ℝ := by rw [mul_comm, ← mul_assoc, h4, one_mul]

/-- Gradient bound for `log f_t` on the continuity path. -/
theorem norm_fderiv_log_path_le {S : Set E} (hS : IsOpen S) {d : E → ℝ}
    (hd : ContDiffOn ℝ ∞ d S) {t Λ Λ₁ K₁ : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hΛ₁ : 0 < Λ₁)
    {x : E} (hx : x ∈ S) (hfx : Λ₁ ≤ (1 - t) * d x + t * Λ) (hK₁ : ‖fderiv ℝ d x‖ ≤ K₁) :
    ‖fderiv ℝ (fun y => Real.log ((1 - t) * d y + t * Λ)) x‖ ≤ K₁ / Λ₁ := by
  have hpos : 0 < (1 - t) * d x + t * Λ := hΛ₁.trans_le hfx
  have hdx : DifferentiableAt ℝ d x :=
    (hd.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)
  have hF : HasFDerivAt (fun y => (1 - t) * d y + t * Λ) ((1 - t) • fderiv ℝ d x) x :=
    (hdx.hasFDerivAt.const_mul (1 - t)).add_const (t * Λ)
  rw [(hF.log hpos.ne').fderiv]
  have ht1 : |1 - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have hK0 : 0 ≤ K₁ := (norm_nonneg _).trans hK₁
  calc ‖((1 - t) * d x + t * Λ)⁻¹ • (1 - t) • fderiv ℝ d x‖
      = ((1 - t) * d x + t * Λ)⁻¹ * (|1 - t| * ‖fderiv ℝ d x‖) := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 hpos)]
    _ ≤ Λ₁⁻¹ * (1 * K₁) := by
        gcongr
    _ = K₁ / Λ₁ := by ring

/-- **Uniform global `C²` bound and uniform ellipticity along the continuity
path.** Data as in `exists_continuityPath_C2_reduction` (from `exists_continuityPath_data`
with `d = det D²w₀`). There is `K₂ > 0` such that for every `t ∈ [0, 1]` and every convex `w`,
`C⁴` on an open `O ⊇ closure U`, with `det D²w = f_t` in `U` and `w = g` on `∂U`:
`‖D²w x‖ ≤ K₂` and `D²w x ≥ Λ₁ / (2ⁿ K₂^{n-1})` for `x ∈ closure U`. -/
theorem exists_continuityPath_C2_bound [NeZero n] {U : Set E}
    (hU : MongeAmpere.IsSmoothUniformlyConvexDomain U) {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    {S : Set E} (hS : IsOpen S) (hUS : closure U ⊆ S) {d : E → ℝ} (hd : ContDiffOn ℝ ∞ d S)
    {Λ Λ₁ Λ₂ : ℝ} (hΛ₁ : 0 < Λ₁)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closure U,
      Λ₁ ≤ (1 - t) * d x + t * Λ ∧ (1 - t) * d x + t * Λ ≤ Λ₂) :
    ∃ K₂ : ℝ, 0 < K₂ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ (O : Set E) (w : E → ℝ), IsOpen O →
      closure U ⊆ O → ContDiffOn ℝ 4 w O → ConvexOn ℝ (closure U) w →
      (∀ x ∈ U, (fderiv ℝ (gradient w) x).det = (1 - t) * d x + t * Λ) →
      (∀ x ∈ frontier U, w x = g x) →
      ∀ x ∈ closure U, ‖fderiv ℝ (gradient w) x‖ ≤ K₂ ∧
        ∀ v : E, Λ₁ / (2 ^ n * K₂ ^ (n - 1)) * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient w) x v, v⟫_ℝ := by
  have hUo : IsOpen U := hU.1
  have hUb : Bornology.IsBounded U := hU.2.2.1
  obtain ⟨K₁, KK₂, -, -, hK⟩ :=
    exists_fderiv_bounds_of_contDiffOn hS hUb.isCompact_closure hUS hd
  obtain ⟨C₁, hC₁⟩ := exists_C1_bound hU hg Λ₂
  obtain ⟨CB, hCB⟩ := exists_boundary_C2_bound hU hg Λ₁ Λ₂ (K₁ / Λ₁) C₁ hΛ₁
  obtain ⟨KR, hKR⟩ := exists_continuityPath_C2_reduction hU hg hS hUS hd hΛ₁ hf
  refine ⟨max (CB + KR) 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    fun t ht O w hO hUO hw hwc hdet hwg => ?_⟩
  set K₂ := max (CB + KR) 1 with hK₂
  have hK₂0 : 0 < K₂ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hUO' : U ⊆ O := subset_closure.trans hUO
  have h2 : ContDiffOn ℝ 2 w O := hw.of_le (by norm_num)
  have hw2 : ∀ y ∈ O, ContDiffAt ℝ 2 w y := fun y hy => h2.contDiffAt (hO.mem_nhds hy)
  -- inputs of the boundary estimate
  have hC1 := hC₁ w (h2.continuousOn.mono hUO) (h2.mono hUO') hwc
    (fun x hx => (hdet x hx).trans_le (hf t ht x (subset_closure hx)).2) hwg
    (fun x hx => (hw2 x (hUO (frontier_subset_closure hx))).differentiableAt (by norm_num))
  have hgrad : ∀ x ∈ closure U, ‖gradient w x‖ ≤ C₁ := fun x hx =>
    le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hC1 x hx)
  have hlog : ∀ x ∈ U,
      ‖fderiv ℝ (fun y => Real.log (fderiv ℝ (gradient w) y).det) x‖ ≤ K₁ / Λ₁ := by
    intro x hx
    have hev : (fun y => Real.log (fderiv ℝ (gradient w) y).det) =ᶠ[𝓝 x]
        fun y => Real.log ((1 - t) * d y + t * Λ) := by
      filter_upwards [hUo.mem_nhds hx] with y hy
      rw [hdet y hy]
    rw [hev.fderiv_eq]
    exact norm_fderiv_log_path_le hS hd ht hΛ₁ (hUS (subset_closure hx))
      (hf t ht x (subset_closure hx)).1 (hK x (subset_closure hx)).1
  have hbd := hCB O w hO hUO (hw.of_le (by norm_num)) hwc
    (fun x hx => (hf t ht x (subset_closure hx)).1.trans_eq (hdet x hx).symm)
    (fun x hx => (hdet x hx).trans_le (hf t ht x (subset_closure hx)).2) hlog hwg hgrad
  have hup := hKR t ht O w CB hO hUO hw hwc hdet hwg hbd
  -- continuity of the Hessian on `O`
  have hHc : ContinuousOn (hessian w) O :=
    (MongeAmpere.contDiffOn_hessian_of_four hO hw).continuousOn
  have hpsdU : ∀ y ∈ U, ∀ v, 0 ≤ ⟪hessian w y v, v⟫_ℝ := fun y hy v =>
    hessian_inner_nonneg_of_convexOn (hw2 y (hUO' hy))
      ⟨closure U, mem_of_superset (hUo.mem_nhds hy) subset_closure, hwc⟩ v
  have hpsd : ∀ y ∈ closure U, ∀ v, 0 ≤ ⟪hessian w y v, v⟫_ℝ := fun y hy v =>
    le_on_closure_of_continuousOn hUO continuousOn_const
      ((hHc.clm_apply continuousOn_const).inner continuousOn_const)
      (fun z hz => hpsdU z hz v) y hy
  have hfc : ContinuousOn (fun y => (1 - t) * d y + t * Λ) S :=
    (continuousOn_const.mul hd.continuousOn).add continuousOn_const
  have hdetc : ContinuousOn (fun y => (hessian w y).det) O :=
    ContinuousLinearMap.continuous_det.comp_continuousOn hHc
  have hdet1 : ∀ y ∈ closure U, Λ₁ ≤ (hessian w y).det := by
    intro y hy
    refine le_on_closure_of_continuousOn hUO continuousOn_const hdetc (fun z hz => ?_) y hy
    exact (hf t ht z (subset_closure hz)).1.trans_eq (hdet z hz).symm
  intro x hx
  have hxO : x ∈ O := hUO hx
  have hsymm : ∀ u v, ⟪hessian w x u, v⟫_ℝ = ⟪u, hessian w x v⟫_ℝ :=
    hessian_inner_symm (hw2 x hxO)
  have hle : ∀ v, ⟪hessian w x v, v⟫_ℝ ≤ K₂ * ‖v‖ ^ 2 :=
    MongeAmpere.inner_le_mul_norm_sq_of_unit fun e he =>
      (hup x hx e he).trans (le_max_left _ _)
  refine ⟨?_, inner_ge_of_det_ge hsymm (hpsd x hx) hK₂0 hle (hdet1 x hx)⟩
  refine MongeAmpere.norm_le_of_abs_inner_le (isSelfAdjoint_hessian (hw2 x hxO)) hK₂0.le fun e => ?_
  rw [abs_of_nonneg (hpsd x hx e)]
  exact hle e

end MongeAmpere

end
