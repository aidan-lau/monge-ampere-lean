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
import MongeAmpere.Dirichlet.Smooth.Continuity.Path
import MongeAmpere.Dirichlet.Smooth.Estimate.GradientBound
import MongeAmpere.Dirichlet.Smooth.Estimate.HessianBoundOfBoundary
import MongeAmpere.Dirichlet.Smooth.Domain.Basic
import MongeAmpere.Viscosity.Stability
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Lower bound for `D²(log f_t)` on the path

* `fderiv_fderiv_log_apply`: `D²(log F)[e, e] = D²F[e, e] / F - (DF e)² / F²`;
* `neg_le_fderiv_fderiv_log`: hence `D²(log F)[e, e] ≥ -K₂/Λ₁ - K₁²/Λ₁²` for unit `e` when
  `F ≥ Λ₁ > 0`, `‖DF‖ ≤ K₁`, `‖D²F‖ ≤ K₂`;
* `exists_continuityPath_logDet_lowerBound`: on the continuity path of `Path.lean`
  (`exists_continuityPath_data`) the right-hand sides `f_t = (1 - t) det D²w₀ + t Λ` satisfy
  `D²(log f_t)[e, e] ≥ -C_F` in `U` uniformly in `t ∈ [0, 1]` and unit `e`;
* `exists_continuityPath_C2_reduction`: on the path, a boundary bound `D²w[e, e] ≤ C₂` on `∂U`
  for a convex `C⁴` solution `w` of `det D²w = f_t`, `w = g` on `∂U` implies
  `D²w[e, e] ≤ C₂ + K` on `closure U`, with `K` independent of `t`, `w` and `C₂`.
-/

public section

namespace MongeAmpere

open Set Filter Topology Metric
open scoped InnerProductSpace ContDiff

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Second derivative of `log F` along a direction. -/
theorem fderiv_fderiv_log_apply {F : E → ℝ} {x : E} (hF : ContDiffAt ℝ 2 F x) (hpos : 0 < F x)
    (e : E) :
    fderiv ℝ (fderiv ℝ (fun y => Real.log (F y))) x e e =
      fderiv ℝ (fderiv ℝ F) x e e / F x - (fderiv ℝ F x e) ^ 2 / F x ^ 2 := by
  have hev1 : ∀ᶠ y in 𝓝 x, 0 < F y ∧ DifferentiableAt ℝ F y := by
    filter_upwards [hF.continuousAt.eventually (lt_mem_nhds hpos),
      hF.eventually (by simp)] with y h1 h2
    exact ⟨h1, h2.differentiableAt (by simp)⟩
  have hev : fderiv ℝ (fun y => Real.log (F y)) =ᶠ[𝓝 x] fun y => (F y)⁻¹ • fderiv ℝ F y := by
    filter_upwards [hev1] with y hy
    exact (hy.2.hasFDerivAt.log hy.1.ne').fderiv
  have hd1 : DifferentiableAt ℝ F x := hF.differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hinv : HasFDerivAt (fun y => (F y)⁻¹) ((-(F x ^ 2)⁻¹) • fderiv ℝ F x) x :=
    (hasDerivAt_inv hpos.ne').comp_hasFDerivAt x hd1.hasFDerivAt
  have hprod : HasFDerivAt (fun y => (F y)⁻¹ • fderiv ℝ F y) _ x := hinv.smul hd2.hasFDerivAt
  rw [hev.fderiv_eq, hprod.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, neg_apply, smul_eq_mul, neg_smul]
  field_simp
  ring

/-- Lower bound for `D²(log F)[e, e]`, `e` a unit vector. -/
theorem neg_le_fderiv_fderiv_log {F : E → ℝ} {x : E} (hF : ContDiffAt ℝ 2 F x) {Λ₁ K₁ K₂ : ℝ}
    (hΛ₁ : 0 < Λ₁) (hFx : Λ₁ ≤ F x) (h1 : ‖fderiv ℝ F x‖ ≤ K₁)
    (h2 : ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K₂) {e : E} (he : ‖e‖ = 1) :
    -(K₂ / Λ₁ + K₁ ^ 2 / Λ₁ ^ 2) ≤ fderiv ℝ (fderiv ℝ (fun y => Real.log (F y))) x e e := by
  have hpos : 0 < F x := hΛ₁.trans_le hFx
  rw [fderiv_fderiv_log_apply hF hpos e]
  have ha : |fderiv ℝ F x e| ≤ K₁ := by
    have := (fderiv ℝ F x).le_opNorm e
    rw [he, mul_one, Real.norm_eq_abs] at this
    exact this.trans h1
  have hb : |fderiv ℝ (fderiv ℝ F) x e e| ≤ K₂ := by
    have := ((fderiv ℝ (fderiv ℝ F) x) e).le_opNorm e
    have h' := (fderiv ℝ (fderiv ℝ F) x).le_opNorm e
    rw [he, mul_one] at this h'
    rw [← Real.norm_eq_abs]
    exact this.trans (h'.trans h2)
  have hK2 : 0 ≤ K₂ := (abs_nonneg _).trans hb
  have t1 : -(K₂ / Λ₁) ≤ fderiv ℝ (fderiv ℝ F) x e e / F x := by
    rw [neg_le, ← neg_div]
    calc -fderiv ℝ (fderiv ℝ F) x e e / F x ≤ K₂ / F x :=
          div_le_div_of_nonneg_right (by linarith [(abs_le.1 hb).1]) hpos.le
      _ ≤ K₂ / Λ₁ := div_le_div_of_nonneg_left hK2 hΛ₁ hFx
  have t2 : (fderiv ℝ F x e) ^ 2 / F x ^ 2 ≤ K₁ ^ 2 / Λ₁ ^ 2 := by
    have hsq : (fderiv ℝ F x e) ^ 2 ≤ K₁ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    calc (fderiv ℝ F x e) ^ 2 / F x ^ 2 ≤ K₁ ^ 2 / F x ^ 2 :=
          div_le_div_of_nonneg_right hsq (by positivity)
      _ ≤ K₁ ^ 2 / Λ₁ ^ 2 :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            (pow_le_pow_left₀ hΛ₁.le hFx 2)
  linarith

/-- `C²` bounds for a smooth function on a compact subset of an open set. -/
theorem exists_fderiv_bounds_of_contDiffOn {S K : Set E} (hS : IsOpen S) (hK : IsCompact K)
    (hKS : K ⊆ S) {d : E → ℝ} (hd : ContDiffOn ℝ ∞ d S) :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ ∀ x ∈ K, ‖fderiv ℝ d x‖ ≤ K₁ ∧
      ‖fderiv ℝ (fderiv ℝ d) x‖ ≤ K₂ := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ d) S := hd.fderiv_of_isOpen hS le_rfl
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (h1.continuousOn.mono hKS)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    ((h1.continuousOn_fderiv_of_isOpen hS (by simp)).mono hKS)
  exact ⟨max A 0, max B 0, le_max_right _ _, le_max_right _ _, fun x hx =>
    ⟨(hA x hx).trans (le_max_left _ _), (hB x hx).trans (le_max_left _ _)⟩⟩

/-- **Lower bound for `D²(log f_t)` on the continuity path.** Let `d` be smooth on an open
`S ⊇ closure U` (`U` bounded) and `f_t = (1 - t) d + t Λ ≥ Λ₁ > 0` on `closure U` for
`t ∈ [0, 1]`. Then `D²(log f_t)[e, e] ≥ -C_F` in `U` for all `t ∈ [0, 1]` and unit `e`. -/
theorem exists_logPath_lowerBound {U S : Set E} (hUb : Bornology.IsBounded U) (hS : IsOpen S)
    (hUS : closure U ⊆ S) {d : E → ℝ} (hd : ContDiffOn ℝ ∞ d S) {Λ Λ₁ : ℝ} (hΛ₁ : 0 < Λ₁)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closure U, Λ₁ ≤ (1 - t) * d x + t * Λ) :
    ∃ CF : ℝ, 0 ≤ CF ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, ∀ e : E, ‖e‖ = 1 →
      -CF ≤ fderiv ℝ (fderiv ℝ (fun y => Real.log ((1 - t) * d y + t * Λ))) x e e := by
  obtain ⟨K₁, K₂, hK₁, hK₂, hK⟩ :=
    exists_fderiv_bounds_of_contDiffOn hS hUb.isCompact_closure hUS hd
  refine ⟨K₂ / Λ₁ + K₁ ^ 2 / Λ₁ ^ 2, by positivity, fun t ht x hx e he => ?_⟩
  have hxS : x ∈ S := hUS (subset_closure hx)
  have h2le : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hdx : ContDiffAt ℝ ∞ d x := hd.contDiffAt (hS.mem_nhds hxS)
  set F : E → ℝ := fun y => (1 - t) * d y + t * Λ with hFdef
  have hF : ContDiffAt ℝ 2 F x :=
    (contDiffAt_const.mul (hdx.of_le h2le)).add contDiffAt_const
  have ht1 : |1 - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have hDF : ∀ y ∈ S, fderiv ℝ F y = (1 - t) • fderiv ℝ d y := by
    intro y hy
    have hdy : DifferentiableAt ℝ d y :=
      (hd.contDiffAt (hS.mem_nhds hy)).differentiableAt (by simp)
    exact (((hdy.hasFDerivAt.const_mul (1 - t)).add_const (t * Λ))).fderiv
  have hevD : fderiv ℝ F =ᶠ[𝓝 x] fun y => (1 - t) • fderiv ℝ d y := by
    filter_upwards [hS.mem_nhds hxS] with y hy using hDF y hy
  have hdd : DifferentiableAt ℝ (fderiv ℝ d) x :=
    (hdx.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hD2F : fderiv ℝ (fderiv ℝ F) x = (1 - t) • fderiv ℝ (fderiv ℝ d) x := by
    rw [hevD.fderiv_eq]
    exact (hdd.hasFDerivAt.const_smul (1 - t)).fderiv
  have hb := hK x (subset_closure hx)
  refine neg_le_fderiv_fderiv_log hF hΛ₁ (hf t ht x (subset_closure hx)) ?_ ?_ he
  · rw [hDF x hxS]
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs]
    exact (mul_le_mul ht1 hb.1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [hD2F]
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs]
    exact (mul_le_mul ht1 hb.2 (ContinuousLinearMap.opNorm_nonneg _) zero_le_one).trans_eq
      (one_mul _)

/-- **On the continuity path, a global `C²` bound reduces to a boundary `C²`
bound.** Let `U` be a smooth uniformly convex domain, `g` smooth, `d` smooth on an open
`S ⊇ closure U` with `Λ₁ ≤ f_t := (1 - t) d + t Λ ≤ Λ₂` on `closure U` for `t ∈ [0, 1]`
(the data of `exists_continuityPath_data`, with `d = det D²w₀`). There is `K` such that for
every `t ∈ [0, 1]` and every convex `w ∈ C⁴` on an open `O ⊇ closure U` with `det D²w = f_t` in
`U` and `w = g` on `∂U`, a bound `D²w[e, e] ≤ C₂` on `∂U` (unit `e`) implies
`D²w[e, e] ≤ C₂ + K` on `closure U`. -/
theorem exists_continuityPath_C2_reduction [NeZero n] {U : Set E}
    (hU : MongeAmpere.IsSmoothUniformlyConvexDomain U) {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    {S : Set E} (hS : IsOpen S) (hUS : closure U ⊆ S) {d : E → ℝ} (hd : ContDiffOn ℝ ∞ d S)
    {Λ Λ₁ Λ₂ : ℝ} (hΛ₁ : 0 < Λ₁)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closure U,
      Λ₁ ≤ (1 - t) * d x + t * Λ ∧ (1 - t) * d x + t * Λ ≤ Λ₂) :
    ∃ K : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ (O : Set E) (w : E → ℝ) (C₂ : ℝ), IsOpen O →
      closure U ⊆ O → ContDiffOn ℝ 4 w O → ConvexOn ℝ (closure U) w →
      (∀ x ∈ U, (fderiv ℝ (gradient w) x).det = (1 - t) * d x + t * Λ) →
      (∀ x ∈ frontier U, w x = g x) →
      (∀ x ∈ frontier U, ∀ e : E, ‖e‖ = 1 → ⟪fderiv ℝ (gradient w) x e, e⟫_ℝ ≤ C₂) →
      ∀ x ∈ closure U, ∀ e : E, ‖e‖ = 1 → ⟪fderiv ℝ (gradient w) x e, e⟫_ℝ ≤ C₂ + K := by
  have hUo : IsOpen U := hU.1
  have hUb : Bornology.IsBounded U := hU.2.2.1
  obtain ⟨CF, hCF, hlog⟩ :=
    exists_logPath_lowerBound hUb hS hUS hd hΛ₁ fun t ht x hx => (hf t ht x hx).1
  obtain ⟨C, hC⟩ := exists_C1_bound hU hg Λ₂
  refine ⟨2 * ((CF + 1) / n) * C, fun t ht O w C₂ hO hUO hw hwc hdet hwg hbd => ?_⟩
  have hUO' : U ⊆ O := subset_closure.trans hUO
  have h2 : ContDiffOn ℝ 2 w O := hw.of_le (by norm_num)
  have hC1 := hC w (h2.continuousOn.mono hUO) (h2.mono hUO') hwc
    (fun x hx => (hdet x hx).trans_le (hf t ht x (subset_closure hx)).2) hwg
    (fun x hx => (h2.contDiffAt (hO.mem_nhds (hUO (frontier_subset_closure hx)))).differentiableAt
      (by norm_num))
  have hpsd : ∀ x ∈ U, ∀ v, 0 ≤ ⟪hessian w x v, v⟫_ℝ := fun x hx v =>
    hessian_inner_nonneg_of_convexOn (h2.contDiffAt (hO.mem_nhds (hUO' hx)))
      ⟨closure U, mem_of_superset (hUo.mem_nhds hx) subset_closure, hwc⟩ v
  have hdetpos : ∀ x ∈ U, 0 < (hessian w x).det := fun x hx =>
    hΛ₁.trans_le ((hf t ht x (subset_closure hx)).1.trans_eq (hdet x hx).symm)
  have hF : ∀ x ∈ U, ∀ e : E, ‖e‖ = 1 →
      -CF ≤ fderiv ℝ (fderiv ℝ (fun y => Real.log (hessian w y).det)) x e e := by
    intro x hx e he
    have hev : (fun y => Real.log (hessian w y).det) =ᶠ[𝓝 x]
        fun y => Real.log ((1 - t) * d y + t * Λ) := by
      filter_upwards [hUo.mem_nhds hx] with y hy
      rw [hessian_def, hdet y hy]
    have hev2 : fderiv ℝ (fun y => Real.log (hessian w y).det) =ᶠ[𝓝 x]
        fderiv ℝ (fun y => Real.log ((1 - t) * d y + t * Λ)) := by
      filter_upwards [hev.eventuallyEq_nhds] with y hy using hy.fderiv_eq
    rw [hev2.fderiv_eq]
    exact hlog t ht x hx e he
  have hw0 : ∀ x ∈ closure U, |w x| ≤ C := fun x hx =>
    le_trans (le_add_of_nonneg_right (norm_nonneg _)) (hC1 x hx)
  exact inner_hessian_le_of_frontier hUo hUb hO hUO hw hpsd hdetpos hCF hF hw0 hbd

end MongeAmpere

end
