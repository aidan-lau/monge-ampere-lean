/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Basic.Hessian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import MongeAmpere.Dirichlet.Smooth.Estimate.LinearizedOperatorField
import MongeAmpere.Dirichlet.Smooth.Estimate.Comparison
import MongeAmpere.Dirichlet.Smooth.Domain.ConvexDefiningFunction
import MongeAmpere.Pogorelov.Eigenbasis
import MongeAmpere.Viscosity.ClassicalSolution
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Boundary tools for the boundary `C²` estimate

* `fderiv_eq_zero_of_frontier`: a `C¹` function vanishing on `∂U = {ρ = 0}` (regular level set)
  has zero tangential derivative there (Lagrange multipliers);
* `nonneg_add_barrier`: the barrier argument. If `φ = Dw(·)(a ·) + b ≥ 0` on `∂U`, then
  `φ - A ρ + B (g - w) ≥ 0` on `closure U` for explicit `A`, `B` depending only on the bounds of
  `a`, `b`, `g`, `|∇w|`, `|∇ log det D²w|` and the convexity constant of `ρ`. The proof applies
  the linearized operator `L = tr((D²w)⁻¹ D²·)`: `L w = n`, `L ρ ≥ c tr (D²w)⁻¹`.
-/

public section

namespace MongeAmpere

open Set Filter Topology
open scoped InnerProductSpace

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Points of the regular level set `{ρ = 0}` lie on `∂U` for `U = {ρ < 0} ∩ O`. -/
theorem mem_frontier_of_eq_zero {O U : Set E} (hO : IsOpen O) (hUo : IsOpen U)
    {ρ : E → ℝ} (hUeq : U = {x ∈ O | ρ x < 0}) {x : E} (hxO : x ∈ O) (hρx : ρ x = 0)
    (hd : DifferentiableAt ℝ ρ x) (hne : fderiv ℝ ρ x ≠ 0) : x ∈ frontier U := by
  rw [hUo.frontier_eq]
  refine ⟨?_, fun hx => ?_⟩
  · obtain ⟨e, he⟩ : ∃ e, fderiv ℝ ρ x e ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (ContinuousLinearMap.ext h)
    obtain ⟨e', he'⟩ : ∃ e', fderiv ℝ ρ x e' < 0 := by
      rcases he.lt_or_gt with h | h
      · exact ⟨e, h⟩
      · exact ⟨-e, by rw [map_neg]; linarith⟩
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), x + s • e' ∈ U := by
      filter_upwards [eventually_neg_of_fderiv_neg hd hρx he',
        eventually_add_smul_mem hO hxO e'] with s h1 h2
      rw [hUeq]
      exact ⟨h2, h1⟩
    have ht : Tendsto (fun s : ℝ => x + s • e') (𝓝[>] 0) (𝓝 x) := by
      have hc : Continuous fun s : ℝ => x + s • e' := by fun_prop
      have := hc.tendsto 0
      simp only [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto ht hev
  · rw [hUeq] at hx
    exact absurd hx.2 (by rw [hρx]; exact lt_irrefl 0)

/-- **Tangential derivatives vanish on the boundary.** Let `U = {ρ < 0} ∩ O` with `ρ ∈ C¹(O)`,
`x₀ ∈ ∂U` with `ρ(x₀) = 0` and `∇ρ(x₀) ≠ 0`. If `F` is `C¹` at `x₀` and `F = 0` on `∂U`, then
`DF(x₀) v = 0` for every `v ⊥ ∇ρ(x₀)`. -/
theorem fderiv_eq_zero_of_frontier {O U : Set E} (hO : IsOpen O) (hUo : IsOpen U)
    {ρ F : E → ℝ} (hUeq : U = {x ∈ O | ρ x < 0}) (hρ : ContDiffOn ℝ 1 ρ O) {x₀ : E}
    (hx₀ : x₀ ∈ frontier U) (hx₀O : x₀ ∈ O) (hρ0 : ρ x₀ = 0) (hν : gradient ρ x₀ ≠ 0)
    (hF : ContDiffAt ℝ 1 F x₀) (hF0 : ∀ x ∈ frontier U, F x = 0) {v : E}
    (hv : ⟪gradient ρ x₀, v⟫_ℝ = 0) : fderiv ℝ F x₀ v = 0 := by
  have hne : fderiv ℝ ρ x₀ ≠ 0 := by
    intro h
    apply hν
    simp [gradient, h]
  have hcont : ContinuousAt (fderiv ℝ ρ) x₀ :=
    (hρ.continuousOn_fderiv_of_isOpen hO le_rfl).continuousAt (hO.mem_nhds hx₀O)
  have hev : ∀ᶠ x in 𝓝 x₀, x ∈ O ∧ fderiv ℝ ρ x ≠ 0 :=
    (hO.eventually_mem hx₀O).and (hcont.eventually_ne hne)
  have hext : IsLocalExtrOn F {x | ρ x = ρ x₀} x₀ := by
    refine IsMaxFilter.isExtrFilter ?_
    change ∀ᶠ x in 𝓝[{x | ρ x = ρ x₀}] x₀, F x ≤ F x₀
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with x hx hxs
    have hxs' : ρ x = 0 := by rw [hxs, hρ0]
    have hd : DifferentiableAt ℝ ρ x :=
      (hρ.contDiffAt (hO.mem_nhds hx.1)).differentiableAt (by simp)
    rw [hF0 x (mem_frontier_of_eq_zero hO hUo hUeq hx.1 hxs' hd hx.2), hF0 x₀ hx₀]
  have hρx : ContDiffAt ℝ 1 ρ x₀ := hρ.contDiffAt (hO.mem_nhds hx₀O)
  have hρs := hρx.hasStrictFDerivAt (hρx.differentiableAt (by simp)).hasFDerivAt (by simp)
  have hFs := hF.hasStrictFDerivAt (hF.differentiableAt (by simp)).hasFDerivAt (by simp)
  obtain ⟨a, b, hab, hsum⟩ := hext.exists_multipliers_of_hasStrictFDerivAt_1d hρs hFs
  have hsv := congrArg (fun L : StrongDual ℝ E => L v) hsum
  simp only [add_apply, smul_apply, smul_eq_mul, zero_apply] at hsv
  rw [fderiv_eq_inner_gradient, hv, mul_zero, zero_add] at hsv
  by_cases hb : b = 0
  · exfalso
    have ha : a ≠ 0 := by
      intro ha
      exact hab (by simp [ha, hb])
    rw [hb, zero_smul, add_zero] at hsum
    exact hne ((smul_eq_zero.1 hsum).resolve_left ha)
  · exact (mul_eq_zero.1 hsv).resolve_left hb

/-- `⟪D²φ(x) v, v⟫ ≤ ‖D²φ(x)‖` for a unit vector `v`. -/
theorem inner_hessian_le_norm {φ : E → ℝ} {x v : E} (hv : ‖v‖ = 1) :
    ⟪hessian φ x v, v⟫_ℝ ≤ ‖fderiv ℝ (fderiv ℝ φ) x‖ := by
  rw [hessian_inner]
  calc fderiv ℝ (fderiv ℝ φ) x v v ≤ ‖fderiv ℝ (fderiv ℝ φ) x v v‖ := Real.le_norm_self _
    _ ≤ ‖fderiv ℝ (fderiv ℝ φ) x‖ * ‖v‖ * ‖v‖ := (fderiv ℝ (fderiv ℝ φ) x).le_opNorm₂ _ _
    _ = ‖fderiv ℝ (fderiv ℝ φ) x‖ := by rw [hv]; ring

/-- `y ↦ Dw(y)(a y)` is `C²` where `w ∈ C³` and `a ∈ C²`. -/
theorem contDiffOn_fderiv_apply_field {V : Set E} (hV : IsOpen V) {w : E → ℝ} {a : E → E}
    (hw : ContDiffOn ℝ 3 w V) (ha : ContDiffOn ℝ 2 a V) :
    ContDiffOn ℝ 2 (fun y => fderiv ℝ w y (a y)) V :=
  (hw.fderiv_of_isOpen hV (m := 2) (by norm_num)).clm_apply ha

/-- **Barrier argument for first-order expressions.** Let `U` be bounded and open,
`closure U ⊆ V` open, `ρ, g, b ∈ C²(V)`, `a ∈ C²(V; ℝⁿ)`, `w ∈ C³(V)` with `D²w ≥ 0`,
`det D²w > 0`, `|Dw| ≤ C₁`, `|D log det D²w| ≤ F₁` in `U`, `D²ρ ≥ c > 0`, `|D²g| ≤ G₂`,
`|a| ≤ K₀`, `|Da| ≤ K₁`, `|D²a| ≤ K₂`, `|D²b| ≤ K_b` in `U`, `ρ = 0` and `w = g` on `∂U`.
If `φ = Dw(·)(a ·) + b ≥ 0` on `∂U`, then `φ - A ρ + B (g - w) ≥ 0` on `closure U` with
`B = (F₁ K₀ + 2 n K₁ + 1) / n` and `A = (C₁ K₂ + K_b + B G₂ + 1) / c`. -/
theorem nonneg_add_barrier [NeZero n] {U V : Set E} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hV : IsOpen V) (hUV : closure U ⊆ V)
    {ρ g w b : E → ℝ} {a : E → E} (hρ : ContDiffOn ℝ 2 ρ V) (hg : ContDiffOn ℝ 2 g V)
    (hw : ContDiffOn ℝ 3 w V) (ha : ContDiffOn ℝ 2 a V) (hb : ContDiffOn ℝ 2 b V)
    {c G₂ C₁ F₁ K₀ K₁ K₂ Kb : ℝ} (hc : 0 < c)
    (hρc : ∀ x ∈ U, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪hessian ρ x v, v⟫_ℝ)
    (hg2 : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ G₂)
    (hpsd : ∀ x ∈ U, ∀ v, 0 ≤ ⟪hessian w x v, v⟫_ℝ) (hdet : ∀ x ∈ U, 0 < (hessian w x).det)
    (hC₁ : ∀ x ∈ U, ‖fderiv ℝ w x‖ ≤ C₁)
    (hF₁ : ∀ x ∈ U, ‖fderiv ℝ (fun y => Real.log (hessian w y).det) x‖ ≤ F₁)
    (ha0 : ∀ x ∈ U, ‖a x‖ ≤ K₀) (ha1 : ∀ x ∈ U, ‖fderiv ℝ a x‖ ≤ K₁)
    (ha2 : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ a) x‖ ≤ K₂)
    (hb2 : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ b) x‖ ≤ Kb)
    (hρ0 : ∀ x ∈ frontier U, ρ x = 0) (hwg : ∀ x ∈ frontier U, w x = g x)
    (hφ : ∀ x ∈ frontier U, 0 ≤ fderiv ℝ w x (a x) + b x) :
    ∀ x ∈ closure U, 0 ≤ fderiv ℝ w x (a x) + b x -
      (C₁ * K₂ + Kb + (F₁ * K₀ + 2 * n * K₁ + 1) / n * G₂ + 1) / c * ρ x +
      (F₁ * K₀ + 2 * n * K₁ + 1) / n * (g x - w x) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  set B := (F₁ * K₀ + 2 * n * K₁ + 1) / n with hB
  set A := (C₁ * K₂ + Kb + B * G₂ + 1) / c with hA
  have hBn : B * n = F₁ * K₀ + 2 * n * K₁ + 1 := by rw [hB, div_mul_cancel₀ _ hn.ne']
  have hAc : A * c = C₁ * K₂ + Kb + B * G₂ + 1 := by rw [hA, div_mul_cancel₀ _ hc.ne']
  set φ₀ : E → ℝ := fun y => fderiv ℝ w y (a y)
  set ψ : E → ℝ := fun y => φ₀ y + (b y + ((-A) * ρ y + (B * g y + (-B) * w y))) with hψ
  have hψeq : ∀ y, ψ y = fderiv ℝ w y (a y) + b y - A * ρ y + B * (g y - w y) := by
    intro y; simp only [hψ, φ₀]; ring
  have hφ₀ : ContDiffOn ℝ 2 φ₀ V := contDiffOn_fderiv_apply_field hV hw ha
  have hw2 : ContDiffOn ℝ 2 w V := hw.of_le (by norm_num)
  have hψ2 : ContDiffOn ℝ 2 ψ V :=
    hφ₀.add (hb.add ((contDiffOn_const.mul hρ).add
      ((contDiffOn_const.mul hg).add (contDiffOn_const.mul hw2))))
  intro x hx
  rw [← hψeq]
  refine nonneg_of_frontier_nonneg hUo hUb (hψ2.continuousOn.mono hUV)
    (fun y hy => hψ2.contDiffAt (hV.mem_nhds (hUV (subset_closure hy)))) ?_ ?_ x hx
  · intro y hy
    have hyV : y ∈ V := hUV (subset_closure hy)
    have hN := hV.mem_nhds hyV
    have hw2y : ContDiffAt ℝ 2 w y := hw2.contDiffAt hN
    have hHs := hessian_inner_symm hw2y
    obtain ⟨e, lam, -, he, hdetp⟩ := exists_eigenbasis finrank_euclideanSpace_fin hHs
    have hlam0 : ∀ i, 0 ≤ lam i := fun i => by
      rw [← inner_apply_eigen he i]; exact hpsd y hy _
    have hlampos : ∀ i, 0 < lam i := by
      intro i
      refine lt_of_le_of_ne (hlam0 i) fun h => ?_
      have : ∏ j, lam j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h.symm
      rw [← hdetp] at this
      exact (hdet y hy).ne' this
    refine ⟨fun i => e i, fun i => (lam i)⁻¹, fun i => inv_nonneg.2 (hlam0 i), ?_⟩
    -- splitting the Hessian of `ψ`
    have hsplit : ∀ v, ⟪hessian ψ y v, v⟫_ℝ = ⟪hessian φ₀ y v, v⟫_ℝ + ⟪hessian b y v, v⟫_ℝ -
        A * ⟪hessian ρ y v, v⟫_ℝ + B * ⟪hessian g y v, v⟫_ℝ - B * ⟪hessian w y v, v⟫_ℝ := by
      intro v
      have hm : ∀ (K : ℝ) (q : E → ℝ), ContDiffAt ℝ 2 q y →
          hessian (fun z => K * q z) y = K • hessian q y := fun K q hq => by
        have := hessian_const_mul_add hq K 0
        simpa only [add_zero] using this
      have hρy := hρ.contDiffAt hN
      have hgy := hg.contDiffAt hN
      have e1 : hessian ψ y = hessian φ₀ y + (hessian b y + ((-A) • hessian ρ y +
          (B • hessian g y + (-B) • hessian w y))) := by
        rw [hψ, hessian_add_of_contDiffAt (hφ₀.contDiffAt hN)
            ((hb.contDiffAt hN).add ((contDiffAt_const.mul hρy).add
              ((contDiffAt_const.mul hgy).add (contDiffAt_const.mul hw2y)))),
          hessian_add_of_contDiffAt (hb.contDiffAt hN) ((contDiffAt_const.mul hρy).add
              ((contDiffAt_const.mul hgy).add (contDiffAt_const.mul hw2y))),
          hessian_add_of_contDiffAt (contDiffAt_const.mul hρy)
            ((contDiffAt_const.mul hgy).add (contDiffAt_const.mul hw2y)),
          hessian_add_of_contDiffAt (contDiffAt_const.mul hgy) (contDiffAt_const.mul hw2y),
          hm _ _ hρy, hm _ _ hgy, hm _ _ hw2y]
      rw [e1]
      simp only [add_apply, smul_apply, inner_add_left, real_inner_smul_left]
      ring
    -- bounds for the field part
    have hfield := sum_inv_mul_hessian_field_le hV hw ha hyV (hdet y hy) he hlampos
    have hF0 : 0 ≤ F₁ := (norm_nonneg _).trans (hF₁ y hy)
    have hK00 : 0 ≤ K₀ := (norm_nonneg _).trans (ha0 y hy)
    have hK10 : 0 ≤ K₁ := (norm_nonneg _).trans (ha1 y hy)
    have hC0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ y hy)
    have hK20 : 0 ≤ K₂ := (ContinuousLinearMap.opNorm_nonneg _).trans (ha2 y hy)
    have hS0 : 0 ≤ ∑ i, (lam i)⁻¹ := Finset.sum_nonneg fun i _ => inv_nonneg.2 (hlam0 i)
    have hB0 : 0 ≤ B := by rw [hB]; positivity
    have b1 : ‖fderiv ℝ (fun y => Real.log (hessian w y).det) y‖ * ‖a y‖ ≤ F₁ * K₀ :=
      mul_le_mul (hF₁ y hy) (ha0 y hy) (norm_nonneg _) hF0
    have b2 : 2 * n * ‖fderiv ℝ a y‖ ≤ 2 * n * K₁ :=
      mul_le_mul_of_nonneg_left (ha1 y hy) (by positivity)
    have b3 : ‖fderiv ℝ w y‖ * ‖fderiv ℝ (fderiv ℝ a) y‖ * ∑ i, (lam i)⁻¹ ≤
        C₁ * K₂ * ∑ i, (lam i)⁻¹ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (hC₁ y hy) (ha2 y hy) (ContinuousLinearMap.opNorm_nonneg _) hC0) hS0
    -- bounds for the remaining part
    have hrest : ∀ i, (lam i)⁻¹ * (⟪hessian b y (e i), e i⟫_ℝ - A * ⟪hessian ρ y (e i), e i⟫_ℝ +
        B * ⟪hessian g y (e i), e i⟫_ℝ - B * ⟪hessian w y (e i), e i⟫_ℝ) ≤
        (lam i)⁻¹ * (Kb - A * c + B * G₂) - B := by
      intro i
      have h1 := (inner_hessian_le_norm (φ := b) (x := y) (e.norm_eq_one i)).trans (hb2 y hy)
      have h2 := hρc y hy (e i)
      rw [e.norm_eq_one i, one_pow, mul_one] at h2
      have h3 := (inner_hessian_le_norm (φ := g) (x := y) (e.norm_eq_one i)).trans (hg2 y hy)
      have h4 := inner_apply_eigen he i
      have hA0 : 0 ≤ A := by
        rw [hA]
        have : 0 ≤ Kb := (ContinuousLinearMap.opNorm_nonneg _).trans (hb2 y hy)
        have : 0 ≤ G₂ := (ContinuousLinearMap.opNorm_nonneg _).trans (hg2 y hy)
        positivity
      rw [h4]
      have hl := hlampos i
      have hli : (lam i)⁻¹ * (B * lam i) = B := by field_simp
      have h5 : ⟪hessian b y (e i), e i⟫_ℝ - A * ⟪hessian ρ y (e i), e i⟫_ℝ +
          B * ⟪hessian g y (e i), e i⟫_ℝ ≤ Kb - A * c + B * G₂ := by
        have := mul_le_mul_of_nonneg_left h2 hA0
        have := mul_le_mul_of_nonneg_left h3 hB0
        linarith
      have := mul_le_mul_of_nonneg_left h5 (inv_nonneg.2 (hlam0 i))
      nlinarith
    have hsum : ∑ i, (lam i)⁻¹ * ⟪hessian ψ y (e i), e i⟫_ℝ =
        ∑ i, (lam i)⁻¹ * ⟪hessian φ₀ y (e i), e i⟫_ℝ +
        ∑ i, (lam i)⁻¹ * (⟪hessian b y (e i), e i⟫_ℝ - A * ⟪hessian ρ y (e i), e i⟫_ℝ +
          B * ⟪hessian g y (e i), e i⟫_ℝ - B * ⟪hessian w y (e i), e i⟫_ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsplit]
      ring
    have hrs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hrest i
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hrs
    rw [hsum]
    nlinarith
  · intro y hy
    rw [hψeq, hρ0 y hy, hwg y hy]
    simpa using hφ y hy

end MongeAmpere

end
