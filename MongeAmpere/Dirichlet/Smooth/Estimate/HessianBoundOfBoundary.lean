/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Basic.Hessian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Trace
import MongeAmpere.Pogorelov.FourthDerivativeCalculus
import MongeAmpere.Pogorelov.Eigenbasis
import MongeAmpere.Basic.JacobiFormula
import MongeAmpere.Basic.EllipticInverse
import MongeAmpere.Dirichlet.Smooth.Continuity.Path
import MongeAmpere.Dirichlet.Smooth.Domain.ConvexDefiningFunction
import MongeAmpere.Viscosity.VariableDensity
import MongeAmpere.Viscosity.ClassicalSolution
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Global `C²` bound from the boundary `C²` bound

For `w ∈ C⁴` with `D²w ≥ 0`, `det D²w > 0`, `B = (D²w)⁻¹` and `F = log det D²w`:

* `trace_inv_mul_fderiv_fderiv_hessian_eq`: `tr (B ∂_ee D²w) = tr (B Ḣ B Ḣ) + D²F[e, e]`
  (variable-right-hand-side analogue of `trace_inv_mul_fderiv_fderiv_hessian`);
* `inner_hessian_dir_dir_eq`: `∂_ee D²w = D²(∂_ee w)` as quadratic forms;
* `le_of_frontier_dir_dir_add_mul`: maximum principle for `∂_ee w + M w` (`L w = n`);
* `inner_hessian_le_of_frontier`: `sup_{closure U} D²w[e, e] ≤ sup_{∂U} D²w[e, e] + C`.
-/

public section

namespace MongeAmpere

open Set Filter Topology InnerProductSpace
open scoped InnerProductSpace

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Derivative of `log det H`: `D(log det H)(y)[e] = tr (H(y)⁻¹ ∂_e H(y))`. -/
theorem fderiv_log_det_apply {H : E → E →L[ℝ] E} {y : E} (hH : DifferentiableAt ℝ H y)
    (hdet : 0 < (H y).det) (e : E) :
    fderiv ℝ (fun z => Real.log (H z).det) y e =
      LinearMap.trace ℝ E ((Ring.inverse (H y) * fderiv ℝ H y e : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
  obtain ⟨B, hBA, hAB⟩ := exists_mul_eq_one_of_det_ne_zero hdet.ne'
  let u : (E →L[ℝ] E)ˣ := ⟨H y, B, hAB, hBA⟩
  have hinv : Ring.inverse (H y) = B := by
    change Ring.inverse (u : E →L[ℝ] E) = _
    rw [Ring.inverse_unit]
    rfl
  have hd : HasFDerivAt (fun z => (H z).det)
      ((fderiv ℝ (fun A : E →L[ℝ] E => A.det) (H y)).comp (fderiv ℝ H y)) y :=
    (differentiable_det (H y)).hasFDerivAt.comp y hH.hasFDerivAt
  have hl : HasFDerivAt (fun z => Real.log (H z).det) ((H y).det⁻¹ •
      (fderiv ℝ (fun A : E →L[ℝ] E => A.det) (H y)).comp (fderiv ℝ H y)) y :=
    hd.log hdet.ne'
  rw [hl.fderiv, hinv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  rw [fderiv_det_apply hBA hAB]
  field_simp

/-- `log det D²w` is `C²` on `U` when `w ∈ C⁴(U)` and `det D²w > 0` on `U`. -/
theorem contDiffOn_log_det_hessian {w : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hw : ContDiffOn ℝ 4 w U) (hdet : ∀ y ∈ U, 0 < (hessian w y).det) :
    ContDiffOn ℝ 2 (fun y => Real.log (hessian w y).det) U :=
  (contDiff_det_euclidean.comp_contDiffOn (contDiffOn_hessian_two hU hw)).log
    fun y hy => (hdet y hy).ne'

/-- **Differentiating `log det D²w` twice in the direction `e`.** With `B = (D²w(x))⁻¹`,
`Ḣ = ∂_e D²w(x)`, `Ḧ = ∂_e ∂_e D²w(x)` and `F = log det D²w`:
`tr (B Ḧ) = tr (B Ḣ B Ḣ) + D²F(x)[e, e]`. -/
theorem trace_inv_mul_fderiv_fderiv_hessian_eq {w : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hw : ContDiffOn ℝ 4 w U) (hdet : ∀ y ∈ U, 0 < (hessian w y).det) {x : E} (hx : x ∈ U)
    {B : E →L[ℝ] E} (hBA : B * hessian w x = 1) (hAB : hessian w x * B = 1) (e : E) :
    LinearMap.trace ℝ E ((B * fderiv ℝ (fun y => fderiv ℝ (hessian w) y e) x e :
        E →L[ℝ] E) : E →ₗ[ℝ] E) =
      LinearMap.trace ℝ E ((B * fderiv ℝ (hessian w) x e * (B * fderiv ℝ (hessian w) x e) :
        E →L[ℝ] E) : E →ₗ[ℝ] E) +
        fderiv ℝ (fderiv ℝ (fun y => Real.log (hessian w y).det)) x e e := by
  set H := hessian w
  have hH2 := contDiffOn_hessian_two hU hw
  have hH1 : ContDiffOn ℝ 1 (fderiv ℝ H) U := hH2.fderiv_of_isOpen hU (by norm_num)
  have hHd : ∀ y ∈ U, DifferentiableAt ℝ H y := fun y hy =>
    (hH2.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have hK : DifferentiableAt ℝ (fun y => fderiv ℝ H y e) x :=
    ((hH1.clm_apply contDiffOn_const).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  set Hd := fderiv ℝ H x e
  set Hdd := fderiv ℝ (fun y => fderiv ℝ H y e) x e
  let L : (E →L[ℝ] E) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ))
  have hL : ∀ X : E →L[ℝ] E, L X = LinearMap.trace ℝ E (X : E →ₗ[ℝ] E) := fun X => rfl
  let u : (E →L[ℝ] E)ˣ := ⟨H x, B, hAB, hBA⟩
  have hinvx : Ring.inverse (H x) = B := by
    change Ring.inverse (u : E →L[ℝ] E) = _
    rw [Ring.inverse_unit]
    rfl
  have hHl : HasDerivAt (fun t : ℝ => H (x + t • e)) Hd 0 := hasDerivAt_line_zero (hHd x hx)
  have hinv : HasDerivAt (fun t : ℝ => Ring.inverse (H (x + t • e))) (-(B * Hd * B)) 0 := by
    have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq (x := (0 : ℝ)) hHl
      (by simp [u])
    convert h using 1
    · rfl
    · rw [neg_apply, ContinuousLinearMap.mulLeftRight_apply]
      rfl
  have hKl : HasDerivAt (fun t : ℝ => fderiv ℝ H (x + t • e) e) Hdd 0 :=
    hasDerivAt_line_zero (g := fun y => fderiv ℝ H y e) hK
  have hprod := hinv.mul hKl
  have hF := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hprod
  -- the second derivative of `F = log det D²w` along the line
  set F := fun y => Real.log (H y).det with hFdef
  have hF2 : ContDiffOn ℝ 2 F U := contDiffOn_log_det_hessian hU hw hdet
  have hF1 : ContDiffOn ℝ 1 (fderiv ℝ F) U := hF2.fderiv_of_isOpen hU (by norm_num)
  have hdF : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF1.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hFe : DifferentiableAt ℝ (fun y => fderiv ℝ F y e) x :=
    hdF.clm_apply (differentiableAt_const e)
  have hG : HasDerivAt (fun t : ℝ => fderiv ℝ F (x + t • e) e)
      (fderiv ℝ (fderiv ℝ F) x e e) 0 := by
    have := hasDerivAt_line_zero (g := fun y => fderiv ℝ F y e) (b := e) hFe
    rwa [fderiv_apply_const hdF e e] at this
  have heq : (L ∘ ((fun t : ℝ => Ring.inverse (H (x + t • e))) *
      fun t : ℝ => fderiv ℝ H (x + t • e) e)) =ᶠ[𝓝 (0 : ℝ)]
      fun t => fderiv ℝ F (x + t • e) e := by
    have hcont : Continuous fun t : ℝ => x + t • e := by fun_prop
    have ht : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • e ∈ U :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hx)
    filter_upwards [ht] with t hty
    exact (fderiv_log_det_apply (hHd _ hty) (hdet _ hty) e).symm
  have huniq := hF.unique (hG.congr_of_eventuallyEq heq)
  simp only [zero_smul, add_zero, hinvx] at huniq
  rw [map_add, hL, hL] at huniq
  have e1 : (-(B * Hd * B) * Hd : E →L[ℝ] E) = -(B * Hd * (B * Hd)) := by
    ext v
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, neg_apply]
  rw [e1, ContinuousLinearMap.toLinearMap_neg, map_neg] at huniq
  linarith

/-- `D²(∂_e∂_e w)(x)[b, b] = ⟪(∂_e∂_e D²w)(x) b, b⟫` for `w ∈ C⁴`. -/
theorem inner_hessian_dir_dir_eq {w : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hw : ContDiffOn ℝ 4 w U) {x : E} (hx : x ∈ U) (e b : E) :
    ⟪hessian (fun y => fderiv ℝ (fderiv ℝ w) y e e) x b, b⟫_ℝ =
      ⟪fderiv ℝ (fun y => fderiv ℝ (hessian w) y e) x e b, b⟫_ℝ := by
  rw [inner_fderiv_fderiv_hessian_apply hU hw hx e b b, ← fderiv4_symm hU hw hx b e,
    hessian_inner]
  set g2 := fderiv ℝ (fderiv ℝ w) with hg2
  have h1 : ContDiffOn ℝ 3 (fderiv ℝ w) U := hw.fderiv_of_isOpen hU (by norm_num)
  have h2 : ContDiffOn ℝ 2 g2 U := h1.fderiv_of_isOpen hU (by norm_num)
  have hu2 : ContDiffOn ℝ 2 (fun y => g2 y e e) U :=
    (h2.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hdu : DifferentiableAt ℝ (fderiv ℝ (fun y => g2 y e e)) x :=
    ((hu2.fderiv_of_isOpen hU (m := 1) (by norm_num)).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
  have hev : (fun y => fderiv ℝ (fun y => g2 y e e) y b) =ᶠ[𝓝 x]
      fun y => fderiv ℝ g2 y b e e := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact fderiv_apply_apply_const ((h2.contDiffAt (hU.mem_nhds hy)).differentiableAt
      (by simp)) e e b
  rw [← fderiv_apply_const hdu b b, hev.fderiv_eq,
    fderiv_apply_three (differentiableAt_fderiv3 hU hw hx) b e e b]

/-- **Maximum principle for `∂_ee w`.** Let `U` be bounded and open, `w ∈ C⁴` on an open
`O ⊇ closure U`, `D²w ≥ 0` and `det D²w > 0` in `U`, `e` a direction, and suppose
`D²(log det D²w)[e, e] ≥ -C_F` in `U` and `C_F < M n`. Then `∂_ee w + M w` attains its maximum
over `closure U` on `∂U`. (Proof: with `B = (D²w)⁻¹`, `L = tr (B D²·)`,
`L(∂_ee w) = tr (B Ḣ B Ḣ) + ∂_ee log det D²w ≥ -C_F` and `L w = n`.) -/
theorem le_of_frontier_dir_dir_add_mul {U : Set E} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) {O : Set E} (hO : IsOpen O) (hUO : closure U ⊆ O)
    {w : E → ℝ} (hw : ContDiffOn ℝ 4 w O) (hpsd : ∀ x ∈ U, ∀ v, 0 ≤ ⟪hessian w x v, v⟫_ℝ)
    (hdet : ∀ x ∈ U, 0 < (hessian w x).det) (e : E) {CF M A : ℝ}
    (hF : ∀ x ∈ U,
      -CF ≤ fderiv ℝ (fderiv ℝ (fun y => Real.log (hessian w y).det)) x e e)
    (hM : CF < M * n)
    (hbd : ∀ x ∈ frontier U, fderiv ℝ (fderiv ℝ w) x e e + M * w x ≤ A) :
    ∀ x ∈ closure U, fderiv ℝ (fderiv ℝ w) x e e + M * w x ≤ A := by
  intro x hx
  have hUO' : U ⊆ O := subset_closure.trans hUO
  have hwU : ContDiffOn ℝ 4 w U := hw.mono hUO'
  set φ : E → ℝ := fun y => fderiv ℝ (fderiv ℝ w) y e e + M * w y with hφ
  have h1 : ContDiffOn ℝ 3 (fderiv ℝ w) O := hw.fderiv_of_isOpen hO (by norm_num)
  have h2 : ContDiffOn ℝ 2 (fderiv ℝ (fderiv ℝ w)) O := h1.fderiv_of_isOpen hO (by norm_num)
  have hu2 : ContDiffOn ℝ 2 (fun y => fderiv ℝ (fderiv ℝ w) y e e) O :=
    (h2.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hφ2 : ContDiffOn ℝ 2 φ O :=
    hu2.add (contDiffOn_const.mul (hw.of_le (by norm_num)))
  have hK : IsCompact (closure U) := hUb.isCompact_closure
  obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ (hφ2.continuousOn.mono hUO)
  have hfin : x₀ ∈ frontier U := by
    by_contra hnf
    have hx₀U : x₀ ∈ U := by
      rw [closure_eq_self_union_frontier] at hx₀
      exact hx₀.resolve_right hnf
    have hnhds : U ∈ 𝓝 x₀ := hUo.mem_nhds hx₀U
    have hφx : ContDiffAt ℝ 2 φ x₀ := hφ2.contDiffAt (hO.mem_nhds (hUO' hx₀U))
    have hux : ContDiffAt ℝ 2 (fun y => fderiv ℝ (fderiv ℝ w) y e e) x₀ :=
      hu2.contDiffAt (hO.mem_nhds (hUO' hx₀U))
    have hw2 : ContDiffAt ℝ 2 w x₀ :=
      ((hw.contDiffAt (hO.mem_nhds (hUO' hx₀U))).of_le (by norm_num))
    -- second-order condition
    have hneg : ∀ v, ⟪hessian φ x₀ v, v⟫_ℝ ≤ 0 := by
      intro v
      have hc : ContDiffAt ℝ 2 (fun y : E => ⟪(0 : E), y⟫_ℝ + φ x₀) x₀ :=
        ((contDiff_const.inner ℝ contDiff_id).add contDiff_const).contDiffAt
      have hloc : IsLocalMax (φ - fun y : E => ⟪(0 : E), y⟫_ℝ + φ x₀) x₀ := by
        filter_upwards [mem_of_superset hnhds subset_closure] with y hy
        simp only [Pi.sub_apply, inner_zero_left, zero_add, sub_self]
        exact sub_nonpos.2 (isMaxOn_iff.mp hmax y hy)
      have := inner_hessian_le_of_isLocalMax hφx hc hloc v
      rwa [hessian_affine, zero_apply, inner_zero_left] at this
    -- `D²φ = D²(∂_ee w) + M D²w`
    have hsplit : hessian φ x₀ =
        hessian (fun y => fderiv ℝ (fderiv ℝ w) y e e) x₀ + M • hessian w x₀ := by
      have e2 : (fun y => M * w y) = fun y => M * w y + 0 := by simp
      have h3 : hessian (fun y => M * w y) x₀ = M • hessian w x₀ := by
        rw [e2]; exact hessian_const_mul_add hw2 M 0
      rw [← h3]
      exact hessian_add_of_contDiffAt hux (contDiffAt_const.mul hw2)
    -- spectral data of `H = D²w(x₀)`
    have hHs := hessian_inner_symm hw2
    obtain ⟨b, lam, -, hb, hdetp⟩ := exists_eigenbasis (finrank_euclideanSpace_fin) hHs
    obtain ⟨B, hBA, hAB⟩ := exists_mul_eq_one_of_det_ne_zero (hdet x₀ hx₀U).ne'
    have hlam0 : ∀ i, 0 ≤ lam i := fun i => by
      rw [← inner_apply_eigen hb i]; exact hpsd x₀ hx₀U _
    have hlam : ∀ i, lam i ≠ 0 := by
      intro i h
      have : ∏ j, lam j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h
      rw [← hdetp] at this
      exact (hdet x₀ hx₀U).ne' this
    have hlampos : ∀ i, 0 < lam i := fun i => lt_of_le_of_ne (hlam0 i) (Ne.symm (hlam i))
    -- `tr (B Ḣ B Ḣ) ≥ 0`
    set Hd := fderiv ℝ (hessian w) x₀ e
    set Hdd := fderiv ℝ (fun y => fderiv ℝ (hessian w) y e) x₀ e
    have hw3 : ContDiffAt ℝ 3 w x₀ :=
      ((hw.contDiffAt (hO.mem_nhds (hUO' hx₀U))).of_le (by norm_num))
    have hHds : ∀ u v, ⟪Hd u, v⟫_ℝ = ⟪u, Hd v⟫_ℝ := by
      intro u v
      change ⟪fderiv ℝ (hessian w) x₀ e u, v⟫_ℝ = ⟪u, fderiv ℝ (hessian w) x₀ e v⟫_ℝ
      rw [real_inner_comm (fderiv ℝ (hessian w) x₀ e v) u, inner_fderiv_hessian_apply hw3,
        inner_fderiv_hessian_apply hw3]
      exact fderiv_fderiv_fderiv_apply_comm_right hUo (hwU.of_le (by norm_num)) hx₀U u v e
    have htr2 : 0 ≤ LinearMap.trace ℝ E ((B * Hd * (B * Hd) : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
      rw [trace_inv_mul_inv_mul_eq hHs hb hlam hBA hAB hHds]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        div_nonneg (sq_nonneg _) (mul_pos (hlampos i) (hlampos j)).le
    have hid := trace_inv_mul_fderiv_fderiv_hessian_eq hUo hwU hdet hx₀U hBA hAB e
    have hS1 : -CF ≤ ∑ i, (lam i)⁻¹ * ⟪Hdd (b i), b i⟫_ℝ := by
      rw [← trace_inv_mul_eq hHs hb hlam hBA hAB Hdd]
      linarith [hF x₀ hx₀U]
    have hS2 : ∑ i, (lam i)⁻¹ * ⟪hessian φ x₀ (b i), b i⟫_ℝ =
        ∑ i, (lam i)⁻¹ * ⟪Hdd (b i), b i⟫_ℝ + M * n := by
      have : ∀ i, (lam i)⁻¹ * ⟪hessian φ x₀ (b i), b i⟫_ℝ =
          (lam i)⁻¹ * ⟪Hdd (b i), b i⟫_ℝ + M := by
        intro i
        rw [hsplit, add_apply, smul_apply, inner_add_left, real_inner_smul_left,
          inner_apply_eigen hb i, inner_hessian_dir_dir_eq hUo hwU hx₀U e (b i)]
        field_simp [hlam i]
        rfl
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    have hS3 : ∑ i, (lam i)⁻¹ * ⟪hessian φ x₀ (b i), b i⟫_ℝ ≤ 0 :=
      Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (hlam0 i))
        (hneg (b i))
    linarith
  have h0 := hbd x₀ hfin
  have h3 := isMaxOn_iff.mp hmax x hx
  simp only [hφ] at h3
  linarith

/-- **Global `C²` bound from the boundary `C²` bound.** Under the hypotheses of
`le_of_frontier_dir_dir_add_mul`, if `D²(log det D²w)[e, e] ≥ -C_F` for unit `e` in `U`,
`|w| ≤ C₀` on `closure U` and `D²w[e, e] ≤ C₂` on `∂U` for unit `e`, then
`D²w[e, e] ≤ C₂ + 2 ((C_F + 1) / n) C₀` on `closure U` for unit `e`. -/
theorem inner_hessian_le_of_frontier [NeZero n] {U : Set E} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) {O : Set E} (hO : IsOpen O) (hUO : closure U ⊆ O)
    {w : E → ℝ} (hw : ContDiffOn ℝ 4 w O) (hpsd : ∀ x ∈ U, ∀ v, 0 ≤ ⟪hessian w x v, v⟫_ℝ)
    (hdet : ∀ x ∈ U, 0 < (hessian w x).det) {CF C₀ C₂ : ℝ} (hCF : 0 ≤ CF)
    (hF : ∀ x ∈ U, ∀ e : E, ‖e‖ = 1 →
      -CF ≤ fderiv ℝ (fderiv ℝ (fun y => Real.log (hessian w y).det)) x e e)
    (hw0 : ∀ x ∈ closure U, |w x| ≤ C₀)
    (hbd : ∀ x ∈ frontier U, ∀ e : E, ‖e‖ = 1 → ⟪hessian w x e, e⟫_ℝ ≤ C₂) :
    ∀ x ∈ closure U, ∀ e : E, ‖e‖ = 1 → ⟪hessian w x e, e⟫_ℝ ≤ C₂ + 2 * ((CF + 1) / n) * C₀ := by
  intro x hx e he
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  set M := (CF + 1) / n with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hMn : CF < M * n := by rw [hMdef, div_mul_cancel₀ _ hn.ne']; linarith
  have key := le_of_frontier_dir_dir_add_mul hUo hUb hO hUO hw hpsd hdet e
    (fun y hy => hF y hy e he) hMn (A := C₂ + M * C₀) (fun y hy => by
      rw [← hessian_inner]
      have h1 := hbd y hy e he
      have h2 := (abs_le.1 (hw0 y (frontier_subset_closure hy))).2
      nlinarith) x hx
  rw [← hessian_inner] at key
  have h3 := (abs_le.1 (hw0 x hx)).1
  nlinarith

end MongeAmpere

end
