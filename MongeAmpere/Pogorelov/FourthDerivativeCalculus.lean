/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Basic.Hessian
public import MongeAmpere.ModelSolution.LinearizedEquation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Pogorelov's estimate: calculus

* `deriv_eq_zero_and_le_of_isLocalMax`: first- and second-order conditions at a local maximum of
  a function of one variable.
* `hasDerivAt_line_comp`: derivative along the line `t ↦ x + t b`.
* `fderiv_apply_three`: `D (y ↦ g y a b c)(x)[e] = Dg(x)[e] a b c`.
* `fderiv4_symm`: `D⁴v(x)[b, b, e, e] = D⁴v(x)[e, e, b, b]` for `v ∈ C⁴`.
* `trace_inv_mul_fderiv_fderiv_hessian`: differentiating `log det D²v = 0` twice in the
  direction `e`: `tr (B Ḧ) = tr (B Ḣ B Ḣ)`, where `B = (D²v)⁻¹`, `Ḣ = ∂_e D²v`,
  `Ḧ = ∂_e ∂_e D²v`.
-/

public section

namespace MongeAmpere

open Set Filter Topology InnerProductSpace
open scoped InnerProductSpace

/-- First- and second-order conditions at an interior local maximum on the line. -/
theorem deriv_eq_zero_and_le_of_isLocalMax {φ φ' : ℝ → ℝ} {c : ℝ} (hmax : IsLocalMax φ 0)
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt φ (φ' t) t) (hd2 : HasDerivAt φ' c 0) :
    φ' 0 = 0 ∧ c ≤ 0 := by
  have hder : deriv φ =ᶠ[𝓝 0] φ' := by
    filter_upwards [hd] with t ht using ht.deriv
  have hd0 : deriv φ 0 = 0 := hmax.deriv_eq_zero
  have h0 : φ' 0 = 0 := by rw [← hder.eq_of_nhds, hd0]
  refine ⟨h0, ?_⟩
  have hdd : deriv (deriv φ) 0 = c := by rw [hder.deriv_eq]; exact hd2.deriv
  have hcont : ContinuousAt φ 0 := hd.self_of_nhds.continuousAt
  by_contra hneg
  push Not at hneg
  have hmin := isLocalMin_of_deriv_deriv_pos (by rw [hdd]; exact hneg) hd0 hcont
  have hconst : φ =ᶠ[𝓝 0] fun _ => φ 0 := by
    filter_upwards [hmax, hmin] with s h1 h2 using le_antisymm h1 h2
  have : deriv (deriv φ) 0 = 0 := by
    have hd' : deriv φ =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [hconst.eventuallyEq_nhds] with s hs
      rw [hs.deriv_eq, deriv_const]
    rw [hd'.deriv_eq, deriv_const]
  rw [hdd] at this
  linarith

section General

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- Derivative along the line `t ↦ x + t b`. -/
theorem hasDerivAt_line_comp {g : F → G} {x b : F} {t : ℝ} (hd : DifferentiableAt ℝ g (x + t • b)) :
    HasDerivAt (fun s : ℝ => g (x + s • b)) (fderiv ℝ g (x + t • b) b) t := by
  have hγ : HasDerivAt (fun s : ℝ => x + s • b) b t := by
    simpa using ((hasDerivAt_id t).smul_const b).const_add x
  exact hd.hasFDerivAt.comp_hasDerivAt t hγ

/-- Derivative along the line `t ↦ x + t b`, at `t = 0`. -/
theorem hasDerivAt_line_zero {g : F → G} {x b : F} (hd : DifferentiableAt ℝ g x) :
    HasDerivAt (fun s : ℝ => g (x + s • b)) (fderiv ℝ g x b) 0 := by
  have h := hasDerivAt_line_comp (g := g) (x := x) (b := b) (t := 0) (by simpa using hd)
  simpa using h

/-- `D (y ↦ g y a b c)(x)[e] = Dg(x)[e] a b c`. -/
theorem fderiv_apply_three {g : F → G →L[ℝ] G →L[ℝ] G →L[ℝ] ℝ} {x : F}
    (hg : DifferentiableAt ℝ g x) (a b c : G) (e : F) :
    fderiv ℝ (fun y => g y a b c) x e = fderiv ℝ g x e a b c := by
  have hga : DifferentiableAt ℝ (fun y => g y a) x :=
    (hg.hasFDerivAt.clm_apply (hasFDerivAt_const a x)).differentiableAt
  have hgab : DifferentiableAt ℝ (fun y => g y a b) x :=
    (hga.hasFDerivAt.clm_apply (hasFDerivAt_const b x)).differentiableAt
  rw [fderiv_apply_const hgab c e, fderiv_apply_const hga b e, fderiv_apply_const hg a e]

/-- Derivative of `y ↦ L (f y)` for a continuous linear functional `L`. -/
theorem fderiv_clm_comp_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : X →L[ℝ] ℝ) {f : F → X} {x : F} (hf : DifferentiableAt ℝ f x) (e : F) :
    fderiv ℝ (fun y => L (f y)) x e = L (fderiv ℝ f x e) := by
  rw [show (fun y => L (f y)) = L ∘ f from rfl, (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv]
  rfl

end General

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Regularity bookkeeping: `D³v` is differentiable on `U` for `v ∈ C⁴(U)`. -/
theorem differentiableAt_fderiv3 {v : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hv : ContDiffOn ℝ 4 v U) {x : E} (hx : x ∈ U) :
    DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) x := by
  have h1 : ContDiffOn ℝ 3 (fderiv ℝ v) U := hv.fderiv_of_isOpen hU (by norm_num)
  have h2 : ContDiffOn ℝ 2 (fderiv ℝ (fderiv ℝ v)) U := h1.fderiv_of_isOpen hU (by norm_num)
  have h3 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) U :=
    h2.fderiv_of_isOpen hU (by norm_num)
  exact (h3.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

/-- `D³v` is fully symmetric: `D³v(x)[a, b, c] = D³v(x)[c, a, b]`. -/
theorem fderiv3_rotate {v : E → ℝ} {U : Set E} (hU : IsOpen U) (hv : ContDiffOn ℝ 3 v U)
    {x : E} (hx : x ∈ U) (a b c : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x a b c = fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x c a b := by
  rw [fderiv_fderiv_fderiv_apply_comm_right hU hv hx b c a,
    fderiv_fderiv_fderiv_apply_comm_left (hv.contDiffAt (hU.mem_nhds hx)) a c b]

private theorem fderiv4_s12 {v : E → ℝ} {U : Set E} (hU : IsOpen U) (hv : ContDiffOn ℝ 4 v U)
    {x : E} (hx : x ∈ U) (a b c d : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) x a b c d =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) x b a c d := by
  have h2 : ContDiffOn ℝ 2 (fderiv ℝ (fderiv ℝ v)) U :=
    (hv.fderiv_of_isOpen hU (m := 3) (by norm_num)).fderiv_of_isOpen hU (by norm_num)
  have h := ((h2.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by simp)).eq a b
  rw [h]

private theorem fderiv4_s23 {v : E → ℝ} {U : Set E} (hU : IsOpen U) (hv : ContDiffOn ℝ 4 v U)
    {x : E} (hx : x ∈ U) (a b c d : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) x a b c d =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) x a c b d := by
  have hd := differentiableAt_fderiv3 hU hv hx
  have hev : (fun y => fderiv ℝ (fderiv ℝ (fderiv ℝ v)) y b c d) =ᶠ[𝓝 x]
      fun y => fderiv ℝ (fderiv ℝ (fderiv ℝ v)) y c b d := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [fderiv_fderiv_fderiv_apply_comm_left
      ((hv.contDiffAt (hU.mem_nhds hy)).of_le (by norm_num)) b c d]
  rw [← fderiv_apply_three hd, ← fderiv_apply_three hd, hev.fderiv_eq]

private theorem fderiv4_s34 {v : E → ℝ} {U : Set E} (hU : IsOpen U) (hv : ContDiffOn ℝ 4 v U)
    {x : E} (hx : x ∈ U) (a b c d : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) x a b c d =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) x a b d c := by
  have hd := differentiableAt_fderiv3 hU hv hx
  have hev : (fun y => fderiv ℝ (fderiv ℝ (fderiv ℝ v)) y b c d) =ᶠ[𝓝 x]
      fun y => fderiv ℝ (fderiv ℝ (fderiv ℝ v)) y b d c := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [fderiv_fderiv_fderiv_apply_comm_right hU (hv.of_le (by norm_num)) hy c d b]
  rw [← fderiv_apply_three hd, ← fderiv_apply_three hd, hev.fderiv_eq]

/-- `D⁴v(x)[b, b, e, e] = D⁴v(x)[e, e, b, b]`. -/
theorem fderiv4_symm {v : E → ℝ} {U : Set E} (hU : IsOpen U) (hv : ContDiffOn ℝ 4 v U)
    {x : E} (hx : x ∈ U) (b e : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) x b b e e =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) x e e b b := by
  rw [fderiv4_s23 hU hv hx b b e e, fderiv4_s12 hU hv hx b e b e,
    fderiv4_s34 hU hv hx e b b e, fderiv4_s23 hU hv hx e b e b]

/-- The gradient of `v ∈ C⁴(U)` is `C³` on `U`. -/
theorem contDiffOn_gradient_three {v : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hv : ContDiffOn ℝ 4 v U) : ContDiffOn ℝ 3 (gradient v) U := by
  let Φ : StrongDual ℝ E ≃ₗᵢ[ℝ] E := (toDual ℝ E).symm
  have h1 : ContDiffOn ℝ 3 (fderiv ℝ v) U := hv.fderiv_of_isOpen hU (by norm_num)
  exact Φ.contDiff.comp_contDiffOn h1

/-- The Hessian of `v ∈ C⁴(U)` is `C²` on `U`. -/
theorem contDiffOn_hessian_two {v : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hv : ContDiffOn ℝ 4 v U) : ContDiffOn ℝ 2 (hessian v) U :=
  (contDiffOn_gradient_three hU hv).fderiv_of_isOpen hU (by norm_num)

/-- `⟪Ḧ u, w⟫ = D⁴v(x)[e, e, u, w]` with `Ḧ = ∂_e ∂_e D²v`. -/
theorem inner_fderiv_fderiv_hessian_apply {v : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hv : ContDiffOn ℝ 4 v U) {x : E} (hx : x ∈ U) (e u w : E) :
    ⟪fderiv ℝ (fun y => fderiv ℝ (hessian v) y e) x e u, w⟫_ℝ =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) x e e u w := by
  let ℓ : (E →L[ℝ] E) →L[ℝ] ℝ := (innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ E u)
  have hℓ : ∀ A : E →L[ℝ] E, ℓ A = ⟪A u, w⟫_ℝ := fun A => by
    simp [ℓ, real_inner_comm]
  have hH1 : ContDiffOn ℝ 1 (fderiv ℝ (hessian v)) U :=
    (contDiffOn_hessian_two hU hv).fderiv_of_isOpen hU (by norm_num)
  have hK : DifferentiableAt ℝ (fun y => fderiv ℝ (hessian v) y e) x :=
    ((hH1.clm_apply contDiffOn_const).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hev : (fun y => ℓ (fderiv ℝ (hessian v) y e)) =ᶠ[𝓝 x]
      fun y => fderiv ℝ (fderiv ℝ (fderiv ℝ v)) y e u w := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [hℓ, inner_fderiv_hessian_apply ((hv.contDiffAt (hU.mem_nhds hy)).of_le (by norm_num))]
  rw [← hℓ, ← fderiv_clm_comp_apply ℓ hK, hev.fderiv_eq,
    fderiv_apply_three (differentiableAt_fderiv3 hU hv hx)]

/-- **Differentiating `det D²v = 1` twice in the direction `e`.** With `B = (D²v(x))⁻¹`,
`Ḣ = ∂_e D²v(x)` and `Ḧ = ∂_e ∂_e D²v(x)`: `tr (B Ḧ) = tr (B Ḣ B Ḣ)`. -/
theorem trace_inv_mul_fderiv_fderiv_hessian {v : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hv : ContDiffOn ℝ 4 v U) (hdet : ∀ y ∈ U, (hessian v y).det = 1) {x : E} (hx : x ∈ U)
    {B : E →L[ℝ] E} (hBA : B * hessian v x = 1) (hAB : hessian v x * B = 1) (e : E) :
    LinearMap.trace ℝ E ((B * fderiv ℝ (fun y => fderiv ℝ (hessian v) y e) x e :
        E →L[ℝ] E) : E →ₗ[ℝ] E) =
      LinearMap.trace ℝ E ((B * fderiv ℝ (hessian v) x e * (B * fderiv ℝ (hessian v) x e) :
        E →L[ℝ] E) : E →ₗ[ℝ] E) := by
  set H := hessian v
  have hH2 := contDiffOn_hessian_two hU hv
  have hH1 : ContDiffOn ℝ 1 (fderiv ℝ H) U := hH2.fderiv_of_isOpen hU (by norm_num)
  have hHd : ∀ y ∈ U, DifferentiableAt ℝ H y := fun y hy =>
    (hH2.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have hK : DifferentiableAt ℝ (fun y => fderiv ℝ H y e) x :=
    ((hH1.clm_apply contDiffOn_const).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  set Hd := fderiv ℝ H x e
  set Hdd := fderiv ℝ (fun y => fderiv ℝ H y e) x e
  -- the trace as a continuous linear functional
  let L : (E →L[ℝ] E) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ))
  have hL : ∀ X : E →L[ℝ] E, L X = LinearMap.trace ℝ E (X : E →ₗ[ℝ] E) := fun X => rfl
  -- the unit `H x`
  let u : (E →L[ℝ] E)ˣ := ⟨H x, B, hAB, hBA⟩
  have hinvx : Ring.inverse (H x) = B := by
    change Ring.inverse (u : E →L[ℝ] E) = _
    rw [Ring.inverse_unit]
    rfl
  -- derivatives along the line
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
  -- the function is identically zero near `0`
  have hzero : (L ∘ ((fun t : ℝ => Ring.inverse (H (x + t • e))) *
      fun t : ℝ => fderiv ℝ H (x + t • e) e)) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
    have hcont : Continuous fun t : ℝ => x + t • e := by fun_prop
    have ht : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • e ∈ U :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hx)
    filter_upwards [ht] with t hty
    have hu := isUnit_hessian_of_det_eq_one (hdet _ hty)
    have hBA' : Ring.inverse (H (x + t • e)) * H (x + t • e) = 1 := Ring.inverse_mul_cancel _ hu
    have hAB' : H (x + t • e) * Ring.inverse (H (x + t • e)) = 1 := Ring.mul_inverse_cancel _ hu
    have := trace_mul_fderiv_eq_zero_of_det_eq_one (hHd _ hty)
      (Filter.eventually_of_mem (hU.mem_nhds hty) hdet) hBA' hAB' e
    simpa [hL] using this
  have h0 : HasDerivAt (L ∘ ((fun t : ℝ => Ring.inverse (H (x + t • e))) *
      fun t : ℝ => fderiv ℝ H (x + t • e) e)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero
  have huniq := hF.unique h0
  simp only [zero_smul, add_zero, hinvx] at huniq
  rw [map_add, hL, hL] at huniq
  have e1 : (-(B * Hd * B) * Hd : E →L[ℝ] E) = -(B * Hd * (B * Hd)) := by
    rw [neg_mul, mul_assoc (B * Hd) B Hd]
  rw [e1, ContinuousLinearMap.toLinearMap_neg, map_neg] at huniq
  linarith

end MongeAmpere

end
