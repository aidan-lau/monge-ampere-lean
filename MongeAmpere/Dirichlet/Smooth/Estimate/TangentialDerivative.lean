/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Basic.Hessian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MongeAmpere.Dirichlet.Smooth.Estimate.TangentField
import MongeAmpere.Dirichlet.Smooth.Estimate.BoundaryBarrier
import MongeAmpere.Dirichlet.Smooth.Estimate.Comparison
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Tangential derivatives on the boundary

Let `U = {ρ < 0} ∩ O` with `∇ρ ≠ 0` on `∂U`, and `w = g` on `∂U`.

* `fderiv_apply_eq_of_frontier`: a `C¹` function `F` vanishing on `∂U` has
  `DF(x) v = κ ⟪∇ρ(x), v⟫` with `κ = DF(x)(∇ρ(x)) / |∇ρ(x)|²` (normal derivative only);
* `fderiv_sub_apply_tangentField_eq_zero`: `D(w - g)(τ_e) = 0` on `∂U` for the tangential field
  `τ_e = tangentField ρ e`;
* `fderiv_fderiv_tangential_eq`: the tangential–tangential identity
  `D²(w - g)(x)[v, t] = κ D²ρ(x)[v, t]` for `v, t ⊥ ∇ρ(x)`, `x ∈ ∂U`.
-/

public section

namespace MongeAmpere

open Set Filter Topology
open scoped InnerProductSpace

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

theorem norm_gradient_eq_norm_fderiv (f : E → ℝ) (x : E) :
    ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

/-- First derivative of `y ↦ DF(y)(a y)`. -/
theorem fderiv_fderiv_apply_field {F : E → ℝ} {a : E → E} {y : E}
    (hF : DifferentiableAt ℝ (fderiv ℝ F) y) (ha : DifferentiableAt ℝ a y) (v : E) :
    fderiv ℝ (fun z => fderiv ℝ F z (a z)) y v =
      fderiv ℝ F y (fderiv ℝ a y v) + fderiv ℝ (fderiv ℝ F) y v (a y) := by
  rw [(hF.hasFDerivAt.clm_apply ha.hasFDerivAt).fderiv]
  simp

/-- Decomposition of a linear form vanishing on `ν^⊥`. -/
theorem apply_eq_of_vanish_perp {L : E →L[ℝ] ℝ} {ν : E} (hν : ν ≠ 0)
    (hL : ∀ v, ⟪ν, v⟫_ℝ = 0 → L v = 0) (v : E) :
    L v = L ν / ‖ν‖ ^ 2 * ⟪ν, v⟫_ℝ := by
  have hn : ‖ν‖ ^ 2 ≠ 0 := by positivity
  have ht : ⟪ν, v - (⟪ν, v⟫_ℝ / ‖ν‖ ^ 2) • ν⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    ring
  have h := hL _ ht
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h
  rw [h]
  field_simp


/-- A `C¹` function vanishing on `∂U` has only a normal derivative there. -/
theorem fderiv_apply_eq_of_frontier {O U : Set E} {ρ : E → ℝ} (hO : IsOpen O) (hUo : IsOpen U)
    (hUeq : U = {x ∈ O | ρ x < 0}) (hρ : ContDiffOn ℝ 1 ρ O) (hUO : closure U ⊆ O)
    (hρ0 : ∀ x ∈ frontier U, ρ x = 0) (hν : ∀ x ∈ frontier U, gradient ρ x ≠ 0)
    {F : E → ℝ} {x : E} (hx : x ∈ frontier U)
    (hF : ContDiffAt ℝ 1 F x) (hF0 : ∀ y ∈ frontier U, F y = 0) (v : E) :
    fderiv ℝ F x v = fderiv ℝ F x (gradient ρ x) / ‖gradient ρ x‖ ^ 2 *
      ⟪gradient ρ x, v⟫_ℝ :=
  apply_eq_of_vanish_perp (hν x hx) (fun _ hv => fderiv_eq_zero_of_frontier hO hUo hUeq hρ hx
    (hUO (frontier_subset_closure hx)) (hρ0 x hx) (hν x hx) hF hF0 hv) v

/-- `D(w - g)(τ_e) = 0` on `∂U` when `w = g` on `∂U`. -/
theorem fderiv_sub_apply_tangentField_eq_zero {O U : Set E} {ρ : E → ℝ} (hO : IsOpen O)
    (hUo : IsOpen U)
    (hUeq : U = {x ∈ O | ρ x < 0}) (hρ : ContDiffOn ℝ 1 ρ O) (hUO : closure U ⊆ O)
    (hρ0 : ∀ x ∈ frontier U, ρ x = 0) (hν : ∀ x ∈ frontier U, gradient ρ x ≠ 0)
    {w g : E → ℝ} {x : E} (hx : x ∈ frontier U)
    (hw : ContDiffAt ℝ 1 w x) (hg : ContDiffAt ℝ 1 g x) (hwg : ∀ y ∈ frontier U, w y = g y)
    (e : E) : fderiv ℝ w x (levelSetTangentField ρ e x) - fderiv ℝ g x
    (levelSetTangentField ρ e x) = 0 := by
  have hd : fderiv ℝ (fun y => w y - g y) x = fderiv ℝ w x - fderiv ℝ g x :=
    fderiv_sub (hw.differentiableAt (by simp)) (hg.differentiableAt (by simp))
  have h := fderiv_apply_eq_of_frontier hO hUo hUeq hρ hUO hρ0 hν hx (hw.sub hg)
    (fun y hy => by rw [hwg y hy, sub_self]) (levelSetTangentField ρ e x)
  rw [inner_gradient_tangentField, mul_zero, hd] at h
  simpa using h

/-- The tangential field is `C¹` in `x` where `ρ` is `C²`. -/
theorem contDiffAt_tangentField_right {O : Set E} (hO : IsOpen O) {ρ : E → ℝ} {k : ℕ}
    (hρ : ContDiffOn ℝ (k + 1) ρ O) (e : E) {x : E} (hx : x ∈ O) :
    ContDiffAt ℝ k (levelSetTangentField ρ e) x :=
  ContDiffAt.comp (g := fun q : E × E => levelSetTangentField ρ q.1 q.2) (f := fun y => (e, y)) x
    (contDiffAt_tangentField hO hρ e hx) (contDiffAt_const.prodMk contDiffAt_id)

/-- **Tangential–tangential identity.** For `x ∈ ∂U` and `v, t ⊥ ∇ρ(x)`:
`D²w(x)[v, t] = D²g(x)[v, t] + κ D²ρ(x)[v, t]` with `κ = D(w - g)(x)(∇ρ(x)) / |∇ρ(x)|²`. -/
theorem fderiv_fderiv_tangential_eq {O U : Set E} {ρ : E → ℝ} (hO : IsOpen O)
    (hUo : IsOpen U) (hUeq : U = {x ∈ O | ρ x < 0}) (hρ : ContDiffOn ℝ 2 ρ O)
    (hUO : closure U ⊆ O) (hρ0 : ∀ x ∈ frontier U, ρ x = 0)
    (hν : ∀ x ∈ frontier U, gradient ρ x ≠ 0) {w g : E → ℝ}
    (hw : ∀ y ∈ frontier U, ContDiffAt ℝ 2 w y) (hg : ∀ y ∈ frontier U, ContDiffAt ℝ 2 g y)
    (hwg : ∀ y ∈ frontier U, w y = g y) {x : E} (hx : x ∈ frontier U) {v t : E}
    (hv : ⟪gradient ρ x, v⟫_ℝ = 0) (ht : ⟪t, gradient ρ x⟫_ℝ = 0) :
    fderiv ℝ (fderiv ℝ w) x v t = fderiv ℝ (fderiv ℝ g) x v t +
      (fderiv ℝ w x (gradient ρ x) - fderiv ℝ g x (gradient ρ x)) / ‖gradient ρ x‖ ^ 2 *
        fderiv ℝ (fderiv ℝ ρ) x v t := by
  have hρ1 : ContDiffOn ℝ 1 ρ O := hρ.of_le (by norm_num)
  have hxO : x ∈ O := hUO (frontier_subset_closure hx)
  have hρx : ContDiffAt ℝ 2 ρ x := hρ.contDiffAt (hO.mem_nhds hxO)
  set τ := levelSetTangentField ρ t
  have hτ : ContDiffAt ℝ 1 τ x := contDiffAt_tangentField_right hO (k := 1) hρ t hxO
  have hτd : DifferentiableAt ℝ τ x := hτ.differentiableAt (by simp)
  have hd2 : ∀ {f : E → ℝ}, ContDiffAt ℝ 2 f x → DifferentiableAt ℝ (fderiv ℝ f) x :=
    fun hf => (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hc1 : ∀ {f : E → ℝ}, ContDiffAt ℝ 2 f x → ContDiffAt ℝ 1 (fun y => fderiv ℝ f y (τ y)) x :=
    fun hf => (hf.fderiv_right (m := 1) (by norm_num)).clm_apply hτ
  -- `φ = D(w - g)(τ)` vanishes on `∂U`
  have hφ0 : ∀ y ∈ frontier U, fderiv ℝ w y (τ y) - fderiv ℝ g y (τ y) = 0 := fun y hy =>
    fderiv_sub_apply_tangentField_eq_zero hO hUo hUeq hρ1 hUO hρ0 hν hy
      ((hw y hy).of_le (by norm_num)) ((hg y hy).of_le (by norm_num)) hwg t
  have hφ := fderiv_eq_zero_of_frontier hO hUo hUeq hρ1 hx hxO (hρ0 x hx) (hν x hx)
    ((hc1 (hw x hx)).sub (hc1 (hg x hx))) hφ0 hv
  rw [fderiv_fun_sub ((hc1 (hw x hx)).differentiableAt (by simp))
      ((hc1 (hg x hx)).differentiableAt (by simp)), sub_apply,
    fderiv_fderiv_apply_field (hd2 (hw x hx)) hτd, fderiv_fderiv_apply_field (hd2 (hg x hx)) hτd]
    at hφ
  -- `D(w - g)` is normal
  have hF := fderiv_apply_eq_of_frontier hO hUo hUeq hρ1 hUO hρ0 hν hx
    (((hw x hx).sub (hg x hx)).of_le (by norm_num)) (fun y hy => by rw [hwg y hy, sub_self])
    (fderiv ℝ τ x v)
  rw [fderiv_fun_sub ((hw x hx).differentiableAt (by simp)) ((hg x hx).differentiableAt (by simp)),
    sub_apply, sub_apply] at hF
  -- `⟪∇ρ, τ⟫ ≡ 0`
  have hψ : (fun y => fderiv ℝ ρ y (τ y)) = fun _ => 0 := by
    funext y
    rw [fderiv_eq_inner_gradient, inner_gradient_tangentField]
  have hψd := fderiv_fderiv_apply_field (hd2 hρx) hτd v
  rw [hψ, (hasFDerivAt_const (0 : ℝ) x).fderiv, zero_apply, fderiv_eq_inner_gradient] at hψd
  have hτx : τ x = ‖gradient ρ x‖ ^ 2 • t := tangentField_of_inner_eq_zero ρ ht
  rw [hτx] at hφ hψd
  simp only [map_smul, smul_eq_mul] at hφ hψd
  have hn : ‖gradient ρ x‖ ^ 2 ≠ 0 := by have := norm_pos_iff.2 (hν x hx); positivity
  have e1 : ⟪gradient ρ x, fderiv ℝ τ x v⟫_ℝ = -(‖gradient ρ x‖ ^ 2 *
      fderiv ℝ (fderiv ℝ ρ) x v t) := by linarith
  rw [e1] at hF
  set κ := (fderiv ℝ w x (gradient ρ x) - fderiv ℝ g x (gradient ρ x)) / ‖gradient ρ x‖ ^ 2
  have key : ‖gradient ρ x‖ ^ 2 * (fderiv ℝ (fderiv ℝ w) x v t - fderiv ℝ (fderiv ℝ g) x v t -
      κ * fderiv ℝ (fderiv ℝ ρ) x v t) = 0 := by
    linear_combination hφ - hF
  have := (mul_eq_zero.1 key).resolve_left hn
  linarith

/-- Derivative bound for the barrier `-A ρ + B (g - w)`. -/
theorem norm_fderiv_barrier_le {ρ g w : E → ℝ} {x : E} (hρ : DifferentiableAt ℝ ρ x)
    (hg : DifferentiableAt ℝ g x) (hw : DifferentiableAt ℝ w x) {A B R₁ G₁ C₁ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : ‖fderiv ℝ ρ x‖ ≤ R₁) (hG : ‖fderiv ℝ g x‖ ≤ G₁)
    (hC : ‖fderiv ℝ w x‖ ≤ C₁) :
    ‖fderiv ℝ (fun y => -A * ρ y + B * (g y - w y)) x‖ ≤ A * R₁ + B * (G₁ + C₁) := by
  have hd : HasFDerivAt (fun y => -A * ρ y + B * (g y - w y))
      ((-A) • fderiv ℝ ρ x + B • (fderiv ℝ g x - fderiv ℝ w x)) x :=
    (hρ.hasFDerivAt.const_mul (-A)).add ((hg.hasFDerivAt.sub hw.hasFDerivAt).const_mul B)
  rw [hd.fderiv]
  calc ‖(-A) • fderiv ℝ ρ x + B • (fderiv ℝ g x - fderiv ℝ w x)‖
      ≤ ‖(-A) • fderiv ℝ ρ x‖ + ‖B • (fderiv ℝ g x - fderiv ℝ w x)‖ := norm_add_le _ _
    _ ≤ A * R₁ + B * (G₁ + C₁) := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_nonneg hA,
        abs_of_nonneg hB]
      gcongr
      exact (norm_sub_le _ _).trans (add_le_add hG hC)

/-- **Boundary gradient bound by the barrier** (two-sided). If `φ = Dw(·)(a ·) + b` vanishes on
`∂U`, then at `x₀ ∈ ∂U`, `|Dφ(x₀)| ≤ A R₁ + B (G₁ + C₁)` (constants of `nonneg_add_barrier`,
`|Dρ(x₀)| ≤ R₁`, `|Dg(x₀)| ≤ G₁`, `|Dw(x₀)| ≤ C₁`). -/
theorem norm_fderiv_field_le_of_barrier [NeZero n] {O U V : Set E} {ρ g w b : E → ℝ}
    {a : E → E} (hO : IsOpen O) (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUeq : U = {x ∈ O | ρ x < 0}) (hV : IsOpen V) (hUV : closure U ⊆ V)
    (hρ : ContDiffOn ℝ 2 ρ V) (hg : ContDiffOn ℝ 2 g V)
    (hw : ContDiffOn ℝ 3 w V) (ha : ContDiffOn ℝ 2 a V) (hb : ContDiffOn ℝ 2 b V)
    {c G₂ C₁ F₁ K₀ K₁ K₂ Kb R₁ G₁ : ℝ} (hc : 0 < c) (hC0 : 0 ≤ C₁) (hF0 : 0 ≤ F₁)
    (hK00 : 0 ≤ K₀) (hK10 : 0 ≤ K₁) (hK20 : 0 ≤ K₂) (hKb0 : 0 ≤ Kb) (hG0 : 0 ≤ G₂)
    (hρc : ∀ x ∈ U, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪hessian ρ x v, v⟫_ℝ)
    (hg2 : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ G₂)
    (hpsd : ∀ x ∈ U, ∀ v, 0 ≤ ⟪hessian w x v, v⟫_ℝ) (hdet : ∀ x ∈ U, 0 < (hessian w x).det)
    (hC₁ : ∀ x ∈ closure U, ‖fderiv ℝ w x‖ ≤ C₁)
    (hF₁ : ∀ x ∈ U, ‖fderiv ℝ (fun y => Real.log (hessian w y).det) x‖ ≤ F₁)
    (ha0 : ∀ x ∈ U, ‖a x‖ ≤ K₀) (ha1 : ∀ x ∈ U, ‖fderiv ℝ a x‖ ≤ K₁)
    (ha2 : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ a) x‖ ≤ K₂)
    (hb2 : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ b) x‖ ≤ Kb)
    (hρ0 : ∀ x ∈ frontier U, ρ x = 0) (hwg : ∀ x ∈ frontier U, w x = g x)
    (hφ : ∀ x ∈ frontier U, fderiv ℝ w x (a x) + b x = 0) {x₀ : E} (hx₀ : x₀ ∈ frontier U)
    (hx₀O : x₀ ∈ O) (hν : gradient ρ x₀ ≠ 0) (hR : ‖fderiv ℝ ρ x₀‖ ≤ R₁)
    (hG : ‖fderiv ℝ g x₀‖ ≤ G₁) :
    ‖fderiv ℝ (fun y => fderiv ℝ w y (a y) + b y) x₀‖ ≤
      (C₁ * K₂ + Kb + (F₁ * K₀ + 2 * n * K₁ + 1) / n * G₂ + 1) / c * R₁ +
        (F₁ * K₀ + 2 * n * K₁ + 1) / n * (G₁ + C₁) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  set B := (F₁ * K₀ + 2 * n * K₁ + 1) / n with hB
  set A := (C₁ * K₂ + Kb + B * G₂ + 1) / c with hA
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hCU : ∀ x ∈ U, ‖fderiv ℝ w x‖ ≤ C₁ := fun x hx => hC₁ x (subset_closure hx)
  have h1 := nonneg_add_barrier hUo hUb hV hUV hρ hg hw ha hb hc hρc hg2 hpsd hdet hCU hF₁
    ha0 ha1 ha2 hb2 hρ0 hwg fun x hx => (hφ x hx).ge
  have h2 := nonneg_add_barrier (a := fun y => -a y) (b := fun y => -b y) hUo hUb hV hUV hρ hg
    hw ha.neg hb.neg hc hρc hg2 hpsd hdet hCU hF₁
    (fun x hx => by rw [norm_neg]; exact ha0 x hx)
    (fun x hx => by rw [fderiv_fun_neg, norm_neg]; exact ha1 x hx)
    (fun x hx => by
      rw [show fderiv ℝ (fun y => -a y) = fun y => -fderiv ℝ a y from
          funext fun y => fderiv_fun_neg,
        fderiv_fun_neg, ContinuousLinearMap.opNorm_neg]
      exact ha2 x hx)
    (fun x hx => by
      rw [show fderiv ℝ (fun y => -b y) = fun y => -fderiv ℝ b y from
          funext fun y => fderiv_fun_neg,
        fderiv_fun_neg, ContinuousLinearMap.opNorm_neg]
      exact hb2 x hx) hρ0 hwg
    (fun x hx => by rw [map_neg, ← neg_add, hφ x hx, neg_zero])
  set β' : E → ℝ := fun y => -A * ρ y + B * (g y - w y) with hβ'
  have hUO : ∀ y ∈ O, ρ y < 0 → y ∈ closure U := fun y hy hρy =>
    subset_closure (by rw [hUeq]; exact ⟨hy, hρy⟩)
  have hx₀V : x₀ ∈ V := hUV (frontier_subset_closure hx₀)
  have hN := hV.mem_nhds hx₀V
  have hρd : DifferentiableAt ℝ ρ x₀ := (hρ.contDiffAt hN).differentiableAt (by simp)
  have hgd : DifferentiableAt ℝ g x₀ := (hg.contDiffAt hN).differentiableAt (by simp)
  have hwd : DifferentiableAt ℝ w x₀ := (hw.contDiffAt hN).differentiableAt (by simp)
  have hφd : DifferentiableAt ℝ (fun y => fderiv ℝ w y (a y) + b y) x₀ :=
    (((contDiffOn_fderiv_apply_field hV hw ha).add hb).contDiffAt hN).differentiableAt (by simp)
  have hβ'd : DifferentiableAt ℝ β' x₀ :=
    (hρd.const_mul (-A)).add ((hgd.sub hwd).const_mul B)
  have key := norm_gradient_le_of_barriers (β := fun y => -β' y) (β' := β') hO hx₀O (hρ0 x₀ hx₀)
    hρd hν hφd hβ'd.neg hβ'd
    (fun y hy hρy => by have := h1 y (hUO y hy hρy); simp only [hβ']; linarith)
    (fun y hy hρy => by
      have := h2 y (hUO y hy hρy)
      simp only [hβ', map_neg] at this ⊢
      linarith)
    (by simp only [hβ', hρ0 x₀ hx₀, hwg x₀ hx₀, hφ x₀ hx₀]; ring)
    (by simp only [hβ', hρ0 x₀ hx₀, hwg x₀ hx₀, hφ x₀ hx₀]; ring)
  have hb' := norm_fderiv_barrier_le hρd hgd hwd hA0 hB0 hR hG
    (hC₁ x₀ (frontier_subset_closure hx₀))
  rw [norm_gradient_eq_norm_fderiv, norm_gradient_eq_norm_fderiv, norm_gradient_eq_norm_fderiv,
    fderiv_fun_neg, norm_neg, max_self] at key
  exact key.trans hb'

/-- **Boundary normal derivative bound by the barrier** (one-sided). If
`φ = Dw(·)(a ·) + b ≥ 0` on `∂U` and `φ(x₀) = 0` at `x₀ ∈ ∂U`, then
`Dφ(x₀)(∇ρ(x₀)) ≤ (A R₁ + B (G₁ + C₁)) R₁`. -/
theorem fderiv_field_gradient_le_of_barrier [NeZero n] {O U V : Set E} {ρ g w b : E → ℝ}
    {a : E → E} (hO : IsOpen O) (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUeq : U = {x ∈ O | ρ x < 0}) (hV : IsOpen V) (hUV : closure U ⊆ V)
    (hρ : ContDiffOn ℝ 2 ρ V) (hg : ContDiffOn ℝ 2 g V)
    (hw : ContDiffOn ℝ 3 w V) (ha : ContDiffOn ℝ 2 a V) (hb : ContDiffOn ℝ 2 b V)
    {c G₂ C₁ F₁ K₀ K₁ K₂ Kb R₁ G₁ : ℝ} (hc : 0 < c) (hC0 : 0 ≤ C₁) (hF0 : 0 ≤ F₁)
    (hK00 : 0 ≤ K₀) (hK10 : 0 ≤ K₁) (hK20 : 0 ≤ K₂) (hKb0 : 0 ≤ Kb) (hG0 : 0 ≤ G₂)
    (hρc : ∀ x ∈ U, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪hessian ρ x v, v⟫_ℝ)
    (hg2 : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ G₂)
    (hpsd : ∀ x ∈ U, ∀ v, 0 ≤ ⟪hessian w x v, v⟫_ℝ) (hdet : ∀ x ∈ U, 0 < (hessian w x).det)
    (hC₁ : ∀ x ∈ closure U, ‖fderiv ℝ w x‖ ≤ C₁)
    (hF₁ : ∀ x ∈ U, ‖fderiv ℝ (fun y => Real.log (hessian w y).det) x‖ ≤ F₁)
    (ha0 : ∀ x ∈ U, ‖a x‖ ≤ K₀) (ha1 : ∀ x ∈ U, ‖fderiv ℝ a x‖ ≤ K₁)
    (ha2 : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ a) x‖ ≤ K₂)
    (hb2 : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ b) x‖ ≤ Kb)
    (hρ0 : ∀ x ∈ frontier U, ρ x = 0) (hwg : ∀ x ∈ frontier U, w x = g x)
    (hφ : ∀ x ∈ frontier U, 0 ≤ fderiv ℝ w x (a x) + b x) {x₀ : E} (hx₀ : x₀ ∈ frontier U)
    (hx₀O : x₀ ∈ O) (hν : gradient ρ x₀ ≠ 0) (hφ₀ : fderiv ℝ w x₀ (a x₀) + b x₀ = 0)
    (hR : ‖fderiv ℝ ρ x₀‖ ≤ R₁) (hG : ‖fderiv ℝ g x₀‖ ≤ G₁) :
    fderiv ℝ (fun y => fderiv ℝ w y (a y) + b y) x₀ (gradient ρ x₀) ≤
      ((C₁ * K₂ + Kb + (F₁ * K₀ + 2 * n * K₁ + 1) / n * G₂ + 1) / c * R₁ +
        (F₁ * K₀ + 2 * n * K₁ + 1) / n * (G₁ + C₁)) * R₁ := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  set B := (F₁ * K₀ + 2 * n * K₁ + 1) / n with hB
  set A := (C₁ * K₂ + Kb + B * G₂ + 1) / c with hA
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hCU : ∀ x ∈ U, ‖fderiv ℝ w x‖ ≤ C₁ := fun x hx => hC₁ x (subset_closure hx)
  have h1 := nonneg_add_barrier hUo hUb hV hUV hρ hg hw ha hb hc hρc hg2 hpsd hdet hCU hF₁
    ha0 ha1 ha2 hb2 hρ0 hwg hφ
  have hx₀V : x₀ ∈ V := hUV (frontier_subset_closure hx₀)
  have hN := hV.mem_nhds hx₀V
  have hρd : DifferentiableAt ℝ ρ x₀ := (hρ.contDiffAt hN).differentiableAt (by simp)
  have hgd : DifferentiableAt ℝ g x₀ := (hg.contDiffAt hN).differentiableAt (by simp)
  have hwd : DifferentiableAt ℝ w x₀ := (hw.contDiffAt hN).differentiableAt (by simp)
  have hφd : DifferentiableAt ℝ (fun y => fderiv ℝ w y (a y) + b y) x₀ :=
    (((contDiffOn_fderiv_apply_field hV hw ha).add hb).contDiffAt hN).differentiableAt (by simp)
  set β' : E → ℝ := fun y => -A * ρ y + B * (g y - w y) with hβ'
  have hβ'd : DifferentiableAt ℝ β' x₀ :=
    (hρd.const_mul (-A)).add ((hgd.sub hwd).const_mul B)
  have hmin := fderiv_nonneg_of_min_on_sublevel
    (h := fun y => (fun y => fderiv ℝ w y (a y) + b y) y + β' y) hO hx₀O (hρ0 x₀ hx₀) hρd hν
    (hφd.add hβ'd)
    (fun y hy hρy => by
      have := h1 y (subset_closure (by rw [hUeq]; exact ⟨hy, hρy⟩))
      simp only [hβ', hρ0 x₀ hx₀, hwg x₀ hx₀, hφ₀]
      linarith)
    (e := -gradient ρ x₀) (by
      rw [inner_neg_right, real_inner_self_eq_norm_sq]; nlinarith [sq_nonneg ‖gradient ρ x₀‖])
  rw [fderiv_fun_add hφd hβ'd, add_apply, map_neg, map_neg] at hmin
  have hb' := norm_fderiv_barrier_le hρd hgd hwd hA0 hB0 hR hG
    (hC₁ x₀ (frontier_subset_closure hx₀))
  have hgr : ‖gradient ρ x₀‖ ≤ R₁ := by rw [norm_gradient_eq_norm_fderiv]; exact hR
  have h3 : fderiv ℝ β' x₀ (gradient ρ x₀) ≥ -((A * R₁ + B * (G₁ + C₁)) * R₁) := by
    have := (fderiv ℝ β' x₀).le_opNorm (gradient ρ x₀)
    have h4 := neg_abs_le (fderiv ℝ β' x₀ (gradient ρ x₀))
    rw [← Real.norm_eq_abs] at h4
    have h5 : ‖fderiv ℝ β' x₀‖ * ‖gradient ρ x₀‖ ≤ (A * R₁ + B * (G₁ + C₁)) * R₁ :=
      mul_le_mul hb' hgr (norm_nonneg _) (by
        have h6 := (norm_nonneg _).trans hR
        have h7 := (norm_nonneg _).trans hG
        positivity)
    linarith
  linarith

end MongeAmpere

end
