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
import MongeAmpere.Dirichlet.Smooth.Estimate.TangentialDerivative
import MongeAmpere.Dirichlet.Smooth.Estimate.BoundaryBarrier
import MongeAmpere.Dirichlet.Smooth.Estimate.LogDensityLowerBound
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# The double normal derivative at the minimum point

Let `m = D²w(x₀)[u₀, u₀]` be the minimum of the tangential second derivatives
`D²w(x)[u, u]` (`x ∈ ∂U`, `|u| = 1`, `u ⊥ ∇ρ(x)`). With `ξ = tangentField ρ u₀` the function
`χ = |∇ρ|² (D²g[ξ, ξ] - m |ξ|²) + D(w - g)(∇ρ) D²ρ[ξ, ξ]` equals `|∇ρ|² (D²w[ξ, ξ] - m |ξ|²) ≥ 0`
on `∂U` (tangential identity) and vanishes at `x₀`; it has the form `Dw(·)(a ·) + b` with smooth
`a`, `b`. The one-sided barrier argument bounds `Dχ(x₀)(∇ρ)`, which contains
`D²ρ[ξ₀, ξ₀] D²w(x₀)[∇ρ, ∇ρ]`, and `D²ρ[ξ₀, ξ₀] ≥ c |∇ρ|⁴`. Result:
`exists_normal_bound_at_min` (Trudinger's argument, [CNS §2], [GT §17.7]).
-/

public section

namespace MongeAmpere

open Set Filter Topology Metric
open scoped InnerProductSpace ContDiff

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The vector field of the double-normal argument: `D²ρ[ξ, ξ] ∇ρ`, `ξ = τ_u`. -/
@[expose] noncomputable def normalFieldA (ρ : E → ℝ) (u x : E) : E :=
  fderiv ℝ (fderiv ℝ ρ) x (levelSetTangentField ρ u x) (levelSetTangentField ρ u x) • gradient ρ x

/-- The scalar part of the double-normal argument. -/
@[expose] noncomputable def normalFieldB (ρ g : E → ℝ) (u : E) (m : ℝ) (x : E) : ℝ :=
  ‖gradient ρ x‖ ^ 2 * (fderiv ℝ (fderiv ℝ g) x (levelSetTangentField ρ u x)
      (levelSetTangentField ρ u x) -
    m * ‖levelSetTangentField ρ u x‖ ^ 2) -
    fderiv ℝ g x (gradient ρ x) *
      fderiv ℝ (fderiv ℝ ρ) x (levelSetTangentField ρ u x) (levelSetTangentField ρ u x)

theorem contDiffAt_gradient_of_contDiffOn {O : Set E} (hO : IsOpen O) {ρ : E → ℝ} {k : ℕ}
    (hρ : ContDiffOn ℝ (k + 1) ρ O) {x : E} (hx : x ∈ O) : ContDiffAt ℝ k (gradient ρ) x :=
  (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp x
    ((hρ.contDiffAt (hO.mem_nhds hx)).fderiv_right (m := k) le_rfl)

/-- Joint smoothness of the fields `normalFieldA` and `normalFieldB` in `((u, m), x)`. -/
theorem contDiffAt_normalFields {O : Set E} (hO : IsOpen O) {ρ g : E → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ O) (hg : ContDiff ℝ ∞ g) (p : E × ℝ) {x : E} (hx : x ∈ O) :
    ContDiffAt ℝ 2 (fun q : (E × ℝ) × E => normalFieldA ρ q.1.1 q.2) (p, x) ∧
      ContDiffAt ℝ 2 (fun q : (E × ℝ) × E => normalFieldB ρ g q.1.1 q.1.2 q.2) (p, x) := by
  have hle : ∀ k : ℕ, (k : WithTop ℕ∞) ≤ ∞ := fun k => WithTop.coe_le_coe.2 le_top
  have hsnd : ContDiffAt ℝ 2 (fun q : (E × ℝ) × E => q.2) (p, x) := contDiffAt_snd
  have hgr : ContDiffAt ℝ 2 (fun q : (E × ℝ) × E => gradient ρ q.2) (p, x) :=
    ContDiffAt.comp (g := gradient ρ) (p, x)
      (contDiffAt_gradient_of_contDiffOn hO (k := 2) (hρ.of_le (hle _)) hx) hsnd
  have hH : ContDiffAt ℝ 2 (fun q : (E × ℝ) × E => fderiv ℝ (fderiv ℝ ρ) q.2) (p, x) := by
    have h1 : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ ρ)) x :=
      ((hρ.contDiffAt (hO.mem_nhds hx)).fderiv_right (m := 3) (hle _)).fderiv_right
        (m := 2) (by norm_num)
    exact ContDiffAt.comp (g := fderiv ℝ (fderiv ℝ ρ)) (p, x) h1 hsnd
  have hξ : ContDiffAt ℝ 2 (fun q : (E × ℝ) × E => levelSetTangentField ρ q.1.1 q.2) (p, x) :=
    ContDiffAt.comp (g := fun r : E × E => levelSetTangentField ρ r.1 r.2)
      (f := fun q : (E × ℝ) × E => (q.1.1, q.2)) (p, x)
      (contDiffAt_tangentField hO (k := 2) (hρ.of_le (hle _)) p.1 hx) (by fun_prop)
  have hG : ContDiffAt ℝ 2 (fun q : (E × ℝ) × E => fderiv ℝ (fderiv ℝ g) q.2) (p, x) :=
    ContDiffAt.comp (g := fderiv ℝ (fderiv ℝ g)) (p, x)
      ((hg.fderiv_right (m := 3) (hle _)).fderiv_right (m := 2) (by norm_num)).contDiffAt hsnd
  have hDg : ContDiffAt ℝ 2 (fun q : (E × ℝ) × E => fderiv ℝ g q.2) (p, x) :=
    ContDiffAt.comp (g := fderiv ℝ g) (p, x) (hg.fderiv_right (m := 2) (hle _)).contDiffAt hsnd
  have hHξ := (hH.clm_apply hξ).clm_apply hξ
  constructor
  · simp only [normalFieldA]
    exact hHξ.smul hgr
  · simp only [normalFieldB]
    have hm : ContDiffAt ℝ 2 (fun q : (E × ℝ) × E => q.1.2) (p, x) := by fun_prop
    exact ((hgr.norm_sq ℝ).mul (((hG.clm_apply hξ).clm_apply hξ).sub
      (hm.mul (hξ.norm_sq ℝ)))).sub ((hDg.clm_apply hgr).mul hHξ)

/-- On `∂U`, `Dw(a) + b = |∇ρ|² (D²w[ξ, ξ] - m |ξ|²)` for the fields of the double-normal
argument (`ξ = τ_u`). -/
theorem normalField_eq_on_frontier {O U : Set E} {ρ g w : E → ℝ} (hO : IsOpen O)
    (hUo : IsOpen U) (hUeq : U = {x ∈ O | ρ x < 0}) (hρ : ContDiffOn ℝ 2 ρ O)
    (hUO : closure U ⊆ O) (hρ0 : ∀ x ∈ frontier U, ρ x = 0)
    (hν : ∀ x ∈ frontier U, gradient ρ x ≠ 0) (hw : ∀ y ∈ frontier U, ContDiffAt ℝ 2 w y)
    (hg : ∀ y ∈ frontier U, ContDiffAt ℝ 2 g y) (hwg : ∀ y ∈ frontier U, w y = g y)
    (u : E) (m : ℝ) {y : E} (hy : y ∈ frontier U) :
    fderiv ℝ w y (normalFieldA ρ u y) + normalFieldB ρ g u m y =
      ‖gradient ρ y‖ ^ 2 * (fderiv ℝ (fderiv ℝ w) y (levelSetTangentField ρ u y)
          (levelSetTangentField ρ u y) -
        m * ‖levelSetTangentField ρ u y‖ ^ 2) := by
  have hξ : ⟪gradient ρ y, levelSetTangentField ρ u y⟫_ℝ = 0 := inner_gradient_tangentField ρ u y
  have hξ' : ⟪levelSetTangentField ρ u y, gradient ρ y⟫_ℝ = 0 := by rw [real_inner_comm]; exact hξ
  have hTT := fderiv_fderiv_tangential_eq hO hUo hUeq hρ hUO hρ0 hν hw hg hwg hy hξ hξ'
  have hN : ‖gradient ρ y‖ ≠ 0 := norm_ne_zero_iff.2 (hν y hy)
  simp only [normalFieldA, normalFieldB, map_smul, smul_eq_mul]
  rw [hTT]
  field_simp
  ring

/-- **Double normal derivative at the minimum point.** -/
theorem exists_normal_bound_at_min [NeZero n] {O U : Set E} {ρ g : E → ℝ} {c : ℝ}
    (hO : IsOpen O) (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUeq : U = {x ∈ O | ρ x < 0}) (hUO : closure U ⊆ O) (hρ : ContDiffOn ℝ ∞ ρ O)
    (hρ0 : ∀ x ∈ frontier U, ρ x = 0) (hν : ∀ x ∈ frontier U, gradient ρ x ≠ 0) (hc : 0 < c)
    (hρc : ∀ x ∈ O, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪hessian ρ x v, v⟫_ℝ) (hg : ContDiff ℝ ∞ g)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₀ν : ∀ x ∈ frontier U, c₀ ≤ ‖gradient ρ x‖) (C₁ F₁ M : ℝ) :
    ∃ K : ℝ, ∀ (V : Set E) (w : E → ℝ), IsOpen V → closure U ⊆ V → V ⊆ O →
      ContDiffOn ℝ 3 w V → (∀ x ∈ U, ∀ v, 0 ≤ ⟪hessian w x v, v⟫_ℝ) →
      (∀ x ∈ U, 0 < (hessian w x).det) → (∀ x ∈ closure U, ‖fderiv ℝ w x‖ ≤ C₁) →
      (∀ x ∈ U, ‖fderiv ℝ (fun y => Real.log (hessian w y).det) x‖ ≤ F₁) →
      (∀ x ∈ frontier U, w x = g x) →
      ∀ x₀ ∈ frontier U, ∀ u₀ : E, ‖u₀‖ = 1 → ⟪u₀, gradient ρ x₀⟫_ℝ = 0 →
      ∀ m ∈ Icc (0 : ℝ) M, fderiv ℝ (fderiv ℝ w) x₀ u₀ u₀ = m →
      (∀ x ∈ frontier U, ∀ u : E, ⟪u, gradient ρ x⟫_ℝ = 0 →
        m * ‖u‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ w) x u u) →
      fderiv ℝ (fderiv ℝ w) x₀ (gradient ρ x₀) (gradient ρ x₀) ≤ K := by
  have hle : ∀ k : ℕ, (k : WithTop ℕ∞) ≤ ∞ := fun k => WithTop.coe_le_coe.2 le_top
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hK : IsCompact (closure U) := hUb.isCompact_closure
  obtain ⟨R₁, P₂, hR0, hP0, hR⟩ := exists_fderiv_bounds_of_contDiffOn hO hK hUO hρ
  obtain ⟨G₁, G₂, hG10, hG20, hG⟩ :=
    exists_fderiv_bounds_of_contDiffOn isOpen_univ hK (subset_univ _) hg.contDiffOn
  have hQ : IsCompact (closedBall (0 : E) 1 ×ˢ Icc (0 : ℝ) M) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨Ma, hMa⟩ := exists_bound_param (V := O) hK hUO hQ
    (F := fun p x => normalFieldA ρ p.1 x) fun p x hx =>
      (contDiffAt_normalFields hO hρ hg p hx).1
  obtain ⟨Mb, hMb⟩ := exists_bound_param (V := O) hK hUO hQ
    (F := fun p x => normalFieldB ρ g p.1 p.2 x) fun p x hx =>
      (contDiffAt_normalFields hO hρ hg p hx).2
  set Ma' := max Ma 0
  set Mb' := max Mb 0
  set C₁' := max C₁ 0
  set F₁' := max F₁ 0
  have hMa0 : 0 ≤ Ma' := le_max_right _ _
  have hMb0 : 0 ≤ Mb' := le_max_right _ _
  have hC0 : 0 ≤ C₁' := le_max_right _ _
  have hF0 : 0 ≤ F₁' := le_max_right _ _
  set B := (F₁' * Ma' + 2 * n * Ma' + 1) / n
  set A := (C₁' * Ma' + Mb' + B * G₂ + 1) / c
  have hB0 : 0 ≤ B := by positivity
  have hA0 : 0 ≤ A := by positivity
  set K' := (A * R₁ + B * (G₁ + C₁')) * R₁ + C₁' * Ma' * R₁ + Mb' * R₁
  have hK'0 : 0 ≤ K' := by positivity
  refine ⟨K' / (c * c₀ ^ 4), fun V w hV hUV hVO hw hpsd hdet hC₁ hF₁ hwg x₀ hx₀ u₀ hu₀ hu₀t
    m hm hmin hmmin => ?_⟩
  have hρV : ContDiffOn ℝ 2 ρ V := (hρ.of_le (hle 2)).mono hVO
  have hgV : ContDiffOn ℝ 2 g V := (hg.of_le (hle 2)).contDiffOn
  have hp : (u₀, m) ∈ closedBall (0 : E) 1 ×ˢ Icc (0 : ℝ) M :=
    ⟨by rw [mem_closedBall, dist_zero_right, hu₀], hm⟩
  set a : E → E := normalFieldA ρ u₀ with ha_def
  set b : E → ℝ := normalFieldB ρ g u₀ m with hb_def
  have hcomp : ∀ y : E, ContDiffAt ℝ 2 (fun x : E => ((u₀, m), x)) y := fun y => by fun_prop
  have ha : ContDiffOn ℝ 2 a V := fun y hy =>
    (ContDiffAt.comp (g := fun q : (E × ℝ) × E => normalFieldA ρ q.1.1 q.2) y
      (contDiffAt_normalFields hO hρ hg (u₀, m) (hVO hy)).1 (hcomp y)).contDiffWithinAt
  have hb : ContDiffOn ℝ 2 b V := fun y hy =>
    (ContDiffAt.comp (g := fun q : (E × ℝ) × E => normalFieldB ρ g q.1.1 q.1.2 q.2) y
      (contDiffAt_normalFields hO hρ hg (u₀, m) (hVO hy)).2 (hcomp y)).contDiffWithinAt
  have hwF : ∀ y ∈ frontier U, ContDiffAt ℝ 2 w y := fun y hy =>
    (hw.contDiffAt (hV.mem_nhds (hUV (frontier_subset_closure hy)))).of_le (by norm_num)
  have hgF : ∀ y ∈ frontier U, ContDiffAt ℝ 2 g y := fun y _ => (hg.of_le (hle 2)).contDiffAt
  have hρO : ContDiffOn ℝ 2 ρ O := hρ.of_le (hle 2)
  have hχ : ∀ y ∈ frontier U, fderiv ℝ w y (a y) + b y =
      ‖gradient ρ y‖ ^ 2 * (fderiv ℝ (fderiv ℝ w) y (levelSetTangentField ρ u₀ y)
        (levelSetTangentField ρ u₀ y) - m * ‖levelSetTangentField ρ u₀ y‖ ^ 2) := fun y hy =>
    normalField_eq_on_frontier hO hUo hUeq hρO hUO hρ0 hν hwF hgF hwg u₀ m hy
  have hφ : ∀ y ∈ frontier U, 0 ≤ fderiv ℝ w y (a y) + b y := by
    intro y hy
    rw [hχ y hy]
    have := hmmin y hy (levelSetTangentField ρ u₀ y)
      (by rw [real_inner_comm]; exact inner_gradient_tangentField ρ u₀ y)
    have : 0 ≤ ‖gradient ρ y‖ ^ 2 := sq_nonneg _
    nlinarith
  set N := ‖gradient ρ x₀‖ ^ 2 with hNdef
  have hξ₀ : levelSetTangentField ρ u₀ x₀ = N • u₀ := tangentField_of_inner_eq_zero ρ hu₀t
  have hφ₀ : fderiv ℝ w x₀ (a x₀) + b x₀ = 0 := by
    rw [hχ x₀ hx₀, hξ₀]
    simp only [map_smul, smul_apply, smul_eq_mul, norm_smul, hu₀, Real.norm_eq_abs]
    rw [hmin, mul_one, sq_abs]
    ring
  have hCU : ∀ y ∈ closure U, ‖fderiv ℝ w y‖ ≤ C₁' := fun y hy =>
    (hC₁ y hy).trans (le_max_left _ _)
  have hFU : ∀ y ∈ U, ‖fderiv ℝ (fun y => Real.log (hessian w y).det) y‖ ≤ F₁' :=
    fun y hy => (hF₁ y hy).trans (le_max_left _ _)
  have hx₀c := frontier_subset_closure hx₀
  have hx₀O : x₀ ∈ O := hUO hx₀c
  have key := fderiv_field_gradient_le_of_barrier hO hUo hUb hUeq hV hUV hρV hgV hw ha hb hc
    hC0 hF0 hMa0 hMa0 hMa0 hMb0 hG20
    (fun y hy => hρc y (hUO (subset_closure hy))) (fun y hy => (hG y (subset_closure hy)).2)
    hpsd hdet hCU hFU
    (fun y hy => ((hMa _ hp y (subset_closure hy)).1).trans (le_max_left _ _))
    (fun y hy => ((hMa _ hp y (subset_closure hy)).2.1).trans (le_max_left _ _))
    (fun y hy => ((hMa _ hp y (subset_closure hy)).2.2).trans (le_max_left _ _))
    (fun y hy => ((hMb _ hp y (subset_closure hy)).2.2).trans (le_max_left _ _))
    hρ0 hwg hφ hx₀ hx₀O (hν x₀ hx₀) hφ₀ (hR x₀ hx₀c).1 (hG x₀ hx₀c).1
  -- expand `Dχ(x₀)(∇ρ)`
  set v := gradient ρ x₀ with hv
  have hxV : x₀ ∈ V := hUV hx₀c
  have hNV := hV.mem_nhds hxV
  have hw2 : ContDiffAt ℝ 2 w x₀ := (hw.contDiffAt hNV).of_le (by norm_num)
  have hdw : DifferentiableAt ℝ (fderiv ℝ w) x₀ :=
    (hw2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hda : DifferentiableAt ℝ a x₀ := (ha.contDiffAt hNV).differentiableAt (by simp)
  have hdb : DifferentiableAt ℝ b x₀ := (hb.contDiffAt hNV).differentiableAt (by simp)
  rw [fderiv_fun_add (hdw.clm_apply hda) hdb, add_apply,
    fderiv_fderiv_apply_field hdw hda] at key
  set s := fderiv ℝ (fderiv ℝ ρ) x₀ (levelSetTangentField ρ u₀ x₀)
      (levelSetTangentField ρ u₀ x₀) with hs
  have hax : a x₀ = s • v := rfl
  rw [hax, map_smul, smul_eq_mul] at key
  have hvR : ‖v‖ ≤ R₁ := by rw [hv, norm_gradient_eq_norm_fderiv]; exact (hR x₀ hx₀c).1
  have hDa : ‖fderiv ℝ a x₀ v‖ ≤ Ma' * R₁ :=
    ((fderiv ℝ a x₀).le_opNorm v).trans (mul_le_mul
      ((hMa _ hp x₀ hx₀c).2.1.trans (le_max_left _ _)) hvR (norm_nonneg _) hMa0)
  have b1 : -(C₁' * (Ma' * R₁)) ≤ fderiv ℝ w x₀ (fderiv ℝ a x₀ v) := by
    have h := ((fderiv ℝ w x₀).le_opNorm (fderiv ℝ a x₀ v)).trans
      (mul_le_mul (hCU x₀ hx₀c) hDa (norm_nonneg _) hC0)
    have h' := neg_abs_le (fderiv ℝ w x₀ (fderiv ℝ a x₀ v))
    rw [← Real.norm_eq_abs] at h'
    linarith
  have b2 : -(Mb' * R₁) ≤ fderiv ℝ b x₀ v := by
    have h := ((fderiv ℝ b x₀).le_opNorm v).trans (mul_le_mul
      ((hMb _ hp x₀ hx₀c).2.1.trans (le_max_left _ _)) hvR (norm_nonneg _) hMb0)
    have h' := neg_abs_le (fderiv ℝ b x₀ v)
    rw [← Real.norm_eq_abs] at h'
    linarith
  have hsK : s * fderiv ℝ (fderiv ℝ w) x₀ v v ≤ K' := by
    have : C₁' * (Ma' * R₁) = C₁' * Ma' * R₁ := by ring
    simp only [K']
    linarith
  -- lower bound on `s`
  have hc₀x := hc₀ν x₀ hx₀
  have hs0 : c * c₀ ^ 4 ≤ s := by
    have h1 := hρc x₀ hx₀O (levelSetTangentField ρ u₀ x₀)
    rw [hessian_inner, hξ₀, norm_smul, hu₀, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      mul_one] at h1
    rw [hs, hξ₀]
    have h2 : c₀ ^ 4 ≤ N ^ 2 := by
      rw [hNdef, ← pow_mul]
      exact pow_le_pow_left₀ hc₀.le hc₀x 4
    calc c * c₀ ^ 4 ≤ c * N ^ 2 := mul_le_mul_of_nonneg_left h2 hc.le
      _ ≤ _ := h1
  have hpos : 0 < c * c₀ ^ 4 := by positivity
  by_cases hD : fderiv ℝ (fderiv ℝ w) x₀ v v ≤ 0
  · exact hD.trans (div_nonneg hK'0 hpos.le)
  · push Not at hD
    have hspos : 0 < s := hpos.trans_le hs0
    calc fderiv ℝ (fderiv ℝ w) x₀ v v ≤ K' / s := by
          rw [le_div_iff₀ hspos]; linarith
      _ ≤ K' / (c * c₀ ^ 4) := div_le_div_of_nonneg_left hK'0 hpos hs0

end MongeAmpere

end
