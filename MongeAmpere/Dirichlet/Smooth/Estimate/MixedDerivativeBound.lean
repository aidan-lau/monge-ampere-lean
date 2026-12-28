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
# Mixed second derivatives on the boundary

`exists_mixed_bound`: for the uniformly convex defining function `ρ` of
`Dirichlet/Smooth/Domain/ConvexDefiningFunction.lean` and smooth `g`, there is `K` (depending only
on `U`, `ρ`, `g`, `C₁`, `F₁`) such that every convex `w ∈ C³` near `closure U` with `D²w ≥ 0`,
`det D²w > 0`, `|∇w| ≤ C₁`, `|∇ log det D²w| ≤ F₁`, `w = g` on `∂U` satisfies
`|D²w(x)[v, τ_e(x)]| ≤ K |v|` for `x ∈ ∂U`, `|e| ≤ 1`, where `τ_e = tangentField ρ e`. Proof: the
barrier argument (`norm_fderiv_field_le_of_barrier`) for `φ = D(w - g)(τ_e)`, which vanishes on
`∂U`.
-/

public section

namespace MongeAmpere

open Set Filter Topology Metric
open scoped InnerProductSpace ContDiff

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The function `x ↦ -Dg(x)(τ_e(x))` is jointly smooth in `(e, x)`. -/
theorem contDiffAt_neg_fderiv_tangentField {O : Set E} (hO : IsOpen O) {ρ g : E → ℝ}
    {k : ℕ} (hρ : ContDiffOn ℝ (k + 1) ρ O) (hg : ContDiff ℝ (k + 1) g) (e : E) {x : E}
    (hx : x ∈ O) :
    ContDiffAt ℝ k (fun q : E × E => -(fderiv ℝ g q.2 (levelSetTangentField ρ q.1 q.2)))
        (e, x) := by
  have h1 : ContDiffAt ℝ k (fun q : E × E => fderiv ℝ g q.2) (e, x) :=
    ContDiffAt.comp (g := fderiv ℝ g) (f := (Prod.snd : E × E → E)) (e, x)
      (hg.fderiv_right le_rfl).contDiffAt contDiffAt_snd
  exact (h1.clm_apply (contDiffAt_tangentField hO hρ e hx)).neg

/-- **Mixed boundary bound.** -/
theorem exists_mixed_bound [NeZero n] {O U : Set E} {ρ g : E → ℝ} {c : ℝ} (hO : IsOpen O)
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUeq : U = {x ∈ O | ρ x < 0})
    (hUO : closure U ⊆ O) (hρ : ContDiffOn ℝ ∞ ρ O) (hρ0 : ∀ x ∈ frontier U, ρ x = 0)
    (hν : ∀ x ∈ frontier U, gradient ρ x ≠ 0) (hc : 0 < c)
    (hρc : ∀ x ∈ O, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪hessian ρ x v, v⟫_ℝ) (hg : ContDiff ℝ ∞ g)
    (C₁ F₁ : ℝ) :
    ∃ K : ℝ, ∀ (V : Set E) (w : E → ℝ), IsOpen V → closure U ⊆ V → V ⊆ O →
      ContDiffOn ℝ 3 w V → (∀ x ∈ U, ∀ v, 0 ≤ ⟪hessian w x v, v⟫_ℝ) →
      (∀ x ∈ U, 0 < (hessian w x).det) → (∀ x ∈ closure U, ‖fderiv ℝ w x‖ ≤ C₁) →
      (∀ x ∈ U, ‖fderiv ℝ (fun y => Real.log (hessian w y).det) x‖ ≤ F₁) →
      (∀ x ∈ frontier U, w x = g x) →
      ∀ x ∈ frontier U, ∀ e : E, ‖e‖ ≤ 1 → ∀ v : E,
        |fderiv ℝ (fderiv ℝ w) x v (levelSetTangentField ρ e x)| ≤ K * ‖v‖ := by
  have hK : IsCompact (closure U) := hUb.isCompact_closure
  obtain ⟨R₁, P₂, hR0, hP0, hR⟩ := exists_fderiv_bounds_of_contDiffOn hO hK hUO hρ
  obtain ⟨G₁, G₂, hG10, hG20, hG⟩ :=
    exists_fderiv_bounds_of_contDiffOn isOpen_univ hK (subset_univ _) hg.contDiffOn
  have h3 : ContDiffOn ℝ ((2 : ℕ) + 1) ρ O := hρ.of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨Ma, hMa⟩ := exists_bound_param (V := O) hK hUO (isCompact_closedBall (0 : E) 1)
    (F := fun e x => levelSetTangentField ρ e x) fun e x hx => contDiffAt_tangentField hO h3 e hx
  obtain ⟨Mb, hMb⟩ := exists_bound_param (V := O) hK hUO (isCompact_closedBall (0 : E) 1)
    (F := fun e x => -(fderiv ℝ g x (levelSetTangentField ρ e x))) fun e x hx =>
      contDiffAt_neg_fderiv_tangentField hO h3 (hg.of_le (WithTop.coe_le_coe.2 le_top)) e hx
  set Ma' := max Ma 0
  set Mb' := max Mb 0
  set C₁' := max C₁ 0
  set F₁' := max F₁ 0
  set B := (F₁' * Ma' + 2 * n * Ma' + 1) / n
  set A := (C₁' * Ma' + Mb' + B * G₂ + 1) / c
  refine ⟨A * R₁ + B * (G₁ + C₁') + (C₁' + G₁) * Ma' + G₂ * Ma',
    fun V w hV hUV hVO hw hpsd hdet hC₁ hF₁ hwg x hx e he v => ?_⟩
  have hρV : ContDiffOn ℝ 2 ρ V := (hρ.of_le (WithTop.coe_le_coe.2 le_top)).mono hVO
  have hgV : ContDiffOn ℝ 2 g V := (hg.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn
  have he' : e ∈ closedBall (0 : E) 1 := by rw [mem_closedBall, dist_zero_right]; exact he
  set a : E → E := levelSetTangentField ρ e with ha_def
  set b : E → ℝ := fun y => -(fderiv ℝ g y (a y)) with hb_def
  have ha : ContDiffOn ℝ 2 a V := fun y hy =>
    (contDiffAt_tangentField_right hO (k := 2) h3 e (hVO hy)).contDiffWithinAt
  have hb : ContDiffOn ℝ 2 b V :=
    (((hg.fderiv_right (m := 2) (WithTop.coe_le_coe.2 le_top)).contDiffOn).clm_apply ha).neg
  have hxV : x ∈ V := hUV (frontier_subset_closure hx)
  have hxO : x ∈ O := hUO (frontier_subset_closure hx)
  have hCU : ∀ y ∈ closure U, ‖fderiv ℝ w y‖ ≤ C₁' := fun y hy =>
    (hC₁ y hy).trans (le_max_left _ _)
  have hFU : ∀ y ∈ U, ‖fderiv ℝ (fun y => Real.log (hessian w y).det) y‖ ≤ F₁' := fun y hy =>
    (hF₁ y hy).trans (le_max_left _ _)
  have hφ0 : ∀ y ∈ frontier U, fderiv ℝ w y (a y) + b y = 0 := by
    intro y hy
    have hyV : y ∈ V := hUV (frontier_subset_closure hy)
    have := fderiv_sub_apply_tangentField_eq_zero hO hUo hUeq (hρ.of_le (by simp)) hUO hρ0 hν
      hy ((hw.contDiffAt (hV.mem_nhds hyV)).of_le (by norm_num))
      (hg.of_le (by simp)).contDiffAt hwg e
    simp only [hb_def, ha_def]
    linarith
  have key := norm_fderiv_field_le_of_barrier hO hUo hUb hUeq hV hUV hρV hgV hw ha hb hc
    (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
    (le_max_right _ _) (le_max_right _ _) hG20
    (fun y hy => hρc y (hUO (subset_closure hy))) (fun y hy => (hG y (subset_closure hy)).2)
    hpsd hdet hCU hFU
    (fun y hy => ((hMa e he' y (subset_closure hy)).1).trans (le_max_left _ _))
    (fun y hy => ((hMa e he' y (subset_closure hy)).2.1).trans (le_max_left _ _))
    (fun y hy => ((hMa e he' y (subset_closure hy)).2.2).trans (le_max_left _ _))
    (fun y hy => ((hMb e he' y (subset_closure hy)).2.2).trans (le_max_left _ _))
    hρ0 hwg hφ0 hx hxO (hν x hx) (hR x (frontier_subset_closure hx)).1
    (hG x (frontier_subset_closure hx)).1
  -- expand `Dφ(x) v`
  have hN := hV.mem_nhds hxV
  have hw2 : ContDiffAt ℝ 2 w x := (hw.contDiffAt hN).of_le (by norm_num)
  have hdw : DifferentiableAt ℝ (fderiv ℝ w) x :=
    (hw2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hdg : DifferentiableAt ℝ (fderiv ℝ g) x :=
    ((hg.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable (by simp)) x
  have hda : DifferentiableAt ℝ a x := (ha.contDiffAt hN).differentiableAt (by simp)
  have hφw : DifferentiableAt ℝ (fun y => fderiv ℝ w y (a y)) x :=
    hdw.clm_apply hda
  have hφg : DifferentiableAt ℝ (fun y => fderiv ℝ g y (a y)) x := hdg.clm_apply hda
  have hexp : fderiv ℝ (fun y => fderiv ℝ w y (a y) + b y) x v =
      fderiv ℝ w x (fderiv ℝ a x v) + fderiv ℝ (fderiv ℝ w) x v (a x) -
        (fderiv ℝ g x (fderiv ℝ a x v) + fderiv ℝ (fderiv ℝ g) x v (a x)) := by
    have hbd : DifferentiableAt ℝ b x := hφg.neg
    rw [fderiv_fun_add hφw hbd, add_apply, hb_def, fderiv_fun_neg, neg_apply,
      fderiv_fderiv_apply_field hdw hda, fderiv_fderiv_apply_field hdg hda]
    ring
  have hxc := frontier_subset_closure hx
  have bφ : |fderiv ℝ (fun y => fderiv ℝ w y (a y) + b y) x v| ≤
      (A * R₁ + B * (G₁ + C₁')) * ‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right key
      (norm_nonneg _))
  have hDa : ‖fderiv ℝ a x v‖ ≤ Ma' * ‖v‖ :=
    ((fderiv ℝ a x).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      ((hMa e he' x hxc).2.1.trans (le_max_left _ _)) (norm_nonneg _))
  have hax : ‖a x‖ ≤ Ma' := (hMa e he' x hxc).1.trans (le_max_left _ _)
  have b1 : |fderiv ℝ w x (fderiv ℝ a x v)| ≤ C₁' * (Ma' * ‖v‖) := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ w x).le_opNorm _).trans (mul_le_mul (hCU x hxc) hDa (norm_nonneg _)
      (le_max_right _ _))
  have b2 : |fderiv ℝ g x (fderiv ℝ a x v)| ≤ G₁ * (Ma' * ‖v‖) := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ g x).le_opNorm _).trans (mul_le_mul (hG x hxc).1 hDa (norm_nonneg _)
      hG10)
  have b3 : |fderiv ℝ (fderiv ℝ g) x v (a x)| ≤ G₂ * ‖v‖ * Ma' := by
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ (fderiv ℝ g) x).le_opNorm₂ v (a x)).trans ?_
    gcongr
    exact (hG x hxc).2
  have hsolve : fderiv ℝ (fderiv ℝ w) x v (a x) =
      fderiv ℝ (fun y => fderiv ℝ w y (a y) + b y) x v - fderiv ℝ w x (fderiv ℝ a x v) +
        fderiv ℝ g x (fderiv ℝ a x v) + fderiv ℝ (fderiv ℝ g) x v (a x) := by
    rw [hexp]; ring
  rw [hsolve]
  calc |fderiv ℝ (fun y => fderiv ℝ w y (a y) + b y) x v - fderiv ℝ w x (fderiv ℝ a x v) +
        fderiv ℝ g x (fderiv ℝ a x v) + fderiv ℝ (fderiv ℝ g) x v (a x)|
      ≤ |fderiv ℝ (fun y => fderiv ℝ w y (a y) + b y) x v| +
          |fderiv ℝ w x (fderiv ℝ a x v)| + |fderiv ℝ g x (fderiv ℝ a x v)| +
          |fderiv ℝ (fderiv ℝ g) x v (a x)| := by
        have := abs_add_le (fderiv ℝ (fun y => fderiv ℝ w y (a y) + b y) x v -
          fderiv ℝ w x (fderiv ℝ a x v) + fderiv ℝ g x (fderiv ℝ a x v))
          (fderiv ℝ (fderiv ℝ g) x v (a x))
        have := abs_add_le (fderiv ℝ (fun y => fderiv ℝ w y (a y) + b y) x v -
          fderiv ℝ w x (fderiv ℝ a x v)) (fderiv ℝ g x (fderiv ℝ a x v))
        have := abs_sub (fderiv ℝ (fun y => fderiv ℝ w y (a y) + b y) x v)
          (fderiv ℝ w x (fderiv ℝ a x v))
        linarith
    _ ≤ _ := by nlinarith [norm_nonneg v]

end MongeAmpere

end
