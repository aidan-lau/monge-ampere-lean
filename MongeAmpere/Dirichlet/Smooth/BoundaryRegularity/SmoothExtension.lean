/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorW2p.IsSmoothUniformlyConvexDomain
public import MongeAmpere.Statements.InteriorW2p.HasC2AlphaBound
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import MongeAmpere.Elliptic.LinearDirichlet.OddReflection
import MongeAmpere.Dirichlet.Smooth.BoundaryRegularity.ChartHolder
import MongeAmpere.Dirichlet.Smooth.BoundaryRegularity.IteratedDerivativeLimit
import MongeAmpere.Dirichlet.Smooth.InteriorRegularity.MongeAmpereBootstrap
import MongeAmpere.Dirichlet.Smooth.Domain.SmoothExtension

/-!
# Regularity up to the boundary and extension of `C^{2,α}` solutions

The regularity step of the proof of (F7), assembled from interior regularity
(`contDiffOn_of_hasC2AlphaBound_of_det_hessian_eq`), boundary regularity (`holAt_chart` and
`HolAt.eventually_contDiffOn_closure`) and the extension step
(`exists_contDiffOn_extension_of_contDiffOn_closure_ext`).

At a boundary point `x̄`, with `e = Φ x̄` and the chart `X = chartX Ψ e R`, `u = v ∘ X - g ∘ X` is
`C^m` on `closure (B_ρ⁺)` for small `ρ`; hence `v ∘ X` is, and `v = (v ∘ X) ∘ Y` on
`closure U ∩ N` with `N = {⟪Φ x, e⟫ > 0} ∩ Y⁻¹ B_ρ`, as `Y` maps `closure U ∩ N` into
`closure (B_ρ⁺)`. With interior regularity in `U`,
`contDiffOn_of_locally_contDiffOn` gives `ContDiffOn ℝ m v (closure U)`, and the extension step
extends.

## Main results

* `exists_contDiffOn_bdry_nhd`, `exists_contDiffOn_extension_of_solution`.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped ContDiff

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

theorem subset_closure_halfBall_breg {e : E} (he : ‖e‖ = 1) (ρ : ℝ) :
    ball (0 : E) ρ ∩ {y | 0 ≤ inner ℝ y e} ⊆ closure (ball (0 : E) ρ ∩ upperH e) := by
  rintro y ⟨hyb, hy0⟩
  have hyρ : ‖y‖ < ρ := mem_ball_zero_iff.1 hyb
  have ht : Tendsto (fun t : ℝ => y + t • e) (𝓝[>] 0) (𝓝 y) := by
    have : Tendsto (fun t : ℝ => y + t • e) (𝓝 0) (𝓝 (y + (0 : ℝ) • e)) :=
      tendsto_const_nhds.add (tendsto_id.smul_const e)
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ρ - ‖y‖ by linarith)] with t ht
  refine ⟨mem_ball_zero_iff.2 ?_, ?_⟩
  · calc ‖y + t • e‖ ≤ ‖y‖ + ‖t • e‖ := norm_add_le _ _
      _ = ‖y‖ + t := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg ht.1.le]
      _ < ρ := by linarith [ht.2]
  · change 0 < inner ℝ (y + t • e) e
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
    have := ht.1
    change 0 ≤ inner ℝ y e at hy0
    nlinarith

/-- **Regularity at a boundary point.** -/
theorem exists_contDiffOn_bdry_nhd [NeZero n] {U : Set E}
    (hU : MongeAmpere.IsSmoothUniformlyConvexDomain U) {S : Set E} (hS : IsOpen S)
    (hUS : closure U ⊆ S) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f S)
    (hfpos : ∀ x ∈ closure U, 0 < f x) {g : E → ℝ} (hg : ContDiff ℝ ∞ g) {v : E → ℝ}
    {α K : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hvc : ContinuousOn v (closure U))
    (hv : MongeAmpere.HasC2AlphaBound U v α K) (hconv : ConvexOn ℝ (closure U) v)
    (hdet : ∀ x ∈ U, (fderiv ℝ (gradient v) x).det = f x)
    (hbd : ∀ x ∈ frontier U, v x = g x) {x₀ : E} (hx₀ : x₀ ∈ frontier U) (m : ℕ) :
    ∃ N, IsOpen N ∧ x₀ ∈ N ∧ ContDiffOn ℝ m v (closure U ∩ N) := by
  obtain ⟨Ψ, Φ, hΨ, hΦ, hΦΨ, hΨΦ, hmem, hcl, hfr, -, -⟩ := exists_diffeo_ball hU
  set e : E := Φ x₀ with hedef
  have he : ‖e‖ = 1 := (hfr e).1 (by rw [hedef, hΨΦ]; exact hx₀)
  set p : Fin n := 0
  obtain ⟨R, hR⟩ := exists_linearIsometryEquiv_map_unit (norm_stdE p) he
  set X := chartX Ψ e R with hXdef
  set Y := chartY Φ e R with hYdef
  have hXs : ContDiffOn ℝ ∞ X (ball 0 (1 / 3)) := contDiffOn_chartX hΨ he
  have hYs : ContDiff ℝ ∞ Y := contDiff_chartY hΦ
  have hHol := holAt_chart hU.1 hS hUS hf hfpos hg hα₀ hα₁ hvc hv hconv hdet hbd hΨ hΦ hΦΨ
    hmem hcl hfr he hR (m + 1)
  obtain ⟨ρ, hρ, hρI⟩ := ((hHol.eventually_contDiffOn_closure hα₀ hα₁.le).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num))).exists
  set s := ball (0 : E) ρ ∩ upperH (stdE p) with hsdef
  have hcls : closure s ⊆ ball (0 : E) (1 / 3) ∩ {y | 0 ≤ inner ℝ y (stdE p)} := fun y hy => by
    obtain ⟨h1, h2⟩ := closure_halfBall_subset_breg hy
    refine ⟨mem_ball_zero_iff.2 ?_, h2⟩
    have := mem_closedBall_zero_iff.1 h1
    linarith [hρI.2]
  have hXcl : MapsTo X (closure s) (closure U) := fun y hy =>
    (chartX_mem_closure_iff hcl hR he (mem_ball_zero_iff.1 (hcls hy).1)).2 (hcls hy).2
  have hXc : ContinuousOn X (closure s) := hXs.continuousOn.mono fun y hy => (hcls hy).1
  have hgX : ContDiffOn ℝ ∞ (fun y => g (X y)) (ball 0 (1 / 3)) := hg.comp_contDiffOn hXs
  have hcont : ContinuousOn (fun y => v (X y) - g (X y)) (closure s) :=
    (hvc.comp hXc hXcl).sub (hgX.continuousOn.mono fun y hy => (hcls hy).1)
  have hu : ContDiffOn ℝ m (fun y => v (X y) - g (X y)) (closure s) := hρ hcont
  have hw : ContDiffOn ℝ m (fun y => v (X y)) (closure s) :=
    (hu.add ((hgX.mono fun y hy => (hcls hy).1).of_le (by exact_mod_cast le_top))).congr
      fun y _ => by simp
  set N : Set E := {x | 0 < inner ℝ (Φ x) e} ∩ Y ⁻¹' ball 0 ρ with hNdef
  have hNo : IsOpen N := (isOpen_lt continuous_const (hΦ.continuous.inner continuous_const)).inter
    (isOpen_ball.preimage hYs.continuous)
  have hY0 : Y x₀ = 0 := by
    have h := norm_bdryF_le he (x := e) (by rw [he])
    rw [sub_self, norm_zero, mul_zero] at h
    rw [hYdef, chartY, ← hedef, norm_le_zero_iff.1 h, map_zero]
  have hx₀N : x₀ ∈ N := by
    refine ⟨?_, ?_⟩
    · change 0 < inner ℝ (Φ x₀) e
      rw [← hedef, real_inner_self_eq_norm_sq, he]; norm_num
    · change Y x₀ ∈ ball (0 : E) ρ
      rw [hY0]; exact mem_ball_self hρI.1
  have hmaps : MapsTo Y (closure U ∩ N) (closure s) := by
    rintro x ⟨hxU, hxN⟩
    refine subset_closure_halfBall_breg (norm_stdE p) ρ ⟨hxN.2, ?_⟩
    change 0 ≤ inner ℝ (Y x) (stdE p)
    rw [hYdef, inner_chartY hR he]
    have h1 : ‖Φ x‖ ≤ 1 := (hcl (Φ x)).1 (by rw [hΨΦ]; exact hxU)
    have h0 := norm_nonneg (Φ x)
    nlinarith
  refine ⟨N, hNo, hx₀N, ?_⟩
  refine (hw.comp ((hYs.of_le (by exact_mod_cast le_top)).contDiffOn) hmaps).congr ?_
  rintro x ⟨-, hxN⟩
  change v x = v (X (Y x))
  rw [hXdef, hYdef, chartX_chartY hΨΦ he (le_of_lt hxN.1)]

/-- **Regularity up to the boundary and extension.** A convex `C^{2,α}(closure U)` solution of
`det D²v = f` in `U` with smooth boundary values agrees on `closure U` with a `C^m` function on an
open neighbourhood of `closure U`. -/
theorem exists_contDiffOn_extension_of_solution [NeZero n] {U : Set E}
    (hU : MongeAmpere.IsSmoothUniformlyConvexDomain U) {S : Set E} (hS : IsOpen S)
    (hUS : closure U ⊆ S) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f S)
    (hfpos : ∀ x ∈ closure U, 0 < f x) {g : E → ℝ} (hg : ContDiff ℝ ∞ g) {v : E → ℝ}
    {α K : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hvc : ContinuousOn v (closure U))
    (hv : MongeAmpere.HasC2AlphaBound U v α K) (hconv : ConvexOn ℝ (closure U) v)
    (hdet : ∀ x ∈ U, (fderiv ℝ (gradient v) x).det = f x)
    (hbd : ∀ x ∈ frontier U, v x = g x) (m : ℕ) :
    ∃ (O : Set E) (W : E → ℝ), IsOpen O ∧ closure U ⊆ O ∧ ContDiffOn ℝ m W O ∧
      EqOn W v (closure U) := by
  have hint : ContDiffOn ℝ ∞ v U :=
    contDiffOn_of_hasC2AlphaBound_of_det_hessian_eq hα₀ hα₁ (hf.mono (subset_closure.trans hUS))
      (fun x hx => hfpos x (subset_closure hx)) hv (hconv.subset subset_closure hU.2.2.2.1) hdet
  have hcd : ContDiffOn ℝ m v (closure U) := contDiffOn_of_locally_contDiffOn fun x hx => by
    by_cases hxU : x ∈ U
    · exact ⟨U, hU.1, hxU, (hint.mono inter_subset_right).of_le (by exact_mod_cast le_top)⟩
    · exact exists_contDiffOn_bdry_nhd hU hS hUS hf hfpos hg hα₀ hα₁ hvc hv hconv hdet hbd
        ⟨hx, fun h => hxU (interior_subset h)⟩ m
  exact exists_contDiffOn_extension_of_contDiffOn_closure_ext hU hcd

end MongeAmpere

end
