/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorW2p.IsSmoothUniformlyConvexDomain
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.Module.Determinant
import MongeAmpere.Basic.Hessian
import MongeAmpere.Convex.ConvexGeometry
import MongeAmpere.Viscosity.Stability
import MongeAmpere.Pogorelov.InteriorMaximum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Proof of `MongeAmpere.exists_abs_mul_norm_hessian_le`

This module proves the public statement `MongeAmpere.exists_abs_mul_norm_hessian_le`
(stated in `MongeAmpere.Statements.Classical.ExistsAbsMulNormHessianLe`),
in namespace `MongeAmpere`.
It does not import the statement module.
-/

public section

namespace MongeAmpere

open Set Filter Topology InnerProductSpace
open scoped InnerProductSpace

/-- (F8a) Pogorelov's interior `C²` estimate: `|v(x)| ‖D²v(x)‖ ≤ C(n, M)`. With `δ > 0` the
function `W = (-v - δ) ‖D²v‖ exp(|∇v|²/2)` attains its maximum over the compact set
`{v ≤ -δ} ⊆ U`; at an interior maximum `mul_norm_hessian_le_of_isLocalMax` bounds it by
`(n + 2M² + M) exp(M²/2)`; letting `δ → 0` gives the estimate. -/
theorem Proofs.exists_abs_mul_norm_hessian_le {n : ℕ} [NeZero n] {M : ℝ} (hM : 1 ≤ M) :
    ∃ C : ℝ, ∀ (U : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n) → ℝ),
      MongeAmpere.IsSmoothUniformlyConvexDomain U → ContDiffOn ℝ 4 v (closure U) →
      ConvexOn ℝ (closure U) v → (∀ x ∈ U, (fderiv ℝ (gradient v) x).det = 1) →
      (∀ x ∈ frontier U, v x = 0) → (∀ x ∈ U, |v x| + ‖gradient v x‖ ≤ M) →
      ∀ x ∈ U, |v x| * ‖fderiv ℝ (gradient v) x‖ ≤ C := by
  have hM0 : 0 ≤ M := by linarith
  refine ⟨(n + 2 * M ^ 2 + M) * Real.exp (M ^ 2 / 2), ?_⟩
  intro U v hdom hvC hconv hdet hfr hbd x₁ hx₁
  obtain ⟨hU, -, hUb, hUc, -⟩ := hdom
  have hC0 : 0 ≤ (n + 2 * M ^ 2 + M) * Real.exp (M ^ 2 / 2) := by positivity
  have hv : ContDiffOn ℝ 4 v U := hvC.mono subset_closure
  have hvA : ∀ y ∈ U, ContDiffAt ℝ 4 v y := fun y hy => hv.contDiffAt (hU.mem_nhds hy)
  -- the Hessian is positive semidefinite
  have hpsd : ∀ y ∈ U, ∀ w, 0 ≤ ⟪hessian v y w, w⟫_ℝ := fun y hy w =>
    hessian_inner_nonneg_of_convexOn ((hvA y hy).of_le (by norm_num))
      ⟨U, hU.mem_nhds hy, hconv.subset subset_closure hUc⟩ w
  -- `v ≤ 0`
  have hKc : IsCompact (closure U) := hUb.isCompact_closure
  have hnonpos : ∀ x ∈ closure U, v x ≤ 0 := by
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
      have : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
        rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_ne_zero (NeZero.ne n)
      exact Module.nontrivial_of_finrank_pos this
    exact convexOn_nonpos_of_frontier_nonpos hKc hconv fun x hx =>
      (hfr x (frontier_closure_subset hx)).le
  have hfrU : ∀ x ∈ closure U, x ∉ U → v x = 0 := fun x hx hxU =>
    hfr x ⟨hx, by rwa [hU.interior_eq]⟩
  set s := -v x₁ with hs
  have hs0 : 0 ≤ s := by have := hnonpos x₁ (subset_closure hx₁); linarith
  have habs : |v x₁| = s := by rw [abs_of_nonpos (by linarith)]
  set N := ‖fderiv ℝ (gradient v) x₁‖ with hN
  rw [habs]
  -- the estimate with `δ > 0`
  have hδ : ∀ δ : ℝ, 0 < δ → δ < s →
      (s - δ) * N ≤ (n + 2 * M ^ 2 + M) * Real.exp (M ^ 2 / 2) := by
    intro δ hδ0 hδs
    set K := closure U ∩ v ⁻¹' Iic (-δ) with hK
    have hKcpt : IsCompact K :=
      hKc.of_isClosed_subset (hvC.continuousOn.preimage_isClosed_of_isClosed isClosed_closure
        isClosed_Iic) inter_subset_left
    have hKU : K ⊆ U := by
      intro x hx
      by_contra hxU
      have := hfrU x hx.1 hxU
      have h2 : v x ≤ -δ := hx.2
      linarith
    have hx₁K : x₁ ∈ K := ⟨subset_closure hx₁, by simp only [mem_preimage, mem_Iic]; linarith⟩
    set W : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
      (-v y - δ) * ‖hessian v y‖ * Real.exp (‖gradient v y‖ ^ 2 / 2) with hW
    have hWc : ContinuousOn W K := by
      intro y hy
      have hyU := hKU hy
      have h2 : ContDiffAt ℝ 2 v y := (hvA y hyU).of_le (by norm_num)
      have hHc : ContinuousAt (fun z => hessian v z) y :=
        (ContDiffAt.fderiv_right (MongeAmpere.contDiffAt_gradient h2) (m := 0)
          (by simp)).continuousAt
      have hGc : ContinuousAt (gradient v) y :=
        ContDiffAt.continuousAt (MongeAmpere.contDiffAt_gradient h2)
      exact (((h2.continuousAt.neg.sub continuousAt_const).mul hHc.norm).mul
        ((hGc.norm.pow 2).div_const 2).rexp).continuousWithinAt
    obtain ⟨x₀, hx₀K, hx₀max⟩ := hKcpt.exists_isMaxOn ⟨x₁, hx₁K⟩ hWc
    have hW1 : (s - δ) * N ≤ W x₁ := by
      have hsd : 0 ≤ (s - δ) * N := mul_nonneg (by linarith) (norm_nonneg _)
      exact le_mul_of_one_le_right hsd (Real.one_le_exp (by positivity))
    have hW10 : W x₁ ≤ W x₀ := hx₀max hx₁K
    have hx₀U := hKU hx₀K
    have hW0 : W x₀ ≤ (n + 2 * M ^ 2 + M) * Real.exp (M ^ 2 / 2) := by
      have hgrad : ‖gradient v x₀‖ ≤ M := by
        have := hbd x₀ hx₀U; linarith [abs_nonneg (v x₀)]
      have hexp : Real.exp (‖gradient v x₀‖ ^ 2 / 2) ≤ Real.exp (M ^ 2 / 2) := by
        gcongr
      have hα : 0 ≤ -v x₀ - δ := by have h2 : v x₀ ≤ -δ := hx₀K.2; linarith
      rcases hα.lt_or_eq with hpos | hzero
      · have hopen : IsOpen (U ∩ v ⁻¹' Iio (-δ)) :=
          hv.continuousOn.isOpen_inter_preimage hU isOpen_Iio
        have hmem : U ∩ v ⁻¹' Iio (-δ) ∈ 𝓝 x₀ :=
          hopen.mem_nhds ⟨hx₀U, by simp only [mem_preimage, mem_Iio]; linarith⟩
        have hmax : ∀ᶠ y in 𝓝 x₀, W y ≤ W x₀ := by
          filter_upwards [hmem] with y hy
          exact hx₀max ⟨subset_closure hy.1, le_of_lt hy.2⟩
        have key := mul_norm_hessian_le_of_isLocalMax hU hv hdet hpsd hx₀U hM0 hgrad hpos hmax
        calc W x₀ = (-v x₀ - δ) * ‖hessian v x₀‖ * Real.exp (‖gradient v x₀‖ ^ 2 / 2) := rfl
          _ ≤ (n + 2 * M ^ 2 + M) * Real.exp (M ^ 2 / 2) :=
            mul_le_mul key hexp (Real.exp_pos _).le (by positivity)
      · calc W x₀ = (-v x₀ - δ) * ‖hessian v x₀‖ * Real.exp (‖gradient v x₀‖ ^ 2 / 2) := rfl
          _ = 0 := by rw [← hzero]; ring
          _ ≤ _ := hC0
    linarith
  -- `δ → 0`
  rcases hs0.lt_or_eq with hspos | hszero
  · have ht : Tendsto (fun δ : ℝ => (s - δ) * N) (𝓝[>] 0) (𝓝 (s * N)) := by
      have h := ((continuous_const.sub continuous_id).mul continuous_const).tendsto (0 : ℝ)
        (f := fun δ : ℝ => (s - δ) * N)
      simp only [sub_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT hspos] with δ hδm
    exact hδ δ hδm.1 hδm.2
  · rw [← hszero, zero_mul]
    exact hC0

end MongeAmpere

end
