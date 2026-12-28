/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Bounds for boundary data `φ ∈ C²(Ω̄)`

The barriers of `Boundary/Barriers/LowerBarrier.lean` use three properties of the boundary datum
`φ`: a lower Hessian bound `D²φ ≥ -M` in `Ω`, a Lipschitz bound on `Ω̄`, and, at every point
`z ∈ Ω̄`, a tangent paraboloid below `φ`: `φ(z) + ⟪g, y - z⟫ - M/2 ‖y - z‖² ≤ φ(y)` on `Ω̄`.
`exists_dataBounds_of_contDiffOn_closure` derives all three from `ContDiffOn ℝ 2 φ (closure Ω)` for
`Ω` open, convex, bounded and nonempty: this is the form of the Trudinger–Wang hypothesis
`ContDiffOn ℝ 3 φ (closure Ω)`, and it needs no extension of `φ` beyond `Ω̄`.

Proof: `Ω̄` is convex with nonempty interior, hence `UniqueDiffOn`; `Dφ` and `D(Dφ)` (within
`Ω̄`) are continuous on the compact `Ω̄`, hence bounded; the mean value inequality on the convex
`Ω̄` makes `φ` and `Dφ` Lipschitz; in `Ω` the within-derivatives are the derivatives; the
tangent paraboloid is the mean value inequality for `φ - Dφ(z)` on the segment `[z, y]`.
-/

public section

open Set Metric Filter
open scoped NNReal RealInnerProductSpace Topology

namespace MongeAmpere.BoundaryGeometry

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- **Bounds for `C²(Ω̄)` boundary data.** For `Ω` open, convex, bounded and nonempty and
`φ ∈ C²(Ω̄)` (within `Ω̄`), there are `M, L_φ ≥ 0` with `D²φ ≥ -M` in `Ω`, `φ` `L_φ`-Lipschitz on
`Ω̄`, and at every `z ∈ Ω̄` a slope `g`, `‖g‖ ≤ L_φ`, with
`φ(z) + ⟪g, y - z⟫ - M/2 ‖y - z‖² ≤ φ(y)` on `Ω̄`. -/
theorem exists_dataBounds_of_contDiffOn_closure {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hΩc : Convex ℝ Ω) (hΩb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) {φ : (E d) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (closure Ω)) :
    ∃ M Lφ : ℝ, 0 ≤ M ∧ 0 ≤ Lφ ∧
      (∀ x ∈ Ω, ∀ v : E d, -M * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ φ) x v v) ∧
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |φ y - φ x| ≤ Lφ * ‖y - x‖) ∧
      ∀ z ∈ closure Ω, ∃ g : E d, ‖g‖ ≤ Lφ ∧
        ∀ y ∈ closure Ω, φ z + ⟪g, y - z⟫ - M / 2 * ‖y - z‖ ^ 2 ≤ φ y := by
  set K := closure Ω with hK
  have hKc : Convex ℝ K := hΩc.closure
  have hKk : IsCompact K := hΩb.isCompact_closure
  have hU : UniqueDiffOn ℝ K :=
    uniqueDiffOn_convex hKc (hne.mono (interior_maximal subset_closure hΩo))
  set f' := fderivWithin ℝ φ K with hf'
  have hf'C : ContDiffOn ℝ 1 f' K := hφ.fderivWithin hU (by norm_num)
  obtain ⟨B1, hB1⟩ := hKk.exists_bound_of_continuousOn hf'C.continuousOn
  obtain ⟨B2, hB2⟩ := hKk.exists_bound_of_continuousOn (hf'C.continuousOn_fderivWithin hU le_rfl)
  set L1 := max B1 0 with hL1
  set L2 := max B2 0 with hL2
  have hL10 : 0 ≤ L1 := le_max_right _ _
  have hL20 : 0 ≤ L2 := le_max_right _ _
  have hφL : ∀ x ∈ K, ∀ y ∈ K, ‖φ y - φ x‖ ≤ L1 * ‖y - x‖ := fun x hx y hy =>
    hKc.norm_image_sub_le_of_norm_fderivWithin_le (hφ.differentiableOn two_ne_zero)
      (fun z hz => (hB1 z hz).trans (le_max_left _ _)) hx hy
  have hf'L : ∀ x ∈ K, ∀ y ∈ K, ‖f' y - f' x‖ ≤ L2 * ‖y - x‖ := fun x hx y hy =>
    hKc.norm_image_sub_le_of_norm_fderivWithin_le (hf'C.differentiableOn one_ne_zero)
      (fun z hz => (hB2 z hz).trans (le_max_left _ _)) hx hy
  refine ⟨2 * L2, L1, by positivity, hL10, ?_, ?_, ?_⟩
  · intro x hx v
    have hev : fderiv ℝ φ =ᶠ[𝓝 x] f' := by
      filter_upwards [hΩo.mem_nhds hx] with y hy
      exact (fderivWithin_of_mem_nhds (mem_of_superset (hΩo.mem_nhds hy) subset_closure)).symm
    have hD : fderiv ℝ (fderiv ℝ φ) x = fderiv ℝ f' x := hev.fderiv_eq
    have hlip : LipschitzOnWith (Real.toNNReal L2) f' Ω :=
      LipschitzOnWith.of_dist_le_mul fun y hy y' hy' => by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL20]
        exact hf'L y' (subset_closure hy') y (subset_closure hy)
    have hn : ‖fderiv ℝ f' x‖ ≤ L2 := by
      have := norm_fderiv_le_of_lipschitzOn ℝ (hΩo.mem_nhds hx) hlip
      rwa [Real.coe_toNNReal _ hL20] at this
    have h1 : |fderiv ℝ (fderiv ℝ φ) x v v| ≤ L2 * ‖v‖ * ‖v‖ := by
      rw [hD, ← Real.norm_eq_abs]
      refine ((fderiv ℝ f' x).le_opNorm₂ v v).trans ?_
      gcongr
    have h2 := neg_abs_le (fderiv ℝ (fderiv ℝ φ) x v v)
    nlinarith [norm_nonneg v, sq_nonneg ‖v‖]
  · intro x hx y hy
    rw [← Real.norm_eq_abs]
    exact hφL x hx y hy
  · intro z hz
    refine ⟨(InnerProductSpace.toDual ℝ (E d)).symm (f' z), ?_, fun y hy => ?_⟩
    · rw [LinearIsometryEquiv.norm_map]
      exact (hB1 z hz).trans (le_max_left _ _)
    have hsK : segment ℝ z y ⊆ K := hKc.segment_subset hz hy
    have hbound : ∀ w ∈ segment ℝ z y, ‖f' w - f' z‖ ≤ L2 * ‖y - z‖ := by
      intro w hw
      refine (hf'L z hz w (hsK hw)).trans ?_
      gcongr
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
      have e : a • z + b • y - z = b • (y - z) := by
        rw [show a = 1 - b by linarith]; module
      rw [e, norm_smul, Real.norm_of_nonneg hb]
      have hb1 : b ≤ 1 := by linarith
      nlinarith [norm_nonneg (y - z)]
    have key := (convex_segment z y).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := φ) (f' := f') (φ := f' z)
      (fun w hw => ((hφ.differentiableOn (by norm_num) w (hsK hw)).hasFDerivWithinAt).mono hsK)
      hbound (left_mem_segment ℝ z y) (right_mem_segment ℝ z y)
    rw [InnerProductSpace.toDual_symm_apply]
    rw [Real.norm_eq_abs] at key
    have h3 := neg_abs_le (φ y - φ z - f' z (y - z))
    have h4 : L2 * ‖y - z‖ * ‖y - z‖ = 2 * L2 / 2 * ‖y - z‖ ^ 2 := by ring
    linarith

end MongeAmpere.BoundaryGeometry

end
