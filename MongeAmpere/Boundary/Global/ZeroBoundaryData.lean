/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Global.GlobalC2Alpha
public import MongeAmpere.Boundary.Barriers.UniformBarrierConstants
public import MongeAmpere.Boundary.OneDim.LowDimensionalCases

/-!
# Savin's Theorem 1.3, conditional on Savin's Theorem 7.1

`exists_holderNormLE_two_of_pointwiseC2AlphaSep` is the public statement
`exists_holderNormLE_two_of_isConvexDirichletSolution`
(`MongeAmpere/Statements/Cited/ExistsHolderNormLETwoOfIsConvexDirichletSolution.lean`) verbatim,
with one extra leading premise: Savin's pointwise boundary estimate [S] Thm 7.1 in the shape
`GlobalRegularity.PointwiseC2AlphaSep d α` (lower separation on all of `∂Ω`,
`Boundary/Global/PointwiseEstimateRotation.lean`), for every `d ≥ 2` and `α ∈ (0, 1)`.

Proof ([S] p. 2: "the simple situation when `φ ∈ C^{2,α}` and `φ` is constant"):
* `d = 0`: `exists_holderNormLE_two_zeroBoundary_dim_zero` (the space is a point);
* `d = 1`: `exists_holderNormLE_two_zeroBoundary_dim_one` (`u'' = f` on an interval);
* `d ≥ 2`: Lipschitz bound, supporting slopes and quadratic separation for `φ = 0`
  (`exists_barriers_of_savin_data`, [S] Prop 3.2(1)) feed the global estimate
  `GlobalRegularity.exists_global_c2Alpha_of_separation` ([S] Thm 7.3) with boundary data `φ = 0`
  (`Mφ = 0`, `g = 0`, `B = 0`).
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Matrix RealInnerProductSpace

namespace MongeAmpere

/-- **Savin's Theorem 1.3**, conditional on Savin's Theorem 7.1
(`MongeAmpere.GlobalRegularity.PointwiseC2AlphaSep d α` for all `d ≥ 2`, `α ∈ (0, 1)`). After the
premise, the
statement is the public `exists_holderNormLE_two_of_isConvexDirichletSolution` verbatim. -/
theorem exists_holderNormLE_two_of_pointwiseC2AlphaSep
    (h71 : ∀ (d : ℕ) (α : ℝ≥0), 2 ≤ d → α ∈ Ioo (0 : ℝ≥0) 1 →
      GlobalRegularity.PointwiseC2AlphaSep d α)
    {d : ℕ} {α : ℝ≥0} (hα : α ∈ Ioo (0 : ℝ≥0) 1)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsUniformlyConvexDomain 2 α Ω)
    {f u : EuclideanSpace ℝ (Fin d) → ℝ} {lam : ℝ} {K : ℝ≥0} (hlam : 0 < lam)
    (hf_lower : ∀ x ∈ Ω, lam ≤ f x) (hf_holder : HolderNormLE 0 α Ω f K)
    (hu : IsConvexDirichletSolution Ω f u) :
    ∃ C : ℝ≥0, HolderNormLE 2 α Ω u C := by
  obtain rfl | rfl | hd : d = 0 ∨ d = 1 ∨ 2 ≤ d := by omega
  · exact exists_holderNormLE_two_zeroBoundary_dim_zero hα hΩ hlam hf_lower hf_holder hu
  · exact exists_holderNormLE_two_zeroBoundary_dim_one hα hΩ hlam hf_lower hf_holder hu
  obtain ⟨L, ϱ, P, -, hϱ, -, hbar⟩ :=
    exists_barriers_of_savin_data (by omega) hα.1 hΩ hlam α K
  obtain ⟨C, hC⟩ := GlobalRegularity.exists_global_c2Alpha_of_separation hd hα (h71 d α hd hα) hΩ
    (φ := fun _ => 0) (Mφ := 0) (fun _ _ => by simp)
    (fun _ _ => ⟨0, 0, by simp, by simp, fun _ _ => by simp⟩) (L := L) (P := P) hlam hϱ K
  obtain ⟨hLip, hsep⟩ := hbar f u hf_lower hf_holder hu
  exact ⟨C, hC f u hu.convexOn hu.continuousOn hu.contDiffOn hu.det_hessian hf_lower hf_holder
    hu.eq_zero_of_mem_frontier hLip (fun z hz => (hsep z hz).1) (fun z hz => (hsep z hz).2)⟩

end MongeAmpere

end
