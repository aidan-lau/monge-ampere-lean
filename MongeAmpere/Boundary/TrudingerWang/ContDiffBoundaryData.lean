/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.TrudingerWang.BoundaryDataExpansion
public import MongeAmpere.Boundary.Global.GlobalC2Alpha
public import MongeAmpere.Boundary.TrudingerWang.BoundarySeparation
public import MongeAmpere.Boundary.OneDim.LowDimensionalCases

/-!
# Trudinger–Wang Thm 1.1 from Savin's Thm 7.1

The Trudinger–Wang estimate is proved here by Savin's route.
`exists_holderNormLE_two_boundaryData_of_pointwiseC2AlphaSep` is the public
`exists_holderNormLE_two_of_contDiffOn_boundaryData` (Trudinger–Wang, Theorem 1.1), verbatim, under
the single premise `2 ≤ d → GlobalRegularity.PointwiseC2AlphaSep d α` (Savin JAMS 2013 Thm 7.1 with
the lower separation on all of `∂Ω`, `Boundary/Global/PointwiseEstimateRotation.lean`).

* `d = 1`: `exists_holderNormLE_two_boundaryData_dim_one` (the premise is not used).
* `d ≥ 2`: `GlobalRegularity.exists_global_c2Alpha_of_separation`, with the constants chosen before
  `(f, u)`:
  - domain: `IsUniformlyConvexDomain 3 0 Ω → IsUniformlyConvexDomain 2 α Ω` (`mono`);
  - boundary data: `Mφ` from `exists_expansion_of_contDiffOn_three`;
  - Lipschitz bound `L` and slope bound `P`: `exists_barriers_of_trudingerWang_data`;
  - separation `ϱ`: `BoundarySeparation.exists_separation_of_trudingerWang_data`.
-/

public section

open Set Metric
open scoped NNReal RealInnerProductSpace

namespace MongeAmpere

/-- **Trudinger–Wang Thm 1.1** (Annals 2008), the public statement
`exists_holderNormLE_two_of_contDiffOn_boundaryData` verbatim, conditional on Savin's pointwise
boundary estimate `PointwiseC2AlphaSep d α` ([S] Thm 7.1), needed only for `d ≥ 2`. -/
theorem exists_holderNormLE_two_boundaryData_of_pointwiseC2AlphaSep {d : ℕ} {α : ℝ≥0}
    (h71 : 2 ≤ d → GlobalRegularity.PointwiseC2AlphaSep d α) (hd : 1 ≤ d) (hα : α ∈ Ioo (0 : ℝ≥0) 1)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsUniformlyConvexDomain 3 0 Ω)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiffOn ℝ 3 φ (closure Ω))
    {lam : ℝ} (hlam : 0 < lam) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ f u : EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ x ∈ Ω, lam ≤ f x) → HolderNormLE 0 α Ω f K →
      ConvexOn ℝ (closure Ω) u → ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω →
      (∀ x ∈ Ω, (hessianMatrix u x).det = f x) → (∀ x ∈ frontier Ω, u x = φ x) →
      HolderNormLE 2 α Ω u C := by
  obtain rfl | hd2 : d = 1 ∨ 2 ≤ d := by omega
  · exact exists_holderNormLE_two_boundaryData_dim_one hd hα hΩ hφ hlam K
  have hΩ2 : IsUniformlyConvexDomain 2 α Ω := hΩ.mono (Or.inl ⟨by norm_num, hα.2.le⟩)
  obtain ⟨Mφ, hφ0, hφT⟩ := BoundarySeparation.exists_expansion_of_contDiffOn_three hα.2.le
    hΩ.isOpen hΩ.convex hΩ.isBounded hΩ.nonempty hφ
  obtain ⟨L, P, -, hLP⟩ := exists_barriers_of_trudingerWang_data hd hα hΩ hφ K
  obtain ⟨ϱ, hϱ, hsep⟩ := BoundarySeparation.exists_separation_of_trudingerWang_data hd2 hα hΩ hφ
    hlam K
  obtain ⟨C, hC⟩ := GlobalRegularity.exists_global_c2Alpha_of_separation hd2 hα (h71 hd2) hΩ2
    (φ := φ) (Mφ := Mφ) (fun z hz => hφ0 z (frontier_subset_closure hz))
    (fun z hz => by
      obtain ⟨g, B, hg, hB, h⟩ := hφT z (frontier_subset_closure hz)
      exact ⟨g, B, hg, hB, fun x hx => h x (frontier_subset_closure hx)⟩)
    (L := L) (P := P) hlam hϱ K
  refine ⟨C, fun f u hfl hfK hucv huc hu2 hdet hbd => ?_⟩
  obtain ⟨hLip, hsupp⟩ := hLP f u hfK hucv huc hu2 hdet hbd
  exact hC f u hucv huc hu2 hdet hfl hfK hbd hLip hsupp
    (hsep f u hfl hfK hucv huc hu2 hdet hbd)

end MongeAmpere

end
