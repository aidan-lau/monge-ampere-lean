/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.OneDim.C2AlphaBound
public import MongeAmpere.Defs.IsUniformlyConvexDomain
public import MongeAmpere.Defs.IsConvexDirichletSolution

/-!
# The global `C^{2,α}` theorems of Savin and Trudinger–Wang for `d = 0` and `d = 1`

The public statements
(`MongeAmpere/Statements/Cited/ExistsHolderNormLETwoOfIsConvexDirichletSolution.lean`,
`MongeAmpere/Statements/Cited/ExistsHolderNormLETwoOfContDiffOnBoundaryData.lean`) with `d` replaced
by `0` and `1`, with the same binders (the unused hypotheses `hlam`, `hf_lower`, convexity are kept
for exactness of the statements).

* `exists_holderNormLE_two_zeroBoundary_dim_zero`, `exists_holderNormLE_two_zeroBoundary_dim_one`;
* `exists_holderNormLE_two_boundaryData_dim_zero` (vacuous: `hd : 1 ≤ 0` is false; the statement is
  in fact false without `hd`, since `u 0` is then unconstrained),
  `exists_holderNormLE_two_boundaryData_dim_one`.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Matrix

namespace MongeAmpere

/-- In dimension `0`, every function that is `C²` on `Ω` has bounded `C^{2,α}(Ω)` norm. -/
theorem exists_holderNormLE_two_dim_zero {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin 0))}
    {u : EuclideanSpace ℝ (Fin 0) → ℝ} (hu : ContDiffOn ℝ 2 u Ω) :
    ∃ C : ℝ≥0, HolderNormLE 2 α Ω u C := by
  have : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
  refine ⟨‖u 0‖₊, hu, ?_, ?_⟩
  · intro j _ x _
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero, Subsingleton.elim x 0]
      simp
    | succ j =>
      have : iteratedFDeriv ℝ (j + 1) u x = 0 := by
        ext m
        have hm : m = 0 := Subsingleton.elim _ _
        subst hm
        simp
      rw [this]; simp
  · intro x _ y _
    obtain rfl := Subsingleton.elim x y
    simp

/-- `exists_holderNormLE_two_of_isConvexDirichletSolution` for `d = 0`. -/
theorem exists_holderNormLE_two_zeroBoundary_dim_zero {α : ℝ≥0} (hα : α ∈ Ioo (0 : ℝ≥0) 1)
    {Ω : Set (EuclideanSpace ℝ (Fin 0))} (hΩ : IsUniformlyConvexDomain 2 α Ω)
    {f u : EuclideanSpace ℝ (Fin 0) → ℝ} {lam : ℝ} {K : ℝ≥0} (hlam : 0 < lam)
    (hf_lower : ∀ x ∈ Ω, lam ≤ f x) (hf_holder : HolderNormLE 0 α Ω f K)
    (hu : IsConvexDirichletSolution Ω f u) :
    ∃ C : ℝ≥0, HolderNormLE 2 α Ω u C :=
  exists_holderNormLE_two_dim_zero hu.contDiffOn

/-- `exists_holderNormLE_two_of_isConvexDirichletSolution` for `d = 1`. -/
theorem exists_holderNormLE_two_zeroBoundary_dim_one {α : ℝ≥0} (hα : α ∈ Ioo (0 : ℝ≥0) 1)
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : IsUniformlyConvexDomain 2 α Ω)
    {f u : EuclideanSpace ℝ (Fin 1) → ℝ} {lam : ℝ} {K : ℝ≥0} (hlam : 0 < lam)
    (hf_lower : ∀ x ∈ Ω, lam ≤ f x) (hf_holder : HolderNormLE 0 α Ω f K)
    (hu : IsConvexDirichletSolution Ω f u) :
    ∃ C : ℝ≥0, HolderNormLE 2 α Ω u C := by
  obtain ⟨C, hC⟩ := OneDim.exists_holderNormLE_two (α := α) hΩ.isOpen hΩ.nonempty hΩ.isBounded
    hΩ.convex (fun _ => 0) K
  exact ⟨C, hC f u hf_holder hu.continuousOn hu.contDiffOn hu.det_hessian
    hu.eq_zero_of_mem_frontier⟩

/-- `exists_holderNormLE_two_of_contDiffOn_boundaryData` for `d = 0`: the hypothesis `1 ≤ d` is
false. -/
theorem exists_holderNormLE_two_boundaryData_dim_zero (hd : 1 ≤ 0) {α : ℝ≥0}
    (hα : α ∈ Ioo (0 : ℝ≥0) 1)
    {Ω : Set (EuclideanSpace ℝ (Fin 0))} (hΩ : IsUniformlyConvexDomain 3 0 Ω)
    {φ : EuclideanSpace ℝ (Fin 0) → ℝ} (hφ : ContDiffOn ℝ 3 φ (closure Ω))
    {lam : ℝ} (hlam : 0 < lam) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ f u : EuclideanSpace ℝ (Fin 0) → ℝ,
      (∀ x ∈ Ω, lam ≤ f x) → HolderNormLE 0 α Ω f K →
      ConvexOn ℝ (closure Ω) u → ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω →
      (∀ x ∈ Ω, (hessianMatrix u x).det = f x) → (∀ x ∈ frontier Ω, u x = φ x) →
      HolderNormLE 2 α Ω u C :=
  absurd hd (by norm_num)

/-- `exists_holderNormLE_two_of_contDiffOn_boundaryData` for `d = 1`. -/
theorem exists_holderNormLE_two_boundaryData_dim_one (hd : 1 ≤ 1) {α : ℝ≥0}
    (hα : α ∈ Ioo (0 : ℝ≥0) 1)
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : IsUniformlyConvexDomain 3 0 Ω)
    {φ : EuclideanSpace ℝ (Fin 1) → ℝ} (hφ : ContDiffOn ℝ 3 φ (closure Ω))
    {lam : ℝ} (hlam : 0 < lam) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ f u : EuclideanSpace ℝ (Fin 1) → ℝ,
      (∀ x ∈ Ω, lam ≤ f x) → HolderNormLE 0 α Ω f K →
      ConvexOn ℝ (closure Ω) u → ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω →
      (∀ x ∈ Ω, (hessianMatrix u x).det = f x) → (∀ x ∈ frontier Ω, u x = φ x) →
      HolderNormLE 2 α Ω u C := by
  obtain ⟨C, hC⟩ := OneDim.exists_holderNormLE_two (α := α) hΩ.isOpen hΩ.nonempty hΩ.isBounded
    hΩ.convex φ K
  exact ⟨C, fun f u _ hf _ hc hu hH hb => hC f u hf hc hu hH hb⟩

end MongeAmpere
