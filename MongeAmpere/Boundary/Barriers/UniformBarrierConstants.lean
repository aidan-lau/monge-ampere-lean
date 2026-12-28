/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Barriers.ZeroDataSeparation
public import MongeAmpere.Boundary.Barriers.BoundaryDataBounds
public import MongeAmpere.Compat.Holder
public import MongeAmpere.Defs.IsConvexDirichletSolution

/-!
# Uniform Lipschitz and separation constants

The constants of `Boundary/Barriers/LowerBarrier.lean` and
`Boundary/Barriers/ZeroDataSeparation.lean` depend only on the data, so they can be chosen before
quantifying over the solutions (the quantifier order `∃ C, ∀ f u` of the public
`exists_holderNormLE_two_of_contDiffOn_boundaryData`):

* `IsUniformlyConvexDomain.exists_lipschitz`: for `IsUniformlyConvexDomain 2 α Ω` (`0 < α`) and
  `φ` with `D²φ ≥ -M` in `Ω`, `L_φ`-Lipschitz on `Ω̄`, there is `L` such that every convex
  classical `u` with `det D²u ≤ Λ`, `u = φ` on `∂Ω` is `L`-Lipschitz on `Ω̄` (`#lipschitz`);
* `IsUniformlyConvexDomain.exists_supporting`: with also a tangent paraboloid of `φ` at each
  boundary point, a supporting slope of `u` at every boundary point, of norm `≤ P`;
* `IsUniformlyConvexDomain.exists_separation_zero`: for `φ = 0` and `λ ≤ det D²u ≤ Λ`, `ϱ > 0`
  and `P` such that `u` has a supporting slope of norm `≤ P` at every `z ∈ ∂Ω`, and every
  supporting slope `p` separates quadratically on `∂Ω` (`#separation_zero`, [S] (3.3));
* `exists_barriers_of_savin_data`: the Savin Thm 1.3 hypotheses (`IsConvexDirichletSolution`,
  `λ ≤ f`, `HolderNormLE 0 β Ω f K`) give both, uniformly in `(f, u)`;
* `exists_barriers_of_trudingerWang_data`: the Trudinger–Wang Thm 1.1 hypotheses
  (`IsUniformlyConvexDomain 3 0 Ω`, `φ ∈ C³(Ω̄)`, `HolderNormLE 0 α Ω f K`) give the Lipschitz
  bound and bounded supporting slopes at every boundary point, uniformly in `(f, u)`.

All results assume `1 ≤ d` (`d = 0` is handled in `Boundary/OneDim`).
-/

public section

open Set Metric
open scoped NNReal RealInnerProductSpace

namespace MongeAmpere

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

open MongeAmpere.BoundaryGeometry

/-- **Uniform boundary Lipschitz bound** (`infra:boundary_lipschitz`). -/
theorem IsUniformlyConvexDomain.exists_lipschitz (hd : 1 ≤ d) {α : ℝ≥0} (hα : 0 < α)
    {Ω : Set (E d)} (hΩ : IsUniformlyConvexDomain 2 α Ω) {φ : (E d) → ℝ} {M Lφ : ℝ}
    (hφc : ContinuousOn φ (closure Ω)) (hφ2 : ContDiffOn ℝ 2 φ Ω)
    (hφH : ∀ x ∈ Ω, ∀ v : E d, -M * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ φ) x v v)
    (hφL : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |φ y - φ x| ≤ Lφ * ‖y - x‖) (Λ : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u : (E d) → ℝ, ConvexOn ℝ (closure Ω) u →
      ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω →
      (∀ x ∈ Ω, (hessianMatrix u x).det ≤ Λ) → (∀ x ∈ frontier Ω, u x = φ x) →
      ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |u y - u x| ≤ L * ‖y - x‖ := by
  obtain ⟨μ, M', ν, Q, h⟩ := hΩ.exists_uniformBoundaryGeometry hα
  have hμ := h.μ_pos
  refine ⟨max Lφ 0 + (max M 0 + max Λ 0 + 1) / (2 * μ), by positivity,
    fun u hucv huc hu2 hudet hbd => ?_⟩
  refine abs_sub_le_of_lowerBarrier hd hΩ.isOpen hΩ.isBounded (le_max_right _ _)
    (le_max_right _ _) hμ hφc hφ2 (fun x hx v => ?_)
    (fun x hx y hy => (hφL x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    hucv huc hu2 (fun x hx => (hudet x hx).trans (le_max_left _ _)) hbd
    (fun z hz => (h.norm_normal z hz).le)
    (fun z hz x hx => h.separation z hz x (frontier_subset_closure hx))
  have h1 := hφH x hx v
  have h2 : -max M 0 * ‖v‖ ^ 2 ≤ -M * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left _ _)) (sq_nonneg _)
  linarith

/-- **Uniformly bounded supporting slopes** at the boundary (slope bound for [S] (3.3)), for
data `φ` with a tangent paraboloid `φ(z) + ⟪g z, y - z⟫ - M/2 ‖y - z‖² ≤ φ(y)`, `‖g z‖ ≤ G`, at
every boundary point. -/
theorem IsUniformlyConvexDomain.exists_supporting (hd : 1 ≤ d) {α : ℝ≥0} (hα : 0 < α)
    {Ω : Set (E d)} (hΩ : IsUniformlyConvexDomain 2 α Ω) {φ : (E d) → ℝ} {M G : ℝ}
    (hφc : ContinuousOn φ (closure Ω)) (hφ2 : ContDiffOn ℝ 2 φ Ω)
    (hφH : ∀ x ∈ Ω, ∀ v : E d, -M * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ φ) x v v)
    (hφT : ∀ z ∈ frontier Ω, ∃ g : E d, ‖g‖ ≤ G ∧
      ∀ y ∈ closure Ω, φ z + ⟪g, y - z⟫ - M / 2 * ‖y - z‖ ^ 2 ≤ φ y) (Λ : ℝ) :
    ∃ P : ℝ, ∀ u : (E d) → ℝ, ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω →
      (∀ x ∈ Ω, (hessianMatrix u x).det ≤ Λ) → (∀ x ∈ frontier Ω, u x = φ x) →
      ∀ z ∈ frontier Ω, ∃ p : E d, ‖p‖ ≤ P ∧ ∀ y ∈ closure Ω, u z + ⟪p, y - z⟫ ≤ u y := by
  obtain ⟨μ, M', ν, Q, h⟩ := hΩ.exists_uniformBoundaryGeometry hα
  have hμ := h.μ_pos
  set M₀ := max M 0 with hM₀
  set Λ₀ := max Λ 0 with hΛ₀
  refine ⟨G + (M₀ + Λ₀ + 1) / (2 * μ), fun u huc hu2 hudet hbd z hz => ?_⟩
  obtain ⟨g, hgG, hg⟩ := hφT z hz
  have hM : M ≤ M₀ := le_max_left _ _
  refine ⟨g - ((M₀ + Λ₀ + 1) / (2 * μ)) • ν z, ?_, ?_⟩
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, h.norm_normal z hz, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith
  · refine supporting_of_lowerBarrier hd hΩ.isOpen hΩ.isBounded (le_max_right _ _)
      (le_max_right _ _) hμ hφc hφ2 (fun x hx v => ?_) huc hu2
      (fun x hx => (hudet x hx).trans (le_max_left _ _)) hbd hz
      (fun x hx => h.separation z hz x (frontier_subset_closure hx)) (fun y hy => ?_)
    · have h1 := hφH x hx v
      have h2 : -M₀ * ‖v‖ ^ 2 ≤ -M * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (neg_le_neg hM) (sq_nonneg _)
      linarith
    · have h1 := hg y hy
      have h2 : M / 2 * ‖y - z‖ ^ 2 ≤ M₀ / 2 * ‖y - z‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      linarith

/-- **Uniform separation for zero boundary data** (`infra:boundary_separation_zero`, [S]
Prop. 3.2(1) and (3.3)). -/
theorem IsUniformlyConvexDomain.exists_separation_zero (hd : 1 ≤ d) {α : ℝ≥0} (hα : 0 < α)
    {Ω : Set (E d)} (hΩ : IsUniformlyConvexDomain 2 α Ω) {lam : ℝ} (hlam : 0 < lam) (Λ : ℝ) :
    ∃ ϱ : ℝ, 0 < ϱ ∧ ∃ P : ℝ, 0 ≤ P ∧ ∀ u : (E d) → ℝ, ConvexOn ℝ (closure Ω) u →
      ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω →
      (∀ x ∈ Ω, lam ≤ (hessianMatrix u x).det) → (∀ x ∈ Ω, (hessianMatrix u x).det ≤ Λ) →
      (∀ x ∈ frontier Ω, u x = 0) → ∀ z ∈ frontier Ω,
        (∃ p : E d, ‖p‖ ≤ P ∧ ∀ y ∈ closure Ω, u z + ⟪p, y - z⟫ ≤ u y) ∧
        ∀ p : E d, (∀ y ∈ closure Ω, u z + ⟪p, y - z⟫ ≤ u y) →
          ∀ y ∈ frontier Ω, ϱ * ‖y - z‖ ^ 2 ≤ u y - u z - ⟪p, y - z⟫ := by
  obtain ⟨μ, M', ν, Q, h⟩ := hΩ.exists_uniformBoundaryGeometry hα
  have hμ := h.μ_pos
  have ha : 0 < min 1 (lam / 2) := lt_min one_pos (by positivity)
  refine ⟨min 1 (lam / 2) * μ ^ 2 / 2, by positivity, (max Λ 0 + 1) / (2 * μ), by positivity,
    fun u hucv huc hu2 hlo hhi hbd z hz => ⟨⟨-(((max Λ 0 + 1) / (2 * μ)) • ν z), ?_, ?_⟩,
      fun p hp => (separation_of_supporting hd h hΩ.isBounded hlam hucv huc hu2 hlo hbd hz
        hp).2.2⟩⟩
  · rw [norm_neg, norm_smul, h.norm_normal z hz, mul_one, Real.norm_of_nonneg (by positivity)]
  · exact exists_supporting_zero hd h hΩ.isBounded (le_max_right _ _) huc hu2
      (fun x hx => (hhi x hx).trans (le_max_left _ _)) hbd hz

/-- `HolderNormLE 0 β Ω f K` bounds `f` by `K` on `Ω`. -/
theorem le_of_holderNormLE_zero {Ω : Set (E d)} {f : (E d) → ℝ} {β K : ℝ≥0}
    (hf : HolderNormLE 0 β Ω f K) {x : E d} (hx : x ∈ Ω) : f x ≤ K :=
  (le_abs_self _).trans (by
    have := (Compat.holderNormLE_zero_iff.1 hf).2.1 x hx
    rwa [Real.norm_eq_abs] at this)

/-- **Barriers under the hypotheses of Savin's Thm 1.3**: Lipschitz constant `L`, separation
constant `ϱ > 0` and slope bound `P`, uniform over all `(f, u)` with `λ ≤ f`, `‖f‖_{C^{0,β}(Ω)} ≤ K`
and `u` a convex classical solution with zero boundary values. -/
theorem exists_barriers_of_savin_data (hd : 1 ≤ d) {α : ℝ≥0} (hα : 0 < α) {Ω : Set (E d)}
    (hΩ : IsUniformlyConvexDomain 2 α Ω) {lam : ℝ} (hlam : 0 < lam) (β K : ℝ≥0) :
    ∃ L ϱ P : ℝ, 0 ≤ L ∧ 0 < ϱ ∧ 0 ≤ P ∧ ∀ f u : (E d) → ℝ, (∀ x ∈ Ω, lam ≤ f x) →
      HolderNormLE 0 β Ω f K → IsConvexDirichletSolution Ω f u →
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |u y - u x| ≤ L * ‖y - x‖) ∧
      ∀ z ∈ frontier Ω,
        (∃ p : E d, ‖p‖ ≤ P ∧ ∀ y ∈ closure Ω, u z + ⟪p, y - z⟫ ≤ u y) ∧
        ∀ p : E d, (∀ y ∈ closure Ω, u z + ⟪p, y - z⟫ ≤ u y) →
          ∀ y ∈ frontier Ω, ϱ * ‖y - z‖ ^ 2 ≤ u y - u z - ⟪p, y - z⟫ := by
  obtain ⟨L, hL, hLip⟩ := hΩ.exists_lipschitz hd hα (φ := fun _ => 0) (M := 0) (Lφ := 0)
    continuousOn_const contDiffOn_const (fun x _ v => by simp) (fun x _ y _ => by simp)
    (K : ℝ)
  obtain ⟨ϱ, hϱ, P, hP, hsep⟩ := hΩ.exists_separation_zero hd hα hlam (K : ℝ)
  refine ⟨L, ϱ, P, hL, hϱ, hP, fun f u hf hfK hu => ⟨?_, ?_⟩⟩
  · exact hLip u hu.convexOn hu.continuousOn hu.contDiffOn
      (fun x hx => (hu.det_hessian x hx).trans_le (le_of_holderNormLE_zero hfK hx))
      hu.eq_zero_of_mem_frontier
  · exact hsep u hu.convexOn hu.continuousOn hu.contDiffOn
      (fun x hx => (hf x hx).trans_eq (hu.det_hessian x hx).symm)
      (fun x hx => (hu.det_hessian x hx).trans_le (le_of_holderNormLE_zero hfK hx))
      hu.eq_zero_of_mem_frontier

/-- **Barriers under the hypotheses of Trudinger–Wang Thm 1.1**: Lipschitz constant `L` and slope
bound `P`, uniform over all `(f, u)` with `‖f‖_{C^{0,α}(Ω)} ≤ K`, `u` convex on `Ω̄`, continuous on
`Ω̄`, `C²` in `Ω`, `det D²u = f` in `Ω`, `u = φ` on `∂Ω`; here `Ω` is `C³` uniformly convex and
`φ ∈ C³(Ω̄)`. The supporting slope at each boundary point is `Dφ(z) - A ν(z)` (lower barrier). -/
theorem exists_barriers_of_trudingerWang_data (hd : 1 ≤ d) {α : ℝ≥0}
    (hα : α ∈ Ioo (0 : ℝ≥0) 1) {Ω : Set (E d)} (hΩ : IsUniformlyConvexDomain 3 0 Ω)
    {φ : (E d) → ℝ} (hφ : ContDiffOn ℝ 3 φ (closure Ω)) (K : ℝ≥0) :
    ∃ L P : ℝ, 0 ≤ L ∧ ∀ f u : (E d) → ℝ, HolderNormLE 0 α Ω f K →
      ConvexOn ℝ (closure Ω) u → ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω →
      (∀ x ∈ Ω, (hessianMatrix u x).det = f x) → (∀ x ∈ frontier Ω, u x = φ x) →
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |u y - u x| ≤ L * ‖y - x‖) ∧
      ∀ z ∈ frontier Ω, ∃ p : E d, ‖p‖ ≤ P ∧ ∀ y ∈ closure Ω, u z + ⟪p, y - z⟫ ≤ u y := by
  have hΩ2 : IsUniformlyConvexDomain 2 α Ω := hΩ.mono (Or.inl ⟨by norm_num, hα.2.le⟩)
  obtain ⟨M, Lφ, -, -, hφH, hφL, hφT⟩ := exists_dataBounds_of_contDiffOn_closure hΩ.isOpen
    hΩ.convex hΩ.isBounded hΩ.nonempty (hφ.of_le (by norm_num))
  have hφc : ContinuousOn φ (closure Ω) := hφ.continuousOn
  have hφ2 : ContDiffOn ℝ 2 φ Ω := (hφ.mono subset_closure).of_le (by norm_num)
  obtain ⟨L, hL, hLip⟩ := hΩ2.exists_lipschitz hd hα.1 hφc hφ2 hφH hφL (K : ℝ)
  obtain ⟨P, hP⟩ := hΩ2.exists_supporting hd hα.1 hφc hφ2 hφH
    (fun z hz => hφT z (frontier_subset_closure hz)) (K : ℝ)
  refine ⟨L, P, hL, fun f u hfK hucv huc hu2 hdet hbd => ⟨?_, ?_⟩⟩
  · exact hLip u hucv huc hu2 (fun x hx => (hdet x hx).trans_le (le_of_holderNormLE_zero hfK hx))
      hbd
  · exact hP u huc hu2 (fun x hx => (hdet x hx).trans_le (le_of_holderNormLE_zero hfK hx)) hbd

end MongeAmpere

end
