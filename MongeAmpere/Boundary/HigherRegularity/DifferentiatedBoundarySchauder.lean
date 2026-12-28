/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.HigherRegularity.DifferentiatedCoefficientHolder
public import MongeAmpere.Boundary.HigherRegularity.DifferentiatedQuotientBounds
public import MongeAmpere.Boundary.HigherRegularity.ClosedChartCoefficients

/-! # Boundary Schauder for an equation with bounded first coefficient derivatives -/

public section

open Set Filter Finset Matrix Metric
open scoped NNReal Topology

namespace MongeAmpere

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

set_option hygiene false in
local notation "e" => (fun k : Fin d => (EuclideanSpace.single k (1 : ℝ) : E))

set_option hygiene false in
local notation "halfBall" => (fun n : Fin d => fun r : ℝ => ball (0 : E) r ∩ {x | 0 < x n})

set_option linter.unusedVariables false in
/-- Apply the second boundary Schauder step from bounded `C^{1,α}` coefficient and forcing
norms, taking a single finite maximum over all the scalar estimates. -/
theorem second_chart_tangential_regular_of_data
    (hGT : ∀ (d : ℕ) (α : ℝ≥0) (hα : α ∈ Ioo (0 : ℝ≥0) 1) (lam : ℝ)
      (Λ : ℝ≥0) (r : ℝ) (hlam : 0 < lam) (hr : 0 < r),
      ∃ C : ℝ≥0, ∀ (n : Fin d) (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (c u f : EuclideanSpace ℝ (Fin d) → ℝ) (Mu Kf : ℝ≥0),
        ContDiffOn ℝ 2 u (ball 0 r ∩ {x | 0 ≤ x n}) →
        IsLocallyHolderOn α (ball 0 r ∩ {x | 0 ≤ x n})
          (iteratedFDerivWithin ℝ 2 u (ball 0 r ∩ {x | 0 ≤ x n})) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r, x n = 0 → u x = 0) →
        (∀ x ∈ ball 0 r ∩ {x | 0 < x n}, ∀ ξ : Fin d → ℝ,
          lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (a x *ᵥ ξ)) →
        (∀ x ∈ ball 0 r ∩ {x | 0 < x n},
          (∀ i j, |a x i j| ≤ Λ) ∧ (∀ i, |b x i| ≤ Λ) ∧ |c x| ≤ Λ) →
        (∀ i j, HolderOnWith Λ α (fun x => a x i j) (ball 0 r ∩ {x | 0 < x n})) →
        (∀ i, HolderOnWith Λ α (fun x => b x i) (ball 0 r ∩ {x | 0 < x n})) →
        HolderOnWith Λ α c (ball 0 r ∩ {x | 0 < x n}) →
        (∀ x ∈ ball 0 r ∩ {x | 0 < x n}, |u x| ≤ Mu) →
        (∀ x ∈ ball 0 r ∩ {x | 0 < x n}, |f x| ≤ Kf) →
        HolderOnWith Kf α f (ball 0 r ∩ {x | 0 < x n}) →
        (∀ x ∈ ball 0 r ∩ {x | 0 < x n}, ∑ i, ∑ j, a x i j * hessianMatrix u x i j +
          ∑ i, b x i * fderiv ℝ u x (EuclideanSpace.single i 1) + c x * u x = f x) →
        HolderNormLE 2 α (ball 0 (r / 2) ∩ {x | 0 < x n}) u (C * (Mu + Kf)))
    (n : Fin d) {r R : ℝ} (hr : 0 < r) (hrR : r < R) {α Kq : ℝ≥0}
    (hα : α ∈ Ioo (0 : ℝ≥0) 1) {v : E} (hv : v n = 0) {q F : E → ℝ}
    (a : E → Mat) (b : E → Fin d → ℝ)
    (hq : HolderNormLE 2 α (halfBall n R) q Kq)
    (hsmooth : ContDiffOn ℝ 3 q (halfBall n R))
    (hqc : ContinuousOn q (closure (halfBall n R)))
    (hflat : ∀ x ∈ ball 0 R, x n = 0 → q x = 0)
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ halfBall n R, (a x - lam • (1 : Mat)).PosSemidef)
    (hEq : ∀ x ∈ halfBall n R, (∑ i, ∑ j, a x i j * hessianMatrix q x i j) +
      (∑ k, b x k * fderiv ℝ q x (e k)) = F x)
    (ha : ∀ i j, ∃ C, HolderNormLE 1 α (halfBall n R) (fun x => a x i j) C)
    (hb : ∀ k, ∃ C, HolderNormLE 1 α (halfBall n R) (fun x => b x k) C)
    (hF : ∃ C, HolderNormLE 1 α (halfBall n R) F C) :
    ∃ C : ℝ≥0,
      let S := closure (halfBall n (r / 2))
      let D := fun x => fderivWithin ℝ q S x v
      ContDiffOn ℝ 2 D S ∧
        (∀ j ≤ 2, ∀ x ∈ S, ‖iteratedFDerivWithin ℝ j D S x‖ ≤ C) ∧
        HolderOnWith C α (iteratedFDerivWithin ℝ 2 D S) S := by
  let W := halfBall n R
  have hW : IsOpen W :=
    isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj n).continuous)
  have hcW : Convex ℝ W := (convex_ball _ _).inter
    ((convex_Ioi (0 : ℝ)).linear_preimage (EuclideanSpace.proj n : E →L[ℝ] ℝ).toLinearMap)
  have hbW : Bornology.IsBounded W := Metric.isBounded_ball.subset inter_subset_left
  choose Ca hCa using ha
  choose Cb hCb using hb
  obtain ⟨CF, hCF⟩ := hF
  obtain ⟨BA, hBA⟩ := exists_holderZero_family (ι := Fin d × Fin d) fun ij =>
    exists_holderZero_of_holderNormLE_one hW hcW hbW hα (hCa ij.1 ij.2)
  obtain ⟨BB, hBB⟩ := exists_holderZero_family (ι := Fin d) fun k =>
    exists_holderZero_of_holderNormLE_one hW hcW hbW hα (hCb k)
  let ev := ContinuousLinearMap.apply ℝ ℝ v
  obtain ⟨DA, hDA⟩ := exists_holderZero_family (ι := Fin d × Fin d) fun ij =>
    ⟨_, ((hCa ij.1 ij.2).fderiv_of_isOpen hW).clm_comp_of_isOpen hW ev⟩
  obtain ⟨DB, hDB⟩ := exists_holderZero_family (ι := Fin d) fun k =>
    ⟨_, ((hCb k).fderiv_of_isOpen hW).clm_comp_of_isOpen hW ev⟩
  have hDF := (hCF.fderiv_of_isOpen hW).clm_comp_of_isOpen hW ev
  obtain ⟨CQ, hCQ⟩ := exists_holderZero_family (ι := Fin d) fun k =>
    exists_holderZero_directional_of_holderNormLE_two hW hcW hbW hα hq (e k)
  obtain ⟨CV, hCV⟩ := exists_holderZero_directional_of_holderNormLE_two hW hcW hbW hα hq v
  let K := max Kq (max BA (max BB (max DA (max DB (max (‖ev‖₊ * CF) (max CQ CV))))))
  have hKq : Kq ≤ K := le_max_left _ _
  have hqK : HolderNormLE 2 α W q K :=
    ⟨hq.1, fun j hj x hx => (hq.2.1 j hj x hx).trans (by exact_mod_cast hKq),
      hq.2.2.mono_const hKq⟩
  exact second_chart_tangential_regular hGT n hr hrR hα hv a b hqK hsmooth hqc hflat
    hlam hell hEq (fun i j => holderZero_weaken (hBA (i, j)) (by simp [K, le_max_iff]))
    (fun k => holderZero_weaken (hBB k) (by simp [K, le_max_iff]))
    (holderZero_weaken hCV (by simp [K, le_max_iff]))
    (fun k => holderZero_weaken (hCQ k) (by simp [K, le_max_iff]))
    (fun i j => (hCa i j).1) (fun k => (hCb k).1) hCF.1
    (fun i j => holderZero_weaken (hDA (i, j)) (by simp [K, le_max_iff]))
    (fun k => holderZero_weaken (hDB k) (by simp [K, le_max_iff]))
    (holderZero_weaken hDF (by simp [K, le_max_iff]))

end MongeAmpere

end
