/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Smooth.BoundaryRegularity.LinearTangentialDerivative
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The linear boundary bootstrap

Steps S2, S3 of the outline in `MongeAmpere/Dirichlet/Smooth/BoundaryRegularity/HolderClassAt.lean`. The flat
boundary is `{y p = 0}` (normal `stdE p`).

## Main results

* `holAt_succ_of_tangential_breg` (S2): if all tangential derivatives `∂ᵢ u` (`i ≠ p`) are in
  `HolAt (k + 2)`, `u ∈ HolAt (k + 2)` and `∂ₚₚ u = R` near the point with `R ∈ HolAt (k + 1)`,
  then `u ∈ HolAt (k + 3)`.
* `holAt_of_linear_bdry` (S3): `a, b, h ∈ HolAt k`, `a` symmetric and uniformly elliptic,
  `u ∈ HolAt 2`, `u → 0` at the flat boundary and `linOp a b u = h` give `u ∈ HolAt (k + 2)`.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped ContDiff

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

theorem sum_offdiag_breg (F : Fin n → Fin n → ℝ) (p : Fin n) :
    ∑ i, ∑ j, (if i = p ∧ j = p then 0 else F i j) = ∑ i, ∑ j, F i j - F p p := by
  rw [eq_sub_iff_add_eq]
  have h : ∀ i j, F i j = (if i = p ∧ j = p then 0 else F i j) +
      (if i = p then (if j = p then F p p else 0) else 0) := fun i j => by
    by_cases hi : i = p <;> by_cases hj : j = p <;> simp [hi, hj]
  conv_rhs => rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j]
  simp only [Finset.sum_add_distrib]
  simp

theorem quad_stdE_breg (A : Matrix (Fin n) (Fin n) ℝ) (p : Fin n) :
    ∑ i, ∑ j, A i j * (stdE p : E n) i * (stdE p : E n) j = A p p := by
  simp [stdE]

theorem inner_stdE_breg {i p : Fin n} (h : i ≠ p) : inner ℝ (stdE i : E n) (stdE p) = (0 : ℝ) := by
  simp [stdE, EuclideanSpace.inner_single_left, h]

variable {p : Fin n} {α : ℝ} {x₀ : E n}

/-- **Normal–normal derivative (S2).** -/
theorem holAt_succ_of_tangential_breg (hα₀ : 0 < α) (hα₁ : α ≤ 1) {k : ℕ} {u R : (E n) → ℝ}
    (hu : HolAt (stdE p) α (k + 2) u x₀)
    (htan : ∀ i, i ≠ p → HolAt (stdE p) α (k + 2) (fun y => fderiv ℝ u y (stdE i)) x₀)
    (hR : HolAt (stdE p) α (k + 1) R x₀)
    (hpp : ∀ᶠ y in 𝓝[upperH (stdE p)] x₀, fderiv ℝ (fderiv ℝ u) y (stdE p) (stdE p) = R y) :
    HolAt (stdE p) α (k + 3) u x₀ := by
  have hc2 : ∀ᶠ y in 𝓝[upperH (stdE p)] x₀, ContDiffAt ℝ 2 u y :=
    (hu.eventually_contDiffAt hα₀).mono fun y hy => hy.of_le (by exact_mod_cast (by omega))
  refine HolAt.of_basis hα₀ hα₁ hu.1 fun j => ?_
  by_cases hj : j = p
  · subst hj
    refine HolAt.of_basis hα₀ hα₁ (hu.2 (stdE j)).1 fun m => ?_
    by_cases hm : m = j
    · subst hm
      refine hR.congr ?_
      filter_upwards [hpp, hc2] with y hy hyc
      rw [fderiv_fderiv_apply_breg hyc, hy]
    · refine ((htan m hm).2 (stdE j)).congr ?_
      filter_upwards [hc2] with y hyc
      exact fderiv_dir_comm_breg hyc (stdE j) (stdE m)
  · exact htan j hj

/-- **The linear boundary bootstrap (S3).** -/
theorem holAt_of_linear_bdry [NeZero n] (hx₀ : inner ℝ x₀ (stdE p) = (0 : ℝ)) {θ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : 0 < θ) {a : (E n) → Matrix (Fin n) (Fin n) ℝ}
    {b : (E n) → E n}
    (hell : ∀ᶠ y in 𝓝[upperH (stdE p)] x₀, (a y).IsSymm ∧
      ∀ ξ : E n, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a y i j * ξ i * ξ j) (k : ℕ) :
    ∀ {u h : (E n) → ℝ}, (∀ i j, HolAt (stdE p) α k (fun y => a y i j) x₀) →
      (∀ i, HolAt (stdE p) α k (fun y => b y i) x₀) → HolAt (stdE p) α k h x₀ →
      HolAt (stdE p) α 2 u x₀ →
      (∀ᶠ y in 𝓝 x₀, inner ℝ y (stdE p) = (0 : ℝ) → Tendsto u (𝓝[upperH (stdE p)] y) (𝓝 0)) →
      (∀ᶠ y in 𝓝[upperH (stdE p)] x₀, linOp a b u y = h y) →
      HolAt (stdE p) α (k + 2) u x₀ := by
  have hα₁' : α ≤ 1 := hα₁.le
  have he : ‖(stdE p : E n)‖ = 1 := norm_stdE_reg p
  induction k with
  | zero => exact fun _ _ _ hu _ _ => hu
  | succ k ih =>
    intro u h ha hb hh hu hu0 heq
    have hak : ∀ i j, HolAt (stdE p) α k (fun y => a y i j) x₀ := fun i j =>
      (ha i j).mono_succ hα₀ hα₁'
    have hbk : ∀ i, HolAt (stdE p) α k (fun y => b y i) x₀ := fun i =>
      (hb i).mono_succ hα₀ hα₁'
    have huk : HolAt (stdE p) α (k + 2) u x₀ :=
      ih hak hbk (hh.mono_succ hα₀ hα₁') hu hu0 heq
    have ha1 : ∀ i j, HolAt (stdE p) α 1 (fun y => a y i j) x₀ := fun i j =>
      (ha i j).mono hα₀ hα₁' (by omega)
    have hb1 : ∀ i, HolAt (stdE p) α 1 (fun y => b y i) x₀ := fun i =>
      (hb i).mono hα₀ hα₁' (by omega)
    -- tangential derivatives
    have htan : ∀ i, i ≠ p → HolAt (stdE p) α (k + 2) (fun y => fderiv ℝ u y (stdE i)) x₀ := by
      intro i hi
      obtain ⟨h2, h0⟩ := tangential_deriv_holAt_two_of_linOp_eq he hx₀
          (inner_stdE_breg hi) hα₀ hα₁ hθ hell ha1 hb1
        (hh.mono hα₀ hα₁' (by omega)) hu hu0 heq (τ := stdE i)
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; exact h2
      -- the differentiated equation
      have hc3 : ∀ᶠ y in 𝓝[upperH (stdE p)] x₀, ContDiffAt ℝ 3 u y :=
        (huk.eventually_contDiffAt hα₀).mono fun y hy => hy.of_le (by exact_mod_cast (by omega))
      have hda : ∀ᶠ y in 𝓝[upperH (stdE p)] x₀, ∀ ij : Fin n × Fin n,
          DifferentiableAt ℝ (fun z => a z ij.1 ij.2) y :=
        eventually_all.2 fun ij => (ha ij.1 ij.2).1
      have hdb : ∀ᶠ y in 𝓝[upperH (stdE p)] x₀, ∀ i, DifferentiableAt ℝ (fun z => b z i) y :=
        eventually_all.2 fun i => (hb i).1
      have heqn := eventually_nhds_of_nhdsWithin_breg (isOpen_upperH _) heq
      have hτeq : ∀ᶠ y in 𝓝[upperH (stdE p)] x₀,
          linOp a b (fun z => fderiv ℝ u z (stdE i)) y = fderiv ℝ h y (stdE i) -
            ∑ i', ∑ j, fderiv ℝ (fun z => a z i' j) y (stdE i) *
              fderiv ℝ (fderiv ℝ u) y (stdE i') (stdE j) -
            ∑ i', fderiv ℝ (fun z => b z i') y (stdE i) * fderiv ℝ u y (stdE i') := by
        filter_upwards [hc3, hda, hdb, heqn] with y h3 h4 h5 h6
        exact linOp_fderiv_eq_breg h3 (fun i' j => h4 (i', j)) h5 h6 _
      have hhτ : HolAt (stdE p) α k (fun y => fderiv ℝ h y (stdE i) -
          ∑ i', ∑ j, fderiv ℝ (fun z => a z i' j) y (stdE i) *
            fderiv ℝ (fderiv ℝ u) y (stdE i') (stdE j) -
          ∑ i', fderiv ℝ (fun z => b z i') y (stdE i) * fderiv ℝ u y (stdE i')) x₀ :=
        ((hh.2 _).sub hα₀ hα₁' (HolAt.sum _ fun i' _ => HolAt.sum _ fun j _ =>
          ((ha i' j).2 _).mul hα₀ hα₁' (huk.fderiv_fderiv hα₀ _ _))).sub hα₀ hα₁'
          (HolAt.sum _ fun i' _ => ((hb i').2 _).mul hα₀ hα₁'
            ((huk.2 _).mono_succ hα₀ hα₁'))
      exact ih hak hbk hhτ h2 h0 hτeq
    -- the normal–normal derivative from the equation
    have hlow : ∀ᶠ y in 𝓝[upperH (stdE p)] x₀, θ ≤ a y p p := by
      filter_upwards [hell] with y hy
      have := hy.2 (stdE p)
      rwa [quad_stdE_breg, he, one_pow, mul_one] at this
    have hc2 : ∀ᶠ y in 𝓝[upperH (stdE p)] x₀, ContDiffAt ℝ 2 u y :=
      (huk.eventually_contDiffAt hα₀).mono fun y hy => hy.of_le (by exact_mod_cast (by omega))
    have hD2 : ∀ i j, ¬(i = p ∧ j = p) →
        HolAt (stdE p) α (k + 1) (fun y => fderiv ℝ (fderiv ℝ u) y (stdE i) (stdE j)) x₀ := by
      intro i j hij
      by_cases hj : j = p
      · have hi : i ≠ p := fun hi => hij ⟨hi, hj⟩
        refine ((htan i hi).2 (stdE j)).congr ?_
        filter_upwards [hc2] with y hyc
        rw [fderiv_fderiv_apply_breg hyc, (hyc.isSymmSndFDerivAt (by simp)).eq]
      · refine ((htan j hj).2 (stdE i)).congr ?_
        filter_upwards [hc2] with y hyc
        rw [fderiv_fderiv_apply_breg hyc]
    set R : (E n) → ℝ := fun y => (a y p p)⁻¹ * (h y -
      ∑ i, ∑ j, (if i = p ∧ j = p then 0 else a y i j *
        fderiv ℝ (fderiv ℝ u) y (stdE i) (stdE j)) -
      ∑ i, b y i * fderiv ℝ u y (stdE i)) with hRdef
    have hR : HolAt (stdE p) α (k + 1) R x₀ := by
      refine ((ha p p).inv hα₀ hα₁' hθ hlow).mul hα₀ hα₁' ((hh.sub hα₀ hα₁'
        (HolAt.sum _ fun i _ => HolAt.sum _ fun j _ => ?_)).sub hα₀ hα₁'
        (HolAt.sum _ fun i _ => (hb i).mul hα₀ hα₁' (huk.2 _)))
      by_cases hij : i = p ∧ j = p
      · exact (HolAt.const 0).congr' fun y => by simp [hij]
      · exact ((ha i j).mul hα₀ hα₁' (hD2 i j hij)).congr' fun y => by simp [hij]
    refine holAt_succ_of_tangential_breg hα₀ hα₁' huk htan hR ?_
    filter_upwards [heq, hlow] with y hy hyl
    have hpos : a y p p ≠ 0 := (hθ.trans_le hyl).ne'
    simp only [hRdef]
    rw [sum_offdiag_breg (fun i j => a y i j * fderiv ℝ (fderiv ℝ u) y (stdE i) (stdE j)) p,
      ← hy]
    simp only [linOp, stdE]
    field_simp
    ring

end MongeAmpere

end
