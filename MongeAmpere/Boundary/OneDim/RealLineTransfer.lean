/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import MongeAmpere.Defs.HessianMatrix
public import MongeAmpere.Defs.HolderNormLE

/-!
# Transfer from `EuclideanSpace ℝ (Fin 1)` to `ℝ`

The linear isometry `eqv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)`, `t ↦ (t)`, and the dictionary
between derivatives on the two sides: iterated derivatives, norms, the `1 × 1` Hessian, and the
structure of a bounded open convex set.
-/

public section

open Set
open scoped NNReal

namespace MongeAmpere.OneDim

/-- The standard isometry `ℝ ≃ EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def eqv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr

theorem eqv_one : eqv 1 = EuclideanSpace.single 0 1 := by
  ext i
  fin_cases i
  exact OrthonormalBasis.singleton_repr 1 0

theorem det_hessianMatrix (u : EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    (hessianMatrix u x).det =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) := by
  rw [Matrix.det_fin_one]; rfl

theorem iteratedFDeriv_comp_eqv (u : EuclideanSpace ℝ (Fin 1) → ℝ) (j : ℕ) (t : ℝ) :
    iteratedFDeriv ℝ j (u ∘ eqv) t =
      (iteratedFDeriv ℝ j u (eqv t)).compContinuousLinearMap
        fun _ => (eqv : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) := by
  have := eqv.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right u
    (uniqueDiffOn_univ) (mem_univ (eqv t)) j
  simpa [iteratedFDerivWithin_univ] using this

theorem iteratedDeriv_two_comp_eqv (u : EuclideanSpace ℝ (Fin 1) → ℝ) (t : ℝ) :
    iteratedDeriv 2 (u ∘ eqv) t =
      fderiv ℝ (fderiv ℝ u) (eqv t) (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_comp_eqv]
  simp [iteratedFDeriv_two_apply, eqv_one]

theorem norm_iteratedFDeriv_eqv (u : EuclideanSpace ℝ (Fin 1) → ℝ) (j : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ j u (eqv t)‖ = ‖iteratedDeriv j (u ∘ eqv) t‖ := by
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, eqv.norm_iteratedFDeriv_comp_right]

theorem norm_iteratedFDeriv_sub_eqv (u : EuclideanSpace ℝ (Fin 1) → ℝ) (j : ℕ) (s t : ℝ) :
    ‖iteratedFDeriv ℝ j u (eqv s) - iteratedFDeriv ℝ j u (eqv t)‖ =
      ‖iteratedDeriv j (u ∘ eqv) s - iteratedDeriv j (u ∘ eqv) t‖ := by
  have h1 : ‖iteratedFDeriv ℝ j u (eqv s) - iteratedFDeriv ℝ j u (eqv t)‖ =
      ‖iteratedFDeriv ℝ j (u ∘ eqv) s - iteratedFDeriv ℝ j (u ∘ eqv) t‖ := by
    rw [iteratedFDeriv_comp_eqv, iteratedFDeriv_comp_eqv]
    have this : ∀ A B : ContinuousMultilinearMap ℝ (fun _ : Fin j => EuclideanSpace ℝ (Fin 1)) ℝ,
        A.compContinuousLinearMap (fun _ => (eqv : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))) -
          B.compContinuousLinearMap (fun _ => (eqv : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))) =
        (A - B).compContinuousLinearMap (fun _ => (eqv : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))) := by
      intro A B; ext; simp
    rw [this (iteratedFDeriv ℝ j u (eqv s)) (iteratedFDeriv ℝ j u (eqv t))]
    exact (ContinuousMultilinearMap.norm_compContinuous_linearIsometryEquiv
      (iteratedFDeriv ℝ j u (eqv s) - iteratedFDeriv ℝ j u (eqv t)) (fun _ : Fin j => eqv)).symm
  rw [h1, iteratedFDeriv_eq_equiv_comp]
  simp only [Function.comp_apply]
  rw [← map_sub, LinearIsometryEquiv.norm_map]

/-- A nonempty bounded open convex subset of `ℝ` is an open interval. -/
theorem exists_eq_Ioo {s : Set ℝ} (ho : IsOpen s) (hc : Convex ℝ s) (hne : s.Nonempty)
    (hb : Bornology.IsBounded s) : ∃ a b : ℝ, a < b ∧ s = Ioo a b := by
  have hbb : BddBelow s := hb.bddBelow
  have hba : BddAbove s := hb.bddAbove
  have hoc : s.OrdConnected := hc.ordConnected
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho x0 hx0
  have hlow : x0 - ε / 2 ∈ s := hball (by simp [abs_of_pos hε]; linarith)
  have hup : x0 + ε / 2 ∈ s := hball (by simp [abs_of_pos hε]; linarith)
  refine ⟨sInf s, sSup s, ?_, ?_⟩
  · have h1 : sInf s ≤ x0 - ε / 2 := csInf_le hbb hlow
    have h2 : x0 + ε / 2 ≤ sSup s := le_csSup hba hup
    linarith
  · ext x
    constructor
    · intro hx
      obtain ⟨δ, hδ, hball'⟩ := Metric.isOpen_iff.1 ho x hx
      have hl : x - δ / 2 ∈ s := hball' (by simp [abs_of_pos hδ]; linarith)
      have hu : x + δ / 2 ∈ s := hball' (by simp [abs_of_pos hδ]; linarith)
      exact ⟨by linarith [csInf_le hbb hl], by linarith [le_csSup hba hu]⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt ⟨x0, hx0⟩ h1
      obtain ⟨z, hz, hxz⟩ := exists_lt_of_lt_csSup ⟨x0, hx0⟩ h2
      exact hoc.out hy hz ⟨hyx.le, hxz.le⟩

theorem holderOnWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} {s : Set X}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ)) :
    HolderOnWith C r f s := by
  intro x hx y hy
  rw [edist_dist, edist_dist]
  calc ENNReal.ofReal (dist (f x) (f y)) ≤ ENNReal.ofReal (C * dist x y ^ (r : ℝ)) :=
        ENNReal.ofReal_le_ofReal (h x hx y hy)
    _ = _ := by
        rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg,
          ENNReal.ofReal_coe_nnreal]

end MongeAmpere.OneDim
