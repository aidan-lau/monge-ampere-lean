/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import MongeAmpere.Defs.HessianMatrix
public import MongeAmpere.InteriorC2Alpha.Applications.DetOneEvansKrylov

/-!
# Proof of `MongeAmpere.exists_holderOnWith_hessian_of_det_eq_one`

Exports `MongeAmpere.Proofs.exists_holderOnWith_hessian_of_det_eq_one`, the proof of the public
theorem `MongeAmpere.exists_holderOnWith_hessian_of_det_eq_one`. The proof combines the local
estimate `DetOneEvansKrylov.exists_local_estimate` (Caffarelli's interior `C^{2,γ}` estimate
`InteriorC2Alpha.interior_C2alpha` applied to the rescaled section of `u` at each `x ∈ Ω'`, with
`γ = α = 1/2`) with a two-case argument on `Ω'` (nearby points: the local Hölder bound; distant
points: the bound on `‖D²u‖`). `d = 0` is trivial (a one-point space).
-/

public section

open MeasureTheory Set Filter Metric Matrix
open scoped NNReal ENNReal Topology ContDiff Pointwise

namespace MongeAmpere.Proofs

/-- Gilbarg–Trudinger, Section 17.4 (Evans–Krylov for `det D²u = 1`), proved from Caffarelli's
interior `C^{2,γ}` estimate (`DetOneEvansKrylov.exists_local_estimate`), with `α = 1/2`. -/
theorem exists_holderOnWith_hessian_of_det_eq_one (d : ℕ) (lam Λ : ℝ) (hlam : 0 < lam) :
    ∃ α : ℝ≥0, α ∈ Ioo (0 : ℝ≥0) 1 ∧ ∀ ϱ : ℝ, 0 < ϱ → ∃ C : ℝ≥0,
      ∀ (Ω Ω' : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ),
        IsOpen Ω → (∀ x ∈ Ω', ball x ϱ ⊆ Ω) → ContDiffOn ℝ 2 u Ω →
        (∀ x ∈ Ω, (hessianMatrix u x).det = 1) →
        (∀ x ∈ Ω, ∀ ξ : Fin d → ℝ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (hessianMatrix u x *ᵥ ξ) ∧
          ξ ⬝ᵥ (hessianMatrix u x *ᵥ ξ) ≤ Λ * (ξ ⬝ᵥ ξ)) →
        HolderOnWith C α (iteratedFDeriv ℝ 2 u) Ω' := by
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun ϱ hϱ => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, fun Ω Ω' u _ _ _ _ _ y _ y' _ => ?_⟩
    rw [Subsingleton.elim y y']
    simp
  obtain ⟨δ, hδ, M, K, hM, hK, hloc⟩ := DetOneEvansKrylov.exists_local_estimate hd hlam hϱ
  set r : ℝ := ((1 / 2 : ℝ≥0) : ℝ) with hr
  have hr0 : 0 ≤ r := NNReal.coe_nonneg _
  have hδr : 0 < δ ^ r := Real.rpow_pos_of_pos hδ r
  refine ⟨(K + 2 * M / δ ^ r).toNNReal, fun Ω Ω' u hΩ hball hu hdet hb => ?_⟩
  have hloc' := fun x (hx : x ∈ Ω') => hloc u x (hu.mono (hball x hx))
    (fun z hz => hdet z (hball x hx hz)) (fun z hz => hb z (hball x hx hz))
  rw [Compat.holderOnWith_iteratedFDeriv_two_iff]
  refine Compat.holderOnWith_of_dist_le fun y hy y' hy' => ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
  have hdr : 0 ≤ dist y y' ^ r := Real.rpow_nonneg dist_nonneg r
  have hM' : 0 ≤ 2 * M / δ ^ r * dist y y' ^ r := by positivity
  have hK' : 0 ≤ K * dist y y' ^ r := by positivity
  rcases lt_or_ge (dist y y') δ with h | h
  · -- nearby points: the local Hölder bound on `B_δ(y)`
    have := (hloc' y hy).2 y (mem_ball_self hδ) y' (by rw [mem_ball, dist_comm]; exact h)
    nlinarith
  · -- distant points: `‖D²u(y) - D²u(y')‖ ≤ 2M ≤ 2M (dist y y' / δ)^r`
    have h1 := (hloc' y hy).1
    have h2 := (hloc' y' hy').1
    have hmono : δ ^ r ≤ dist y y' ^ r := Real.rpow_le_rpow hδ.le h hr0
    have h3 : 2 * M ≤ 2 * M / δ ^ r * dist y y' ^ r := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδr]
      exact mul_le_mul_of_nonneg_left hmono (by positivity)
    have h4 := norm_sub_le (fderiv ℝ (fderiv ℝ u) y) (fderiv ℝ (fderiv ℝ u) y')
    nlinarith

end MongeAmpere.Proofs

end
