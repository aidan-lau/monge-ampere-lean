/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.AlexandrovMeasure.MeasureOfContDiff
public import Mathlib.Algebra.Order.Star.Real

/-!
# Pointwise Hessian bounds give Monge–Ampère measure bounds

For `Ω` open and convex and `u` convex and `C²` on `Ω` (so that `|∂u(A)| = ∫_A det D²u` for Borel
`A ⊆ Ω`, `volume_subdifferentialImage`):

* `ofReal_mul_volume_le_volume_subdifferentialImage`,
  `volume_subdifferentialImage_le_ofReal_mul_volume`, `volume_subdifferentialImage_bounds`:
  `λ ≤ det D²u ≤ Λ` on `Ω` gives `λ|A| ≤ |∂u(A)| ≤ Λ|A|` for Borel `A ⊆ Ω`, in the exact shape
  of the premise `hMA` of the proved input `contactSet_eq_singleton_or_exposedPoints_eq_empty`;
* `isMongeAmpereMeasure_const_of_det_eq`: `det D²u = c` on `Ω` gives the Monge–Ampère measure
  `c dx`;
* `posSemidef_hessianMatrix`, `posDef_hessianMatrix_of_det_pos`: `D²u(x)` is positive
  semidefinite, and positive definite when `det D²u(x) > 0`.

The matrix fact "a positive semidefinite matrix with nonzero determinant is positive definite" is
Mathlib's `Matrix.PosSemidef.posDef_iff_det_ne_zero`.
-/

public section

open MeasureTheory Set

namespace MongeAmpere

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Lower bound: if `λ ≤ det D²u` on `Ω` for a convex `C²` function `u` on an open convex `Ω`,
then `λ|A| ≤ |∂u(A)|` for every Borel `A ⊆ Ω`. -/
theorem ofReal_mul_volume_le_volume_subdifferentialImage (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hu : ConvexOn ℝ Ω u) (hu2 : ContDiffOn ℝ 2 u Ω) {lam : ℝ}
    (hlam : ∀ x ∈ Ω, lam ≤ (hessianMatrix u x).det) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hAΩ : A ⊆ Ω) (hA : MeasurableSet A) :
    ENNReal.ofReal lam * volume A ≤ volume (subdifferentialImage Ω u A) := by
  rw [volume_subdifferentialImage hΩo hΩc hu hu2 hAΩ hA, ← setLIntegral_const]
  exact setLIntegral_mono' hA fun x hx => ENNReal.ofReal_le_ofReal (hlam x (hAΩ hx))

/-- Upper bound: if `det D²u ≤ Λ` on `Ω` for a convex `C²` function `u` on an open convex `Ω`,
then `|∂u(A)| ≤ Λ|A|` for every Borel `A ⊆ Ω`. -/
theorem volume_subdifferentialImage_le_ofReal_mul_volume (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hu : ConvexOn ℝ Ω u) (hu2 : ContDiffOn ℝ 2 u Ω) {Λ : ℝ}
    (hΛ : ∀ x ∈ Ω, (hessianMatrix u x).det ≤ Λ) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hAΩ : A ⊆ Ω) (hA : MeasurableSet A) :
    volume (subdifferentialImage Ω u A) ≤ ENNReal.ofReal Λ * volume A := by
  rw [volume_subdifferentialImage hΩo hΩc hu hu2 hAΩ hA, ← setLIntegral_const]
  exact setLIntegral_mono' hA fun x hx => ENNReal.ofReal_le_ofReal (hΛ x (hAΩ hx))

/-- Two-sided bound, in the exact shape of the premise `hMA` of
`contactSet_eq_singleton_or_exposedPoints_eq_empty`: if
`λ ≤ det D²u ≤ Λ` on `Ω` for a convex `C²` function `u` on an open convex `Ω`, then
`λ|A| ≤ |∂u(A)| ≤ Λ|A|` for every Borel `A ⊆ Ω`. -/
theorem volume_subdifferentialImage_bounds (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hu : ConvexOn ℝ Ω u) (hu2 : ContDiffOn ℝ 2 u Ω) {lam Λ : ℝ}
    (hdet : ∀ x ∈ Ω, lam ≤ (hessianMatrix u x).det ∧ (hessianMatrix u x).det ≤ Λ) :
    ∀ A ⊆ Ω, MeasurableSet A →
      ENNReal.ofReal lam * volume A ≤ volume (subdifferentialImage Ω u A) ∧
        volume (subdifferentialImage Ω u A) ≤ ENNReal.ofReal Λ * volume A :=
  fun _ hAΩ hA =>
    ⟨ofReal_mul_volume_le_volume_subdifferentialImage hΩo hΩc hu hu2
        (fun x hx => (hdet x hx).1) hAΩ hA,
      volume_subdifferentialImage_le_ofReal_mul_volume hΩo hΩc hu hu2
        (fun x hx => (hdet x hx).2) hAΩ hA⟩

/-- Constant density: if `det D²u = c` on `Ω` for a convex `C²` function `u` on an open convex
`Ω`, then the Monge–Ampère measure of `u` in `Ω` is `c dx`. (No sign condition on `c` is needed:
`IsMongeAmpereMeasure` only tests Borel subsets of `Ω`, and `c = det D²u ≥ 0` there.) -/
theorem isMongeAmpereMeasure_const_of_det_eq (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hu : ConvexOn ℝ Ω u) (hu2 : ContDiffOn ℝ 2 u Ω) {c : ℝ}
    (hc : ∀ x ∈ Ω, (hessianMatrix u x).det = c) :
    IsMongeAmpereMeasure Ω u (ENNReal.ofReal c • volume) := by
  intro A hAΩ hA
  rw [volume_subdifferentialImage hΩo hΩc hu hu2 hAΩ hA, smul_apply, smul_eq_mul,
    ← setLIntegral_const]
  exact setLIntegral_congr_fun hA fun x hx => by rw [hc x (hAΩ hx)]

/-- The Hessian matrix of a convex `C²` function on an open set is positive semidefinite. -/
theorem posSemidef_hessianMatrix (hΩo : IsOpen Ω) (hu : ConvexOn ℝ Ω u)
    (hu2 : ContDiffOn ℝ 2 u Ω) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    (hessianMatrix u x).PosSemidef := by
  rw [← toMatrix_hessianCLM hΩo hu2 hx]
  exact (LinearMap.posSemidef_toMatrix_iff _).2 (isPositive_hessianCLM hΩo hu hu2 hx)

/-- The Hessian matrix of a convex `C²` function on an open set is positive definite at every
point where its determinant is positive (via `Matrix.PosSemidef.posDef_iff_det_ne_zero`). -/
theorem posDef_hessianMatrix_of_det_pos (hΩo : IsOpen Ω) (hu : ConvexOn ℝ Ω u)
    (hu2 : ContDiffOn ℝ 2 u Ω) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω)
    (hdet : 0 < (hessianMatrix u x).det) : (hessianMatrix u x).PosDef :=
  (posSemidef_hessianMatrix hΩo hu hu2 hx).posDef_iff_det_ne_zero.2 hdet.ne'

end MongeAmpere

end
