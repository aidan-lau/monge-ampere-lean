/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Basic.Hessian
public import Mathlib.Analysis.Convex.Function
import MongeAmpere.Viscosity.ClassicalSolution

/-!
# Uniqueness part of (F7) (Caffarelli–Nirenberg–Spruck)

Classical comparison: two convex functions, `C²` on the closure of a bounded convex open set
`U`, with `det D² = Λ > 0` in `U` and equal boundary values, coincide on `closure U`. The proof
uses Lemma A(c) (a classical solution is a viscosity solution, `detHessianLE_of_classical`) and
Lemma 4A (a) (`le_of_detHessianLE_of_det_ge`) twice.

## Main results

* `le_of_detHessian_eq_of_frontier_le`: one-sided comparison.
* `eqOn_closure_of_detHessian_eq`: the uniqueness clause of (F7), for `C²` solutions.
-/

public section

namespace MongeAmpere

open Set
open scoped ContDiff

variable {n : ℕ}

/-- One-sided classical comparison: if `w, w'` are `C²` on the open set `U`, continuous on
`closure U`, `w` convex, `det D²w = det D²w' = Λ > 0` in `U` and `w ≤ w'` on `∂U`, then
`w ≤ w'` in `U`. -/
theorem le_of_detHessian_eq_of_frontier_le [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) {Λ : ℝ} (hΛ : 0 < Λ)
    {w w' : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContinuousOn w (closure U)) (hw2 : ContDiffOn ℝ 2 w U) (hwc : ConvexOn ℝ U w)
    (hwd : ∀ x ∈ U, (fderiv ℝ (gradient w) x).det = Λ)
    (hw' : ContinuousOn w' (closure U)) (hw'2 : ContDiffOn ℝ 2 w' U)
    (hw'd : ∀ x ∈ U, (fderiv ℝ (gradient w') x).det = Λ)
    (hbd : ∀ x ∈ frontier U, w x ≤ w' x) : ∀ x ∈ U, w x ≤ w' x :=
  le_of_detHessianLE_of_det_ge hΛ hUo hUb hw'
      (detHessianLE_of_classical hUo hw'2 fun x hx => (hw'd x hx).le)
    hw hw2 hwc (fun x hx => (hwd x hx).ge) hbd

/-- **Uniqueness in (F7)** (`w2p:F:cns`): two convex functions that are `C²` on the closure of a
bounded convex open set `U`, solve `det D² = Λ > 0` in `U` and agree on `∂U`, agree on
`closure U`. -/
theorem eqOn_closure_of_detHessian_eq [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) {Λ : ℝ} (hΛ : 0 < Λ)
    {w w' : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContDiffOn ℝ 2 w (closure U)) (hwc : ConvexOn ℝ (closure U) w)
    (hwd : ∀ x ∈ U, (fderiv ℝ (gradient w) x).det = Λ)
    (hw' : ContDiffOn ℝ 2 w' (closure U)) (hw'c : ConvexOn ℝ (closure U) w')
    (hw'd : ∀ x ∈ U, (fderiv ℝ (gradient w') x).det = Λ)
    (hbd : ∀ x ∈ frontier U, w' x = w x) : EqOn w' w (closure U) := by
  have h1 := le_of_detHessian_eq_of_frontier_le hUo hUb hΛ hw.continuousOn
    (hw.mono subset_closure) (hwc.subset subset_closure hUc) hwd hw'.continuousOn
    (hw'.mono subset_closure) hw'd (fun x hx => (hbd x hx).ge)
  have h2 := le_of_detHessian_eq_of_frontier_le hUo hUb hΛ hw'.continuousOn
    (hw'.mono subset_closure) (hw'c.subset subset_closure hUc) hw'd hw.continuousOn
    (hw.mono subset_closure) hwd (fun x hx => (hbd x hx).le)
  intro x hx
  rw [closure_eq_self_union_frontier] at hx
  rcases hx with hx | hx
  · exact le_antisymm (h2 x hx) (h1 x hx)
  · exact hbd x hx

/-- The uniqueness clause of (F7) in the exact form of the public statement (`C^∞` solutions, common
boundary datum `g`). -/
theorem eqOn_closure_of_smooth_dirichlet [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) {Λ : ℝ} (hΛ : 0 < Λ)
    {g w w' : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContDiffOn ℝ ∞ w (closure U)) (hwc : ConvexOn ℝ (closure U) w)
    (hwd : ∀ x ∈ U, (fderiv ℝ (gradient w) x).det = Λ) (hwg : ∀ x ∈ frontier U, w x = g x)
    (hw' : ContDiffOn ℝ ∞ w' (closure U)) (hw'c : ConvexOn ℝ (closure U) w')
    (hw'd : ∀ x ∈ U, (fderiv ℝ (gradient w') x).det = Λ) (hw'g : ∀ x ∈ frontier U, w' x = g x) :
    EqOn w' w (closure U) := by
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  exact eqOn_closure_of_detHessian_eq hUo hUb hUc hΛ (hw.of_le h2) hwc hwd (hw'.of_le h2) hw'c
    hw'd fun x hx => (hw'g x hx).trans (hwg x hx).symm

end MongeAmpere

end
