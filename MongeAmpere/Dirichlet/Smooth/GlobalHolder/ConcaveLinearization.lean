/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.EvansKrylov.Linearization
import MongeAmpere.Viscosity.VariableDensity
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Linearization of a concave equation with a right-hand side

Step E1a of the global `C^{2,α}` estimate along the continuity path.

`exists_coeff_linearized_rhs`: the analogue of
`exists_coeff_linearized` for `F (D²v) = h(x)`. With `a` the supergradient of `F` at `D²v(x)`:
`h(y) - h(x) ≤ tr (a (D²v(y) - D²v(x)))` on `U`, and `D²h(x)[e, e] ≤ tr (a D²(∂_ee v)(x))` for every
direction `e`. Proof: `y ↦ tr (a D²v(y)) - h(y)` has a local minimum at `x`.
-/

public section

namespace MongeAmpere

open Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

variable {n : ℕ} {lam Lam : ℝ}
  {F : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → ℝ}

/-- **E1a** (linearization of `F (D²v) = h`). -/
theorem exists_coeff_linearized_rhs (hlam : 0 ≤ lam) (hLam : 0 ≤ Lam)
    (hconc : ConcaveOn ℝ {A | IsSelfAdjoint A} F)
    (hell : ∀ A P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n), IsSelfAdjoint A →
      P.IsPositive → lam * ‖P‖ ≤ F (A + P) - F A ∧ F (A + P) - F A ≤ Lam * ‖P‖)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {v h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiffOn ℝ 4 v U) (hh : ContDiffOn ℝ 2 h U) (hF : ∀ y ∈ U, F (hessian v y) = h y)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    ∃ a, EllipticCoeff lam Lam a ∧
      (∀ y ∈ U, h y - h x ≤ traceComp a (hessian v y - hessian v x)) ∧
      ∀ e, ⟪hessian h x e, e⟫ ≤ traceComp a (hessian (fun y => ⟪hessian v y e, e⟫) x) := by
  have hv2 : ContDiffOn ℝ 2 v U := hv.of_le (by norm_num)
  have hsa : ∀ y ∈ U, IsSelfAdjoint (hessian v y) := fun y hy =>
    isSelfAdjoint_hessian (hv2.contDiffAt (hU.mem_nhds hy))
  obtain ⟨a, ha, hsup⟩ := exists_supergradient hlam hLam hconc hell (hsa x hx)
  have hpart1 : ∀ y ∈ U, h y - h x ≤ traceComp a (hessian v y - hessian v x) := fun y hy => by
    have := hsup _ (hsa y hy)
    rw [hF y hy, hF x hx] at this
    linarith
  refine ⟨a, ha, hpart1, fun e => ?_⟩
  set b := EuclideanSpace.basisFun (Fin n) ℝ with hb
  set c : Fin n → EuclideanSpace ℝ (Fin n) := fun k => star a (b k) with hc
  have hd2 : ∀ p q : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 2 (ddir p (ddir q v)) U :=
    fun p q => contDiffOn_ddir hU (contDiffOn_ddir hU hv (m := 3) (by norm_num) q) (by norm_num) p
  have hd1 : ∀ p q r : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 (ddir r (ddir p (ddir q v))) U :=
    fun p q r => contDiffOn_ddir hU (hd2 p q) (by norm_num) r
  have hdiff1 : ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiffOn ℝ 1 g U → ∀ y ∈ U,
      DifferentiableAt ℝ g y := fun hg y hy =>
    (hg.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
  have hdiff2 : ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiffOn ℝ 2 g U → ∀ y ∈ U,
      DifferentiableAt ℝ g y := fun hg y hy =>
    (hg.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
  set ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => ∑ k, ddir (b k) (ddir (c k) v) y with hψ
  have hψU : ∀ y ∈ U, ψ y = traceComp a (hessian v y) := fun y hy => by
    rw [traceComp_eq_sum_inner_star]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_hessian_eq_ddir hU hv2 hy]
  have hψc : ContDiffOn ℝ 2 ψ U := ContDiffOn.sum fun k _ => hd2 (b k) (c k)
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun y => ψ y - h y with hg
  have hgc : ContDiffOn ℝ 2 g U := hψc.sub hh
  have hgmin : IsLocalMin g x := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have := hpart1 y hy
    rw [traceComp_sub_right, ← hψU y hy, ← hψU x hx] at this
    simp only [hg]
    linarith
  have hnonneg := inner_hessian_nonneg_of_isLocalMin (hgc.contDiffAt (hU.mem_nhds hx)) hgmin e
  rw [inner_hessian_eq_ddir hU hgc hx] at hnonneg
  -- `∂_e ∂_e g = ∂_e ∂_e ψ - ∂_e ∂_e h` at `x`
  have hψ1 : ContDiffOn ℝ 1 (ddir e ψ) U := contDiffOn_ddir hU hψc (by norm_num) e
  have hh1 : ContDiffOn ℝ 1 (ddir e h) U := contDiffOn_ddir hU hh (by norm_num) e
  have hg1 : EqOn (ddir e g) (fun y => ddir e ψ y - ddir e h y) U := fun y hy => by
    simp only [ddir, hg]
    rw [fderiv_fun_sub (hdiff2 hψc y hy) (hdiff2 hh y hy)]
    rfl
  have hg2 : ddir e (ddir e g) x = ddir e (ddir e ψ) x - ddir e (ddir e h) x := by
    rw [eqOn_ddir hU hg1 e hx]
    change fderiv ℝ (fun y => ddir e ψ y - ddir e h y) x e = _
    rw [fderiv_fun_sub (hdiff1 hψ1 x hx) (hdiff1 hh1 x hx)]
    rfl
  rw [hg2] at hnonneg
  have hhx : ⟪hessian h x e, e⟫ = ddir e (ddir e h) x := inner_hessian_eq_ddir hU hh hx e e
  rw [hhx]
  -- the rest as in S3
  have hstep1 : EqOn (ddir e ψ) (fun y => ∑ k, ddir e (ddir (b k) (ddir (c k) v)) y) U :=
    fun y hy => ddir_sum Finset.univ (fun k _ => hdiff2 (hd2 (b k) (c k)) y hy) e
  have hstep2 : ddir e (ddir e ψ) x = ∑ k, ddir e (ddir e (ddir (b k) (ddir (c k) v))) x := by
    rw [eqOn_ddir hU hstep1 e hx]
    exact ddir_sum Finset.univ (fun k _ => hdiff1 (hd1 (b k) (c k) e) x hx) e
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun y => ⟪hessian v y e, e⟫ with hw
  have hwU : EqOn w (ddir e (ddir e v)) U := fun y hy => inner_hessian_eq_ddir hU hv2 hy e e
  have hwc : ContDiffOn ℝ 2 w U := (hd2 e e).congr hwU
  have htr : traceComp a (hessian w x) =
      ∑ k, ddir (b k) (ddir (c k) (ddir e (ddir e v))) x := by
    rw [traceComp_eq_sum_inner_star]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_hessian_eq_ddir hU hwc hx]
    exact eqOn_ddir hU (eqOn_ddir hU hwU (c k)) (b k) hx
  rw [htr]
  rw [hstep2] at hnonneg
  have hsw : ∑ k, ddir e (ddir e (ddir (b k) (ddir (c k) v))) x =
      ∑ k, ddir (b k) (ddir (c k) (ddir e (ddir e v))) x :=
    Finset.sum_congr rfl fun k _ => eqOn_ddir4_swap hU hv e e (b k) (c k) hx
  linarith

end MongeAmpere

end
