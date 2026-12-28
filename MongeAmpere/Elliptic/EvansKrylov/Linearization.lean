/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.EvansKrylov.Supergradient
public import MongeAmpere.Elliptic.EvansKrylov.DirectionalDerivative
public import MongeAmpere.Basic.Hessian
import MongeAmpere.Viscosity.VariableDensity
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Evans–Krylov: the linearized inequalities

Two consequences of the supergradient `exists_supergradient`.

* Pucci bounds: for a concave elliptic `F` and self-adjoint `X`, `M⁻(X) ≤ F X - F 0 ≤ M⁺(X)` in
  the pointwise form `PucciSuper` / `PucciSub`; a classical solution of `F (D²v) = 0` is therefore
  in the class `S(lam, Lam, -F 0)`.
* Linearization: if `v ∈ C⁴(U)` solves `F (D²v) = 0` in the open set `U` and `x ∈ U`, then the
  supergradient `a` of `F` at `D²v(x)` satisfies `tr (a (D²v(y) - D²v(x))) ≥ 0` for all `y ∈ U`, and
  `tr (a D²(∂_ee v)(x)) ≥ 0` for every direction `e`, i.e. every pure second derivative
  `∂_ee v = ⟪D²v · e, e⟫` is a classical subsolution, with one coefficient `a(x)` for all `e`.
  Proof: `ψ(y) = tr (a D²v(y))` has a local minimum at `x`, so `∂_ee ψ(x) ≥ 0`, and
  `∂_ee ψ = tr (a D²(∂_ee v))` by commuting fourth derivatives (`eqOn_ddir4_swap`).
-/

@[expose] public section

namespace MongeAmpere

open Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

variable {n : ℕ}

theorem traceComp_sub_right (a H K : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    traceComp a (H - K) = traceComp a H - traceComp a K := by
  rw [sub_eq_add_neg, traceComp_add_right, traceComp_neg_right, ← sub_eq_add_neg]

/-- `tr (a K) = Σₖ ⟪K bₖ, a† bₖ⟫` in the standard basis. -/
theorem traceComp_eq_sum_inner_star
    (a K : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    traceComp a K = ∑ k, ⟪K (EuclideanSpace.basisFun (Fin n) ℝ k),
      star a (EuclideanSpace.basisFun (Fin n) ℝ k)⟫ := by
  rw [traceComp_eq_sum_inner a K (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    real_inner_comm]

section Concave

variable {lam Lam : ℝ} {F : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → ℝ}

/-- **Pucci bound**, subsolution half: `M⁺(X) ≥ F X - F 0`. -/
theorem pucciSub_of_concave (hlam : 0 ≤ lam) (hLam : 0 ≤ Lam)
    (hconc : ConcaveOn ℝ {A | IsSelfAdjoint A} F)
    (hell : ∀ A P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n), IsSelfAdjoint A →
      P.IsPositive → lam * ‖P‖ ≤ F (A + P) - F A ∧ F (A + P) - F A ≤ Lam * ‖P‖)
    {X : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hX : IsSelfAdjoint X) :
    PucciSub lam Lam X (F X - F 0) := by
  obtain ⟨a, ha, hsup⟩ := exists_supergradient hlam hLam hconc hell (IsSelfAdjoint.zero _)
  refine ⟨a, ha, ?_⟩
  have := hsup X hX
  rw [sub_zero] at this
  linarith

/-- **Pucci bound**, supersolution half: `M⁻(X) ≤ F X - F 0`. -/
theorem pucciSuper_of_concave (hlam : 0 ≤ lam) (hLam : 0 ≤ Lam)
    (hconc : ConcaveOn ℝ {A | IsSelfAdjoint A} F)
    (hell : ∀ A P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n), IsSelfAdjoint A →
      P.IsPositive → lam * ‖P‖ ≤ F (A + P) - F A ∧ F (A + P) - F A ≤ Lam * ‖P‖)
    {X : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hX : IsSelfAdjoint X) :
    PucciSuper lam Lam X (F X - F 0) := by
  obtain ⟨a, ha, hsup⟩ := exists_supergradient hlam hLam hconc hell hX
  refine ⟨a, ha, ?_⟩
  have := hsup 0 (IsSelfAdjoint.zero _)
  rw [zero_sub, traceComp_neg_right] at this
  linarith

/-- For `g ∈ C²(U)` and `y ∈ U`: `⟪D²g(y) p, q⟫ = ∂_p ∂_q g (y)`. -/
theorem inner_hessian_eq_ddir {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiffOn ℝ 2 g U) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ U) (p q : EuclideanSpace ℝ (Fin n)) :
    ⟪hessian g y p, q⟫ = ddir p (ddir q g) y := by
  rw [hessian_inner, ddir_ddir_eq (differentiableAt_fderiv (hg.contDiffAt (hU.mem_nhds hy)))]

/-- **Linearization of a concave equation**: with `a` the supergradient of `F` at
`D²v(x)`, `tr (a (D²v(y) - D²v(x))) ≥ 0` on `U` and `tr (a D²(∂_ee v)(x)) ≥ 0` for every `e`. -/
theorem exists_coeff_linearized (hlam : 0 ≤ lam) (hLam : 0 ≤ Lam)
    (hconc : ConcaveOn ℝ {A | IsSelfAdjoint A} F)
    (hell : ∀ A P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n), IsSelfAdjoint A →
      P.IsPositive → lam * ‖P‖ ≤ F (A + P) - F A ∧ F (A + P) - F A ≤ Lam * ‖P‖)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiffOn ℝ 4 v U) (hF : ∀ y ∈ U, F (hessian v y) = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    ∃ a, EllipticCoeff lam Lam a ∧
      (∀ y ∈ U, 0 ≤ traceComp a (hessian v y - hessian v x)) ∧
      ∀ e, 0 ≤ traceComp a (hessian (fun y => ⟪hessian v y e, e⟫) x) := by
  have hv2 : ContDiffOn ℝ 2 v U := hv.of_le (by norm_num)
  have hsa : ∀ y ∈ U, IsSelfAdjoint (hessian v y) := fun y hy =>
    isSelfAdjoint_hessian (hv2.contDiffAt (hU.mem_nhds hy))
  obtain ⟨a, ha, hsup⟩ := exists_supergradient hlam hLam hconc hell (hsa x hx)
  have hpart1 : ∀ y ∈ U, 0 ≤ traceComp a (hessian v y - hessian v x) := fun y hy => by
    have := hsup _ (hsa y hy)
    rw [hF y hy, hF x hx] at this
    linarith
  refine ⟨a, ha, hpart1, fun e => ?_⟩
  set b := EuclideanSpace.basisFun (Fin n) ℝ with hb
  set c : Fin n → EuclideanSpace ℝ (Fin n) := fun k => star a (b k) with hc
  -- regularity of iterated directional derivatives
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
  -- `ψ y = tr (a D²v(y))` written with directional derivatives
  set ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => ∑ k, ddir (b k) (ddir (c k) v) y with hψ
  have hψU : ∀ y ∈ U, ψ y = traceComp a (hessian v y) := fun y hy => by
    rw [traceComp_eq_sum_inner_star]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_hessian_eq_ddir hU hv2 hy]
  have hψc : ContDiffOn ℝ 2 ψ U := ContDiffOn.sum fun k _ => hd2 (b k) (c k)
  have hψmin : IsLocalMin ψ x := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have := hpart1 y hy
    rw [traceComp_sub_right, ← hψU y hy, ← hψU x hx] at this
    linarith
  have hnonneg := inner_hessian_nonneg_of_isLocalMin (hψc.contDiffAt (hU.mem_nhds hx)) hψmin e
  rw [inner_hessian_eq_ddir hU hψc hx] at hnonneg
  -- `∂_e ∂_e ψ (x) = Σₖ ∂_e ∂_e ∂_{bₖ} ∂_{cₖ} v (x)`
  have hstep1 : EqOn (ddir e ψ) (fun y => ∑ k, ddir e (ddir (b k) (ddir (c k) v)) y) U :=
    fun y hy => ddir_sum Finset.univ (fun k _ => hdiff2 (hd2 (b k) (c k)) y hy) e
  have hstep2 : ddir e (ddir e ψ) x = ∑ k, ddir e (ddir e (ddir (b k) (ddir (c k) v))) x := by
    rw [eqOn_ddir hU hstep1 e hx]
    exact ddir_sum Finset.univ (fun k _ => hdiff1 (hd1 (b k) (c k) e) x hx) e
  -- the pure second derivative `w = ∂_e ∂_e v` on `U`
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
  refine hnonneg.trans_eq (Finset.sum_congr rfl fun k _ => ?_)
  exact eqOn_ddir4_swap hU hv e e (b k) (c k) hx

end Concave

end MongeAmpere

end
