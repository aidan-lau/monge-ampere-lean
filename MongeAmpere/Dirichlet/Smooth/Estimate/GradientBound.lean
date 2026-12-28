/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorW2p.IsSmoothUniformlyConvexDomain
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.Module.Determinant
import MongeAmpere.Dirichlet.Smooth.Domain.ConvexDefiningFunction
import MongeAmpere.Dirichlet.Smooth.Estimate.Comparison
import MongeAmpere.Dirichlet.Smooth.Estimate.ConcaveBarrier
import MongeAmpere.Viscosity.ClassicalSolution
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The `C¹` a priori estimate of the continuity method for (F7)

`exists_C1_bound`: a uniform bound for `|w| + |∇w|` on `closure U` over all convex `w` with
boundary values `g` and `det D²w ≤ Λ₂` in `U`. The lower barrier `g + K ρ` (strict
comparison, `le_of_det_hessian_lt_of_frontier_le`) and the concave upper barrier `g - K ρ`
(`le_of_concaveOn_of_frontier_le`) give the `C⁰` bound and, touching `w` on `∂U`, the boundary
gradient bound (`norm_gradient_le_of_barriers`); convexity carries it inside
(`exists_frontier_norm_gradient_ge`).
-/

public section

namespace MongeAmpere

open Set Filter Topology Metric
open scoped InnerProductSpace ContDiff

variable {n : ℕ}

/-- **`C¹` a priori bound.** For a smooth uniformly convex domain `U`, smooth
boundary datum `g` and an upper bound `Λ₂` for the Monge–Ampère measure, there is `C` such that
every convex `w`, continuous on `closure U`, `C²` in `U`, differentiable at the points of `∂U`,
with `det D²w ≤ Λ₂` in `U` and `w = g` on `∂U`, satisfies `|w| + |∇w| ≤ C` on `closure U`.
Barriers: `g + K ρ ≤ w ≤ g - K ρ` (`ρ` from `exists_uniformlyConvex_definingFunction`). -/
theorem exists_C1_bound [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : MongeAmpere.IsSmoothUniformlyConvexDomain U) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ ∞ g) (Λ₂ : ℝ) :
    ∃ C : ℝ, ∀ w : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn w (closure U) →
      ContDiffOn ℝ 2 w U → ConvexOn ℝ (closure U) w →
      (∀ x ∈ U, (fderiv ℝ (gradient w) x).det ≤ Λ₂) → (∀ x ∈ frontier U, w x = g x) →
      (∀ x ∈ frontier U, DifferentiableAt ℝ w x) →
      ∀ x ∈ closure U, |w x| + ‖gradient w x‖ ≤ C := by
  have hUo : IsOpen U := hU.1
  have hUb : Bornology.IsBounded U := hU.2.2.1
  have hUc : Convex ℝ U := hU.2.2.2.1
  have hKc : IsCompact (closure U) := hUb.isCompact_closure
  have hfc : IsCompact (frontier U) := hKc.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  obtain ⟨O, ρ, c, hc, hO, hUO, hρ, hUρ, hρ0, hρg, hρH⟩ :=
    exists_uniformlyConvex_definingFunction hU
  obtain ⟨η, hη, hηO⟩ := hKc.exists_cthickening_subset_open hO hUO
  set S := thickening η (closure U) with hS
  have hSo : IsOpen S := isOpen_thickening
  have hSc : Convex ℝ S := hUc.closure.thickening η
  have hSO : S ⊆ O := (thickening_subset_cthickening _ _).trans hηO
  have hUS : closure U ⊆ S := self_subset_thickening hη _
  have h2le : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hgat : ∀ x, ContDiffAt ℝ ∞ g x := fun x => hg.contDiffAt
  have hρat : ∀ x ∈ O, ContDiffAt ℝ ∞ ρ x := fun x hx => hρ.contDiffAt (hO.mem_nhds hx)
  -- bound on `D²g`
  obtain ⟨Mg, hMg⟩ : ∃ Mg, ∀ x ∈ cthickening η (closure U),
      ‖fderiv ℝ (gradient g) x‖ ≤ Mg :=
    hKc.cthickening.exists_bound_of_continuousOn fun x _ =>
      (continuousAt_gradient_and_fderiv_gradient_of_contDiffAt (hgat x)).2.continuousWithinAt
  have hgH : ∀ x ∈ S, ∀ v, -Mg * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient g) x v, v⟫_ℝ := by
    intro x hx v
    have h1 := abs_real_inner_le_norm (fderiv ℝ (gradient g) x v) v
    have h2 : ‖fderiv ℝ (gradient g) x v‖ ≤ Mg * ‖v‖ :=
      ((fderiv ℝ (gradient g) x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hMg x (thickening_subset_cthickening _ _ hx))
          (norm_nonneg _))
    have h3 := neg_abs_le ⟪fderiv ℝ (gradient g) x v, v⟫_ℝ
    nlinarith [norm_nonneg v]
  have hMg0 : 0 ≤ Mg := by
    obtain ⟨x₀, hx₀⟩ := hU.2.1
    exact (norm_nonneg _).trans (hMg x₀ (self_subset_cthickening _ (subset_closure hx₀)))
  set a : ℝ := max 1 (Λ₂ + 1) with ha
  have ha1 : 1 ≤ a := le_max_left _ _
  have haΛ : Λ₂ < a ^ n :=
    (lt_of_lt_of_le (by linarith) (le_max_right 1 (Λ₂ + 1))).trans_le
      (le_self_pow₀ ha1 (NeZero.ne n))
  set K : ℝ := (Mg + a) / c with hK
  have hKc' : K * c = Mg + a := by rw [hK, div_mul_cancel₀ _ hc.ne']
  have hK0 : 0 ≤ K := div_nonneg (by linarith) hc.le
  -- Hessian of `s g + t ρ`
  have hlin : ∀ s t : ℝ, ∀ x ∈ O, ∀ v,
      ⟪fderiv ℝ (gradient (fun y => s * g y + t * ρ y)) x v, v⟫_ℝ =
        s * ⟪fderiv ℝ (gradient g) x v, v⟫_ℝ + t * ⟪fderiv ℝ (gradient ρ) x v, v⟫_ℝ := by
    intro s t x hx v
    have hg2 : ContDiffAt ℝ 2 g x := (hgat x).of_le h2le
    have hρ2 : ContDiffAt ℝ 2 ρ x := (hρat x hx).of_le h2le
    have e1 : (fun y => s * g y) = fun y => s * g y + 0 := by simp
    have e2 : (fun y => t * ρ y) = fun y => t * ρ y + 0 := by simp
    have h1 : fderiv ℝ (gradient (fun y => s * g y + t * ρ y)) x =
        fderiv ℝ (gradient (fun y => s * g y)) x + fderiv ℝ (gradient (fun y => t * ρ y)) x :=
      hessian_add_of_contDiffAt (contDiffAt_const.mul hg2) (contDiffAt_const.mul hρ2)
    have h2 : fderiv ℝ (gradient (fun y => s * g y)) x = s • fderiv ℝ (gradient g) x := by
      rw [e1]; exact hessian_const_mul_add hg2 s 0
    have h3 : fderiv ℝ (gradient (fun y => t * ρ y)) x = t • fderiv ℝ (gradient ρ) x := by
      rw [e2]; exact hessian_const_mul_add hρ2 t 0
    rw [h1, h2, h3, add_apply, smul_apply, smul_apply, inner_add_left, real_inner_smul_left,
      real_inner_smul_left]
  have hlinC : ∀ s t : ℝ, ContDiffOn ℝ ∞ (fun y => s * g y + t * ρ y) O := fun s t =>
    (contDiffOn_const.mul hg.contDiffOn).add (contDiffOn_const.mul hρ)
  set β : EuclideanSpace ℝ (Fin n) → ℝ := fun y => 1 * g y + K * ρ y with hβ
  set ν : EuclideanSpace ℝ (Fin n) → ℝ := fun y => (-1) * g y + K * ρ y with hν
  set β' : EuclideanSpace ℝ (Fin n) → ℝ := fun y => -ν y with hβ'
  have hβH : ∀ x ∈ S, ∀ v, a * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient β) x v, v⟫_ℝ := by
    intro x hx v
    rw [hlin 1 K x (hSO hx) v]
    have := hρH x (hSO hx) v
    have h1 : K * (c * ‖v‖ ^ 2) ≤ K * ⟪fderiv ℝ (gradient ρ) x v, v⟫_ℝ :=
      mul_le_mul_of_nonneg_left this hK0
    nlinarith [hgH x hx v]
  have hνH : ∀ x ∈ S, ∀ v, 0 ≤ ⟪fderiv ℝ (gradient ν) x v, v⟫_ℝ := by
    intro x hx v
    rw [hlin (-1) K x (hSO hx) v]
    have := hρH x (hSO hx) v
    have h1 : K * (c * ‖v‖ ^ 2) ≤ K * ⟪fderiv ℝ (gradient ρ) x v, v⟫_ℝ :=
      mul_le_mul_of_nonneg_left this hK0
    have h2 := hgH x hx v
    have h3 : -⟪fderiv ℝ (gradient g) x v, v⟫_ℝ ≥ -Mg * ‖v‖ ^ 2 := by
      have h4 := abs_real_inner_le_norm (fderiv ℝ (gradient g) x v) v
      have h5 : ‖fderiv ℝ (gradient g) x v‖ ≤ Mg * ‖v‖ :=
        ((fderiv ℝ (gradient g) x).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hMg x (thickening_subset_cthickening _ _ hx))
            (norm_nonneg _))
      have h6 := le_abs_self ⟪fderiv ℝ (gradient g) x v, v⟫_ℝ
      nlinarith [norm_nonneg v]
    nlinarith [sq_nonneg ‖v‖]
  have hβC : ContDiffOn ℝ ∞ β O := hlinC 1 K
  have hνC : ContDiffOn ℝ ∞ ν O := hlinC (-1) K
  have hβ'C : ContDiffOn ℝ ∞ β' O := hνC.neg
  have hβf : ∀ x ∈ frontier U, β x = g x := fun x hx => by simp [hβ, hρ0 x hx]
  have hβ'f : ∀ x ∈ frontier U, β' x = g x := fun x hx => by simp [hβ', hν, hρ0 x hx]
  have hνconv : ConvexOn ℝ (closure U) ν :=
    (convexOn_of_hessian_nonneg hSo hSc ((hνC.mono hSO).of_le h2le) hνH).subset hUS
      hUc.closure
  have hβ'conc : ConcaveOn ℝ (closure U) β' := hνconv.neg
  -- bounds for the barriers
  obtain ⟨B₁, hB₁⟩ := hKc.exists_bound_of_continuousOn (hβC.continuousOn.mono hUO)
  obtain ⟨B₂, hB₂⟩ := hKc.exists_bound_of_continuousOn (hβ'C.continuousOn.mono hUO)
  have hfO : frontier U ⊆ O := frontier_subset_closure.trans hUO
  obtain ⟨G₁, hG₁⟩ := hfc.exists_bound_of_continuousOn (f := gradient β) fun x hx =>
    (continuousAt_gradient_and_fderiv_gradient_of_contDiffAt
      (hβC.contDiffAt (hO.mem_nhds (hfO hx)))).1.continuousWithinAt
  obtain ⟨G₂, hG₂⟩ := hfc.exists_bound_of_continuousOn (f := gradient β') fun x hx =>
    (continuousAt_gradient_and_fderiv_gradient_of_contDiffAt
      (hβ'C.contDiffAt (hO.mem_nhds (hfO hx)))).1.continuousWithinAt
  refine ⟨B₁ + B₂ + (G₁ + G₂), fun w hwc hw2 hwconv hwdet hwg hwd x hx => ?_⟩
  -- lower barrier
  have hlow : ∀ y ∈ closure U, β y ≤ w y := by
    refine le_of_det_hessian_lt_of_frontier_le hUo hUb (hβC.continuousOn.mono hUO)
      ((hβC.mono (subset_closure.trans hUO)).of_le h2le)
      (fun y hy v => le_trans (by positivity) (hβH y (hUS (subset_closure hy)) v)) hwc hw2
      (fun y hy => ?_) (fun y hy => by rw [hβf y hy, hwg y hy])
    have hβ2 : ContDiffAt ℝ 2 β y :=
      (hβC.contDiffAt (hO.mem_nhds (hUO (subset_closure hy)))).of_le h2le
    exact (hwdet y hy).trans_lt (haΛ.trans_le (pow_le_det_of_inner_ge
      (hessian_inner_symm hβ2) (by linarith) (hβH y (hUS (subset_closure hy)))))
  -- upper barrier
  have hup : ∀ y ∈ closure U, w y ≤ β' y :=
    le_of_concaveOn_of_frontier_le hUb hwconv hβ'conc fun y hy => by rw [hβ'f y hy, hwg y hy]
  have hdiff : ∀ y ∈ closure U, DifferentiableAt ℝ w y := by
    intro y hy
    rw [closure_eq_self_union_frontier] at hy
    rcases hy with hy | hy
    · exact (hw2.contDiffAt (hUo.mem_nhds hy)).differentiableAt (by norm_num)
    · exact hwd y hy
  -- `C⁰` bound
  have h0 : |w x| ≤ B₁ + B₂ := by
    have h1 := hB₁ x hx
    have h2 := hB₂ x hx
    rw [Real.norm_eq_abs] at h1 h2
    have := hlow x hx
    have := hup x hx
    rw [abs_le]
    constructor <;> linarith [abs_le.1 h1, abs_le.1 h2, abs_nonneg (β x), abs_nonneg (β' x),
      neg_abs_le (β x), le_abs_self (β' x)]
  -- gradient bound on the boundary
  have hbd : ∀ y ∈ frontier U, ‖gradient w y‖ ≤ G₁ + G₂ := by
    intro y hy
    have hyO := hfO hy
    have hρd : DifferentiableAt ℝ ρ y := (hρat y hyO).differentiableAt (by simp)
    have hmemU : ∀ z ∈ O, ρ z < 0 → z ∈ closure U := fun z hz hρz =>
      subset_closure (by rw [hUρ]; exact ⟨hz, hρz⟩)
    have := norm_gradient_le_of_barriers hO hyO (hρ0 y hy) hρd (hρg y hy) (hwd y hy)
      ((hβC.contDiffAt (hO.mem_nhds hyO)).differentiableAt (by simp))
      ((hβ'C.contDiffAt (hO.mem_nhds hyO)).differentiableAt (by simp))
      (fun z hz hρz => hlow z (hmemU z hz hρz)) (fun z hz hρz => hup z (hmemU z hz hρz))
      (by rw [hβf y hy, hwg y hy]) (by rw [hβ'f y hy, hwg y hy])
    have h1 := hG₁ y hy
    have h2 := hG₂ y hy
    exact this.trans (max_le (by linarith [norm_nonneg (gradient β' y)])
      (by linarith [norm_nonneg (gradient β y)]))
  -- interior gradient bound
  obtain ⟨y, hy, hxy⟩ := exists_frontier_norm_gradient_ge hKc hwconv hx (hdiff x hx)
    fun y hy => hdiff y (frontier_subset_closure (frontier_closure_subset hy))
  have hyf : y ∈ frontier U := frontier_closure_subset hy
  linarith [hbd y hyf]

end MongeAmpere

end
