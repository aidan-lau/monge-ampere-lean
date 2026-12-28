/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Basic.Hessian
public import Mathlib.Analysis.Convex.Function
import MongeAmpere.Viscosity.VariableDensity
import MongeAmpere.Convex.ClosureConvexEnvelope
import MongeAmpere.Viscosity.ClassicalSolution
import MongeAmpere.Convex.ConvexGeometry
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Comparison and gradient tools for the `C¹` estimate of (F7)

* `le_of_det_hessian_lt_of_frontier_le`: strict classical comparison for `det D²` with a
  variable right-hand side (the lower barrier of the `C⁰` estimate; `w` need not be convex).
* `pow_le_det_of_inner_ge`: `D²φ ≥ a` implies `det D²φ ≥ aⁿ`.
* `norm_gradient_le_of_barriers`: two barriers touching `w` at a regular boundary point bound
  `|∇w|` there (no tangential/normal decomposition needed).
* `exists_frontier_norm_gradient_ge`: the gradient of a convex function is largest on the
  boundary.
-/

public section

namespace MongeAmpere

open Set Filter Topology
open scoped InnerProductSpace ContDiff

variable {n : ℕ}

/-- **Strict classical comparison.** Let `U` be bounded and open, `φ, w` continuous on
`closure U` and `C²` in `U`, `D²φ ≥ 0` in `U` and `det D²w < det D²φ` in `U`. If `φ ≤ w` on
`∂U`, then `φ ≤ w` on `closure U`. (`w` need not be convex.) -/
theorem le_of_det_hessian_lt_of_frontier_le {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) {φ w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContinuousOn φ (closure U)) (hφ2 : ContDiffOn ℝ 2 φ U)
    (hφpsd : ∀ x ∈ U, ∀ v, 0 ≤ ⟪fderiv ℝ (gradient φ) x v, v⟫_ℝ)
    (hw : ContinuousOn w (closure U)) (hw2 : ContDiffOn ℝ 2 w U)
    (hdet : ∀ x ∈ U, (fderiv ℝ (gradient w) x).det < (fderiv ℝ (gradient φ) x).det)
    (hbd : ∀ x ∈ frontier U, φ x ≤ w x) : ∀ x ∈ closure U, φ x ≤ w x := by
  intro x hx
  have hK : IsCompact (closure U) := hUb.isCompact_closure
  obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ (hφ.sub hw)
  have hx₀f : x₀ ∈ frontier U := by
    by_contra hnf
    have hx₀U : x₀ ∈ U := by
      rw [closure_eq_self_union_frontier] at hx₀
      exact hx₀.resolve_right hnf
    have hloc : IsLocalMax (φ - w) x₀ :=
      hmax.isLocalMax (mem_of_superset (hUo.mem_nhds hx₀U) subset_closure)
    have hφx := hφ2.contDiffAt (hUo.mem_nhds hx₀U)
    have hwx := hw2.contDiffAt (hUo.mem_nhds hx₀U)
    have hle := inner_hessian_le_of_isLocalMax hφx hwx hloc
    have := det_le_det_of_inner_le (hessian_inner_symm hwx) (hessian_inner_symm hφx)
      (hφpsd x₀ hx₀U) hle
    exact absurd this (not_le.2 (hdet x₀ hx₀U))
  have h1 := isMaxOn_iff.mp hmax x hx
  have h0 := hbd x₀ hx₀f
  simp only [Pi.sub_apply] at h1
  linarith

/-- A symmetric endomorphism with `⟪A v, v⟫ ≥ a |v|²`, `a ≥ 0`, has `det A ≥ a ^ n`. -/
theorem pow_le_det_of_inner_ge {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA : ∀ v w, ⟪A v, w⟫_ℝ = ⟪v, A w⟫_ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ v, a * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ) : a ^ n ≤ A.det := by
  have key := det_le_det_of_inner_le (B := a • ContinuousLinearMap.id ℝ _) hA
    (fun v w => by
      simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
        real_inner_smul_right])
    (fun v => by
      simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      positivity)
    (fun v => by
      simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      exact h v)
  rwa [det_smul_euclidean, ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id,
    mul_one] at key

/-! ### Boundary gradient from two barriers -/

theorem fderiv_nonneg_of_eventually_le {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {x e : EuclideanSpace ℝ (Fin n)} (hh : DifferentiableAt ℝ h x)
    (hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), h x ≤ h (x + s • e)) : 0 ≤ fderiv ℝ h x e := by
  have hT := (hh.hasFDerivAt.hasLineDerivAt e).tendsto_slope_zero_right
  refine ge_of_tendsto hT ?_
  filter_upwards [hev, self_mem_nhdsWithin] with s hs hs0
  exact smul_nonneg (inv_nonneg.2 (le_of_lt hs0)) (sub_nonneg.2 hs)

theorem eventually_neg_of_fderiv_neg {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x e : EuclideanSpace ℝ (Fin n)} (hρ : DifferentiableAt ℝ ρ x) (h0 : ρ x = 0)
    (hneg : fderiv ℝ ρ x e < 0) : ∀ᶠ s in 𝓝[>] (0 : ℝ), ρ (x + s • e) < 0 := by
  have hT := (hρ.hasFDerivAt.hasLineDerivAt e).tendsto_slope_zero_right
  filter_upwards [hT.eventually (gt_mem_nhds hneg), self_mem_nhdsWithin] with s hs hs0
  rw [h0, sub_zero, smul_eq_mul] at hs
  by_contra hc
  push Not at hc
  have := mul_nonneg (inv_nonneg.2 (le_of_lt (mem_Ioi.1 hs0))) hc
  linarith

theorem eventually_add_smul_mem {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ O) (e : EuclideanSpace ℝ (Fin n)) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), x + s • e ∈ O := by
  have hc : Tendsto (fun s : ℝ => x + s • e) (𝓝 0) (𝓝 x) := by
    have : Continuous fun s : ℝ => x + s • e := by fun_prop
    simpa using this.tendsto 0
  exact (hc.eventually (hO.mem_nhds hx)).filter_mono nhdsWithin_le_nhds

theorem fderiv_eq_inner_gradient (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x u : EuclideanSpace ℝ (Fin n)) : fderiv ℝ f x u = ⟪gradient f x, u⟫_ℝ := by
  rw [gradient, InnerProductSpace.toDual_symm_apply]

/-- If `h` attains its minimum over the sublevel set `{ρ < 0} ∩ O` at a point `x` of the
regular level set `{ρ = 0}`, then `Dh(x) e ≥ 0` for every `e` with `⟪∇ρ(x), e⟫ ≤ 0`. -/
theorem fderiv_nonneg_of_min_on_sublevel {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O)
    {ρ h : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hxO : x ∈ O)
    (hρ0 : ρ x = 0) (hρd : DifferentiableAt ℝ ρ x) (hν : gradient ρ x ≠ 0)
    (hh : DifferentiableAt ℝ h x) (hmin : ∀ y ∈ O, ρ y < 0 → h x ≤ h y)
    {e : EuclideanSpace ℝ (Fin n)} (he : ⟪gradient ρ x, e⟫_ℝ ≤ 0) : 0 ≤ fderiv ℝ h x e := by
  have key : ∀ t : ℝ, 0 < t → 0 ≤ fderiv ℝ h x (e - t • gradient ρ x) := by
    intro t ht
    refine fderiv_nonneg_of_eventually_le hh ?_
    have hneg : fderiv ℝ ρ x (e - t • gradient ρ x) < 0 := by
      rw [fderiv_eq_inner_gradient, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq]
      have : 0 < ‖gradient ρ x‖ ^ 2 := by have := norm_pos_iff.2 hν; positivity
      nlinarith
    filter_upwards [eventually_neg_of_fderiv_neg hρd hρ0 hneg,
      eventually_add_smul_mem hO hxO (e - t • gradient ρ x)] with s hs hsO
    exact hmin _ hsO hs
  have hT : Tendsto (fun t : ℝ => fderiv ℝ h x (e - t • gradient ρ x)) (𝓝[>] 0)
      (𝓝 (fderiv ℝ h x e)) := by
    have hc : Continuous fun t : ℝ => fderiv ℝ h x (e - t • gradient ρ x) := by fun_prop
    have := hc.tendsto 0
    simp only [zero_smul, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hT (eventually_nhdsWithin_of_forall fun t ht => key t ht)

/-- **Boundary gradient bound from barriers.** Let `x` be a point of the regular level set
`{ρ = 0}` (`∇ρ(x) ≠ 0`) and `β ≤ w ≤ β'` on `{ρ < 0} ∩ O` with equality at `x`. Then
`|∇w(x)| ≤ max |∇β(x)| |∇β'(x)|`. -/
theorem norm_gradient_le_of_barriers {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O)
    {ρ w β β' : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hxO : x ∈ O)
    (hρ0 : ρ x = 0) (hρd : DifferentiableAt ℝ ρ x) (hν : gradient ρ x ≠ 0)
    (hw : DifferentiableAt ℝ w x) (hβ : DifferentiableAt ℝ β x)
    (hβ' : DifferentiableAt ℝ β' x) (hlow : ∀ y ∈ O, ρ y < 0 → β y ≤ w y)
    (hup : ∀ y ∈ O, ρ y < 0 → w y ≤ β' y) (hx1 : β x = w x) (hx2 : w x = β' x) :
    ‖gradient w x‖ ≤ max ‖gradient β x‖ ‖gradient β' x‖ := by
  have h1 : ∀ e, ⟪gradient ρ x, e⟫_ℝ ≤ 0 → ⟪gradient β x, e⟫_ℝ ≤ ⟪gradient w x, e⟫_ℝ := by
    intro e he
    have := fderiv_nonneg_of_min_on_sublevel hO hxO hρ0 hρd hν (h := fun y => w y - β y)
      (hw.sub hβ) (fun y hy hρy => by linarith [hlow y hy hρy]) he
    have hd : fderiv ℝ (fun y => w y - β y) x = fderiv ℝ w x - fderiv ℝ β x :=
      (hw.hasFDerivAt.sub hβ.hasFDerivAt).fderiv
    rw [hd] at this
    have := this.trans_eq (sub_apply _ _ e)
    rw [fderiv_eq_inner_gradient, fderiv_eq_inner_gradient] at this
    linarith
  have h2 : ∀ e, ⟪gradient ρ x, e⟫_ℝ ≤ 0 → ⟪gradient w x, e⟫_ℝ ≤ ⟪gradient β' x, e⟫_ℝ := by
    intro e he
    have := fderiv_nonneg_of_min_on_sublevel hO hxO hρ0 hρd hν (h := fun y => β' y - w y)
      (hβ'.sub hw) (fun y hy hρy => by linarith [hup y hy hρy]) he
    have hd : fderiv ℝ (fun y => β' y - w y) x = fderiv ℝ β' x - fderiv ℝ w x :=
      (hβ'.hasFDerivAt.sub hw.hasFDerivAt).fderiv
    rw [hd] at this
    have := this.trans_eq (sub_apply _ _ e)
    rw [fderiv_eq_inner_gradient, fderiv_eq_inner_gradient] at this
    linarith
  set a := gradient w x
  have hdiv : ∀ M : ℝ, 0 ≤ M → ‖a‖ ^ 2 ≤ M * ‖a‖ → ‖a‖ ≤ M := by
    intro M hM h
    rcases (norm_nonneg a).eq_or_lt with h0 | h0
    · rw [← h0]; exact hM
    · nlinarith
  by_cases hs : ⟪gradient ρ x, a⟫_ℝ ≤ 0
  · have := h2 a hs
    rw [real_inner_self_eq_norm_sq] at this
    have hb := real_inner_le_norm (gradient β' x) a
    exact (hdiv _ (norm_nonneg _) (by linarith)).trans (le_max_right _ _)
  · have := h1 (-a) (by rw [inner_neg_right]; linarith)
    rw [inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq] at this
    have hb := real_inner_le_norm (gradient β x) a
    exact (hdiv _ (norm_nonneg _) (by linarith)).trans (le_max_left _ _)

/-! ### Interior gradient of a convex function -/

/-- **Interior gradient bound.** For a function convex on a compact convex set `K` (in `ℝⁿ`,
`n ≥ 1`) and differentiable at `x ∈ K` and on `∂K`, some boundary point `y` has `|∇w(x)| ≤ |∇w(y)|`.
-/
theorem exists_frontier_norm_gradient_ge [NeZero n] {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ConvexOn ℝ K w)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) (hwx : DifferentiableAt ℝ w x)
    (hwf : ∀ y ∈ frontier K, DifferentiableAt ℝ w y) :
    ∃ y ∈ frontier K, ‖gradient w x‖ ≤ ‖gradient w y‖ := by
  by_cases h0 : gradient w x = 0
  · obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
    obtain ⟨t, -, hy⟩ := exists_nonneg_add_smul_mem_frontier hK hx hv
    exact ⟨_, hy, by rw [h0, norm_zero]; exact norm_nonneg _⟩
  obtain ⟨t, ht, hy⟩ := exists_nonneg_add_smul_mem_frontier hK hx h0
  refine ⟨_, hy, ?_⟩
  set a := gradient w x
  set y := x + t • a
  have hyK : y ∈ K := hK.isClosed.frontier_subset hy
  have hsx := isSupportingAt_gradient_of_convexOn hw hx hwx y hyK
  have hsy := isSupportingAt_gradient_of_convexOn hw hyK (hwf y hy) x hx
  have hyx : y - x = t • a := by simp [y]
  have hxy : x - y = -(t • a) := by rw [← hyx, neg_sub]
  rw [hyx, real_inner_smul_right, real_inner_self_eq_norm_sq] at hsx
  rw [hxy, inner_neg_right, real_inner_smul_right] at hsy
  rcases ht.eq_or_lt with ht0 | ht0
  · have : y = x := by simp [y, ← ht0]
    rw [this]
  · have h3 : ‖a‖ ^ 2 ≤ ⟪gradient w y, a⟫_ℝ := by
      by_contra hc
      push Not at hc
      nlinarith
    have hb := real_inner_le_norm (gradient w y) a
    rcases (norm_nonneg a).eq_or_lt with h4 | h4
    · rw [← h4]; exact norm_nonneg _
    · nlinarith

end MongeAmpere

end
