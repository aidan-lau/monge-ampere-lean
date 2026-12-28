/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Smooth.Domain.NormalConvexDefiningFunction
public import MongeAmpere.Basic.Hessian
import MongeAmpere.Viscosity.ClassicalSolution
import MongeAmpere.Dirichlet.Smooth.Domain.SmoothRamp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# A globally uniformly convex defining function

`exists_uniformlyConvex_definingFunction`: a smooth uniformly convex domain `U` has a defining
function `ρ` that is `C^∞` with `D²ρ ≥ c > 0` on a whole open neighbourhood `O` of `closure U`.
Construction: `ψ₁ = L (e^{A r} - 1)` is uniformly convex near `∂U`, the flat paraboloid
`ψ₂ = ε |x|² + const` is uniformly convex everywhere, and `ρ = ψ₂ + smoothRamp (ψ₁ - ψ₂ + const)` is
a smooth convex maximum equal to `ψ₁` near `∂U` and to `ψ₂` deep inside `U`.
-/

public section

namespace MongeAmpere

open Set Filter Topology Metric
open scoped InnerProductSpace ContDiff

variable {n : ℕ}

/-- `D²(u + φ)(x) = D²u(x) + D²φ(x)` for `u`, `φ` `C²` at `x`. -/
theorem hessian_add_of_contDiffAt {u φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (hφ : ContDiffAt ℝ 2 φ x) :
    hessian (fun z => u z + φ z) x = hessian u x + hessian φ x := by
  have h1 : gradient (fun z => u z + φ z) =ᶠ[𝓝 x] fun y => gradient u y + gradient φ y := by
    filter_upwards [eventually_differentiableAt hu, eventually_differentiableAt hφ] with y h1 h2
    change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (u + φ) y) = _
    rw [(h1.hasFDerivAt.add h2.hasFDerivAt).fderiv, map_add]
    rfl
  rw [hessian_def, h1.fderiv_eq]
  exact ((differentiableAt_gradient hu).hasFDerivAt.add
    (differentiableAt_gradient hφ).hasFDerivAt).fderiv

private theorem hasDerivAt_expRamp (L A u : ℝ) :
    HasDerivAt (fun u => L * (Real.exp (A * u) - 1)) (L * A * Real.exp (A * u)) u := by
  have := (((hasDerivAt_id' u).const_mul A).exp.sub_const 1).const_mul L
  convert this using 1
  ring

private theorem deriv_expRamp (L A : ℝ) :
    deriv (fun u => L * (Real.exp (A * u) - 1)) = fun u => L * A * Real.exp (A * u) :=
  funext fun u => (hasDerivAt_expRamp L A u).deriv

private theorem deriv_deriv_expRamp (L A u : ℝ) :
    deriv (deriv (fun u => L * (Real.exp (A * u) - 1))) u = L * A * (A * Real.exp (A * u)) := by
  rw [deriv_expRamp]
  have := ((hasDerivAt_id' u).const_mul A).exp.const_mul (L * A)
  rw [this.deriv]
  ring

private theorem contDiff_expRamp (L A : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun u : ℝ => L * (Real.exp (A * u) - 1)) :=
  by fun_prop

/-- **Uniformly convex defining function.** A smooth uniformly convex domain `U` has a
defining function `ρ`, `C^∞` on an open `O ⊇ closure U`, with `U = {ρ < 0} ∩ O`, `ρ = 0` and
`∇ρ ≠ 0` on `∂U`, and `D²ρ ≥ c > 0` on all of `O`. Construction: the smooth maximum
`ψ₂ + smoothRamp (ψ₁ - ψ₂ + const)` of `ψ₁ = L (e^{A r} - 1)` (uniformly convex near `∂U`) and a
flat paraboloid `ψ₂`. -/
theorem exists_uniformlyConvex_definingFunction {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : MongeAmpere.IsSmoothUniformlyConvexDomain U) :
    ∃ (O : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ),
      0 < c ∧ IsOpen O ∧ closure U ⊆ O ∧ ContDiffOn ℝ ∞ ρ O ∧ U = {x ∈ O | ρ x < 0} ∧
      (∀ x ∈ frontier U, ρ x = 0) ∧ (∀ x ∈ frontier U, gradient ρ x ≠ 0) ∧
      ∀ x ∈ O, ∀ v : EuclideanSpace ℝ (Fin n),
        c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient ρ) x v, v⟫_ℝ := by
  have hcomp : IsCompact (frontier U) := IsSmoothUniformlyConvexDomain.isCompact_frontier hU
  have hUo : IsOpen U := hU.1
  have hUb : Bornology.IsBounded U := hU.2.2.1
  obtain ⟨O, r, hO, hUO, hr, hUr, -, hzero, A₀, c, δ, hc, hδ, hδO, hgr, hpos⟩ :=
    exists_definingFunction_posDef_near_frontier hU
  set A : ℝ := max A₀ 1 with hAdef
  have hA : 0 < A := lt_max_of_lt_right one_pos
  have hposA : ∀ x ∈ thickening δ (frontier U), ∀ v : EuclideanSpace ℝ (Fin n),
      c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient r) x v, v⟫_ℝ + A * ⟪gradient r x, v⟫_ℝ ^ 2 := by
    intro x hx v
    have h1 := hpos x hx v
    have h2 : A₀ * ⟪gradient r x, v⟫_ℝ ^ 2 ≤ A * ⟪gradient r x, v⟫_ℝ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    linarith
  have hrc : ContinuousOn r O := hr.continuousOn
  set N := thickening (δ / 2) (frontier U) with hN
  have hNδ : N ⊆ thickening δ (frontier U) := thickening_mono (by linarith) _
  have hNO : N ⊆ O := hNδ.trans hδO
  have hfN : frontier U ⊆ N := self_subset_thickening (by linarith) _
  set O' := U ∪ N with hO'
  have hO'o : IsOpen O' := hUo.union isOpen_thickening
  have hO'O : O' ⊆ O := union_subset (subset_closure.trans hUO) hNO
  have hclO' : closure U ⊆ O' := by
    intro x hx
    rw [closure_eq_self_union_frontier] at hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr (hfN hx)
  set K₁ := closure U \ N with hK₁
  have hK₁c : IsCompact K₁ :=
    (IsSmoothUniformlyConvexDomain.isCompact_closure hU).diff isOpen_thickening
  have hK₁U : K₁ ⊆ U := by
    rintro x ⟨hx, hxN⟩
    rw [closure_eq_self_union_frontier] at hx
    rcases hx with hx | hx
    · exact hx
    · exact absurd (hfN hx) hxN
  have hrU : ∀ x ∈ U, r x < 0 := fun x hx => by rw [hUr] at hx; exact hx.2
  obtain ⟨μ, hμ, hrμ⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ x ∈ K₁, r x ≤ -μ := by
    rcases K₁.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    obtain ⟨x₀, hx₀, hmax⟩ :=
      hK₁c.exists_isMaxOn hne (hrc.mono (hK₁U.trans (subset_closure.trans hUO)))
    exact ⟨-r x₀, by linarith [hrU x₀ (hK₁U hx₀)], fun x hx => by
      have := isMaxOn_iff.mp hmax x hx; linarith⟩
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℝ, ∀ x ∈ N, -m₀ ≤ r x := by
    have hcc : IsCompact (cthickening (δ / 2) (frontier U)) := hcomp.cthickening
    have hsub : cthickening (δ / 2) (frontier U) ⊆ O :=
      (cthickening_subset_thickening' hδ (by linarith) _).trans hδO
    obtain ⟨M, hM⟩ := hcc.exists_bound_of_continuousOn (hrc.mono hsub)
    refine ⟨M, fun x hx => ?_⟩
    have := hM x (thickening_subset_cthickening _ _ hx)
    rw [Real.norm_eq_abs] at this
    linarith [neg_abs_le (r x)]
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ x ∈ O', ‖x‖ ≤ R := by
    have hb : Bornology.IsBounded O' :=
      hUb.union (hcomp.cthickening.isBounded.subset (thickening_subset_cthickening _ _))
    exact isBounded_iff_forall_norm_le.1 hb
  -- constants
  set γ : ℝ := 1 - Real.exp (-(A * μ)) with hγ
  have hγpos : 0 < γ := by
    have : Real.exp (-(A * μ)) < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos hA hμ))
    linarith
  set L : ℝ := 2 / γ + 1 with hL
  have hLpos : 0 < L := by positivity
  have hLγ : 2 ≤ L * γ := by
    rw [hL, add_mul, div_mul_cancel₀ _ hγpos.ne']; linarith
  set ε : ℝ := 1 / (2 * (R ^ 2 + 1)) with hε
  have hεpos : 0 < ε := by positivity
  have hεR : ∀ x ∈ O', ε * ‖x‖ ^ 2 ≤ 1 / 2 := by
    intro x hx
    have h1 : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg x) (hR x hx) 2
    have h2 : ε * R ^ 2 ≤ 1 / 2 := by
      rw [hε, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith
  set κ : ℝ := smoothRamp 1 with hκ
  set G : ℝ → ℝ := fun u => L * (Real.exp (A * u) - 1) with hG
  have hGc : ∀ {m : WithTop ℕ∞}, ContDiff ℝ m G := contDiff_expRamp L A
  set ψ₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun z => G (r z) with hψ₁
  set q : EuclideanSpace ℝ (Fin n) → ℝ := fun x =>
    (2 * ε) / 2 * ‖x - 0‖ ^ 2 + ⟪(0 : EuclideanSpace ℝ (Fin n)), x⟫_ℝ + (-2) with hq
  set ψ₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun x =>
    (2 * ε) / 2 * ‖x - 0‖ ^ 2 + ⟪(0 : EuclideanSpace ℝ (Fin n)), x⟫_ℝ + ((1 - κ) - 2) with hψ₂
  set φ : EuclideanSpace ℝ (Fin n) → ℝ := fun z => ψ₁ z - q z with hφ
  set ρ : EuclideanSpace ℝ (Fin n) → ℝ := fun z => ψ₂ z + smoothRamp (φ z) with hρ
  have hqv : ∀ x, q x = ε * ‖x‖ ^ 2 - 2 := fun x => by
    simp only [hq, sub_zero, inner_zero_left]; ring
  have hψ₂v : ∀ x, ψ₂ x = q x + (1 - κ) := fun x => by simp only [hq, hψ₂]; ring
  have hρv : ∀ x, ρ x = q x + (1 - κ) + smoothRamp (ψ₁ x - q x) := fun x => by
    simp only [hρ, hφ, hψ₂v]
  -- elementary facts about `ψ₁`
  have hψ₁neg : ∀ x, r x < 0 → ψ₁ x < 0 := fun x hx => by
    have : Real.exp (A * r x) < 1 := Real.exp_lt_one_iff.2 (mul_neg_of_pos_of_neg hA hx)
    simp only [hψ₁, hG]; nlinarith
  have hψ₁nn : ∀ x, 0 ≤ r x → 0 ≤ ψ₁ x := fun x hx => by
    have : 1 ≤ Real.exp (A * r x) := Real.one_le_exp (mul_nonneg hA.le hx)
    simp only [hψ₁, hG]; nlinarith
  -- the three regimes
  have hone : ∀ x, 1 ≤ ψ₁ x - q x → ρ x = ψ₁ x := fun x hx => by
    rw [hρv, smoothRamp_of_one_le hx]; ring
  have hge : ∀ x, ψ₁ x ≤ ρ x := fun x => by
    rw [hρv]; linarith [sub_le_smoothRamp (ψ₁ x - q x)]
  have hnear : ∀ x ∈ O', -1 / 2 ≤ ψ₁ x → 1 ≤ ψ₁ x - q x := fun x hx h => by
    rw [hqv]; linarith [hεR x hx]
  have hle1 : ∀ x ∈ O', ψ₁ x - q x ≤ 1 → ρ x ≤ -1 / 2 := fun x hx h => by
    have h2 : smoothRamp (ψ₁ x - q x) ≤ κ := monotone_smoothRamp h
    rw [hρv]
    linarith [hεR x hx, hqv x]
  have hdeep : ∀ x ∈ K₁, ψ₁ x - q x ≤ 0 := fun x hx => by
    have h1 : Real.exp (A * r x) ≤ Real.exp (-(A * μ)) :=
      Real.exp_le_exp.2 (by nlinarith [hrμ x hx])
    have h2 : ψ₁ x ≤ -2 := by
      simp only [hψ₁, hG]
      nlinarith
    rw [hqv]
    nlinarith [sq_nonneg ‖x‖]
  have h2le : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hdG : deriv G = fun u => L * A * Real.exp (A * u) := deriv_expRamp L A
  have hddG : ∀ u, deriv (deriv G) u = L * A * (A * Real.exp (A * u)) := deriv_deriv_expRamp L A
  have hψ₁ca : ∀ x ∈ O, ContDiffAt ℝ ∞ ψ₁ x := fun x hx =>
    hGc.contDiffAt.comp x (hr.contDiffAt (hO.mem_nhds hx))
  have hqc : ∀ {m : WithTop ℕ∞}, ContDiff ℝ m q := contDiff_quadratic _ _ _ _
  have hψ₂c : ∀ {m : WithTop ℕ∞}, ContDiff ℝ m ψ₂ := contDiff_quadratic _ _ _ _
  have hρca : ∀ x ∈ O, ContDiffAt ℝ ∞ ρ x := fun x hx =>
    hψ₂c.contDiffAt.add
      (contDiff_smoothRamp.contDiffAt.comp x ((hψ₁ca x hx).sub hqc.contDiffAt))
  have hψ0 : ∀ x ∈ frontier U, ψ₁ x = 0 := fun x hx => by
    simp only [hψ₁, hG, hzero x hx, mul_zero, Real.exp_zero, sub_self]
  have hinnq : ∀ x v, ⟪fderiv ℝ (gradient q) x v, v⟫_ℝ = 2 * ε * ‖v‖ ^ 2 := fun x v => by
    have : fderiv ℝ (gradient q) x = (2 * ε) • ContinuousLinearMap.id ℝ _ :=
      hessian_quadratic _ _ _ _ x
    rw [this, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  have hinnψ₂ : ∀ x v, ⟪fderiv ℝ (gradient ψ₂) x v, v⟫_ℝ = 2 * ε * ‖v‖ ^ 2 := fun x v => by
    have : fderiv ℝ (gradient ψ₂) x = (2 * ε) • ContinuousLinearMap.id ℝ _ :=
      hessian_quadratic _ _ _ _ x
    rw [this, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  refine ⟨O', ρ, min (2 * ε) (L * A * Real.exp (-(A * m₀)) * c),
    lt_min (by positivity) (by positivity), hO'o, hclO',
    fun x hx => (hρca x (hO'O hx)).contDiffWithinAt, ?_, ?_, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      refine ⟨Or.inl hx, ?_⟩
      by_cases h1 : 1 ≤ ψ₁ x - q x
      · rw [hone x h1]; exact hψ₁neg x (hrU x hx)
      · linarith [hle1 x (Or.inl hx) (not_le.1 h1).le]
    · rintro ⟨hxO', hρx⟩
      by_contra hxU
      have hr0 : 0 ≤ r x := by
        by_contra hneg
        exact hxU (by rw [hUr]; exact ⟨hO'O hxO', not_le.1 hneg⟩)
      linarith [hge x, hψ₁nn x hr0]
  · intro x hx
    rw [hone x (hnear x (hclO' (frontier_subset_closure hx)) (by rw [hψ0 x hx]; norm_num)),
      hψ0 x hx]
  · intro x hx
    have hxO' : x ∈ O' := hclO' (frontier_subset_closure hx)
    have hxO : x ∈ O := hO'O hxO'
    have hev : ρ =ᶠ[𝓝 x] ψ₁ := by
      have hc1 : ∀ᶠ y in 𝓝 x, -1 / 2 < ψ₁ y :=
        (hψ₁ca x hxO).continuousAt.eventually (lt_mem_nhds (by rw [hψ0 x hx]; norm_num))
      filter_upwards [hc1, hO'o.mem_nhds hxO'] with y hy hyO'
      exact hone y (hnear y hyO' hy.le)
    have hgx : gradient ρ x = gradient ψ₁ x := by simp only [gradient, hev.fderiv_eq]
    have hgψ : gradient ψ₁ x = deriv G (r x) • gradient r x :=
      gradient_comp_real ((hGc (m := 1)).differentiable one_ne_zero _)
        ((hr.contDiffAt (hO.mem_nhds hxO)).differentiableAt (by simp))
    rw [hgx, hgψ, hdG, hzero x hx]
    refine smul_ne_zero (by simp only [mul_zero, Real.exp_zero, mul_one]; positivity) ?_
    have := hgr x (self_subset_thickening hδ _ hx)
    intro h0
    rw [h0, norm_zero] at this
    linarith
  · intro x hx v
    have hxO := hO'O hx
    have hr2 : ContDiffAt ℝ 2 r x := (hr.contDiffAt (hO.mem_nhds hxO)).of_le h2le
    have hψ₁2 : ContDiffAt ℝ 2 ψ₁ x := hGc.contDiffAt.comp x hr2
    have hφ2 : ContDiffAt ℝ 2 φ x := hψ₁2.sub hqc.contDiffAt
    have hsφ2 : ContDiffAt ℝ 2 (fun z => smoothRamp (φ z)) x :=
      (contDiff_smoothRamp.of_le h2le).contDiffAt.comp x hφ2
    have hHρ : fderiv ℝ (gradient ρ) x = fderiv ℝ (gradient ψ₂) x +
        fderiv ℝ (gradient (fun z => smoothRamp (φ z))) x :=
      hessian_add_of_contDiffAt hψ₂c.contDiffAt hsφ2
    have h3 := inner_hessian_comp_real (contDiff_smoothRamp.of_le h2le) hφ2 v
    have h4 : fderiv ℝ (gradient φ) x = fderiv ℝ (gradient ψ₁) x - fderiv ℝ (gradient q) x :=
      hessian_sub hψ₁2 hqc.contDiffAt
    have h6 := inner_hessian_comp_real hGc hr2 v
    rw [hHρ, add_apply, inner_add_left, hinnψ₂, h3, h4, sub_apply, inner_sub_left, h6, hinnq,
      hddG, deriv_smoothRamp, hdG]
    beta_reduce
    set s := Real.smoothTransition (φ x) with hs
    set s' := deriv Real.smoothTransition (φ x) with hs'
    have hs'0 : 0 ≤ s' := Real.smoothTransition.monotone.deriv_nonneg
    have hs0 : 0 ≤ s := Real.smoothTransition.nonneg _
    have hs1 : s ≤ 1 := Real.smoothTransition.le_one _
    set c' := min (2 * ε) (L * A * Real.exp (-(A * m₀)) * c) with hc'
    have hc'1 : c' ≤ 2 * ε := min_le_left _ _
    have hc'2 : c' ≤ L * A * Real.exp (-(A * m₀)) * c := min_le_right _ _
    have hV : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
    have hg2 := mul_nonneg hs'0 (sq_nonneg ⟪gradient φ x, v⟫_ℝ)
    have k2 : c' * ‖v‖ ^ 2 ≤ 2 * ε * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hc'1 hV
    by_cases hxK : x ∈ K₁
    · have : s = 0 := Real.smoothTransition.zero_of_nonpos (hdeep x hxK)
      rw [this]
      nlinarith
    · have hxN : x ∈ N := by
        rcases hx with hxU | hxN
        · by_contra hxN
          exact hxK ⟨subset_closure hxU, hxN⟩
        · exact hxN
      have hP := hposA x (hNδ hxN) v
      have he : Real.exp (-(A * m₀)) ≤ Real.exp (A * r x) :=
        Real.exp_le_exp.2 (by nlinarith [hm₀ x hxN])
      have hLA : 0 < L * A := mul_pos hLpos hA
      have k1 : c' * ‖v‖ ^ 2 ≤ L * A * Real.exp (A * r x) * ⟪fderiv ℝ (gradient r) x v, v⟫_ℝ +
          L * A * (A * Real.exp (A * r x)) * ⟪gradient r x, v⟫_ℝ ^ 2 := by
        calc c' * ‖v‖ ^ 2 ≤ L * A * Real.exp (-(A * m₀)) * c * ‖v‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hc'2 hV
          _ ≤ L * A * Real.exp (A * r x) * (c * ‖v‖ ^ 2) := by
              rw [mul_assoc (L * A * Real.exp (-(A * m₀)))]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hLA.le)
                (mul_nonneg hc.le hV)
          _ ≤ L * A * Real.exp (A * r x) * (⟪fderiv ℝ (gradient r) x v, v⟫_ℝ +
                A * ⟪gradient r x, v⟫_ℝ ^ 2) :=
              mul_le_mul_of_nonneg_left hP (mul_pos hLA (Real.exp_pos _)).le
          _ = _ := by ring
      nlinarith [mul_le_mul_of_nonneg_left k1 hs0, mul_le_mul_of_nonneg_left k2 (sub_nonneg.2 hs1)]

end MongeAmpere

end
