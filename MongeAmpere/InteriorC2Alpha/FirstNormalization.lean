/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Section.NearUnitDensity.Basic
public import MongeAmpere.Viscosity.Alexandrov.RelativeSubdifferential
public import MongeAmpere.Statements.StrictConvexity.IsSupportingAt
public import MongeAmpere.Statements.InteriorW2p.DetHessianGEFun
public import MongeAmpere.Statements.InteriorW2p.DetHessianLEFun
import MongeAmpere.Convex.ConvexGeometry
import MongeAmpere.Convex.AffineNormalization
import MongeAmpere.Convex.SupportingPlane
import MongeAmpere.Viscosity.Basic
import MongeAmpere.Viscosity.ConstantBounds
import MongeAmpere.Viscosity.VariableDensity
import MongeAmpere.Viscosity.ClassicalSolution
import MongeAmpere.Section.NearUnitDensity.CompactContainment
import MongeAmpere.W2p.SectionLocalization
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Theorem 2, Step 1: constant bounds and the first normalization

Step 1 (`w2p:thm2:step1`) of the proof of Theorem 2 (`w2p:thm:2`), together with the constant bounds
of Step 1 of the proof of Theorem 1(b) (`w2p:thm1b:step1`) that it uses.

* `thm2_nonpos`, `thm2_neg_le`, `thm2_le_neg`: `u ≤ 0` on `closure Ω`, `-M₀ ≤ u` in `Ω` with
  `M₀ = λ₂^{1/n} n²/2` (Lemma 4(a)), and `u(x₀) ≤ -λ₁^{1/n} r²/2` when `B̄_r(x₀) ⊆ Ω`. The last
  bound replaces Lemma 4(b) (`u ≤ -λ₁^{1/n} dist(x, ∂Ω)/(2n)`): both come from Lemma 4A with a
  paraboloid, and only a positive lower bound for `-u` on `Ω_ρ` is needed (the `δ` of the 1990
  Corollary 2(b)).
* `first_normalization`: the first normalization of a compactly contained section
  `S = {x ∈ Ω | u x < u x₀ + p·(x - x₀) + h}` (`p` any supporting slope at `x₀`): with
  `T x = A x + b` normalizing `S` (F. John) and `c = ((det A)² / f(x₀))^{1/n}`, the function
  `ũ = c (u - ℓ - h) ∘ T⁻¹` solves `det D²ũ = f̃ = f ∘ T⁻¹ / f(x₀)` in `T(S)` (Lemma A(b)),
  `(T(S), ũ)` satisfies `(H_ε)` when `|f/f(x₀) - 1| ≤ ε` on `S` (Lemma A(d)), `T x₀` is a minimum
  point with `ũ(T x₀) = -c h`, `‖A⁻¹‖ ≤ diam S / 2` (`w2p:lem:N.d#john-bound`) and `‖A‖ ≤ 4n/r`
  whenever `B_r(x₀) ⊆ S`.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

private theorem nontrivial_of_neZero [NeZero n] : Nontrivial (E n) := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  infer_instance

/-- `u ≤ 0` on `closure Ω` for `u` convex, continuous on `closure Ω` and `0` on `∂Ω`. -/
theorem thm2_nonpos [NeZero n] {Ω : Set (E n)} {u : (E n) → ℝ} (hΩb : Bornology.IsBounded Ω)
    (hc : ContinuousOn u (closure Ω)) (hcv : ConvexOn ℝ Ω u)
    (hfr : ∀ x ∈ frontier Ω, u x = 0) : ∀ x ∈ closure Ω, u x ≤ 0 := by
  have := nontrivial_of_neZero (n := n)
  have hcl := convexOn_closure_of_continuousOn hcv hc
  intro x hx
  exact convexOn_nonpos_of_frontier_nonpos hΩb.isCompact_closure hcl (fun y hy => by
    rw [hfr y (frontier_closure_subset hy)]) x hx

/-- The scaled paraboloid `k/2 |x - x₁|² + a` (`k > 0`): smooth, convex, `det D² = kⁿ`. -/
theorem thm2_paraboloid_facts {k : ℝ} (hk : 0 < k) (x₁ : E n) (a : ℝ) :
    let q := fun x : E n => k / 2 * ‖x - x₁‖ ^ 2 + ⟪(0 : E n), x⟫_ℝ + a
    ContDiff ℝ 2 q ∧ (∀ x, (hessian q x).det = k ^ n) ∧ ConvexOn ℝ univ q := by
  intro q
  have hc : ContDiff ℝ 2 q := contDiff_quadratic _ _ _ _
  refine ⟨hc, fun x => det_hessian_quadratic _ _ _ _ _, ?_⟩
  refine MongeAmpere.convexOn_of_hessian_nonneg isOpen_univ convex_univ hc.contDiffOn
    fun x _ v => ?_
  rw [hessian_quadratic]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left]
  exact mul_nonneg hk.le real_inner_self_nonneg

/-- `(λ^{1/n})ⁿ = λ` for `λ > 0`. -/
theorem thm2_rpow_inv_pow {lam : ℝ} (hlam : 0 < lam) (n : ℕ) [NeZero n] :
    (lam ^ ((n : ℝ)⁻¹)) ^ n = lam :=
  Real.rpow_inv_natCast_pow hlam.le (NeZero.ne n)

/-- Lemma 4(a) (`w2p:lem:4.a`), the lower bound: if `Ω ⊆ Bₙ`, `u = 0` on `∂Ω` and
`det D²u ≤ λ₂` in `Ω`, then `u ≥ -λ₂^{1/n} n²/2` in `Ω` (Lemma 4A with `λ₂^{1/n}(|x|² - n²)/2`). -/
theorem thm2_neg_le [NeZero n] {Ω : Set (E n)} {u : (E n) → ℝ} {lam₂ : ℝ} (hlam₂ : 0 < lam₂)
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hBn : Ω ⊆ ball 0 n) (hc : ContinuousOn u (closure Ω))
    (hfr : ∀ x ∈ frontier Ω, u x = 0) (hLE : DetHessianLE Ω u lam₂) :
    ∀ x ∈ Ω, -(lam₂ ^ ((n : ℝ)⁻¹) * n ^ 2 / 2) ≤ u x := by
  set k := lam₂ ^ ((n : ℝ)⁻¹) with hkdef
  have hk : 0 < k := Real.rpow_pos_of_pos hlam₂ _
  obtain ⟨hq2, hqd, hqc⟩ := thm2_paraboloid_facts (n := n) hk 0 (-(k * n ^ 2 / 2))
  have hcl : closure Ω ⊆ closedBall 0 n := closure_minimal (hBn.trans ball_subset_closedBall)
    isClosed_closedBall
  have key := le_of_detHessianLE_of_det_ge (Lam := lam₂) hlam₂ hΩo
      (isBounded_ball.subset hBn) hc hLE
    hq2.continuous.continuousOn hq2.contDiffOn (hqc.subset (subset_univ _) hΩc)
    (fun x _ => by rw [hqd, thm2_rpow_inv_pow hlam₂]) (fun x hx => by
      have hxn : ‖x‖ ≤ n := mem_closedBall_zero_iff.1 (hcl (frontier_subset_closure hx))
      rw [hfr x hx, sub_zero, inner_zero_left, add_zero]
      have : ‖x‖ ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxn 2
      nlinarith)
  intro x hx
  have h1 := key x hx
  simp only [sub_zero, inner_zero_left, add_zero] at h1
  nlinarith [sq_nonneg ‖x‖]

/-- The upper bound at an interior point (in place of Lemma 4(b), `w2p:lem:4.b`): if
`B̄_r(x₀) ⊆ Ω`, `u ≤ 0` on `B̄_r(x₀)` and `det D²u ≥ λ₁` in `Ω`, then
`u(x₀) ≤ -λ₁^{1/n} r²/2` (Lemma 4A with `λ₁^{1/n}(|x - x₀|² - r²)/2` on `B_r(x₀)`). -/
theorem thm2_le_neg [NeZero n] {Ω : Set (E n)} {u : (E n) → ℝ} {lam₁ r : ℝ} (hlam₁ : 0 < lam₁)
    (hr : 0 < r) {x₀ : E n} (hball : closedBall x₀ r ⊆ Ω) (hc : ContinuousOn u (closedBall x₀ r))
    (hnp : ∀ x ∈ closedBall x₀ r, u x ≤ 0) (hGE : DetHessianGE Ω u lam₁) :
    u x₀ ≤ -(lam₁ ^ ((n : ℝ)⁻¹) * r ^ 2 / 2) := by
  set k := lam₁ ^ ((n : ℝ)⁻¹) with hkdef
  have hk : 0 < k := Real.rpow_pos_of_pos hlam₁ _
  obtain ⟨hq2, hqd, -⟩ := thm2_paraboloid_facts (n := n) hk x₀ (-(k * r ^ 2 / 2))
  have hcl : closure (ball x₀ r) = closedBall x₀ r := closure_ball x₀ hr.ne'
  have key := le_of_detHessianGE_of_le_det (lam := lam₁) hlam₁ isOpen_ball isBounded_ball (hcl ▸ hc)
    (hGE.mono isOpen_ball (ball_subset_closedBall.trans hball)) hq2.continuous.continuousOn
    hq2.contDiffOn (fun x _ => by rw [hqd, thm2_rpow_inv_pow hlam₁]) (fun x hx => by
      rw [frontier_ball x₀ hr.ne', mem_sphere_iff_norm] at hx
      rw [hx, inner_zero_left, add_zero]
      have := hnp x (by rw [mem_closedBall, dist_eq_norm, hx])
      linarith)
  have h1 := key x₀ (mem_ball_self hr)
  simp only [sub_self, norm_zero, inner_zero_left, add_zero] at h1
  linarith

/-- **Theorem 2, Step 1** (`w2p:thm2:step1`): the first normalization. Let `Ω` be open and
convex, `u` continuous on `closure Ω` and convex on `Ω`, a viscosity solution of `det D²u = f`
(`f > 0`) in `Ω`; let `p` be a supporting slope at `x₀ ∈ Ω`, `h > 0`, and
`S = {x ∈ Ω | u x < ⟪p, x⟫ + (u x₀ - ⟪p, x₀⟫ + h)}` bounded with `closure S ⊆ Ω` and
`|f / f(x₀) - 1| ≤ ε ≤ 1/2` on `S`. Then there are an affine bijection `T x = A x + b` and
`c > 0` such that, for `ũ = c (u - ℓ - h) ∘ T⁻¹` (`ℓ` the supporting affine function):
`u = ℓ + h + c⁻¹ ũ ∘ T`, `(T(S), ũ)` satisfies `(H_ε)`, `ũ(T x₀) = -c h` is the minimum of `ũ`
on `closure T(S)`, `ũ` solves `det D²ũ = f ∘ T⁻¹ / f(x₀)` in `T(S)`, `‖A⁻¹‖ ≤ diam S / 2`
and `‖A‖ ≤ 4n/r` whenever `B_r(x₀) ⊆ S`. Graph dependencies: `ext:w2p:F:john`,
`w2p:def:section`, `w2p:lem:A.b`, `w2p:lem:A.d`, `w2p:def:H`, `w2p:lem:N.d#john-bound`. -/
theorem first_normalization (hn : 2 ≤ n) {Ω : Set (E n)} {f u : (E n) → ℝ} {ε : ℝ} (hΩo : IsOpen Ω)
    (hcv : ConvexOn ℝ Ω u) (hf_pos : ∀ x ∈ Ω, 0 < f x)
    (hge : MongeAmpere.DetHessianGEFun Ω u f) (hle : MongeAmpere.DetHessianLEFun Ω u f) (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) {x₀ p : E n} (hx₀ : x₀ ∈ Ω) (hp : IsSupportingAt Ω u x₀ p) {h : ℝ}
    (hh : 0 < h) (hSb : Bornology.IsBounded (sectionOf Ω u p (u x₀ - ⟪p, x₀⟫_ℝ + h)))
    (hScl : closure (sectionOf Ω u p (u x₀ - ⟪p, x₀⟫_ℝ + h)) ⊆ Ω)
    (hfS : ∀ x ∈ sectionOf Ω u p (u x₀ - ⟪p, x₀⟫_ℝ + h), |f x / f x₀ - 1| ≤ ε) :
    ∃ (A : (E n) ≃L[ℝ] (E n)) (b : E n) (c : ℝ) (v : (E n) → ℝ), 0 < c ∧
      (∀ x, u x = u x₀ + ⟪p, x - x₀⟫_ℝ + h + c⁻¹ * v (A x + b)) ∧
      NearUnitSolution ((fun x => A x + b) '' sectionOf Ω u p (u x₀ - ⟪p, x₀⟫_ℝ + h)) v ε ∧
      A x₀ + b ∈ (fun x => A x + b) '' sectionOf Ω u p (u x₀ - ⟪p, x₀⟫_ℝ + h) ∧
      v (A x₀ + b) = -(c * h) ∧
      (∀ y ∈ closure ((fun x => A x + b) '' sectionOf Ω u p (u x₀ - ⟪p, x₀⟫_ℝ + h)),
        v (A x₀ + b) ≤ v y) ∧
      MongeAmpere.DetHessianGEFun ((fun x => A x + b) '' sectionOf Ω u p (u x₀ - ⟪p, x₀⟫_ℝ + h)) v
        (fun X => f (A.symm (X - b)) / f x₀) ∧
      MongeAmpere.DetHessianLEFun ((fun x => A x + b) '' sectionOf Ω u p (u x₀ - ⟪p, x₀⟫_ℝ + h)) v
        (fun X => f (A.symm (X - b)) / f x₀) ∧
      ‖(A.symm : (E n) →L[ℝ] (E n))‖ ≤ Metric.diam (sectionOf Ω u p (u x₀ - ⟪p, x₀⟫_ℝ + h)) / 2 ∧
      ∀ r : ℝ, 0 < r → ball x₀ r ⊆ sectionOf Ω u p (u x₀ - ⟪p, x₀⟫_ℝ + h) →
        ‖(A : (E n) →L[ℝ] (E n))‖ ≤ 4 * n / r := by
  have : NeZero n := ⟨by omega⟩
  set a₀ : ℝ := u x₀ - ⟪p, x₀⟫_ℝ with ha₀
  set S := sectionOf Ω u p (a₀ + h) with hSdef
  set w : (E n) → ℝ := fun x => u x - (⟪p, x⟫_ℝ + a₀) with hw
  have hℓ : ∀ x, ⟪p, x⟫_ℝ + a₀ = u x₀ + ⟪p, x - x₀⟫_ℝ := fun x => by
    simp only [a₀, inner_sub_right]; ring
  have hwc : ConvexOn ℝ Ω w := convexOn_sub_inner_add_const hcv p a₀
  have hwcont : ContinuousOn w Ω :=
    (hcv.continuousOn hΩo).sub ((continuous_const.inner continuous_id).add
      continuous_const).continuousOn
  have hw0 : w x₀ = 0 := by simp only [hw, hℓ, sub_self, inner_zero_right, add_zero]
  have hwnn : ∀ x ∈ Ω, 0 ≤ w x := fun x hx => by
    simp only [hw, hℓ]; linarith [hp x hx]
  have hSo : IsOpen S := isOpen_sectionOf hΩo hcv p (a₀ + h)
  have hmemS : ∀ x, x ∈ S ↔ x ∈ Ω ∧ w x < h := fun x => by
    simp only [hSdef, sectionOf, mem_ofPred_eq, hw]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  have hx₀S : x₀ ∈ S := (hmemS x₀).2 ⟨hx₀, by rw [hw0]; exact hh⟩
  have hSc : Convex ℝ S := by
    have := hwc.convex_lt h
    convert this using 1
    ext x
    exact hmemS x
  have hSΩ : S ⊆ Ω := fun x hx => ((hmemS x).1 hx).1
  have hwfr : ∀ x ∈ frontier S, w x = h := fun x hx => by
    have := eq_of_mem_frontier_sectionOf hΩo hcv hScl hx
    simp only [hw]; linarith
  -- the normalization (F. John)
  obtain ⟨A, b, hdet, hin, hout⟩ := exists_normalization_of_isOpen hSo hSc hSb ⟨x₀, hx₀S⟩
  set T : (E n) → (E n) := fun x => A x + b with hT
  set d : ℝ := (A : (E n) →L[ℝ] (E n)).det
  set c : ℝ := (d ^ 2 / f x₀) ^ ((n : ℝ)⁻¹)
  have hfx₀ : 0 < f x₀ := hf_pos x₀ hx₀
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hcn : c ^ n = d ^ 2 / f x₀ := Real.rpow_inv_natCast_pow (by positivity) (NeZero.ne n)
  set v : (E n) → ℝ :=
    fun X => c * w (A.symm (X - b)) + (⟪(0 : E n), X⟫_ℝ + -(c * h)) with hv
  have hvT : ∀ x, v (T x) = c * (w x - h) := fun x => by
    simp only [hv, hT, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply,
      inner_zero_left]
    ring
  have hfun : (fun X => c ^ n * (d ^ 2)⁻¹ * f (A.symm (X - b))) =
      fun X => f (A.symm (X - b)) / f x₀ := by
    funext X
    rw [hcn]
    field_simp
  have hge' := detHessianGEFun_affine_image (detHessianGEFun_mono hSo hSΩ
    (detHessianGEFun_sub_affine hge p a₀)) A b 0 (-(c * h)) hc
  have hle' := detHessianLEFun_affine_image (detHessianLEFun_mono hSo hSΩ
    (detHessianLEFun_sub_affine hle p a₀)) A b 0 (-(c * h)) hc
  rw [hfun] at hge' hle'
  have hfb : ∀ X ∈ T '' S, 1 - ε ≤ f (A.symm (X - b)) / f x₀ ∧
      f (A.symm (X - b)) / f x₀ ≤ 1 + ε := by
    rintro _ ⟨x, hx, rfl⟩
    have := hfS x hx
    simp only [hT, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
    constructor <;> linarith [(abs_le.1 this).1, (abs_le.1 this).2]
  have hclT : closure (T '' S) = T '' closure S := (affine_image_closure A b S).symm
  refine ⟨A, b, c, v, hc, fun x => ?_, ⟨(affineImageHomeomorph A b).isOpenMap S hSo,
    convex_image_equiv_add_const A b hSc, hin, hout, ?_, ?_, ?_, hε, hε2,
    detHessianGE_of_detHessianGEFun hge' fun X hX => (hfb X hX).1,
    detHessianLE_of_detHessianLEFun hle' fun X hX => (hfb X hX).2⟩, ⟨x₀, hx₀S, rfl⟩, ?_, ?_,
    hge', hle', norm_inverse_le_half_diam hSb A b hin, fun r hr hrS => ?_⟩
  · change u x = u x₀ + ⟪p, x - x₀⟫_ℝ + h + c⁻¹ * v (T x)
    rw [hvT x, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul, ← hℓ]
    simp only [hw]
    ring
  · rw [hclT]
    have hinv : ContinuousOn (fun X => A.symm (X - b)) (T '' closure S) :=
      (A.symm.continuous.comp (continuous_id.sub continuous_const)).continuousOn
    have hmaps : MapsTo (fun X => A.symm (X - b)) (T '' closure S) (closure S) := by
      rintro _ ⟨x, hx, rfl⟩
      simpa [hT] using hx
    refine ContinuousOn.add (continuousOn_const.mul ((hwcont.mono hScl).comp hinv hmaps)) ?_
    exact ((continuous_const.inner continuous_id).add continuous_const).continuousOn
  · exact convexOn_affine_image (hwc.subset hSΩ hSc) A b 0 (-(c * h)) hc
  · rw [← affine_image_frontier]
    rintro _ ⟨x, hx, rfl⟩
    rw [hvT, hwfr x hx, sub_self, mul_zero]
  · change v (T x₀) = _
    rw [hvT, hw0]; ring
  · rw [hclT]
    rintro _ ⟨x, hx, rfl⟩
    change v (T x₀) ≤ v (T x)
    rw [hvT, hvT, hw0]
    have := hwnn x (hScl hx)
    nlinarith
  · refine ContinuousLinearMap.opNorm_le_of_shell (c := (2 : ℝ)) hr (by positivity)
      (by norm_num) fun y hy1 hy => ?_
    have hy' : x₀ + y ∈ S := hrS (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hy)
    have h1 := mem_ball_zero_iff.1 (hout ⟨_, hy', rfl⟩)
    have h2 := mem_ball_zero_iff.1 (hout ⟨_, hx₀S, rfl⟩)
    have heq : (A : (E n) →L[ℝ] (E n)) y = (A (x₀ + y) + b) - (A x₀ + b) := by
      simp only [ContinuousLinearEquiv.coe_coe, map_add]; abel
    rw [heq]
    refine (norm_sub_le _ _).trans ?_
    rw [Real.norm_two] at hy1
    have : 2 * (n : ℝ) ≤ 4 * n / r * ‖y‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [div_le_iff₀ two_pos] at hy1
      nlinarith
    change ‖T (x₀ + y)‖ + ‖T x₀‖ ≤ _
    linarith

end MongeAmpere

end
