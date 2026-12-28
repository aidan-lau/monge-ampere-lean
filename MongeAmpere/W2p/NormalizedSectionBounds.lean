/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.W2p.OpeningToSobolev
public import MongeAmpere.W2p.SectionLocalization
public import MongeAmpere.W2p.Sobolev.AffineWeakDerivative
public import MongeAmpere.Viscosity.ConstantBounds
public import MongeAmpere.Section.NearUnitDensity.CompactContainment
import MongeAmpere.Convex.SupportingPlane
import MongeAmpere.Convex.AffineNormalization
import MongeAmpere.Viscosity.Basic
import MongeAmpere.Viscosity.VariableDensity

/-!
# Theorem 1(b), Step 2: a normalized section with quantitative bounds

Step 2 of the proof of Theorem 1(b) (`w2p:thm1b:step2`), together with the bounds on the normalizing
map used in Step 3 (`w2p:thm1b:step3`).

Let `x₀ ∈ Ω` with `B_d(x₀) ⊆ Ω`, `p` a supporting slope of `u` at `x₀`, and `h₁ > 0` such that the
section `{x ∈ closure Ω | u ≤ ℓ + h₁}` (`ℓ(x) = u(x₀) + p · (x - x₀)`) has diameter `≤ η < d`
(this is where Corollary 2(b) of the 1990 paper enters, in `W2p/ContinuousDensityAssembly.lean`),
and assume `|f - f(x₀)| ≤ ε₀ f(x₀)` on `B̄_η(x₀)`. Then `S = {x ∈ Ω | u < ℓ + h₁}` satisfies
`B_{r₁}(x₀) ⊆ S ⊆ B̄_η(x₀)` (`r₁ = min {d/2, h₁ d/(4M₀)}`, from the gradient bound (F1) and
`-M₀ ≤ u ≤ 0`), and with F. John's normalization `T x = A x + b` of `S` and
`c = (det A² / f(x₀))^{1/n}`, `ũ = c (u - ℓ - h₁) ∘ T⁻¹` satisfies `(H_{ε₀})` on `T(S)` (Lemma A(b),
(d)), `T x₀` is the minimum point of `ũ`, `‖A‖ ≤ 2n/r₁`, `‖A⁻¹‖ ≤ η` (Lemma N(d), John bound),
`c⁻¹ ≤ λ₂^{1/n} ‖A⁻¹‖²` and `|det A|⁻¹ ≤ ‖A⁻¹‖ⁿ`.

The source takes `ℓ = ℓ_{x₀}` the tangent plane; any supporting affine function works here.

## Main results

* `abs_det_le_norm_pow`: `|det L| ≤ ‖L‖ⁿ`.
* `opNorm_le_of_forall_norm_lt`: a linear map sending `B_r` into `B̄_R` has norm `≤ R/r`.
* `exists_normalized_section_of_diam`: the normalized section.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- `|det L| ≤ ‖L‖ⁿ` (volume comparison of `L(B₁)` with `B̄_{‖L‖}`). -/
theorem abs_det_le_norm_pow (L : (E n) →L[ℝ] (E n)) : |L.det| ≤ ‖L‖ ^ n := by
  have hsub : L '' ball 0 1 ⊆ closedBall 0 ‖L‖ := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_closedBall_zero_iff]
    rw [mem_ball_zero_iff] at hy
    calc ‖L y‖ ≤ ‖L‖ * ‖y‖ := L.le_opNorm y
      _ ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left hy.le (norm_nonneg _)
      _ = ‖L‖ := mul_one _
  have h := measure_mono (μ := (volume : Measure (E n))) hsub
  rw [Measure.addHaar_image_continuousLinearMap, Measure.addHaar_closedBall _ _ (norm_nonneg _),
    finrank_euclideanSpace_fin] at h
  have h' := (ENNReal.mul_le_mul_iff_left (measure_ball_pos volume (0 : E n) one_pos).ne'
    measure_ball_lt_top.ne).1 h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h'

/-- `det A⁻¹ = (det A)⁻¹`. -/
theorem det_symm_eq_inv (A : (E n) ≃L[ℝ] (E n)) :
    (A.symm : (E n) →L[ℝ] (E n)).det = ((A : (E n) →L[ℝ] (E n)).det)⁻¹ :=
  LinearEquiv.det_coe_symm A.toLinearEquiv

/-- `|det A|⁻¹ ≤ ‖A⁻¹‖ⁿ`, as a bound on the Jacobian factor of the affine change of variables. -/
theorem affineJac_le (A : (E n) ≃L[ℝ] (E n)) :
    affineJac A ≤ ENNReal.ofReal (‖(A.symm : (E n) →L[ℝ] (E n))‖ ^ n) := by
  refine ENNReal.ofReal_le_ofReal ?_
  have h := abs_det_le_norm_pow (A.symm : (E n) →L[ℝ] (E n))
  rw [det_symm_eq_inv] at h
  exact h

/-- A linear map sending `B_r` into `B̄_R` has operator norm at most `R/r`. -/
theorem opNorm_le_of_forall_norm_lt (L : (E n) →L[ℝ] (E n)) {r R : ℝ} (hr : 0 < r)
    (hR : 0 ≤ R) (h : ∀ y : E n, ‖y‖ < r → ‖L y‖ ≤ R) : ‖L‖ ≤ R / r := by
  refine L.opNorm_le_bound (by positivity) fun y => ?_
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  by_contra hlt
  push Not at hlt
  have hLy : 0 < ‖L y‖ := lt_of_le_of_lt (by positivity) hlt
  -- choose `t < r` with `t ‖L y‖ > R ‖y‖`
  have h1 : R * ‖y‖ / ‖L y‖ < r := by
    rw [div_lt_iff₀ hLy]
    have := hlt
    rw [div_mul_eq_mul_div, div_lt_iff₀ hr] at this
    linarith
  set t := (R * ‖y‖ / ‖L y‖ + r) / 2 with ht
  have htr : t < r := by rw [ht]; linarith
  have ht0 : 0 < t := by rw [ht]; positivity
  have htR : R * ‖y‖ < t * ‖L y‖ := by
    have : R * ‖y‖ / ‖L y‖ < t := by rw [ht]; linarith
    rwa [div_lt_iff₀ hLy] at this
  have hz : ‖(t / ‖y‖) • y‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hy0.ne']
  have := h _ (hz ▸ htr)
  rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)] at this
  have h2 : t * ‖L y‖ ≤ R * ‖y‖ :=
    calc t * ‖L y‖ = (t / ‖y‖ * ‖L y‖) * ‖y‖ := by field_simp
      _ ≤ R * ‖y‖ := mul_le_mul_of_nonneg_right this hy0.le
  linarith

/-- **Theorem 1(b), Step 2** (`w2p:thm1b:step2`), with the bounds of Step 3 on the normalization.
See the module docstring. Graph dependencies: `w2p:thm1b:step1` (the diameter bound and
`-M₀ ≤ u ≤ 0` as hypotheses), `ext:w2p:F:john` (`exists_normalization_of_isOpen`),
`w2p:def:section`, `w2p:lem:A.d`, `w2p:lem:A.b`, `w2p:def:H`, `w2p:lem:N.d#john-bound`
(`norm_inverse_le_half_diam`), `ext:w2p:F:convex` (`norm_le_of_isSupportingAt`). -/
theorem exists_normalized_section_of_diam (hn : 2 ≤ n) {Ω : Set (E n)} {f u : (E n) → ℝ}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hf_pos : ∀ x ∈ Ω, 0 < f x)
    (hu_cont : ContinuousOn u (closure Ω)) (hu_conv : ConvexOn ℝ Ω u)
    (hu_ge : MongeAmpere.DetHessianGEFun Ω u f) (hu_le : MongeAmpere.DetHessianLEFun Ω u f)
    {M₀ lam₂ d η h₁ ε₀ : ℝ} (hM₀ : 0 < M₀) (hd : 0 < d) (hηd : η < d) (hh₁ : 0 < h₁)
    (hε₀ : 0 < ε₀) (hε₀2 : ε₀ ≤ 1 / 2) (hlam₂ : ∀ x ∈ Ω, f x ≤ lam₂)
    (hu_lo : ∀ x ∈ Ω, -M₀ ≤ u x) (hu_hi : ∀ x ∈ Ω, u x ≤ 0)
    {x₀ p : E n} (hx₀ : ball x₀ d ⊆ Ω) (hp : IsSupportingAt Ω u x₀ p)
    (hdiam : Metric.diam {x ∈ closure Ω | u x ≤ u x₀ + ⟪p, x - x₀⟫ + h₁} ≤ η)
    (hosc : ∀ x ∈ Ω, dist x x₀ ≤ η → |f x - f x₀| ≤ ε₀ * f x₀) :
    ∃ (S : Set (E n)) (A : (E n) ≃L[ℝ] (E n)) (b : E n) (c a : ℝ) (v : (E n) → ℝ),
      IsOpen S ∧ ball x₀ (min (d / 2) (h₁ * d / (4 * M₀))) ⊆ S ∧ S ⊆ Ω ∧ 0 < c ∧
      (∀ x, u x = c⁻¹ * v (A x + b) + (⟪p, x⟫ + a)) ∧
      IsNearUnitSolution ε₀ ((fun x => A x + b) '' S) v ∧
      (∀ X ∈ closure ((fun x => A x + b) '' S), v (A x₀ + b) ≤ v X) ∧
      ‖(A : (E n) →L[ℝ] (E n))‖ ≤ 2 * n / min (d / 2) (h₁ * d / (4 * M₀)) ∧
      ‖(A.symm : (E n) →L[ℝ] (E n))‖ ≤ η ∧
      c⁻¹ ≤ lam₂ ^ (1 / (n : ℝ)) * ‖(A.symm : (E n) →L[ℝ] (E n))‖ ^ 2 ∧
      affineJac A ≤ ENNReal.ofReal (‖(A.symm : (E n) →L[ℝ] (E n))‖ ^ n) := by
  have : NeZero n := ⟨by omega⟩
  have hx₀Ω : x₀ ∈ Ω := hx₀ (mem_ball_self hd)
  have hucont : ContinuousOn u Ω := hu_cont.mono subset_closure
  set a₀ : ℝ := u x₀ - ⟪p, x₀⟫ with ha₀
  set w : (E n) → ℝ := fun x => u x - (⟪p, x⟫ + a₀) with hw
  have hwx : ∀ x, w x = u x - (u x₀ + ⟪p, x - x₀⟫) := fun x => by
    simp only [hw, ha₀, inner_sub_right]; ring
  have hwc : ConvexOn ℝ Ω w := convexOn_sub_inner_add_const hu_conv p a₀
  have hwcont : ContinuousOn w Ω :=
    hucont.sub ((continuous_const.inner continuous_id).add continuous_const).continuousOn
  have hw0 : w x₀ = 0 := by rw [hwx]; simp
  have hwnn : ∀ x ∈ Ω, 0 ≤ w x := fun x hx => by rw [hwx]; linarith [hp x hx]
  -- the section and its size
  set S : Set (E n) := {x ∈ Ω | w x < h₁} with hS
  have hSo : IsOpen S := hwcont.isOpen_inter_preimage hΩo isOpen_Iio
  have hx₀S : x₀ ∈ S := ⟨hx₀Ω, by rw [hw0]; exact hh₁⟩
  have hSΩ : S ⊆ Ω := fun x hx => hx.1
  set Z := {x ∈ closure Ω | u x ≤ u x₀ + ⟪p, x - x₀⟫ + h₁} with hZ
  have hZb : Bornology.IsBounded Z := hΩb.closure.subset fun x hx => hx.1
  have hx₀Z : x₀ ∈ Z := ⟨subset_closure hx₀Ω, by simp [hh₁.le]⟩
  have hSZ : S ⊆ Z := fun x hx => ⟨subset_closure hx.1, by have := hx.2; rw [hwx] at this; linarith⟩
  have hSη : ∀ x ∈ S, dist x x₀ ≤ η := fun x hx =>
    (dist_le_diam_of_mem hZb (hSZ hx) hx₀Z).trans hdiam
  have hη0 : 0 ≤ η := diam_nonneg.trans hdiam
  have hScl : closure S ⊆ closedBall x₀ η :=
    closure_minimal (fun x hx => mem_closedBall.2 (hSη x hx)) isClosed_closedBall
  have hcbΩ : closedBall x₀ η ⊆ Ω := (closedBall_subset_ball hηd).trans hx₀
  have hSU : closure S ⊆ Ω := hScl.trans hcbΩ
  -- the inner ball `B_{r₁}(x₀) ⊆ S`
  set r₁ := min (d / 2) (h₁ * d / (4 * M₀)) with hr₁
  have hr₁0 : 0 < r₁ := lt_min (by linarith) (by positivity)
  have hpn : ‖p‖ ≤ M₀ / d := norm_le_of_isSupportingAt hp hd hx₀ fun y hy => by
    linarith [hu_hi y (hx₀ hy), hu_lo x₀ hx₀Ω]
  have hball : ball x₀ r₁ ⊆ S := by
    intro y hy
    have hyd : dist y x₀ < d / 2 := lt_of_lt_of_le hy (min_le_left _ _)
    have hyb : ball y (d / 2) ⊆ Ω := fun z hz => hx₀ (by
      rw [mem_ball] at hz ⊢; linarith [dist_triangle z y x₀])
    have hyΩ : y ∈ Ω := hyb (mem_ball_self (by linarith))
    obtain ⟨py, hpy⟩ := exists_isSupportingAt hΩo hu_conv hyΩ
    have hpyn : ‖py‖ ≤ M₀ / (d / 2) := norm_le_of_isSupportingAt hpy (by linarith) hyb
      fun z hz => by linarith [hu_hi z (hyb hz), hu_lo y hyΩ]
    refine ⟨hyΩ, ?_⟩
    have h1 := hpy x₀ hx₀Ω
    have hz : ‖y - x₀‖ < r₁ := by rw [← dist_eq_norm]; exact hy
    have hzr : ‖y - x₀‖ < h₁ * d / (4 * M₀) := lt_of_lt_of_le hz (min_le_right _ _)
    have i1 : ⟪py, x₀ - y⟫ ≥ -(‖py‖ * ‖y - x₀‖) := by
      rw [← neg_sub, inner_neg_right]
      exact neg_le_neg (real_inner_le_norm _ _)
    have i2 : ⟪p, y - x₀⟫ ≥ -(‖p‖ * ‖y - x₀‖) := by
      have := abs_real_inner_le_norm p (y - x₀)
      rw [abs_le] at this; linarith
    rw [hwx]
    have hb1 : (‖py‖ + ‖p‖) * ‖y - x₀‖ ≤ (3 * M₀ / d) * ‖y - x₀‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have : M₀ / (d / 2) = 2 * M₀ / d := by field_simp
      rw [this] at hpyn
      have : 3 * M₀ / d = 2 * M₀ / d + M₀ / d := by ring
      linarith
    have hb2 : (3 * M₀ / d) * ‖y - x₀‖ < (3 * M₀ / d) * (h₁ * d / (4 * M₀)) :=
      mul_lt_mul_of_pos_left hzr (by positivity)
    have hb3 : (3 * M₀ / d) * (h₁ * d / (4 * M₀)) = 3 / 4 * h₁ := by field_simp
    nlinarith
  have hSconv : Convex ℝ S := hwc.convex_lt h₁
  have hwle : ∀ x ∈ closure S, w x ≤ h₁ := by
    have hcl : IsClosed {x ∈ closedBall x₀ η | w x ≤ h₁} :=
      (hwcont.mono hcbΩ).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic
    have : closure S ⊆ {x ∈ closedBall x₀ η | w x ≤ h₁} :=
      closure_minimal (fun x hx => ⟨mem_closedBall.2 (hSη x hx), hx.2.le⟩) hcl
    exact fun x hx => (this hx).2
  have hwfr : ∀ x ∈ frontier S, w x = h₁ := fun x hx => by
    refine le_antisymm (hwle x hx.1) ?_
    by_contra hlt
    exact hx.2 (by rw [hSo.interior_eq]; exact ⟨hSU hx.1, not_le.1 hlt⟩)
  have hfx₀ : 0 < f x₀ := hf_pos x₀ hx₀Ω
  have hfS : ∀ x ∈ S, 1 - ε₀ ≤ f x / f x₀ ∧ f x / f x₀ ≤ 1 + ε₀ := fun x hx => by
    have h := hosc x hx.1 (hSη x hx)
    rw [abs_le] at h
    constructor
    · rw [le_div_iff₀ hfx₀]; linarith
    · rw [div_le_iff₀ hfx₀]; linarith
  -- the normalization (F. John)
  obtain ⟨A, b, hdet, hin, hout⟩ :=
    exists_normalization_of_isOpen hSo hSconv (hΩb.subset hSΩ) ⟨x₀, hx₀S⟩
  set T : (E n) → (E n) := fun x => A x + b with hT
  set dA : ℝ := (A : (E n) →L[ℝ] (E n)).det with hdA
  set c : ℝ := (dA ^ 2 / f x₀) ^ ((n : ℝ)⁻¹) with hcdef
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hcn : c ^ n = dA ^ 2 / f x₀ :=
    Real.rpow_inv_natCast_pow (by positivity) (NeZero.ne n)
  set v : (E n) → ℝ :=
    fun X => c * w (A.symm (X - b)) + (⟪(0 : E n), X⟫ + -(c * h₁)) with hv
  have hvT : ∀ x, v (T x) = c * (w x - h₁) := fun x => by
    simp only [hv, hT, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply,
      inner_zero_left]
    ring
  have hfun : (fun X => c ^ n * (dA ^ 2)⁻¹ * f (A.symm (X - b))) =
      fun X => f (A.symm (X - b)) / f x₀ := by
    funext X
    rw [hcn]
    field_simp
  have hft : ∀ X ∈ T '' S, 1 - ε₀ ≤ f (A.symm (X - b)) / f x₀ ∧
      f (A.symm (X - b)) / f x₀ ≤ 1 + ε₀ := by
    rintro _ ⟨x, hx, rfl⟩
    simpa [hT] using hfS x hx
  have hGE := detHessianGEFun_affine_image (detHessianGEFun_mono hSo hSΩ
    (detHessianGEFun_sub_affine hu_ge p a₀)) A b 0 (-(c * h₁)) hc
  have hLE := detHessianLEFun_affine_image (detHessianLEFun_mono hSo hSΩ
    (detHessianLEFun_sub_affine hu_le p a₀)) A b 0 (-(c * h₁)) hc
  rw [hfun] at hGE hLE
  -- the bounds on the normalization
  have hAinv : ‖(A.symm : (E n) →L[ℝ] (E n))‖ ≤ η := by
    refine (norm_inverse_le_half_diam (hΩb.subset hSΩ) A b hin).trans ?_
    have : Metric.diam S ≤ 2 * η := Metric.diam_le_of_forall_dist_le (by positivity)
      fun x hx y hy => (dist_triangle_right x y x₀).trans (by linarith [hSη x hx, hSη y hy])
    linarith
  have hA : ‖(A : (E n) →L[ℝ] (E n))‖ ≤ 2 * n / r₁ := by
    refine opNorm_le_of_forall_norm_lt _ hr₁0 (by positivity) fun y hy => ?_
    have h1 : T (x₀ + y) ∈ ball (0 : E n) n := hout ⟨_, hball (by simpa using hy), rfl⟩
    have h2 : T x₀ ∈ ball (0 : E n) n := hout ⟨_, hx₀S, rfl⟩
    rw [mem_ball_zero_iff] at h1 h2
    have : (A : (E n) →L[ℝ] (E n)) y = T (x₀ + y) - T x₀ := by
      simp only [hT, map_add, ContinuousLinearEquiv.coe_coe]; abel
    rw [this]
    linarith [norm_sub_le (T (x₀ + y)) (T x₀)]
  have hdinv : |dA|⁻¹ ≤ ‖(A.symm : (E n) →L[ℝ] (E n))‖ ^ n := by
    have h := abs_det_le_norm_pow (A.symm : (E n) →L[ℝ] (E n))
    rwa [det_symm_eq_inv, abs_inv] at h
  have hcinv : c⁻¹ ≤ lam₂ ^ (1 / (n : ℝ)) * ‖(A.symm : (E n) →L[ℝ] (E n))‖ ^ 2 := by
    set m := ‖(A.symm : (E n) →L[ℝ] (E n))‖ with hm
    have hdA0 : 0 < |dA| := abs_pos.2 hdet.ne'
    have hlam : f x₀ ≤ lam₂ := hlam₂ x₀ hx₀Ω
    have h1 : c⁻¹ = (f x₀ / dA ^ 2) ^ ((n : ℝ)⁻¹) := by
      rw [hcdef, ← Real.inv_rpow (by positivity), inv_div]
    have h2 : f x₀ / dA ^ 2 ≤ lam₂ * (m ^ 2) ^ n := by
      rw [div_eq_mul_inv, ← sq_abs, ← inv_pow, ← pow_mul, mul_comm 2 n, pow_mul]
      exact mul_le_mul hlam (pow_le_pow_left₀ (by positivity) hdinv 2) (by positivity)
        (by linarith)
    rw [h1, one_div]
    calc (f x₀ / dA ^ 2) ^ ((n : ℝ)⁻¹) ≤ (lam₂ * (m ^ 2) ^ n) ^ ((n : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) h2 (by positivity)
      _ = lam₂ ^ ((n : ℝ)⁻¹) * m ^ 2 := by
          rw [Real.mul_rpow (by linarith) (by positivity),
            Real.pow_rpow_inv_natCast (by positivity) (NeZero.ne n)]
  refine ⟨S, A, b, c, a₀ + h₁, v, hSo, hball, hSΩ, hc, fun x => ?_, ⟨hn, hε₀, hε₀2,
    (affineImageHomeomorph A b).isOpenMap S hSo, convex_image_equiv_add_const A b hSconv, hin, hout,
    ?_, convexOn_affine_image (hwc.subset hSΩ hSconv) A b 0 (-(c * h₁)) hc, ?_,
    detHessianGE_of_detHessianGEFun hGE fun X hX => (hft X hX).1,
    detHessianLE_of_detHessianLEFun hLE fun X hX => (hft X hX).2⟩, ?_, hA, hAinv, hcinv,
    affineJac_le A⟩
  · change u x = c⁻¹ * v (T x) + _
    rw [hvT x, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    simp only [hw]
    ring
  · rw [← affine_image_closure]
    have hinv : ContinuousOn (fun X => A.symm (X - b)) (T '' closure S) :=
      (A.symm.continuous.comp (continuous_id.sub continuous_const)).continuousOn
    have hmaps : MapsTo (fun X => A.symm (X - b)) (T '' closure S) (closure S) := by
      rintro _ ⟨x, hx, rfl⟩
      simpa [hT] using hx
    refine ContinuousOn.add (continuousOn_const.mul ((hwcont.mono hSU).comp hinv hmaps)) ?_
    exact ((continuous_const.inner continuous_id).add continuous_const).continuousOn
  · rw [← affine_image_frontier]
    rintro _ ⟨x, hx, rfl⟩
    rw [hvT, hwfr x hx, sub_self, mul_zero]
  · rw [← affine_image_closure]
    rintro _ ⟨x, hx, rfl⟩
    change v (T x₀) ≤ v (T x)
    rw [hvT, hvT, hw0]
    exact mul_le_mul_of_nonneg_left (by linarith [hwnn x (hSU hx)]) hc.le

end MongeAmpere

end
