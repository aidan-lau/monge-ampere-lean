/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Mollifiers

Standard facts about mollification, `C^k` bounds for mollifiers, uniform mollification of compact
families and countable dense subsets of `C_c`.

* `IsMollifier η δ`: the four properties of a standard mollifier at scale `δ` used by the source
  (smooth, nonnegative, `support η ⊆ B_δ`, unit mass). All results are stated for an arbitrary
  family `η δ` with `IsMollifier (η δ) δ`, which is the source's generality.
* `stdMollifier E δ`: one such family, `δ^{-n} η₁(x/δ)` for a fixed normed bump `η₁`.
* `tendstoUniformly_convolution`: `η_δ ⋆ g → g` uniformly for uniformly continuous `g`.
* `fderiv_convolution_eq`: `D(η ⋆ g) = η ⋆ Dg` for `g ∈ C¹_c`.
* `norm_iteratedFDeriv_convolution_le`: `‖Dⁿ(φ ⋆[L] g)(x)‖ ≤ ‖L‖ ‖Dⁿφ‖_{L¹} M` for smooth
  compactly supported `φ` and `‖g‖ ≤ M` (derivatives fall on `φ`).

Convolutions are `η ⋆[lsmul ℝ ℝ] g`, i.e. `x ↦ ∫ η(t) g(x − t) dt` for Lebesgue measure; the
source's `g * η_δ` is the same function. The ambient space `E` is a finite-dimensional real
inner product space in `Type` (e.g. `EuclideanSpace ℝ (Fin d)`).
-/

public section

open MeasureTheory Set Filter Metric ContinuousLinearMap Function Module
open scoped Topology Convolution ContDiff

namespace MongeAmpere

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- `η` is a (standard) mollifier at scale `δ`: smooth, nonnegative, supported in the open ball
`B_δ`, with unit mass. -/
structure IsMollifier (η : E → ℝ) (δ : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ η
  nonneg : ∀ x, 0 ≤ η x
  support_subset : support η ⊆ ball 0 δ
  integral_eq_one : ∫ x, η x = 1

namespace IsMollifier

variable {η : E → ℝ} {δ : ℝ}

omit [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- A mollifier has compact support. -/
theorem hasCompactSupport (h : IsMollifier η δ) : HasCompactSupport η :=
  HasCompactSupport.intro (isCompact_closedBall 0 δ) fun _ hx =>
    notMem_support.1 fun h' => hx (ball_subset_closedBall (h.support_subset h'))

omit [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- A mollifier is continuous. -/
theorem continuous (h : IsMollifier η δ) : Continuous η := h.contDiff.continuous

/-- A mollifier is integrable. -/
theorem integrable (h : IsMollifier η δ) : Integrable η :=
  h.continuous.integrable_of_hasCompactSupport h.hasCompactSupport

/-- A mollifier is locally integrable. -/
theorem locallyIntegrable (h : IsMollifier η δ) : LocallyIntegrable η :=
  h.integrable.locallyIntegrable

omit [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- A mollifier at scale `δ` is a mollifier at every larger scale. -/
theorem mono (h : IsMollifier η δ) {δ' : ℝ} (hδ : δ ≤ δ') : IsMollifier η δ' :=
  ⟨h.contDiff, h.nonneg, h.support_subset.trans (ball_subset_ball hδ), h.integral_eq_one⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- The support of `η ⋆ g` lies in the `δ`-thickening of the support of `g`. -/
theorem support_convolution_subset {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : IsMollifier η δ) {g : E → F} {K : Set E} (hg : support g ⊆ K) :
    support (η ⋆[lsmul ℝ ℝ] g) ⊆ cthickening δ K := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := MeasureTheory.support_convolution_subset (lsmul ℝ ℝ) hx
  refine mem_cthickening_of_dist_le _ b _ _ (hg hb) ?_
  have := h.support_subset ha
  rw [mem_ball_zero_iff] at this
  rw [dist_eq_norm, add_sub_cancel_right]
  exact this.le

omit [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- `(η ⋆ g)(x)` only depends on `g` on the ball `B_δ(x)`. -/
theorem convolution_congr_ball {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : IsMollifier η δ) {g g' : E → F} {x : E} (hgg : ∀ y ∈ ball x δ, g y = g' y) :
    (η ⋆[lsmul ℝ ℝ] g) x = (η ⋆[lsmul ℝ ℝ] g') x := by
  simp only [convolution_def]
  congr 1
  funext t
  by_cases ht : t ∈ support η
  · have h2 := h.support_subset ht
    rw [mem_ball_zero_iff] at h2
    rw [hgg (x - t) (by rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact h2)]
  · rw [notMem_support] at ht
    simp [ht]

end IsMollifier

/-- The base bump function `η₁`: a normed `C^∞` bump equal to a positive constant on `B_{1/2}` and
supported in `B_1`. -/
@[expose] noncomputable def baseMollifier (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] : E → ℝ :=
  (⟨1 / 2, 1, by norm_num, by norm_num⟩ : ContDiffBump (0 : E)).normed volume

/-- The base bump `η₁` is a mollifier at scale `1`. -/
theorem isMollifier_baseMollifier : IsMollifier (baseMollifier E) 1 where
  contDiff := ContDiffBump.contDiff_normed _
  nonneg := ContDiffBump.nonneg_normed _
  support_subset := (ContDiffBump.support_normed_eq _).subset
  integral_eq_one := ContDiffBump.integral_normed _

/-- The rescaling `x ↦ ρ^{-n} η(ρ⁻¹ x)` (`n = dim E`) of a mollifier at scale `δ` is a mollifier at
scale `ρ δ`. -/
theorem IsMollifier.rescale {η : E → ℝ} {δ : ℝ} (h : IsMollifier η δ) {ρ : ℝ} (hρ : 0 < ρ) :
    IsMollifier (fun x => (ρ ^ finrank ℝ E)⁻¹ * η (ρ⁻¹ • x)) (ρ * δ) where
  contDiff := contDiff_const.mul (h.contDiff.comp (contDiff_const_smul _))
  nonneg x := mul_nonneg (by positivity) (h.nonneg _)
  support_subset := by
    intro x hx
    have hx' : ρ⁻¹ • x ∈ support η := fun h0 => hx (by simp [h0])
    have := h.support_subset hx'
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le)] at this
    rw [mem_ball_zero_iff]
    calc ‖x‖ = ρ * (ρ⁻¹ * ‖x‖) := by field_simp
      _ < ρ * δ := mul_lt_mul_of_pos_left this hρ
  integral_eq_one := by
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg _ _ hρ.le, smul_eq_mul,
      h.integral_eq_one, mul_one, inv_mul_cancel₀ (pow_pos hρ _).ne']

/-- The standard mollifier family `η_δ(x) = δ^{-n} η₁(x/δ)`, `n = dim E`. -/
@[expose] noncomputable def stdMollifier (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] (δ : ℝ) (x : E) : ℝ :=
  (δ ^ finrank ℝ E)⁻¹ * baseMollifier E (δ⁻¹ • x)

/-- `stdMollifier E δ` is a mollifier at scale `δ`, for every `δ > 0`. -/
theorem isMollifier_stdMollifier {δ : ℝ} (hδ : 0 < δ) : IsMollifier (stdMollifier E δ) δ := by
  have h := isMollifier_baseMollifier.rescale (E := E) hδ
  rw [mul_one] at h
  exact h

section Convergence

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Uniform convergence of mollifications.** If `η δ` is a mollifier at scale `δ` for every
`δ > 0` and `g` is uniformly continuous, then `η δ ⋆ g → g` uniformly as `δ → 0⁺`. -/
theorem tendstoUniformly_convolution {η : ℝ → E → ℝ} (hη : ∀ δ, 0 < δ → IsMollifier (η δ) δ)
    {g : E → F} (hg : UniformContinuous g) :
    TendstoUniformly (fun δ => η δ ⋆[lsmul ℝ ℝ] g) g (𝓝[>] 0) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨r, hr, hgr⟩ := Metric.uniformContinuous_iff.1 hg (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ x
  have hm := hη δ hδ.1
  rw [dist_comm]
  refine lt_of_le_of_lt (dist_convolution_le (half_pos hε).le hm.support_subset hm.nonneg
    hm.integral_eq_one hg.continuous.aestronglyMeasurable fun y hy => ?_) (half_lt_self hε)
  exact (hgr ((mem_ball.1 hy).trans hδ.2)).le

/-- Uniform convergence of mollifications of a continuous compactly supported function. -/
theorem tendstoUniformly_convolution_of_hasCompactSupport {η : ℝ → E → ℝ}
    (hη : ∀ δ, 0 < δ → IsMollifier (η δ) δ) {g : E → F} (hg : Continuous g)
    (hgc : HasCompactSupport g) :
    TendstoUniformly (fun δ => η δ ⋆[lsmul ℝ ℝ] g) g (𝓝[>] 0) :=
  tendstoUniformly_convolution hη (hgc.uniformContinuous_of_continuous hg)

omit [CompleteSpace F] in
/-- **Derivatives commute with mollification.** For `g ∈ C¹_c` and locally integrable `η`,
`D(η ⋆ g) = η ⋆ Dg`. -/
theorem fderiv_convolution_eq {η : E → ℝ} (hη : LocallyIntegrable η) {g : E → F}
    (hgc : HasCompactSupport g) (hg : ContDiff ℝ 1 g) :
    fderiv ℝ (η ⋆[lsmul ℝ ℝ] g) = η ⋆[lsmul ℝ ℝ] fderiv ℝ g := by
  funext x
  rw [(hgc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hη hg x).fderiv]
  simp only [convolution_def]
  congr 1

end Convergence

section IteratedBound

/-- **Derivatives fall on the smooth factor.** If `φ` is smooth with compact support, `g` is
locally integrable with `‖g‖ ≤ M`, and `L` is a continuous bilinear map, then for every `n`,
`‖Dⁿ(φ ⋆[L] g)(x)‖ ≤ ‖L‖ (∫ ‖Dⁿφ‖) M`. -/
theorem norm_iteratedFDeriv_convolution_le (n : ℕ) :
    ∀ {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
      [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
      (L : F →L[ℝ] G →L[ℝ] H) {φ : E → F} {g : E → G} {M : ℝ},
      ContDiff ℝ ∞ φ → HasCompactSupport φ → LocallyIntegrable g → (∀ x, ‖g x‖ ≤ M) →
      ∀ x, ‖iteratedFDeriv ℝ n (φ ⋆[L] g) x‖ ≤ ‖L‖ * (∫ t, ‖iteratedFDeriv ℝ n φ t‖) * M := by
  induction n with
  | zero =>
    intro F G H _ _ _ _ _ _ _ L φ g M hφ hφc hg hM x
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    rw [norm_iteratedFDeriv_zero]
    simp only [norm_iteratedFDeriv_zero]
    have hint : Integrable fun t => ‖L‖ * ‖φ t‖ * M :=
      ((hφ.continuous.integrable_of_hasCompactSupport hφc).norm.const_mul _).mul_const _
    rw [convolution_def]
    refine (norm_integral_le_of_norm_le hint (Eventually.of_forall fun t => ?_)).trans
      (le_of_eq ?_)
    · calc ‖L (φ t) (g (x - t))‖ ≤ ‖L‖ * ‖φ t‖ * ‖g (x - t)‖ := L.le_opNorm₂ _ _
        _ ≤ ‖L‖ * ‖φ t‖ * M := by gcongr; exact hM _
    · rw [integral_mul_const, integral_const_mul]
  | succ n ih =>
    intro F G H _ _ _ _ _ _ _ L φ g M hφ hφc hg hM x
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    have hD : fderiv ℝ (φ ⋆[L] g) = fderiv ℝ φ ⋆[L.precompL E] g := by
      funext y
      exact (hφc.hasFDerivAt_convolution_left L (hφ.of_le (by simp)) hg y).fderiv
    rw [← norm_iteratedFDeriv_fderiv, hD]
    refine (ih (L.precompL E) (contDiff_infty_iff_fderiv.1 hφ).2 (hφc.fderiv ℝ) hg hM x).trans ?_
    simp only [norm_iteratedFDeriv_fderiv]
    gcongr
    exact norm_precompL_le _ _

/-- A mollification `φ ⋆ g` with `φ` smooth and compactly supported and `g` locally integrable is
smooth. -/
theorem contDiff_convolution {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : F →L[ℝ] G →L[ℝ] H) {φ : E → F} {g : E → G} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hg : LocallyIntegrable g) : ContDiff ℝ ∞ (φ ⋆[L] g) :=
  hφc.contDiff_convolution_left L (n := ⊤) hφ hg

end IteratedBound

end MongeAmpere
