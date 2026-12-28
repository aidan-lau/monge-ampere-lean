/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# A weak-star limit theorem for pointwise-dominated sequences

Infrastructure for Lemma W (`w2p:lem:W`). The source's proof of Lemma W represents a bounded
functional on `C_c^∞(V) ⊆ L^{q'}(V)` by an `L^q(V)` function, using `(L^{q'})* = L^q` and density of
`C_c^∞` in `L^{q'}`. Mathlib (v4.36) provides the natural map `L^q → (L^{q'})*` but not its
surjectivity. We use instead the following statement, which suffices for Lemma W and also yields the
pointwise bound `|D_{ee} u| ≤ 2 Θ` directly: a sequence dominated a.e. by a fixed function `W` has a
weak-star cluster value `g` with `|g| ≤ W`, tested against every `ψ` with `ψ² W / h ∈ L¹`.

The proof uses only the Riesz representation theorem in the Hilbert space `L²(h W μ)` and an
ultrafilter limit (compactness of closed intervals).

## Main results

* `exists_abs_le_integral_mul_eq_of_tendsto`: the weak-star limit theorem.
* `ae_lt_top_of_memLp`, `memLp_toReal_of_memLp`: `ℝ≥0∞`-valued `L^p` functions.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace MongeAmpere

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

omit [MeasurableSpace X] in
/-- The `L²` inner product with the class of a function, as an integral. -/
private lemma inner_toLp_right' {m : MeasurableSpace X} {ν : Measure X} (F : Lp ℝ 2 ν) {g : X → ℝ}
    (hg : MemLp g 2 ν) : ⟪F, hg.toLp g⟫_ℝ = ∫ x, F x * g x ∂ν := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx, Real.inner_apply]

/-- **Weak-star compactness of a pointwise-dominated sequence** (the functional-analytic input of
`w2p:lem:W`). Let `W ≥ 0` be measurable and `h > 0` a measurable weight with `h W ∈ L¹(μ)`. If
`|f m| ≤ W` a.e. for all `m`, there is a measurable `g` with `|g| ≤ W` everywhere such that for
every `ψ` with `ψ² W / h ∈ L¹(μ)`, if `∫ f m ψ dμ → L` then `∫ g ψ dμ = L`.

This replaces, in the proof of Lemma W, the duality `(L^{q'})* = L^q` together with the density
of `C_c^∞` in `L^{q'}`: it is proved from the Riesz representation theorem in the Hilbert space
`L²(h W μ)` (Mathlib's `InnerProductSpace.toDual`), applied to an ultrafilter limit of the
pairings with `f m / W`. -/
theorem exists_abs_le_integral_mul_eq_of_tendsto
    {W h : X → ℝ} (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hhm : Measurable h)
    (hh : ∀ x, 0 < h x) (hhW : Integrable (fun x => h x * W x) μ)
    {f : ℕ → X → ℝ} (hfm : ∀ m, AEStronglyMeasurable (f m) μ)
    (hfW : ∀ m, ∀ᵐ x ∂μ, |f m x| ≤ W x) :
    ∃ g : X → ℝ, StronglyMeasurable g ∧ (∀ x, |g x| ≤ W x) ∧
      ∀ (ψ : X → ℝ) (L : ℝ), AEStronglyMeasurable ψ μ →
        Integrable (fun x => ψ x ^ 2 * W x / h x) μ →
        Tendsto (fun m => ∫ x, f m x * ψ x ∂μ) atTop (𝓝 L) → ∫ x, g x * ψ x ∂μ = L := by
  -- the finite weighted measure `ν = h W μ`
  set d : X → ℝ≥0 := fun x => (h x * W x).toNNReal with hd
  have hdm : Measurable d := (hhm.mul hWm).real_toNNReal
  have hdx : ∀ x, (d x : ℝ) = h x * W x := fun x =>
    Real.coe_toNNReal _ (mul_nonneg (hh x).le (hW0 x))
  set ν : Measure X := μ.withDensity (fun x => (d x : ℝ≥0∞)) with hν
  have hνμ : ν ≪ μ := withDensity_absolutelyContinuous _ _
  have hνfin : IsFiniteMeasure ν := by
    refine isFiniteMeasure_withDensity ?_
    have : ∫⁻ x, (d x : ℝ≥0∞) ∂μ = ∫⁻ x, ENNReal.ofReal (h x * W x) ∂μ := rfl
    rw [this]
    exact (hhW.lintegral_lt_top).ne
  -- the normalized functions `k m = f m / W`, bounded by one
  set k : ℕ → X → ℝ := fun m x => f m x / W x with hk
  have hk1 : ∀ m, ∀ᵐ x ∂μ, ‖k m x‖ ≤ 1 := fun m => by
    filter_upwards [hfW m] with x hx
    rw [Real.norm_eq_abs, hk, abs_div, abs_of_nonneg (hW0 x)]
    rcases (hW0 x).eq_or_lt with h0 | h0
    · rw [← h0, div_zero]; exact zero_le_one
    · exact (div_le_one h0).2 hx
  have hkm : ∀ m, AEStronglyMeasurable (k m) ν := fun m =>
    ((hfm m).aemeasurable.div hWm.aemeasurable).aestronglyMeasurable.mono_ac hνμ
  have hkL : ∀ m, MemLp (k m) 2 ν := fun m => MemLp.of_bound (hkm m) 1 (hνμ.ae_le (hk1 m))
  set K : ℕ → Lp ℝ 2 ν := fun m => (hkL m).toLp with hK
  set B : ℝ := (measureUnivNNReal ν : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹ * 1 with hB
  have hB0 : 0 ≤ B := by positivity
  have hKB : ∀ m, ‖K m‖ ≤ B := fun m => by
    refine Lp.norm_le_of_ae_bound zero_le_one ?_
    filter_upwards [(hkL m).coeFn_toLp, hνμ.ae_le (hk1 m)] with x hx h1
    rw [hx]; exact h1
  -- an ultrafilter limit of the pairings
  set U : Ultrafilter ℕ := Ultrafilter.of atTop with hU
  have hUle : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hex : ∀ χ : Lp ℝ 2 ν, ∃ y, Tendsto (fun m => ⟪K m, χ⟫_ℝ) U (𝓝 y) := fun χ => by
    obtain ⟨y, -, hy⟩ := (isCompact_Icc (a := -(B * ‖χ‖)) (b := B * ‖χ‖)).ultrafilter_le_nhds
      (U.map fun m => ⟪K m, χ⟫_ℝ) (by
        rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
        refine univ_mem' fun m => ?_
        have := (abs_real_inner_le_norm (K m) χ).trans
          (mul_le_mul_of_nonneg_right (hKB m) (norm_nonneg χ))
        exact abs_le.1 this)
    exact ⟨y, by rwa [Ultrafilter.coe_map] at hy⟩
  set ℓf : Lp ℝ 2 ν → ℝ := fun χ => limUnder (U : Filter ℕ) fun m => ⟪K m, χ⟫_ℝ with hℓf
  have hℓt : ∀ χ, Tendsto (fun m => ⟪K m, χ⟫_ℝ) U (𝓝 (ℓf χ)) := fun χ =>
    tendsto_nhds_limUnder (hex χ)
  let ℓl : Lp ℝ 2 ν →ₗ[ℝ] ℝ :=
    { toFun := ℓf
      map_add' := fun χ χ' => tendsto_nhds_unique (hℓt (χ + χ')) (by
        simpa only [inner_add_right] using (hℓt χ).add (hℓt χ'))
      map_smul' := fun c χ => tendsto_nhds_unique (hℓt (c • χ)) (by
        simpa only [inner_smul_right, RingHom.id_apply, smul_eq_mul] using
          (hℓt χ).const_mul c) }
  let ℓ : StrongDual ℝ (Lp ℝ 2 ν) := ℓl.mkContinuous B fun χ => by
    rw [Real.norm_eq_abs, abs_le]
    have hb : ∀ m, |⟪K m, χ⟫_ℝ| ≤ B * ‖χ‖ := fun m => (abs_real_inner_le_norm (K m) χ).trans
      (mul_le_mul_of_nonneg_right (hKB m) (norm_nonneg χ))
    constructor
    · exact ge_of_tendsto (hℓt χ) (Eventually.of_forall fun m => (abs_le.1 (hb m)).1)
    · exact le_of_tendsto (hℓt χ) (Eventually.of_forall fun m => (abs_le.1 (hb m)).2)
  have hℓ : ∀ χ, Tendsto (fun m => ⟪K m, χ⟫_ℝ) U (𝓝 (ℓ χ)) := hℓt
  -- the Riesz representative
  set k₀ : Lp ℝ 2 ν := (InnerProductSpace.toDual ℝ (Lp ℝ 2 ν)).symm ℓ with hk₀
  have hk₀ℓ : ∀ χ, ⟪k₀, χ⟫_ℝ = ℓ χ := fun χ => InnerProductSpace.toDual_symm_apply
  -- the representative is bounded by one
  have hkint : ∀ m, Integrable (k m) ν := fun m => (hkL m).integrable one_le_two
  have hk₀int : Integrable k₀ ν := (Lp.memLp k₀).integrable one_le_two
  have hset : ∀ s, MeasurableSet s → ν s < ⊤ →
      |∫ x in s, k₀ x ∂ν| ≤ ∫ x in s, (1 : ℝ) ∂ν := fun s hs hνs => by
    have h1 : ⟪k₀, indicatorConstLp 2 hs hνs.ne (1 : ℝ)⟫_ℝ = ∫ x in s, k₀ x ∂ν := by
      rw [real_inner_comm, L2.inner_indicatorConstLp_one]
    have hm : ∀ m, |⟪K m, indicatorConstLp 2 hs hνs.ne (1 : ℝ)⟫_ℝ| ≤ ∫ x in s, (1 : ℝ) ∂ν :=
      fun m => by
        rw [real_inner_comm, L2.inner_indicatorConstLp_one]
        refine (abs_integral_le_integral_abs).trans (integral_mono_ae ?_ ?_ ?_)
        · exact ((Lp.memLp (K m)).integrable one_le_two).integrableOn.abs
        · exact integrableOn_const hνs.ne
        · filter_upwards [ae_restrict_of_ae ((hkL m).coeFn_toLp),
            ae_restrict_of_ae (hνμ.ae_le (hk1 m))] with x hx h1
          rw [hx]; exact h1
    rw [h1.symm, hk₀ℓ]
    have hl := hℓ (indicatorConstLp 2 hs hνs.ne (1 : ℝ))
    exact le_of_tendsto hl.abs (Eventually.of_forall hm)
  have hk₀le : ∀ᵐ x ∂ν, |k₀ x| ≤ 1 := by
    have hup : (fun x => k₀ x) ≤ᵐ[ν] fun _ => (1 : ℝ) :=
      ae_le_of_forall_setIntegral_le hk₀int (integrable_const _) fun s hs hνs =>
        (le_abs_self _).trans (hset s hs hνs)
    have hlo : (fun x => -k₀ x) ≤ᵐ[ν] fun _ => (1 : ℝ) :=
      ae_le_of_forall_setIntegral_le hk₀int.neg (integrable_const _) fun s hs hνs => by
        rw [integral_neg]; exact (neg_le_abs _).trans (hset s hs hνs)
    filter_upwards [hup, hlo] with x h1 h2
    exact abs_le.2 ⟨by linarith, h1⟩
  set kc : X → ℝ := fun x => max (-1) (min 1 (k₀ x)) with hkc
  have hkc1 : ∀ x, |kc x| ≤ 1 := fun x => abs_le.2
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hkck : kc =ᵐ[ν] k₀ := by
    filter_upwards [hk₀le] with x hx
    obtain ⟨h1, h2⟩ := abs_le.1 hx
    simp only [hkc, min_eq_right h2, max_eq_right h1]
  have hkcm : Measurable kc :=
    measurable_const.max (measurable_const.min (Lp.stronglyMeasurable k₀).measurable)
  refine ⟨fun x => W x * kc x, (hWm.mul hkcm).stronglyMeasurable, fun x => ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg (hW0 x)]
    exact mul_le_of_le_one_right (hW0 x) (hkc1 x)
  intro ψ L hψm hψint hlim
  set Ψf : X → ℝ := fun x => ψ x / h x with hΨf
  have hΨm : AEStronglyMeasurable Ψf ν :=
    (hψm.aemeasurable.div hhm.aemeasurable).aestronglyMeasurable.mono_ac hνμ
  have hΨL : MemLp Ψf 2 ν := by
    refine (memLp_two_iff_integrable_sq hΨm).2 ?_
    rw [hν, integrable_withDensity_iff_integrable_smul hdm]
    refine hψint.congr (Eventually.of_forall fun x => ?_)
    simp only [hΨf, NNReal.smul_def, smul_eq_mul, hdx]
    have := (hh x).ne'
    field_simp
  set Ψ : Lp ℝ 2 ν := hΨL.toLp with hΨ
  have hKΨ : ∀ m, ⟪K m, Ψ⟫_ℝ = ∫ x, f m x * ψ x ∂μ := fun m => by
    rw [hΨ, inner_toLp_right']
    rw [integral_congr_ae (g := fun x => k m x * Ψf x)
      (by filter_upwards [(hkL m).coeFn_toLp] with x hx; rw [hx])]
    rw [hν, integral_withDensity_eq_integral_smul hdm]
    refine integral_congr_ae ?_
    filter_upwards [hfW m] with x hx
    simp only [NNReal.smul_def, smul_eq_mul, hdx, hk, hΨf]
    have := (hh x).ne'
    rcases (hW0 x).eq_or_lt with h0 | h0
    · have : f m x = 0 := abs_nonpos_iff.1 (h0 ▸ hx)
      rw [← h0, this]; ring
    · field_simp
  have hk₀Ψ : ⟪k₀, Ψ⟫_ℝ = ∫ x, W x * kc x * ψ x ∂μ := by
    rw [hΨ, inner_toLp_right']
    rw [integral_congr_ae (g := fun x => kc x * Ψf x)
      (by filter_upwards [hkck] with x hx; rw [hx])]
    rw [hν, integral_withDensity_eq_integral_smul hdm]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [NNReal.smul_def, smul_eq_mul, hdx, hΨf]
    have := (hh x).ne'
    field_simp
  have hU' : Tendsto (fun m => ⟪K m, Ψ⟫_ℝ) U (𝓝 L) := by
    simp only [hKΨ]; exact hlim.mono_left hUle
  rw [← hk₀Ψ, hk₀ℓ]
  exact tendsto_nhds_unique (hℓ Ψ) hU'


/-- An `ℝ≥0∞`-valued function in `L^p` with `0 < p < ∞` is a.e. finite. -/
theorem ae_lt_top_of_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X} {Θ : X → ℝ≥0∞}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤) (h : MemLp Θ p μ) : ∀ᵐ x ∂μ, Θ x < ⊤ := by
  have h1 : eLpNorm' Θ p.toReal μ < ⊤ := by
    rw [← eLpNorm_eq_eLpNorm' hp0 hpt]
    exacts [h.eLpNorm_lt_top, h.aestronglyMeasurable]
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have h2 : ∫⁻ x, ‖Θ x‖ₑ ^ p.toReal ∂μ < ⊤ := by
    rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' hpos]
    exact ENNReal.rpow_lt_top_of_nonneg hpos.le h1.ne
  filter_upwards [ae_lt_top' (h.aestronglyMeasurable.eNorm.pow_const _) h2.ne] with x hx
  rw [eNorm_eq_self] at hx
  by_contra hc
  rw [not_lt, top_le_iff] at hc
  rw [hc, ENNReal.top_rpow_of_pos hpos] at hx
  exact lt_irrefl _ hx

/-- The real part `(Θ ·).toReal` of an `ℝ≥0∞`-valued `L^p` function is in `L^p`. -/
theorem memLp_toReal_of_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {Θ : X → ℝ≥0∞} {p : ℝ≥0∞} (h : MemLp Θ p μ) : MemLp (fun x => (Θ x).toReal) p μ :=
  h.mono'_eNorm h.aestronglyMeasurable.aemeasurable.ennreal_toReal.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      simpa [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg] using ENNReal.ofReal_toReal_le)

end MongeAmpere

end
