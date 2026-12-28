/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorW2p.HasWeakDerivOn
public import MongeAmpere.W2p.Sobolev.SecondDifference
public import MongeAmpere.W2p.Sobolev.LpWeakLimit
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Lemma W: from pointwise paraboloids to `W^{2,q}`

Lemma W (`w2p:lem:W`): let `V ⊆ ℝⁿ` be open, `r > 0`, `u ∈ C¹(V + B_r)`, and `Θ : V → [0, ∞]`
measurable with `|u (x + z) - u x - ∇u (x) · z| ≤ Θ (x) |z|²` for `x ∈ V`, `|z| < r`. If `1 < q < ∞`
and `Θ ∈ L^q(V)`, then every distributional second derivative `D_{ij} u` on `V` is a function in
`L^q(V)` with `‖D_{ij} u‖_{L^q(V)} ≤ 2 ‖Θ‖_{L^q(V)}`.

The conclusion is stated with the public predicate `MongeAmpere.HasWeakDerivOn` for the multi-index
`![i, j]`. "`Θ` measurable and `Θ ∈ L^q(V)`" is `MemLp Θ (ENNReal.ofReal q) (volume.restrict V)`
(which includes a.e.-measurability on `V`); `∇u (x) · z` is `fderiv ℝ u x z`.

## Proof

As in the source: for a direction `v`, the second difference quotients `Δ_s u` satisfy
`|Δ_s u| ≤ 2 Θ |v|²` on `V`, and `∫_V u Δ_s φ = ∫_V Δ_s u φ` for test functions `φ` and small
`s`; as `s → 0`, `∫_V u Δ_s φ → ∫_V u D_{vv} φ`. The representation step deviates from the
source: instead of `(L^{q'})* = L^q` and density of `C_c^∞` in `L^{q'}`, the weak-star limit
theorem `exists_abs_le_integral_mul_eq_of_tendsto` (Riesz representation in a weighted `L²`)
produces `D_{vv} u = G_v` with the pointwise bound `|G_v| ≤ 2 Θ |v|²`, which gives the `L^q`
bound directly. Polarization `D_{ij} = (D_{v₊ v₊} - D_{v₋ v₋}) / 4` with `v± = e_i ± e_j` and
`|v₊|² + |v₋|² = 4` gives `|D_{ij} u| ≤ 2 Θ`.

## Main results

* `exists_weakSecondDeriv_dir`: one direction.
* `exists_hasWeakDerivOn_of_pointwise_paraboloid`: Lemma W.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff Pointwise

namespace MongeAmpere

section Euclid

variable {n : ℕ}

/-- A function integrable on a compact `K ⊆ V`, times a continuous function supported in `K`, is
integrable on `V`. -/
theorem integrableOn_mul_of_tsupport_subset {F ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {K V : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hVm : MeasurableSet V) (hF : IntegrableOn F K) (hψ : Continuous ψ)
    (hsupp : tsupport ψ ⊆ K) : IntegrableOn (fun x => F x * ψ x) V :=
  (hF.mul_continuousOn hψ.continuousOn hK).of_forall_sdiff_eq_zero hVm fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx.2 (hsupp h)), mul_zero]

/-- Translation invariance for functions vanishing off `V`. -/
theorem setIntegral_eq_of_add_eq {V : Set (EuclideanSpace ℝ (Fin n))}
    {a b : EuclideanSpace ℝ (Fin n) → ℝ} (w : EuclideanSpace ℝ (Fin n))
    (hab : ∀ x, a (x + w) = b x) (ha : ∀ x ∉ V, a x = 0) (hb : ∀ x ∉ V, b x = 0) :
    ∫ x in V, b x = ∫ x in V, a x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hb,
    setIntegral_eq_integral_of_forall_compl_eq_zero ha, ← integral_add_right_eq_self a w]
  simp only [hab]

/-- The pointwise Taylor bound of `w2p:lem:W` bounds the second difference quotient. -/
theorem abs_secondDiff_le_of_taylor {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {T : ℝ≥0∞} (hT : T ≠ ⊤) {x v : EuclideanSpace ℝ (Fin n)}
    {s : ℝ} (hs : 0 < s)
    (h1 : ENNReal.ofReal |u (x + s • v) - u x - L (s • v)| ≤ T * ENNReal.ofReal (‖s • v‖ ^ 2))
    (h2 : ENNReal.ofReal |u (x + -(s • v)) - u x - L (-(s • v))| ≤
      T * ENNReal.ofReal (‖-(s • v)‖ ^ 2)) :
    |secondDiff u v s x| ≤ 2 * T.toReal * ‖v‖ ^ 2 := by
  have hne : T * ENNReal.ofReal (‖s • v‖ ^ 2) ≠ ⊤ := ENNReal.mul_ne_top hT ENNReal.ofReal_ne_top
  rw [norm_neg] at h2
  have e1 := (ENNReal.ofReal_le_iff_le_toReal hne).1 h1
  have e2 := (ENNReal.ofReal_le_iff_le_toReal hne).1 h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), norm_smul, Real.norm_eq_abs,
    abs_of_pos hs] at e1 e2
  rw [map_neg, ← sub_eq_add_neg, sub_neg_eq_add] at e2
  rw [mul_pow] at e1 e2
  have hs2 : 0 < s ^ 2 := by positivity
  unfold secondDiff
  rw [abs_div, abs_of_pos hs2, div_le_iff₀ hs2]
  have : u (x + s • v) + u (x - s • v) - 2 * u x =
      (u (x + s • v) - u x - L (s • v)) + (u (x - s • v) - u x + L (s • v)) := by ring
  rw [this]
  refine (abs_add_le _ _).trans ?_
  linarith [e1, e2]

end Euclid

section Direction

variable {n : ℕ}

/-- The weight `(1 + ‖x‖) ^ (-(n + 1))`. -/
private noncomputable def weightFn (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 + ‖x‖) ^ (-((n : ℝ) + 1))

private theorem weightFn_pos (x : EuclideanSpace ℝ (Fin n)) : 0 < weightFn n x :=
  Real.rpow_pos_of_pos (by positivity) _

private theorem continuous_weightFn : Continuous (weightFn n) :=
  (continuous_const.add continuous_norm).rpow_const fun x =>
    Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖x‖))

/-- `weightFn n ^ p` is integrable for `p ≥ 1`. -/
private theorem integrable_weightFn_rpow {p : ℝ} (hp : 1 ≤ p) :
    Integrable fun x : EuclideanSpace ℝ (Fin n) => weightFn n x ^ p := by
  have : (fun x : EuclideanSpace ℝ (Fin n) => weightFn n x ^ p) =
      fun x => (1 + ‖x‖) ^ (-(((n : ℝ) + 1) * p)) := by
    funext x
    rw [weightFn, ← Real.rpow_mul (by positivity), neg_mul]
  rw [this]
  refine integrable_one_add_norm ?_
  rw [finrank_euclideanSpace_fin]
  nlinarith

/-- One direction of `w2p:lem:W`: the distributional second derivative `D_vv u` is a function
bounded by `2 Θ ‖v‖²`. -/
theorem exists_weakSecondDeriv_dir {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) {r : ℝ}
    (hr : 0 < r) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u (V + Metric.ball 0 r))
    {Θ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hΘ : ∀ x ∈ V, ∀ z, ‖z‖ < r →
      ENNReal.ofReal |u (x + z) - u x - fderiv ℝ u x z| ≤ Θ x * ENNReal.ofReal (‖z‖ ^ 2))
    {q : ℝ} (hq : 1 < q) (hΘq : MemLp Θ (ENNReal.ofReal q) (volume.restrict V))
    (v : EuclideanSpace ℝ (Fin n)) :
    ∃ G : EuclideanSpace ℝ (Fin n) → ℝ, StronglyMeasurable G ∧
      (∀ᵐ x ∂(volume.restrict V), |G x| ≤ 2 * (Θ x).toReal * ‖v‖ ^ 2) ∧
      ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ V →
          ∫ x in V, u x * fderiv ℝ (fderiv ℝ φ) x v v = ∫ x in V, G x * φ x := by
  have hVm : MeasurableSet V := hV.measurableSet
  have hVsub : V ⊆ V + Metric.ball 0 r := fun x hx =>
    ⟨x, hx, 0, Metric.mem_ball_self hr, add_zero x⟩
  have huV : ContinuousOn u V := hu.mono hVsub
  have hq0 : (0 : ℝ) < q := by linarith
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq.le
  -- a measurable modification of `Θ`
  have hΘae : AEMeasurable Θ (volume.restrict V) := hΘq.aestronglyMeasurable.aemeasurable
  set Θ' := hΘae.mk Θ with hΘ'
  have hΘ'm : Measurable Θ' := hΘae.measurable_mk
  have hΘ'eq : Θ =ᵐ[volume.restrict V] Θ' := hΘae.ae_eq_mk
  have hfin : ∀ᵐ x ∂(volume.restrict V), Θ x < ⊤ :=
    ae_lt_top_of_memLp (by simpa using hq0) ENNReal.ofReal_ne_top hΘq
  set TR : EuclideanSpace ℝ (Fin n) → ℝ := fun x => (Θ' x).toReal with hTR
  have hTRm : Measurable TR := hΘ'm.ennreal_toReal
  have hTR0 : ∀ x, 0 ≤ TR x := fun x => ENNReal.toReal_nonneg
  have hTRL : MemLp TR (ENNReal.ofReal q) (volume.restrict V) := by
    refine (hΘq.ae_eq hΘ'eq).mono'_eNorm hTRm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    simpa [hTR, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg] using ENNReal.ofReal_toReal_le
  have hTRK : ∀ K, IsCompact K → K ⊆ V → IntegrableOn TR K := fun K hK hKV => by
    have hK' := (hTRL.restrict K)
    rw [Measure.restrict_restrict hK.measurableSet, inter_eq_left.2 hKV] at hK'
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    exact hK'.integrable hq1
  -- the weight and the majorant
  set W : EuclideanSpace ℝ (Fin n) → ℝ := fun x => 2 * TR x * ‖v‖ ^ 2 with hW
  have hWm : Measurable W := (measurable_const.mul hTRm).mul measurable_const
  have hW0 : ∀ x, 0 ≤ W x := fun x => by have := hTR0 x; positivity
  have hWK : ∀ K, IsCompact K → K ⊆ V → IntegrableOn W K := fun K hK hKV =>
    ((hTRK K hK hKV).const_mul 2).mul_const _
  have hhW : Integrable (fun x => weightFn n x * W x) (volume.restrict V) := by
    set q' := q.conjExponent with hq'
    have hpq : q'.HolderConjugate q := (Real.HolderConjugate.conjExponent hq).symm
    have hb : Integrable (fun x => 2 * ‖v‖ ^ 2 * (weightFn n x ^ q' + TR x ^ q))
        (volume.restrict V) := by
      refine Integrable.const_mul (Integrable.add (f := fun x => weightFn n x ^ q')
        (g := fun x => TR x ^ q) ?_ ?_) _
      · exact (integrable_weightFn_rpow hpq.lt.le).restrict
      · have := hTRL.integrable_norm_rpow (by simpa using hq0) ENNReal.ofReal_ne_top
        refine this.congr (Eventually.of_forall fun x => ?_)
        simp only [Real.norm_eq_abs, abs_of_nonneg (hTR0 x), ENNReal.toReal_ofReal hq0.le]
    refine hb.mono' ((continuous_weightFn.measurable.mul hWm).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    have hy := Real.young_inequality_of_nonneg (weightFn_pos x).le (hTR0 x) hpq
    have h1 : weightFn n x ^ q' / q' ≤ weightFn n x ^ q' :=
      div_le_self (by have := weightFn_pos x; positivity) hpq.lt.le
    have h2 : TR x ^ q / q ≤ TR x ^ q := div_le_self (by have := hTR0 x; positivity) hq.le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (weightFn_pos x).le (hW0 x))]
    have hv : 0 ≤ 2 * ‖v‖ ^ 2 := by positivity
    calc weightFn n x * W x = 2 * ‖v‖ ^ 2 * (weightFn n x * TR x) := by rw [hW]; ring
      _ ≤ 2 * ‖v‖ ^ 2 * (weightFn n x ^ q' + TR x ^ q) :=
        mul_le_mul_of_nonneg_left (by linarith) hv
  -- the second difference quotients
  set s : ℕ → ℝ := fun m => (r / (‖v‖ + 1)) / ((m : ℝ) + 2) with hs
  have hspos : ∀ m, 0 < s m := fun m => by positivity
  have hsv : ∀ m, s m * ‖v‖ < r := fun m => by
    have h1 : s m * (‖v‖ + 1) ≤ r / 2 := by
      rw [hs]; field_simp
      have : (2 : ℝ) ≤ m + 2 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      nlinarith
    nlinarith [hspos m]
  have hstend : Tendsto s atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hstend' : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hstend, Eventually.of_forall hspos⟩
  have hmaps : ∀ (c : ℝ), |c| * ‖v‖ < r → MapsTo (fun x => x + c • v) V (V + Metric.ball 0 r) :=
    fun c hc x hx => ⟨x, hx, c • v, by rwa [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs], rfl⟩
  have hcontshift : ∀ (c : ℝ), |c| * ‖v‖ < r → ContinuousOn (fun x => u (x + c • v)) V :=
    fun c hc => hu.comp (continuousOn_id.add continuousOn_const) (hmaps c hc)
  set f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun m => secondDiff u v (s m) with hf
  have hfcont : ∀ m, ContinuousOn (f m) V := fun m => by
    have h1 := hcontshift (s m) (by rw [abs_of_pos (hspos m)]; exact hsv m)
    have h2 := hcontshift (-s m) (by rw [abs_neg, abs_of_pos (hspos m)]; exact hsv m)
    have h2' : ContinuousOn (fun x => u (x - s m • v)) V := by
      simpa [neg_smul, ← sub_eq_add_neg] using h2
    exact (((h1.add h2').sub (continuousOn_const.mul huV)).div_const _)
  have hfm : ∀ m, AEStronglyMeasurable (f m) (volume.restrict V) := fun m =>
    (hfcont m).aestronglyMeasurable hVm
  have hfW : ∀ m, ∀ᵐ x ∂(volume.restrict V), |f m x| ≤ W x := fun m => by
    filter_upwards [ae_restrict_mem hVm, hΘ'eq, hfin] with x hxV hx hxf
    have hsm := hspos m
    have h1 := hΘ x hxV (s m • v) (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsm]; exact hsv m)
    have h2 := hΘ x hxV (-(s m • v)) (by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hsm]; exact hsv m)
    have := abs_secondDiff_le_of_taylor hxf.ne hsm h1 h2
    simpa [hf, hW, hTR, ← hx] using this
  obtain ⟨g, hgm, hgW, hglim⟩ := exists_abs_le_integral_mul_eq_of_tendsto hWm hW0
    continuous_weightFn.measurable weightFn_pos hhW hfm hfW
  refine ⟨g, hgm, ?_, ?_⟩
  · filter_upwards [hΘ'eq] with x hx
    simpa [hW, hTR, ← hx] using hgW x
  intro φ hφ hφc hφV
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hφcont : Continuous φ := hφ.continuous
  set K := tsupport φ with hKdef
  have hK : IsCompact K := hφc
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_cthickening_subset_open hV hφV
  set K₁ := Metric.cthickening δ K with hK₁
  have hK₁c : IsCompact K₁ := hK.cthickening
  have hK₁m : MeasurableSet K₁ := Metric.isClosed_cthickening.measurableSet
  have hKK₁ : K ⊆ K₁ := Metric.self_subset_cthickening K
  have hshift : ∀ (w x : EuclideanSpace ℝ (Fin n)), ‖w‖ ≤ δ → x + w ∈ K → x ∈ K₁ :=
    fun w x hw hx => Metric.mem_cthickening_of_dist_le x (x + w) δ K hx (by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg]; exact hw)
  have hφzero : ∀ y, y ∉ K → φ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  -- the bound on `D²φ`
  obtain ⟨C, hC⟩ : ∃ C, ∀ y, ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ C :=
    ((hφ2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv
      (by norm_num)).bounded_above_of_compact_support ((hφc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ))
  have hC' : ∀ y, |fderiv ℝ (fderiv ℝ φ) y v v| ≤ C * ‖v‖ * ‖v‖ := fun y => by
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ (fderiv ℝ φ) y).le_opNorm₂ v v).trans ?_
    gcongr
    exact hC y
  have hsdcont : ∀ c : ℝ, Continuous (secondDiff φ v c) := fun c => by
    unfold secondDiff; fun_prop
  -- small steps
  have hsmall : ∀ᶠ m in atTop, s m * ‖v‖ ≤ δ := by
    have hδ' : 0 < δ / (‖v‖ + 1) := div_pos hδ (by positivity)
    filter_upwards [hstend.eventually (gt_mem_nhds hδ')]
      with m hm
    rw [lt_div_iff₀ (by positivity)] at hm
    nlinarith [hspos m]
  -- the change of variables
  have hid : ∀ m, s m * ‖v‖ ≤ δ →
      ∫ x in V, f m x * φ x = ∫ x in V, u x * secondDiff φ v (s m) x := fun m hm => by
    set c := s m with hc
    have hc0 : 0 < c := hspos m
    set w : EuclideanSpace ℝ (Fin n) := c • v with hw
    have hwn : ‖w‖ ≤ δ := by rw [hw, norm_smul, Real.norm_eq_abs, abs_of_pos hc0]; exact hm
    have hwn' : ‖-w‖ ≤ δ := by rwa [norm_neg]
    have hcp : ContinuousOn (fun x => u (x + w)) V :=
      hcontshift c (by rw [abs_of_pos hc0]; exact hsv m)
    have hcm : ContinuousOn (fun x => u (x - w)) V := by
      have := hcontshift (-c) (by rw [abs_neg, abs_of_pos hc0]; exact hsv m)
      simpa [neg_smul, ← sub_eq_add_neg, hw] using this
    have I1 : IntegrableOn (fun x => u (x + w) * φ x) V :=
      integrableOn_mul_of_tsupport_subset hK hVm ((hcp.mono hφV).integrableOn_compact hK)
        hφcont subset_rfl
    have I2 : IntegrableOn (fun x => u (x - w) * φ x) V :=
      integrableOn_mul_of_tsupport_subset hK hVm ((hcm.mono hφV).integrableOn_compact hK)
        hφcont subset_rfl
    have I3 : IntegrableOn (fun x => u x * φ x) V :=
      integrableOn_mul_of_tsupport_subset hK hVm ((huV.mono hφV).integrableOn_compact hK)
        hφcont subset_rfl
    have hsupp : ∀ w' : EuclideanSpace ℝ (Fin n), ‖w'‖ ≤ δ → tsupport (fun x => φ (x + w')) ⊆ K₁ :=
      fun w' hw' => closure_minimal (fun x hx => hshift w' x hw' (subset_tsupport φ hx))
        Metric.isClosed_cthickening
    have J1 : IntegrableOn (fun x => u x * φ (x + w)) V :=
      integrableOn_mul_of_tsupport_subset hK₁c hVm ((huV.mono hδV).integrableOn_compact hK₁c)
        (hφcont.comp (continuous_id.add continuous_const)) (hsupp w hwn)
    have J2 : IntegrableOn (fun x => u x * φ (x - w)) V := by
      have := integrableOn_mul_of_tsupport_subset hK₁c hVm
        ((huV.mono hδV).integrableOn_compact hK₁c)
        (hφcont.comp (continuous_id.add continuous_const)) (hsupp (-w) hwn')
      simpa [← sub_eq_add_neg] using this
    have T1 : ∫ x in V, u x * φ (x + w) = ∫ x in V, u (x - w) * φ x :=
      setIntegral_eq_of_add_eq w (fun x => by simp)
        (fun y hy => by rw [hφzero y (fun h => hy (hφV h)), mul_zero])
        (fun x hx => by
          rw [hφzero (x + w) (fun h => hx (hδV (hshift w x hwn h))), mul_zero])
    have T2 : ∫ x in V, u x * φ (x - w) = ∫ x in V, u (x + w) * φ x :=
      setIntegral_eq_of_add_eq (-w) (fun x => by simp [sub_eq_add_neg])
        (fun y hy => by rw [hφzero y (fun h => hy (hφV h)), mul_zero])
        (fun x hx => by
          rw [sub_eq_add_neg, hφzero (x + -w) (fun h => hx (hδV (hshift (-w) x hwn' h))),
            mul_zero])
    have L1 : ∫ x in V, f m x * φ x =
        ∫ x in V, (c ^ 2)⁻¹ * ((u (x + w) * φ x + u (x - w) * φ x) - 2 * (u x * φ x)) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hf, secondDiff, ← hc, ← hw]
      ring
    have L2 : ∫ x in V, u x * secondDiff φ v c x =
        ∫ x in V, (c ^ 2)⁻¹ * ((u x * φ (x + w) + u x * φ (x - w)) - 2 * (u x * φ x)) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [secondDiff, ← hw]
      ring
    rw [L1, L2, integral_const_mul, integral_const_mul,
      integral_sub (f := fun x => u (x + w) * φ x + u (x - w) * φ x) (I1.add I2) (I3.const_mul 2),
      integral_sub (f := fun x => u x * φ (x + w) + u x * φ (x - w)) (J1.add J2) (I3.const_mul 2),
      integral_add I1 I2, integral_add J1 J2, T1, T2]
    ring
  -- dominated convergence for the test side
  have hlimit : Tendsto (fun m => ∫ x in V, u x * secondDiff φ v (s m) x) atTop
      (𝓝 (∫ x in V, u x * fderiv ℝ (fderiv ℝ φ) x v v)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (K₁.indicator fun x => |u x| * (C * ‖v‖ * ‖v‖)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun m =>
        (huV.mul (hsdcont (s m)).continuousOn).aestronglyMeasurable hVm
    · filter_upwards [hsmall] with m hm
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ K₁
      · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_secondDiff_le hφ2 hC' x (hspos m)) (abs_nonneg _)
      · have hwn : ‖s m • v‖ ≤ δ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hspos m)]; exact hm
        have hwn' : ‖-(s m • v)‖ ≤ δ := by rwa [norm_neg]
        have h1 : φ (x + s m • v) = 0 := hφzero _ fun h => hx (hshift _ x hwn h)
        have h2 : φ (x - s m • v) = 0 := by
          rw [sub_eq_add_neg]; exact hφzero _ fun h => hx (hshift _ x hwn' h)
        have h3 : φ x = 0 := hφzero _ fun h => hx (hKK₁ h)
        rw [indicator_of_notMem hx]
        simp [secondDiff, h1, h2, h3]
    · rw [integrable_indicator_iff hK₁m, IntegrableOn, Measure.restrict_restrict hK₁m,
        inter_eq_left.2 hδV]
      exact ((huV.mono hδV).abs.mul continuousOn_const).integrableOn_compact hK₁c
    · exact Eventually.of_forall fun x =>
        ((tendsto_secondDiff hφ2 x v).comp hstend').const_mul (u x)
  have hTend : Tendsto (fun m => ∫ x in V, f m x * φ x) atTop
      (𝓝 (∫ x in V, u x * fderiv ℝ (fderiv ℝ φ) x v v)) :=
    hlimit.congr' (hsmall.mono fun m hm => (hid m hm).symm)
  have hψint : Integrable (fun x => φ x ^ 2 * W x / weightFn n x) (volume.restrict V) := by
    have hψc : Continuous fun x => φ x ^ 2 / weightFn n x :=
      (hφcont.pow 2).div continuous_weightFn fun x => (weightFn_pos x).ne'
    have hψs : tsupport (fun x => φ x ^ 2 / weightFn n x) ⊆ K :=
      closure_minimal (fun x hx => subset_tsupport φ fun h0 => hx (by simp [h0]))
        (isClosed_tsupport φ)
    have := integrableOn_mul_of_tsupport_subset hK hVm (hWK K hK hφV) hψc hψs
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only
    ring
  exact (hglim φ _ hφcont.aestronglyMeasurable hψint hTend).symm

end Direction

section Main

variable {n : ℕ}


/-- An `L^q(V)` function, `q ≥ 1`, is integrable on every compact subset of `V`. -/
theorem integrableOn_of_memLp_restrict {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {V K : Set (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hF : MemLp F p (volume.restrict V)) (hK : IsCompact K) (hKV : K ⊆ V) : IntegrableOn F K := by
  have hK' := hF.restrict K
  rw [Measure.restrict_restrict hK.measurableSet, inter_eq_left.2 hKV] at hK'
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  exact hK'.integrable hp

/-- **Lemma W** (`w2p:lem:W`, from pointwise paraboloids to `W^{2,q}`). Let `V ⊆ ℝⁿ` be open,
`r > 0`, `u ∈ C¹(V + B_r)`, and let `Θ : V → [0, ∞]` satisfy
`|u (x + z) - u x - ∇u (x) · z| ≤ Θ (x) |z|²` for `x ∈ V`, `|z| < r`. If `1 < q < ∞` and `Θ` is
measurable with `Θ ∈ L^q(V)` (`MemLp Θ (ENNReal.ofReal q) (volume.restrict V)`), then for all
`i, j` the distributional second derivative `D_{ij} u` on `V` is a function `H ∈ L^q(V)` with
`‖H‖_{L^q(V)} ≤ 2 ‖Θ‖_{L^q(V)}`. -/
theorem exists_hasWeakDerivOn_of_pointwise_paraboloid {V : Set (EuclideanSpace ℝ (Fin n))}
    (hV : IsOpen V) {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 1 u (V + Metric.ball 0 r))
    {Θ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hΘ : ∀ x ∈ V, ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ < r →
      ENNReal.ofReal |u (x + z) - u x - fderiv ℝ u x z| ≤ Θ x * ENNReal.ofReal (‖z‖ ^ 2))
    {q : ℝ} (hq : 1 < q) (hΘq : MemLp Θ (ENNReal.ofReal q) (volume.restrict V)) :
    ∀ i j : Fin n, ∃ H : EuclideanSpace ℝ (Fin n) → ℝ,
      MongeAmpere.HasWeakDerivOn V u ![i, j] H ∧
      MemLp H (ENNReal.ofReal q) (volume.restrict V) ∧
      eLpNorm H (ENNReal.ofReal q) (volume.restrict V) ≤
        2 * eLpNorm Θ (ENNReal.ofReal q) (volume.restrict V) := by
  intro i j
  have hVm : MeasurableSet V := hV.measurableSet
  have hVsub : V ⊆ V + Metric.ball 0 r := fun x hx =>
    ⟨x, hx, 0, Metric.mem_ball_self hr, add_zero x⟩
  have hcont : ContinuousOn u (V + Metric.ball 0 r) := hu.continuousOn
  have huV : ContinuousOn u V := hcont.mono hVsub
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq.le
  have hTRL := memLp_toReal_of_memLp hΘq
  set e : Fin n → EuclideanSpace ℝ (Fin n) := fun k => EuclideanSpace.single k (1 : ℝ) with he
  have hen : ∀ k, ‖e k‖ = 1 := fun k => by simp [he]
  set vp := e i + e j with hvp
  set vm := e i - e j with hvm
  have hpar : ‖vp‖ ^ 2 + ‖vm‖ ^ 2 = 4 := by
    rw [hvp, hvm, norm_add_sq_real, norm_sub_sq_real, hen, hen]; ring
  obtain ⟨Gp, hGpm, hGpb, hGp⟩ := exists_weakSecondDeriv_dir hV hr hcont hΘ hq hΘq vp
  obtain ⟨Gm, hGmm, hGmb, hGm⟩ := exists_weakSecondDeriv_dir hV hr hcont hΘ hq hΘq vm
  have hGL : ∀ (G : EuclideanSpace ℝ (Fin n) → ℝ) (v : EuclideanSpace ℝ (Fin n)),
      StronglyMeasurable G →
      (∀ᵐ x ∂(volume.restrict V), |G x| ≤ 2 * (Θ x).toReal * ‖v‖ ^ 2) →
      MemLp G (ENNReal.ofReal q) (volume.restrict V) := fun G v hG hb =>
    MemLp.of_le ((hTRL.const_mul 2).mul_const (‖v‖ ^ 2)) hG.aestronglyMeasurable
      (hb.mono fun x hx => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        exact hx.trans (le_abs_self _))
  have hGpL := hGL Gp vp hGpm hGpb
  have hGmL := hGL Gm vm hGmm hGmb
  set H : EuclideanSpace ℝ (Fin n) → ℝ := fun x => (Gp x - Gm x) / 4 with hH
  have hHm : StronglyMeasurable H :=
    ((hGpm.measurable.sub hGmm.measurable).div_const 4).stronglyMeasurable
  have hHb : ∀ᵐ x ∂(volume.restrict V), |H x| ≤ 2 * (Θ x).toReal := by
    filter_upwards [hGpb, hGmb] with x h1 h2
    rw [hH, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_iff₀ (by norm_num)]
    calc |Gp x - Gm x| ≤ |Gp x| + |Gm x| := abs_sub _ _
      _ ≤ 2 * (Θ x).toReal * ‖vp‖ ^ 2 + 2 * (Θ x).toReal * ‖vm‖ ^ 2 := add_le_add h1 h2
      _ = 2 * (Θ x).toReal * 4 := by rw [← mul_add, hpar]
  have hHn : eLpNorm H (ENNReal.ofReal q) (volume.restrict V) ≤
      2 * eLpNorm Θ (ENNReal.ofReal q) (volume.restrict V) := by
    rw [← eLpNorm_const_mul_ennreal hΘq.aestronglyMeasurable]
    refine eLpNorm_mono_eNorm_ae hHm.aestronglyMeasurable ?_
    filter_upwards [hHb] with x hx
    rw [Real.eNorm_eq_ofReal_abs, eNorm_eq_self]
    calc ENNReal.ofReal |H x| ≤ ENNReal.ofReal (2 * (Θ x).toReal) := ENNReal.ofReal_le_ofReal hx
      _ = 2 * ENNReal.ofReal (Θ x).toReal := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      _ ≤ 2 * Θ x := by gcongr; exact ENNReal.ofReal_toReal_le
  have hHL : MemLp H (ENNReal.ofReal q) (volume.restrict V) :=
    (memLp_iff_eLpNorm_of_ne_zero (by simp; linarith)).2
      (lt_of_le_of_lt hHn (ENNReal.mul_lt_top (by norm_num) hΘq.eLpNorm_lt_top))
  refine ⟨H, ⟨huV.locallyIntegrableOn hVm, ?_, ?_⟩, hHL, hHn⟩
  · exact (locallyIntegrableOn_iff hV.isLocallyClosed).2 fun K hKV hK =>
      integrableOn_of_memLp_restrict hq1 hHL hK hKV
  intro φ hφ hφc hφV
  have hK : IsCompact (tsupport φ) := hφc
  have hφcont : Continuous φ := hφ.continuous
  have hD2c : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
    (hφ.fderiv_right (m := 1) (by simp)).continuous_fderiv (by simp)
  have hD2s : ∀ v : EuclideanSpace ℝ (Fin n),
      tsupport (fun x => fderiv ℝ (fderiv ℝ φ) x v v) ⊆ tsupport φ := fun v =>
    closure_minimal (fun x hx => tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ
      (subset_tsupport _ fun h0 => hx (by simp [h0])))) (isClosed_tsupport φ)
  have hIu : ∀ v : EuclideanSpace ℝ (Fin n),
      IntegrableOn (fun x => u x * fderiv ℝ (fderiv ℝ φ) x v v) V := fun v =>
    integrableOn_mul_of_tsupport_subset hK hVm ((huV.mono hφV).integrableOn_compact hK)
      ((hD2c.clm_apply continuous_const).clm_apply continuous_const) (hD2s v)
  have hIG : ∀ G : EuclideanSpace ℝ (Fin n) → ℝ, MemLp G (ENNReal.ofReal q) (volume.restrict V) →
      IntegrableOn (fun x => G x * φ x) V := fun G hG =>
    integrableOn_mul_of_tsupport_subset hK hVm (integrableOn_of_memLp_restrict hq1 hG hK hφV)
      hφcont subset_rfl
  have hpol : ∀ x, u x * iteratedFDeriv ℝ 2 φ x (fun l => EuclideanSpace.single (![i, j] l) 1) =
      (u x * fderiv ℝ (fderiv ℝ φ) x vp vp - u x * fderiv ℝ (fderiv ℝ φ) x vm vm) / 4 := by
    intro x
    have hsym := (hφ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h := hsym (e j) (e i)
    simp only [hvp, hvm, map_add, map_sub, add_apply, sub_apply]
    simp only [he] at h ⊢
    rw [h]
    ring
  rw [integral_congr_ae (Eventually.of_forall hpol), integral_div,
    integral_sub (hIu vp) (hIu vm), hGp φ hφ hφc hφV, hGm φ hφ hφc hφV,
    ← integral_sub (hIG Gp hGpL) (hIG Gm hGmL), ← integral_div]
  norm_num
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [hH]
  ring

end Main

end MongeAmpere

end
