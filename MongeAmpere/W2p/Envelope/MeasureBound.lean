/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.W2p.Envelope.LocalMaps
public import MongeAmpere.W2p.Envelope.ChangeOfVariables
import MongeAmpere.W2p.Envelope.ContactSetCarriesMeasure
import MongeAmpere.W2p.Envelope.DensityDirections
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Order.Disjointed
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Lemma 5 of the `W^{2,p}` estimates

Lemma 5 (`w2p:lem:5`): for a bounded convex domain `Ω`, `u ∈ C(closure Ω)` convex with `MA_u ≤ Λ`,
`v ∈ C(closure Ω) ∩ C²(Ω)` with `D²v > 0`, `Γ = Γ(u - v)` and `C = {Γ = u - v}`,
`MA_Γ(E) ≤ ∫_{E ∩ C} (Λ^{1/n} - (det D²v)^{1/n})_+^n` for every Borel `E ⊆ Ω`.

* `EnvelopeSetting.volume_subgradientImage_le_of_subset_ball`: Step 6 for `E ⊆ C ∩ int K`, `K` a
  closed ball (`w2p:lem5:step6`, assembling Steps 2–5).
* `volume_subgradientImage_convexEnvelopeOnClosure_le`: Lemma 5 (`w2p:lem:5`).

The classical input (F3)(ii) (`w2p:F:area.lipschitz`) is an explicit hypothesis `hF3`, the public
statement `MongeAmpere.nullMeasurableSet_image_and_volume_image_le_of_lipschitzWith` verbatim
(`LipschitzImageVolumeBound`).
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped InnerProductSpace NNReal ENNReal

variable {n : ℕ}

/-- `Λ (1 - (d / Λ)^{1/n})_+^n = (Λ^{1/n} - d^{1/n})_+^n` for `d ≥ 0`, `Λ > 0`. -/
theorem mul_max_one_sub_rpow_pow [NeZero n] {Λ d : ℝ} (hΛ : 0 < Λ) (hd : 0 ≤ d) :
    Λ * max (1 - (d / Λ) ^ (1 / (n : ℝ))) 0 ^ n =
      max (Λ ^ (1 / (n : ℝ)) - d ^ (1 / (n : ℝ))) 0 ^ n := by
  set a := Λ ^ (1 / (n : ℝ))
  have ha : 0 < a := Real.rpow_pos_of_pos hΛ _
  have han : a ^ n = Λ := by
    simp only [a, one_div]
    exact Real.rpow_inv_natCast_pow hΛ.le (NeZero.ne n)
  rw [Real.div_rpow hd hΛ.le]
  change Λ * max (1 - d ^ (1 / (n : ℝ)) / a) 0 ^ n = max (a - d ^ (1 / (n : ℝ))) 0 ^ n
  rw [← han, ← mul_pow, mul_max_of_nonneg _ _ ha.le, mul_zero, mul_sub, mul_one,
    mul_div_cancel₀ _ ha.ne']

namespace EnvelopeSetting

variable {Ω : Set (EuclideanSpace ℝ (Fin n))} {Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
  (hc : EnvelopeSetting Ω Λ u v)
include hc

/-- `det D²v ≥ 0` in `Ω`. -/
theorem det_hessian_nonneg {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    0 ≤ (fderiv ℝ (gradient v) x).det := by
  refine @det_nonneg_of_isSymmetric n
    (fderiv ℝ (gradient v) x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (fun a b => by simpa using hessian_inner_symm (hc.contDiffAt_v hx) a b) fun h => ?_
  rcases eq_or_ne h 0 with rfl | h0
  · simp
  · simpa using (hc.v_pos x hx h h0).le

variable {c₀ : EuclideanSpace ℝ (Fin n)} {r₀ : ℝ}

/-- **Lemma 5, Step 6** (`w2p:lem5:step6`) for `E ⊆ C ∩ int K`, `K = closedBall c₀ r₀` with
`closedBall c₀ (2 r₀) ⊆ Ω`: with `F = ∂ψ(E)`, `MA_Γ(E) = |Π(F)| ≤ ∫_F det DΠ ≤ ∫_F Φ ∘ X ≤
Λ ∫_E Φ = ∫_E (Λ^{1/n} - (det D²v)^{1/n})_+^n`. Consumes Steps 2–5 and the three applications
of (F3)(ii) (`w2p:lem5:step4#apply-area` is not needed: (push) uses only outer measure). -/
theorem volume_subgradientImage_le_of_subset_ball [NeZero n] (hF3 : LipschitzImageVolumeBound)
    (hr₀ : 0 < r₀)
    (hball : closedBall c₀ (2 * r₀) ⊆ Ω) {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : MeasurableSet E) (hEC : ∀ x ∈ E, hc.Γ x = u x - v x) (hEb : E ⊆ ball c₀ r₀) :
    volume (MongeAmpere.subgradientImage Ω hc.Γ E) ≤
      ∫⁻ x in E, ENNReal.ofReal
        (max (Λ ^ (1 / (n : ℝ)) - (fderiv ℝ (gradient v) x).det ^ (1 / (n : ℝ))) 0 ^ n) := by
  set K := closedBall c₀ r₀
  have hKΩ : K ⊆ Ω := (closedBall_subset_closedBall (by linarith)).trans hball
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hKne : K.Nonempty := ⟨c₀, mem_closedBall_self hr₀.le⟩
  have hEΩ : E ⊆ Ω := hEb.trans (ball_subset_closedBall.trans hKΩ)
  set ψ := fun y => hc.Γ y + v y
  have hψc : ContinuousOn ψ K := (hc.ψ_convexOn.continuousOn hc.isOpen).mono hKΩ
  obtain ⟨c, hcpos, hconv⟩ := hc.exists_convexOn_sub_mul_norm_sq hr₀ hball
  -- Step 3: the map `X`
  set X := maximizerOn K ψ
  have hXlip : LipschitzWith (Real.toNNReal (2 * c)⁻¹) X :=
    lipschitzWith_maximizerOn hKc hKne hψc hcpos hconv
  have hXK : ∀ q, X q ∈ K := fun q => (maximizerOn_spec hKc hKne hψc q).1
  -- the Lipschitz map `Π`
  obtain ⟨Lv, hLv0, hLv⟩ := hc.exists_norm_gradient_sub_le hr₀ hball
  set P := fun q => q - gradient v (X q)
  have hPlip : LipschitzWith (Real.toNNReal (1 + Lv * (2 * c)⁻¹)) P := by
    refine LipschitzWith.of_dist_le_mul fun q₁ q₂ => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    calc ‖P q₁ - P q₂‖ = ‖(q₁ - q₂) - (gradient v (X q₁) - gradient v (X q₂))‖ := by
          simp only [P]; congr 1; abel
      _ ≤ ‖q₁ - q₂‖ + ‖gradient v (X q₁) - gradient v (X q₂)‖ := norm_sub_le _ _
      _ ≤ ‖q₁ - q₂‖ + Lv * ((2 * c)⁻¹ * ‖q₁ - q₂‖) := by
          gcongr
          exact (hLv _ (hXK _) _ (hXK _)).trans (mul_le_mul_of_nonneg_left
            (norm_maximizerOn_sub_le hKc hKne hψc hcpos hconv q₁ q₂) hLv0)
      _ = (1 + Lv * (2 * c)⁻¹) * ‖q₁ - q₂‖ := by ring
  -- Step 4: `F = ∂ψ(E)`
  set F := MongeAmpere.subgradientImage Ω ψ E
  have hFm : NullMeasurableSet F volume := by
    have := MongeAmpere.nullMeasurableSet_subgradientImage_inter_interior hc.ψ_convexOn hKc hKne hKΩ
      hψc hE
    rwa [interior_closedBall c₀ hr₀.ne', inter_eq_left.2 hEb] at this
  have hFX : ∀ q ∈ F, X q ∈ E ∧ IsSupportingAt Ω ψ (X q) q := by
    rintro q ⟨x, ⟨hxE, -⟩, hq⟩
    have := maximizerOn_eq_of_isSupportingAt hKΩ hKc hKne hψc hcpos hconv
      (ball_subset_closedBall (hEb hxE)) hq
    have hXq : X q = x := this
    rw [hXq]
    exact ⟨hxE, hq⟩
  have hpush : ∀ F' ⊆ F, volume F' ≤ ENNReal.ofReal Λ * volume (X '' F') := fun F' hF' =>
    hc.volume_le_mul_volume_image fun q hq =>
      ⟨hEΩ (hFX q (hF' hq)).1, hc.isSupportingAt_u (hEC _ (hFX q (hF' hq)).1) (hFX q (hF' hq)).2⟩
  have hPF : ∀ q ∈ F, IsSupportingAt Ω hc.Γ (X q) (P q) := fun q hq =>
    hc.isSupportingAt_Γ (hEΩ (hFX q hq).1) (hFX q hq).2
  have hΓE : MongeAmpere.subgradientImage Ω hc.Γ E ⊆ P '' F := by
    rintro p ⟨x, ⟨hxE, hxΩ⟩, hp⟩
    have hq : IsSupportingAt Ω ψ x (p + gradient v x) := hc.isSupportingAt_ψ hxΩ hp
    have hXq : X (p + gradient v x) = x := maximizerOn_eq_of_isSupportingAt hKΩ hKc hKne hψc
      hcpos hconv (ball_subset_closedBall (hEb hxE)) hq
    exact ⟨p + gradient v x, ⟨x, ⟨hxE, hxΩ⟩, hq⟩, by simp only [P, hXq, add_sub_cancel_right]⟩
  have hmono : ∀ q₁ ∈ F, ∀ q₂ ∈ F, 0 ≤ ⟪P q₁ - P q₂, X q₁ - X q₂⟫_ℝ := fun q₁ h₁ q₂ h₂ =>
    inner_sub_nonneg_of_isSupportingAt (hEΩ (hFX q₁ h₁).1) (hEΩ (hFX q₂ h₂).1) (hPF q₁ h₁)
      (hPF q₂ h₂)
  have hfinXF : volume (X '' F) ≠ ∞ :=
    ne_top_of_le_ne_top hKc.measure_lt_top.ne (measure_mono (image_subset_iff.2 fun q _ => hXK q))
  -- Step 3: `S = DX ≥ 0` symmetric
  have hSs : ∀ q, DifferentiableAt ℝ X q → ∀ a b,
      ⟪fderiv ℝ X q a, b⟫_ℝ = ⟪a, fderiv ℝ X q b⟫_ℝ := fun q hq =>
    inner_fderiv_maximizerOn_symm hKc hKne hψc hcpos hconv hq.hasFDerivAt
  have hSp : ∀ q, DifferentiableAt ℝ X q → ∀ h, 0 ≤ ⟪fderiv ℝ X q h, h⟫_ℝ := fun q hq =>
    inner_fderiv_maximizerOn_self_nonneg hKc hKne hψc hcpos hconv hq.hasFDerivAt
  have hdetX : ∀ q, DifferentiableAt ℝ X q → 0 ≤ (fderiv ℝ X q).det := fun q hq =>
    @det_nonneg_of_isSymmetric n
      (fderiv ℝ X q : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
      (fun a b => by simpa using hSs q hq a b) (fun h => by simpa using hSp q hq h)
  -- Step 5
  have h5i := ae_inv_le_det_fderiv hF3 hc.pos hXlip hFm hfinXF hpush hdetX
  set Φ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => max (1 - ((fderiv ℝ (gradient v) x).det / Λ) ^ (1 / (n : ℝ))) 0 ^ n
  have hpt : ∀ᵐ q ∂volume, q ∈ F → |(fderiv ℝ P q).det| ≤ Φ (X q) := by
    filter_upwards [h5i, LipschitzWith.ae_differentiableAt hXlip, ae_exists_mem_dir_near hFm]
      with q h1 h2 h3 hqF
    have hS : HasFDerivAt X (fderiv ℝ X q) q := h2.hasFDerivAt
    have hxΩ : X q ∈ Ω := hEΩ (hFX q hqF).1
    have hW : HasFDerivAt (gradient v) (fderiv ℝ (gradient v) (X q)) (X q) :=
      (differentiableAt_gradient (hc.contDiffAt_v hxΩ)).hasFDerivAt
    have hP : HasFDerivAt P (ContinuousLinearMap.id ℝ _ -
        (fderiv ℝ (gradient v) (X q)).comp (fderiv ℝ X q)) q :=
      (hasFDerivAt_id q).sub (hW.comp q hS)
    rw [hP.fderiv]
    refine abs_det_id_sub_comp_le hc.pos (hSs q h2) (hSp q h2)
      (fun a b => hessian_inner_symm (hc.contDiffAt_v hxΩ) a b) (fun h => ?_)
      (inner_sub_comp_nonneg hS hP hmono hqF (h3 hqF)) (h1 hqF h2)
    rcases eq_or_ne h 0 with rfl | h0
    · simp
    · exact (hc.v_pos _ hxΩ h h0).le
  -- Step 6
  have hΦm : Measurable fun x => ENNReal.ofReal (Φ x) := by
    have hd : Measurable fun x => (fderiv ℝ (gradient v) x).det :=
      ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ _)
    exact ENNReal.measurable_ofReal.comp
      (((measurable_const.sub ((hd.div_const Λ).pow_const _)).max measurable_const).pow_const n)
  calc volume (MongeAmpere.subgradientImage Ω hc.Γ E) ≤ volume (P '' F) := measure_mono hΓE
    _ ≤ ∫⁻ q in F, ENNReal.ofReal |(fderiv ℝ P q).det| := (hF3 hPlip hFm).2
    _ ≤ ∫⁻ q in F, ENNReal.ofReal (Φ (X q)) :=
        lintegral_mono_ae ((ae_restrict_iff'₀ hFm).2
          (hpt.mono fun q h hq => ENNReal.ofReal_le_ofReal (h hq)))
    _ ≤ ENNReal.ofReal Λ * ∫⁻ x in E, ENNReal.ofReal (Φ x) :=
        setLIntegral_comp_le (LipschitzWith.continuous hXlip).measurable hpush
          (fun q hq => (hFX q hq).1) hΦm
    _ = ∫⁻ x in E, ENNReal.ofReal (Λ * Φ x) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1; ext x
        rw [ENNReal.ofReal_mul hc.pos.le]
    _ = _ := by
        refine setLIntegral_congr_fun hE fun x hx => ?_
        simp only [Φ]
        rw [mul_max_one_sub_rpow_pow hc.pos (hc.det_hessian_nonneg (hEΩ hx))]

end EnvelopeSetting

/-- **Lemma 5** (`w2p:lem:5`). Let `Ω ⊆ ℝⁿ` be a bounded convex domain, `Λ > 0`, `u ∈ C(closure Ω)`
convex with `MA_u ≤ Λ` in `Ω` (`hMA`: `|∂u(G)| ≤ Λ |G|` for Borel `G ⊆ Ω`, i.e.
`MAMeasureLE Ω u Λ` of Definition 0.2), `v ∈ C(closure Ω) ∩ C²(Ω)` with `D²v > 0` in `Ω`,
`Γ = Γ(u - v)` the convex envelope over `closure Ω` (`w2p:sec:2#convex-envelope`), and
`C = {x ∈ Ω | Γ(x) = u(x) - v(x)}` the contact set. Then for every Borel `E ⊆ Ω`,
`MA_Γ(E) = |∂Γ(E)| ≤ ∫_{E ∩ C} (Λ^{1/n} - (det D²v)^{1/n})_+^n dx`.

The classical input (F3)(ii) is the explicit hypothesis `hF3`
(`MongeAmpere.nullMeasurableSet_image_and_volume_image_le_of_lipschitzWith`, verbatim). Graph
dependencies: `w2p:sec:2#convex-envelope`, `w2p:def:alex`, `w2p:lem5:step6` (and through it Steps
1–5). -/
theorem volume_subgradientImage_convexEnvelopeOnClosure_le
    (hF3 : ∀ {n : ℕ} {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ≥0},
      LipschitzWith L Φ → ∀ {F : Set (EuclideanSpace ℝ (Fin n))}, NullMeasurableSet F volume →
        NullMeasurableSet (Φ '' F) volume ∧
          volume (Φ '' F) ≤ ∫⁻ q in F, ENNReal.ofReal |(fderiv ℝ Φ q).det|)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hΩb : Bornology.IsBounded Ω) {Λ : ℝ} (hΛ : 0 < Λ) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContinuousOn u (closure Ω)) (huc : ConvexOn ℝ Ω u)
    (hMA : ∀ G : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet G → G ⊆ Ω →
      volume (MongeAmpere.subgradientImage Ω u G) ≤ ENNReal.ofReal Λ * volume G)
    (hv : ContinuousOn v (closure Ω)) (hv2 : ContDiffOn ℝ 2 v Ω)
    (hvpos : ∀ x ∈ Ω, ∀ h : EuclideanSpace ℝ (Fin n), h ≠ 0 →
      0 < ⟪fderiv ℝ (gradient v) x h, h⟫_ℝ)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : MeasurableSet E) (hEΩ : E ⊆ Ω) :
    volume (MongeAmpere.subgradientImage Ω (convexEnvelopeOnClosure Ω (u - v)) E) ≤
      ∫⁻ x in E ∩ {x ∈ Ω | convexEnvelopeOnClosure Ω (u - v) x = u x - v x},
        ENNReal.ofReal
          (max (Λ ^ (1 / (n : ℝ)) - (fderiv ℝ (gradient v) x).det ^ (1 / (n : ℝ))) 0 ^ n) := by
  have hc : EnvelopeSetting Ω Λ u v := ⟨hΩo, hΩc, hΩb, hΛ, hu, huc, hMA, hv, hv2, hvpos⟩
  change volume (MongeAmpere.subgradientImage Ω hc.Γ E) ≤ _
  set C := {x ∈ Ω | hc.Γ x = u x - v x} with hC_def
  set f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x => ENNReal.ofReal
    (max (Λ ^ (1 / (n : ℝ)) - (fderiv ℝ (gradient v) x).det ^ (1 / (n : ℝ))) 0 ^ n)
  change _ ≤ ∫⁻ x in E ∩ C, f x
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- dimension zero: the space is a point, `C = Ω` and the integrand is `1`
    rcases E.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp [MongeAmpere.subgradientImage]
    have hall : ∀ x : EuclideanSpace ℝ (Fin 0), x = x₀ := fun x => Subsingleton.elim _ _
    have hEC : E ∩ C = univ := by
      refine eq_univ_of_forall fun x => ?_
      rw [hall x]
      refine ⟨hx₀, hEΩ hx₀, le_antisymm (hc.Γ_le (subset_closure (hEΩ hx₀))) ?_⟩
      have := le_convexEnvelopeOnClosure (Ω := Ω) (v₀ := u - v) (p := 0) (c := u x₀ - v x₀)
        (fun y _ => by rw [hall y]; simp) (subset_closure (hEΩ hx₀))
      simpa using this
    have hf : ∀ x, f x = 1 := fun x => by simp [f]
    simp only [hEC, hf, Measure.restrict_univ, lintegral_one]
    exact measure_mono (μ := volume) (subset_univ _)
  have : NeZero n := ⟨hn.ne'⟩
  rcases Ω.eq_empty_or_nonempty with hΩe | hne
  · have : E = ∅ := eq_empty_of_subset hEΩ hΩe
    simp [this, MongeAmpere.subgradientImage]
  -- `C` is measurable
  have hΓcont : ContinuousOn hc.Γ Ω := hc.Γ_convexOn.continuousOn hΩo
  have hCm : MeasurableSet C := by
    have hopen : IsOpen (Ω ∩ (fun x => hc.Γ x - (u x - v x)) ⁻¹' {y | y ≠ 0}) :=
      (hΓcont.sub ((hu.sub hv).mono subset_closure)).isOpen_inter_preimage hΩo isOpen_ne
    have : C = Ω \ (Ω ∩ (fun x => hc.Γ x - (u x - v x)) ⁻¹' {y | y ≠ 0}) := by
      ext x
      simp [C, sub_eq_zero]
    rw [this]
    exact hΩo.measurableSet.diff hopen.measurableSet
  -- Step 1: the part off the contact set is null
  have h1 : volume (MongeAmpere.subgradientImage Ω hc.Γ (E \ C)) = 0 := by
    refine measure_mono_null (MongeAmpere.subgradientImage_mono ?_)
      (volume_subgradientImage_diff_contact_eq_zero hΩo hΩc hΩb hc.v₀_cont)
    rintro x ⟨hxE, hxC⟩
    exact ⟨hEΩ hxE, fun h => hxC h⟩
  -- the part on the contact set, by a countable disjoint cover
  obtain ⟨cs, rs, hrs, hsub, hcov⟩ := exists_seq_closedBall_subset hΩo hne
  set A : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun j => E ∩ C ∩ ball (cs j) (rs j)
  set D := disjointed A
  have hDm : ∀ j, MeasurableSet (D j) :=
    MeasurableSet.disjointed fun j => (hE.inter hCm).inter measurableSet_ball
  have hDU : ⋃ j, D j = E ∩ C := by
    rw [iUnion_disjointed]
    ext x
    simp only [A, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨j, h, -⟩; exact h
    · intro h
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov (hEΩ h.1))
      exact ⟨j, h, hj⟩
  have h2 : volume (MongeAmpere.subgradientImage Ω hc.Γ (E ∩ C)) ≤ ∫⁻ x in E ∩ C, f x := by
    rw [← hDU, MongeAmpere.subgradientImage_iUnion, lintegral_iUnion hDm (disjoint_disjointed A)]
    refine (measure_iUnion_le _).trans (tsum_le_tsum fun j => ?_)
    have hDA : D j ⊆ A j := disjointed_subset A j
    exact hc.volume_subgradientImage_le_of_subset_ball hF3 (hrs j) (hsub j) (hDm j)
      (fun x hx => (hDA hx).1.2.2) (fun x hx => (hDA hx).2)
  calc volume (MongeAmpere.subgradientImage Ω hc.Γ E)
      ≤ volume (MongeAmpere.subgradientImage Ω hc.Γ (E \ C) ∪ MongeAmpere.subgradientImage Ω hc.Γ
          (E ∩ C)) := by
        refine measure_mono ?_
        rintro p ⟨x, ⟨hxE, hxΩ⟩, hp⟩
        by_cases hxC : x ∈ C
        · exact Or.inr ⟨x, ⟨⟨hxE, hxC⟩, hxΩ⟩, hp⟩
        · exact Or.inl ⟨x, ⟨⟨hxE, hxC⟩, hxΩ⟩, hp⟩
    _ ≤ volume (MongeAmpere.subgradientImage Ω hc.Γ (E \ C)) +
        volume (MongeAmpere.subgradientImage Ω hc.Γ (E ∩ C)) := measure_union_le _ _
    _ ≤ ∫⁻ x in E ∩ C, f x := by rw [h1, zero_add]; exact h2

end MongeAmpere

end
