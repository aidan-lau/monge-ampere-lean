/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.W2p.ContactSet.ModelComparison
public import MongeAmpere.W2p.ContactSet.ModelUniformConvexity
public import MongeAmpere.Convex.ClosureConvexEnvelope
public import MongeAmpere.Statements.InteriorW2p.IsSmoothUniformlyConvexDomain
public import MongeAmpere.Statements.InteriorC1Alpha.SubgradientImage
import MongeAmpere.W2p.Envelope.MeasureBound
import MongeAmpere.W2p.Envelope.ChangeOfVariables
import MongeAmpere.Viscosity.Alexandrov.RelativeSubdifferential
import MongeAmpere.Viscosity.Alexandrov.AlexandrovOfViscosity
import MongeAmpere.Viscosity.ClassicalSolution
import MongeAmpere.W2p.InnerParallelSet
import MongeAmpere.Convex.ConvexGeometry
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Lemma 6: the contact set of `Γ(u - w/2)` has almost full measure

Lemma 6 (`w2p:lem:6`) and its Steps 1–3 and 5 (Step 4 is `volume_innerParallel_add_ge` in
`W2p/ContactSet/ModelUniformConvexity.lean`).

Context (LEM6-CTX): `(Ω, u)` satisfies `(H_ε)` (`IsNearUnitSolution ε Ω u`), `w = w_Ω` with the
Lemma M bound `‖D²w‖ ≤ C_P(n, ρ)` on `Ω_ρ` (`IsModelSolution Ω w`, `HasModelHessianBound CP Ω w`,
`C_P ≥ 1`), `Γ = Γ(u - w/2)` the convex envelope over `closure Ω` (`convexEnvelopeOnClosure`),
`C = {x ∈ Ω | Γ(x) = u(x) - w(x)/2}` the contact set, `η = ε n²/2`, `c_ρ = C_P(n, ρ)^{1-n}/4`
(`unifConvConst`) and `r = (3η/c_ρ)^{1/2}`.

The proved inputs (F3)(ii) (through Lemma 5) and (F7) (through Lemma 3(b)) enter as explicit
hypotheses `hF3`, `hF7`, their public statements verbatim.

* `lem6_step1` (`w2p:lem6:step1`), `lem6_step2` (`w2p:lem6:step2`), `lem6_step3`
  (`w2p:lem6:step3`), `lem6_step5` (`w2p:lem6:step5`), `volume_diff_contact_div_le` (`w2p:lem:6`).
-/

@[expose] public section

namespace MongeAmpere

/-- The constant `C_6(n, ρ) = 2n (1 + n (3/(2 c_ρ))^{1/2})` of Lemma 6 (`w2p:lem:6`). -/
noncomputable def lem6Const (CP : ℝ → ℝ) (n : ℕ) (ρ : ℝ) : ℝ :=
  2 * n * (1 + n * Real.sqrt (3 / (2 * unifConvConst CP n ρ)))

end MongeAmpere

end

public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped InnerProductSpace ENNReal NNReal ContDiff


variable {n : ℕ}

/-! ### Helpers -/

/-- For `f, g` continuous on the open set `Ω`, `{x ∈ Ω | f x = g x}` is measurable. -/
theorem measurableSet_setOf_mem_eq {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω) :
    MeasurableSet {x ∈ Ω | f x = g x} := by
  have hopen : IsOpen (Ω ∩ (fun x => f x - g x) ⁻¹' {0}ᶜ) :=
    (hf.sub hg).isOpen_inter_preimage hΩo isOpen_compl_singleton
  have heq : {x ∈ Ω | f x = g x} = Ω \ (Ω ∩ (fun x => f x - g x) ⁻¹' {0}ᶜ) := by
    ext x
    constructor
    · rintro ⟨hx, hfx⟩
      exact ⟨hx, fun h => h.2 (by simp [hfx])⟩
    · rintro ⟨hx, hnot⟩
      refine ⟨hx, ?_⟩
      by_contra hne
      exact hnot ⟨hx, fun h => hne (sub_eq_zero.1 h)⟩
  rw [heq]
  exact hΩo.measurableSet.diff hopen.measurableSet

/-- The Hessian of `w/2` is half the Hessian of `w` in `Ω`. -/
theorem IsModelSolution.hessian_half {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : IsModelSolution Ω w) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Ω) :
    fderiv ℝ (gradient fun y => w y / 2) x = (1 / 2 : ℝ) • fderiv ℝ (gradient w) x := by
  have hx2 : ContDiffAt ℝ 2 w x := (hw.2.1.of_le (by norm_num)).contDiffAt (hΩo.mem_nhds hx)
  have hfun : (fun y => w y / 2) = fun y => (1 / 2 : ℝ) * w y + 0 := by
    funext y; ring
  have h := hessian_const_mul_add hx2 (1 / 2) 0
  rw [hessian_def, ← hfun] at h
  exact h

/-- The volume of a subset of `Ω ⊆ Bₙ` is finite. -/
private theorem volume_lt_top_of_subset {Ω S : Set (EuclideanSpace ℝ (Fin n))}
    (hBn : Ω ⊆ ball 0 n) (hS : S ⊆ Ω) : volume S < ⊤ :=
  (measure_mono (hS.trans hBn)).trans_lt measure_ball_lt_top

/-- `√(3 (ε n²/2) / c) = n (3/(2c))^{1/2} ε^{1/2}`. -/
private theorem sqrt_eq_mul {ε c : ℝ} (hc : 0 < c) :
    Real.sqrt (3 * (ε * (n : ℝ) ^ 2 / 2) / c) =
      n * Real.sqrt (3 / (2 * c)) * Real.sqrt ε := by
  have h : 3 * (ε * (n : ℝ) ^ 2 / 2) / c = (n : ℝ) ^ 2 * (3 / (2 * c)) * ε := by
    field_simp
  rw [h, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (Nat.cast_nonneg n)]

/-! ### Step 1 -/

/-- **Lemma 6, Step 1** (`w2p:lem6:step1`). Under LEM6-CTX, with `a = (1+ε)^{1/n} - 1/2` and
`b = (1-ε)^{1/n} - 1/2`, in `Ω`: `a w ≤ Γ ≤ u - w/2 ≤ b w` and
`|Γ - w/2| ≤ ε |w| ≤ η = ε n²/2`. Graph dependencies: `w2p:lem:4.d`,
`w2p:sec:2#convex-envelope`. -/
theorem lem6_step1 {ε : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hH : IsNearUnitSolution ε Ω u)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : IsModelSolution Ω w) :
    ∀ x ∈ Ω, ((1 + ε) ^ (1 / (n : ℝ)) - 1 / 2) * w x ≤
        convexEnvelopeOnClosure Ω (fun y => u y - w y / 2) x ∧
      convexEnvelopeOnClosure Ω (fun y => u y - w y / 2) x ≤ u x - w x / 2 ∧
      u x - w x / 2 ≤ ((1 - ε) ^ (1 / (n : ℝ)) - 1 / 2) * w x ∧
      |convexEnvelopeOnClosure Ω (fun y => u y - w y / 2) x - w x / 2| ≤ ε * |w x| ∧
      ε * |w x| ≤ ε * (n : ℝ) ^ 2 / 2 := by
  have h4d := abs_sub_model_le hH hw
  obtain ⟨hn, hε0, hε1, hΩo, hΩc, hB1, hBn, hu, huc, hu0, hGE, hLE⟩ := hH
  have h4b := model_quadratic_bounds hn hΩo hΩc hB1 hBn hw
  obtain ⟨hp1, hp2, hm1, hm2⟩ := rpow_one_div_bounds hε0.le (by linarith) (by omega : 1 ≤ n)
  have hb : Bornology.IsBounded Ω := isBounded_ball.subset hBn
  have hwc := hw.1
  set a := (1 + ε) ^ (1 / (n : ℝ)) - 1 / 2 with ha
  have ha0 : 0 ≤ a := by linarith
  have hv₀ : ContinuousOn (fun y => u y - w y / 2) (closure Ω) := hu.sub (hwc.div_const 2)
  -- `a w ≤ u - w/2` on `closure Ω`
  have hle : ∀ y ∈ closure Ω, a * w y ≤ u y - w y / 2 := by
    intro y hy
    by_cases hyΩ : y ∈ Ω
    · have := (h4d y hyΩ).1
      rw [ha, sub_mul]
      linarith
    · have hyf : y ∈ frontier Ω := ⟨hy, by rwa [hΩo.interior_eq]⟩
      rw [hu0 y hyf, hw.2.2.2.2 y hyf]
      simp
  intro x hx
  have hlow : a * w x ≤ convexEnvelopeOnClosure Ω (fun y => u y - w y / 2) x :=
    le_convexEnvelopeOnClosure_of_convexOn hΩo (φ := fun y => a * w y)
      (((hw.2.2.1.subset subset_closure hΩc).smul ha0).congr fun y _ => by simp [smul_eq_mul])
      (continuousOn_const.mul hwc) hle hx
  have hup : convexEnvelopeOnClosure Ω (fun y => u y - w y / 2) x ≤ u x - w x / 2 :=
    convexEnvelopeOnClosure_le hb hv₀ (subset_closure hx)
  obtain ⟨hd1, hd2, hd3, hd4, -, -⟩ := h4d x hx
  have hwle : w x ≤ 0 := by
    have h1 := (h4b x hx).2.2
    have h2 : 0 ≤ infDist x (frontier Ω) / (2 * n) := by
      have := infDist_nonneg (x := x) (s := frontier Ω)
      positivity
    rw [neg_div] at h1
    linarith
  have habs : |w x| = -w x := abs_of_nonpos hwle
  refine ⟨hlow, hup, by linarith, ?_, hd4⟩
  rw [abs_le]
  have h3 := (abs_le.1 hd3).2
  constructor
  · rw [habs]; nlinarith
  · linarith

/-! ### Step 2 -/

/-- **Lemma 6, Step 2** (`w2p:lem6:step2`). Under LEM6-CTX (`ρ > 0`,
`r = (3η/c_ρ)^{1/2}`, `η = ε n²/2`): for `x₀ ∈ Ω_{ρ+r}`,
`(1/2) ∇w(x₀) ∈ ∂Γ(B_r(x₀)) ⊆ ∂Γ(Ω_ρ)`; hence `(1/2)∇w(Ω_{ρ+r}) ⊆ ∂Γ(Ω_ρ)`. Graph
dependencies: `w2p:eq:unifconv` (through `IsModelSolution.add_le_of_mem_innerParallel`),
`w2p:lem:2A` (`mem_subgradientImage_ball_of_abs_sub_le`), `w2p:lem6:step1`,
`w2p:sec:2#convex-envelope`. -/
theorem lem6_step2 {ε : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hH : IsNearUnitSolution ε Ω u)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : IsModelSolution Ω w) {CP : ℝ → ℝ} (hwb : HasModelHessianBound CP Ω w)
    (hCP : ∀ ρ : ℝ, 0 < ρ → 1 ≤ CP ρ) {ρ r : ℝ} (hρ0 : 0 < ρ)
    (hr : r = Real.sqrt (3 * (ε * (n : ℝ) ^ 2 / 2) / unifConvConst CP n ρ)) :
    ∀ x₀ ∈ {x ∈ Ω | ρ + r < infDist x (frontier Ω)},
      (1 / 2 : ℝ) • gradient w x₀ ∈
          subgradientImage Ω (convexEnvelopeOnClosure Ω (fun y => u y - w y / 2)) (ball x₀ r) ∧
        subgradientImage Ω (convexEnvelopeOnClosure Ω (fun y => u y - w y / 2)) (ball x₀ r) ⊆
          subgradientImage Ω (convexEnvelopeOnClosure Ω (fun y => u y - w y / 2))
            {x ∈ Ω | ρ < infDist x (frontier Ω)} := by
  have hstep1 := lem6_step1 hH hw
  obtain ⟨hn, hε0, hε1, hΩo, hΩc, hB1, hBn, hu, huc, hu0, hGE, hLE⟩ := hH
  have hb : Bornology.IsBounded Ω := isBounded_ball.subset hBn
  set c := unifConvConst CP n ρ with hc
  have hc0 : 0 < c := unifConvConst_pos (hCP ρ hρ0)
  set η := ε * (n : ℝ) ^ 2 / 2 with hη
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hη0 : 0 < η := by positivity
  have hr0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.2 (by positivity)
  have hcr : c * r ^ 2 = 3 * η := by
    rw [hr, Real.sq_sqrt (by positivity)]
    field_simp
  set Γ := convexEnvelopeOnClosure Ω (fun y => u y - w y / 2) with hΓ
  have hΓc : ConvexOn ℝ Ω Γ :=
    (convexOn_convexEnvelopeOnClosure hΩc hb (hu.sub (hw.1.div_const 2))).subset subset_closure
      hΩc
  intro x₀ hx₀
  have hball : closedBall x₀ r ⊆ {x ∈ Ω | ρ < infDist x (frontier Ω)} :=
    closedBall_subset_innerParallel hΩo hρ0 hx₀
  have hballΩ : closedBall x₀ r ⊆ Ω := fun y hy => (hball hy).1
  have hx₀P := hball (mem_closedBall_self hr0.le)
  refine ⟨?_, ?_⟩
  · refine mem_subgradientImage_ball_of_abs_sub_le (g := fun y => w y / 2) hΩo hΓc hr0 hballΩ
      ((hw.1.mono (hballΩ.trans subset_closure)).div_const 2) hη0.le
      (fun y hy => ((hstep1 y (hballΩ hy)).2.2.2.1).trans (hstep1 y (hballΩ hy)).2.2.2.2)
      fun y hy => ?_
    have hyP := hball (sphere_subset_closedBall hy)
    have hkey := hw.add_le_of_mem_innerParallel hΩo hΩc hwb hρ0 (hCP ρ hρ0) hx₀P hyP
    have hyr : ‖y - x₀‖ = r := by rw [← dist_eq_norm]; exact hy
    rw [hyr] at hkey
    simp only [real_inner_smul_left]
    nlinarith
  · rintro p ⟨x, ⟨hxE, hxD⟩, hp⟩
    exact ⟨x, ⟨hball (ball_subset_closedBall hxE), hxD⟩, hp⟩

/-! ### Step 3 -/

/-- **Lemma 6, Step 3** (`w2p:lem6:step3`). Under LEM6-CTX (`ρ > 0`,
`r = (3η/c_ρ)^{1/2}`), with `a = (1+ε)^{1/n} - 1/2`:
`|Ω_ρ ∩ C| ≥ (2a)^{-n} |Ω_{ρ+r}| ≥ (1 - 2nε) |Ω_{ρ+r}|` (volumes as real numbers; all sets are
bounded). `hF3` is the proved (F3)(ii) (through Lemma 5) and `hF7` the proved (F7) (through Lemma
3(b)), verbatim. Graph dependencies: `w2p:lem6:step2`, `w2p:lem:model`, `ext:w2p:F:area.i`
(Mathlib's `lintegral_abs_det_fderiv_eq_addHaar_image`), `w2p:lem:3.b`
(`mAMeasureLE_of_detHessianLE`), `w2p:lem:5` (`volume_subgradientImage_convexEnvelopeOnClosure_le`).
-/
theorem lem6_step3
    (hF3 : ∀ {n : ℕ} {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ≥0},
      LipschitzWith L Φ → ∀ {F : Set (EuclideanSpace ℝ (Fin n))}, NullMeasurableSet F volume →
        NullMeasurableSet (Φ '' F) volume ∧
          volume (Φ '' F) ≤ ∫⁻ q in F, ENNReal.ofReal |(fderiv ℝ Φ q).det|)
    (hF7 : ∀ {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))},
      MongeAmpere.IsSmoothUniformlyConvexDomain U → ∀ {Λ : ℝ}, 0 < Λ →
      ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ ∞ g →
      ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w (closure U) ∧
        ConvexOn ℝ (closure U) w ∧ (∀ x ∈ U, (fderiv ℝ (gradient w) x).det = Λ) ∧
        (∀ x ∈ frontier U, w x = g x) ∧
        ∀ w' : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w' (closure U) →
          ConvexOn ℝ (closure U) w' → (∀ x ∈ U, (fderiv ℝ (gradient w') x).det = Λ) →
          (∀ x ∈ frontier U, w' x = g x) → EqOn w' w (closure U))
    {ε : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hH : IsNearUnitSolution ε Ω u)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : IsModelSolution Ω w) {CP : ℝ → ℝ} (hwb : HasModelHessianBound CP Ω w)
    (hCP : ∀ ρ : ℝ, 0 < ρ → 1 ≤ CP ρ) {ρ r : ℝ} (hρ0 : 0 < ρ)
    (hr : r = Real.sqrt (3 * (ε * (n : ℝ) ^ 2 / 2) / unifConvConst CP n ρ)) :
    ((2 * ((1 + ε) ^ (1 / (n : ℝ)) - 1 / 2)) ^ n)⁻¹ *
          (volume {x ∈ Ω | ρ + r < infDist x (frontier Ω)}).toReal ≤
        (volume ({x ∈ Ω | ρ < infDist x (frontier Ω)} ∩
          {x ∈ Ω | convexEnvelopeOnClosure Ω (fun y => u y - w y / 2) x = u x - w x / 2})).toReal ∧
      (1 - 2 * n * ε) * (volume {x ∈ Ω | ρ + r < infDist x (frontier Ω)}).toReal ≤
        ((2 * ((1 + ε) ^ (1 / (n : ℝ)) - 1 / 2)) ^ n)⁻¹ *
          (volume {x ∈ Ω | ρ + r < infDist x (frontier Ω)}).toReal := by
  have hstep2 := lem6_step2 hH hw hwb hCP hρ0 hr
  obtain ⟨hn, hε0, hε1, hΩo, hΩc, hB1, hBn, hu, huc, hu0, hGE, hLE⟩ := hH
  have : NeZero n := ⟨by omega⟩
  have hb : Bornology.IsBounded Ω := isBounded_ball.subset hBn
  obtain ⟨hp1, hp2, -, -⟩ := rpow_one_div_bounds hε0.le (by linarith) (by omega : 1 ≤ n)
  set a := (1 + ε) ^ (1 / (n : ℝ)) - 1 / 2 with ha
  have ha0 : 1 / 2 ≤ a := by linarith
  have hr0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  set P := {x ∈ Ω | ρ < infDist x (frontier Ω)} with hP
  set O := {x ∈ Ω | ρ + r < infDist x (frontier Ω)} with hO
  set Γ := convexEnvelopeOnClosure Ω (fun y => u y - w y / 2) with hΓ
  set C := {x ∈ Ω | Γ x = u x - w x / 2} with hC
  have hOP : O ⊆ P := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have hPΩ : P ⊆ Ω := fun x hx => hx.1
  have hOm : MeasurableSet O := (isOpen_innerParallel hΩo _).measurableSet
  have hPm : MeasurableSet P := (isOpen_innerParallel hΩo _).measurableSet
  have hw2 : ContDiffOn ℝ 2 w Ω := hw.2.1.of_le (by norm_num)
  -- (F3)(i): `|(1/2)∇w(Ω_{ρ+r})| = 2^{-n} |Ω_{ρ+r}|`
  set f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x => (1 / 2 : ℝ) • gradient w x with hf
  have hf' : ∀ x ∈ O, HasFDerivWithinAt f ((1 / 2 : ℝ) • fderiv ℝ (gradient w) x) O x :=
    fun x hx => ((differentiableAt_gradient (hw2.contDiffAt (hΩo.mem_nhds hx.1))).hasFDerivAt
      |>.const_smul (1 / 2 : ℝ)).hasFDerivWithinAt
  have hinj : InjOn f O := by
    intro x hx y hy hxy
    have hg : gradient w x = gradient w y :=
      smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) hxy
    have h1 := hw.add_le_of_mem_innerParallel hΩo hΩc hwb hρ0 (hCP ρ hρ0) (hOP hx) (hOP hy)
    have h2 := hw.add_le_of_mem_innerParallel hΩo hΩc hwb hρ0 (hCP ρ hρ0) (hOP hy) (hOP hx)
    rw [hg] at h1
    have h3 : ⟪gradient w y, x - y⟫_ℝ = -⟪gradient w y, y - x⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    rw [norm_sub_rev x y] at h2
    have hc0 : 0 < unifConvConst CP n ρ := unifConvConst_pos (hCP ρ hρ0)
    have h4 : unifConvConst CP n ρ * ‖y - x‖ ^ 2 ≤ 0 := by nlinarith
    have h5 : ‖y - x‖ ^ 2 ≤ 0 := by
      by_contra h
      push Not at h
      nlinarith
    have : ‖y - x‖ = 0 := by nlinarith [norm_nonneg (y - x)]
    exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm
  have himg : volume (f '' O) = ENNReal.ofReal ((2 ^ n)⁻¹) * volume O := by
    rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hOm hf' hinj, ← setLIntegral_const]
    refine setLIntegral_congr_fun hOm fun x hx => ?_
    rw [det_smul_euclidean, hw.2.2.2.1 x hx.1, mul_one, abs_of_pos (by positivity), one_div,
      inv_pow]
  -- Lemma 3(b) and Lemma 5 with `v = w/2`
  have hMA := (mAMeasureLE_of_detHessianLE hF7 hΩo huc (by linarith : (0 : ℝ) < 1 + ε) hLE).1
  have hvpos : ∀ x ∈ Ω, ∀ h : EuclideanSpace ℝ (Fin n), h ≠ 0 →
      0 < ⟪fderiv ℝ (gradient fun y => w y / 2) x h, h⟫_ℝ := by
    intro x hx h hh
    rw [hw.hessian_half hΩo hx, smul_apply, real_inner_smul_left]
    have := hw.inner_hessian_pos hΩo hx hh
    positivity
  have h5 := volume_subgradientImage_convexEnvelopeOnClosure_le hF3 hΩo hΩc hb
    (by linarith : (0 : ℝ) < 1 + ε) hu huc hMA (v := fun y => w y / 2) (hw.1.div_const 2)
    (hw2.div_const 2) hvpos hPm hPΩ
  have hhalf : ((1 / 2 : ℝ) ^ n) ^ (1 / (n : ℝ)) = 1 / 2 := by
    rw [one_div (n : ℝ)]
    exact Real.pow_rpow_inv_natCast (by norm_num) (NeZero.ne n)
  have hchain :
      ENNReal.ofReal ((2 ^ n)⁻¹) * volume O ≤ ENNReal.ofReal (a ^ n) * volume (P ∩ C) := by
    rw [← himg]
    calc volume (f '' O) ≤ volume (subgradientImage Ω Γ P) := measure_mono (by
            rintro _ ⟨x, hx, rfl⟩
            exact (hstep2 x hx).2 (hstep2 x hx).1)
      _ ≤ _ := h5
      _ ≤ ∫⁻ _ in P ∩ C, ENNReal.ofReal (a ^ n) := by
            refine setLIntegral_mono measurable_const fun x hx => ?_
            rw [hw.hessian_half hΩo hx.1.1, det_smul_euclidean, hw.2.2.2.1 x hx.1.1, mul_one,
              hhalf, max_eq_left (by linarith)]
      _ = ENNReal.ofReal (a ^ n) * volume (P ∩ C) := setLIntegral_const _ _
  have hOfin : volume O ≠ ⊤ := (volume_lt_top_of_subset hBn (hOP.trans hPΩ)).ne
  have hPCfin : volume (P ∩ C) ≠ ⊤ :=
    (volume_lt_top_of_subset hBn (inter_subset_left.trans hPΩ)).ne
  have hreal := (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hOfin)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hPCfin)).2 hchain
  have han : 0 < a ^ n := pow_pos (by linarith) n
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal han.le] at hreal
  set mO := (volume O).toReal
  set mPC := (volume (P ∩ C)).toReal
  have hmO : 0 ≤ mO := ENNReal.toReal_nonneg
  constructor
  · rw [mul_pow, mul_inv, mul_comm ((2 : ℝ) ^ n)⁻¹, mul_assoc]
    calc (a ^ n)⁻¹ * ((2 ^ n)⁻¹ * mO) ≤ (a ^ n)⁻¹ * (a ^ n * mPC) :=
          mul_le_mul_of_nonneg_left hreal (by positivity)
      _ = mPC := by field_simp
  · refine mul_le_mul_of_nonneg_right ?_ hmO
    have h2a : 2 * a ≤ 1 + 2 * ε := by linarith
    have h2a1 : 1 ≤ 2 * a := by linarith
    have hinv : 1 - 2 * ε ≤ (1 + 2 * ε)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity)]
      nlinarith
    have hb1 : 1 - 2 * n * ε ≤ (1 - 2 * ε) ^ n := by
      have := one_add_mul_le_pow (a := -(2 * ε)) (by linarith) n
      rw [← sub_eq_add_neg] at this
      linarith
    calc 1 - 2 * n * ε ≤ (1 - 2 * ε) ^ n := hb1
      _ ≤ ((1 + 2 * ε)⁻¹) ^ n := pow_le_pow_left₀ (by linarith) hinv n
      _ = ((1 + 2 * ε) ^ n)⁻¹ := inv_pow _ _
      _ ≤ ((2 * a) ^ n)⁻¹ :=
          inv_anti₀ (pow_pos (by linarith) n) (pow_le_pow_left₀ (by linarith) h2a n)

/-! ### Step 5 -/

/-- **Lemma 6, Step 5** (`w2p:lem6:step5`). Under LEM6-CTX (`0 < ρ ≤ 1/2`,
`r = (3η/c_ρ)^{1/2}`): `|Ω_ρ \ C| ≤ 2n(ε + r) |Ω_ρ|` and `2n(ε + r) ≤ C_6(n, ρ) ε^{1/2}`.
(The density clause in `B_{1/2}` is part of `volume_diff_contact_div_le`.) Graph dependencies:
`w2p:lem6:step3`,
`w2p:lem6:step4` (`volume_innerParallel_add_ge`), `w2p:def:normalized`. -/
theorem lem6_step5
    (hF3 : ∀ {n : ℕ} {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ≥0},
      LipschitzWith L Φ → ∀ {F : Set (EuclideanSpace ℝ (Fin n))}, NullMeasurableSet F volume →
        NullMeasurableSet (Φ '' F) volume ∧
          volume (Φ '' F) ≤ ∫⁻ q in F, ENNReal.ofReal |(fderiv ℝ Φ q).det|)
    (hF7 : ∀ {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))},
      MongeAmpere.IsSmoothUniformlyConvexDomain U → ∀ {Λ : ℝ}, 0 < Λ →
      ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ ∞ g →
      ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w (closure U) ∧
        ConvexOn ℝ (closure U) w ∧ (∀ x ∈ U, (fderiv ℝ (gradient w) x).det = Λ) ∧
        (∀ x ∈ frontier U, w x = g x) ∧
        ∀ w' : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w' (closure U) →
          ConvexOn ℝ (closure U) w' → (∀ x ∈ U, (fderiv ℝ (gradient w') x).det = Λ) →
          (∀ x ∈ frontier U, w' x = g x) → EqOn w' w (closure U))
    {ε : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hH : IsNearUnitSolution ε Ω u)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : IsModelSolution Ω w) {CP : ℝ → ℝ} (hwb : HasModelHessianBound CP Ω w)
    (hCP : ∀ ρ : ℝ, 0 < ρ → 1 ≤ CP ρ) {ρ r : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hr : r = Real.sqrt (3 * (ε * (n : ℝ) ^ 2 / 2) / unifConvConst CP n ρ)) :
    (volume ({x ∈ Ω | ρ < infDist x (frontier Ω)} \
          {x ∈ Ω | convexEnvelopeOnClosure Ω (fun y => u y - w y / 2) x = u x - w x / 2})).toReal ≤
        2 * n * (ε + r) * (volume {x ∈ Ω | ρ < infDist x (frontier Ω)}).toReal ∧
      2 * n * (ε + r) ≤ lem6Const CP n ρ * Real.sqrt ε := by
  have h3 := lem6_step3 hF3 hF7 hH hw hwb hCP hρ0 hr
  obtain ⟨hn, hε0, hε1, hΩo, hΩc, hB1, hBn, hu, huc, hu0, hGE, hLE⟩ := hH
  have hb : Bornology.IsBounded Ω := isBounded_ball.subset hBn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hc0 : 0 < unifConvConst CP n ρ := unifConvConst_pos (hCP ρ hρ0)
  have hr0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  have h4 := (volume_innerParallel_add_ge hn hΩo hΩc hB1 hBn hρ0 hρ1 hr0).2
  set P := {x ∈ Ω | ρ < infDist x (frontier Ω)} with hP
  set O := {x ∈ Ω | ρ + r < infDist x (frontier Ω)} with hO
  set Γ := convexEnvelopeOnClosure Ω (fun y => u y - w y / 2) with hΓ
  set C := {x ∈ Ω | Γ x = u x - w x / 2} with hC
  have hPΩ : P ⊆ Ω := fun x hx => hx.1
  have hv₀ : ContinuousOn (fun y => u y - w y / 2) (closure Ω) := hu.sub (hw.1.div_const 2)
  have hΓc : ContinuousOn Γ Ω :=
    ((convexOn_convexEnvelopeOnClosure hΩc hb hv₀).subset subset_closure hΩc).continuousOn hΩo
  have hCm : MeasurableSet C := measurableSet_setOf_mem_eq hΩo hΓc (hv₀.mono subset_closure)
  have hPfin : volume P ≠ ⊤ := (volume_lt_top_of_subset hBn hPΩ).ne
  have hOfin : volume O ≠ ⊤ :=
    (volume_lt_top_of_subset hBn (fun x hx => hx.1 : O ⊆ Ω)).ne
  have hPCfin : volume (P ∩ C) ≠ ⊤ :=
    (volume_lt_top_of_subset hBn (inter_subset_left.trans hPΩ)).ne
  have hPmCfin : volume (P \ C) ≠ ⊤ := (volume_lt_top_of_subset hBn (sdiff_subset.trans hPΩ)).ne
  have hsplit : (volume (P ∩ C)).toReal + (volume (P \ C)).toReal = (volume P).toReal := by
    rw [← ENNReal.toReal_add hPCfin hPmCfin, measure_inter_add_sdiff P hCm]
  have hdiffle : (volume (P \ C)).toReal ≤ (volume P).toReal :=
    ENNReal.toReal_mono hPfin (measure_mono sdiff_subset)
  have hconst : 2 * n * (ε + r) ≤ lem6Const CP n ρ * Real.sqrt ε := by
    rw [hr, sqrt_eq_mul hc0]
    unfold lem6Const
    have hsε : ε ≤ Real.sqrt ε := by
      have h1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.2 (by linarith)
      have h2 : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε0.le
      nlinarith [Real.sqrt_nonneg ε]
    have := mul_le_mul_of_nonneg_left hsε (by positivity : (0 : ℝ) ≤ 2 * n)
    set s := Real.sqrt (3 / (2 * unifConvConst CP n ρ))
    calc 2 * n * (ε + n * s * Real.sqrt ε) = 2 * n * ε + 2 * n * n * s * Real.sqrt ε := by ring
      _ ≤ 2 * n * Real.sqrt ε + 2 * n * n * s * Real.sqrt ε := by linarith
      _ = 2 * n * (1 + n * s) * Real.sqrt ε := by ring
  refine ⟨?_, hconst⟩
  have hmP : 0 ≤ (volume P).toReal := ENNReal.toReal_nonneg
  by_cases hbig : 1 ≤ 2 * n * (ε + r)
  · calc (volume (P \ C)).toReal ≤ (volume P).toReal := hdiffle
      _ = 1 * (volume P).toReal := (one_mul _).symm
      _ ≤ 2 * n * (ε + r) * (volume P).toReal := mul_le_mul_of_nonneg_right hbig hmP
  · push Not at hbig
    have hnε : 2 * n * ε < 1 := by nlinarith
    have hnr : 2 * n * r < 1 := by nlinarith
    have h2r : 2 * r ≤ 1 := by nlinarith
    have h4r := ENNReal.toReal_mono hOfin (h4 h2r)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at h4r
    have e1 : (1 - 2 * n * ε) * ((1 - 2 * n * r) * (volume P).toReal) ≤
        (1 - 2 * n * ε) * (volume O).toReal := mul_le_mul_of_nonneg_left h4r (by linarith)
    have e2 : 0 ≤ (2 * n * ε) * (2 * n * r) * (volume P).toReal := by positivity
    obtain ⟨h31, h32⟩ := h3
    nlinarith [e1, e2, h31, h32, hsplit]

/-! ### Lemma 6 -/

/-- **Lemma 6** (`w2p:lem:6`). Let `(Ω, u)` satisfy `(H_ε)` (`IsNearUnitSolution ε Ω u`), let `w =
w_Ω`
(`IsModelSolution Ω w`) with the Lemma M bound `‖D²w‖ ≤ C_P(n, ρ)` on `Ω_ρ`
(`HasModelHessianBound CP Ω w`, `C_P ≥ 1`), `Γ = Γ(u - w/2)` and
`C = {x ∈ Ω | Γ(x) = u(x) - w(x)/2}`. Then for every `ρ ∈ (0, 1/2]`,
`|Ω_ρ \ C| / |Ω_ρ| ≤ δ(ε) = C_6(n, ρ) ε^{1/2}` with
`C_6(n, ρ) = 2n(1 + n (3/(2c_ρ))^{1/2})` (`lem6Const`), and
`|C ∩ B_{1/2}| / |B_{1/2}| ≥ 1 - (2n)^n C_6(n, 1/2) ε^{1/2}`. The constants depend only on `n`,
`ρ` and the Lemma M constant `C_P`. `hF3` (proved (F3)(ii)) and `hF7` (proved (F7)) are the external
inputs, verbatim. Graph dependencies: `w2p:def:H`, `w2p:sec:2#convex-envelope`, `w2p:lem6:step5`,
`w2p:lem:model`, `w2p:eq:unifconv`. -/
theorem volume_diff_contact_div_le
    (hF3 : ∀ {n : ℕ} {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ≥0},
      LipschitzWith L Φ → ∀ {F : Set (EuclideanSpace ℝ (Fin n))}, NullMeasurableSet F volume →
        NullMeasurableSet (Φ '' F) volume ∧
          volume (Φ '' F) ≤ ∫⁻ q in F, ENNReal.ofReal |(fderiv ℝ Φ q).det|)
    (hF7 : ∀ {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))},
      MongeAmpere.IsSmoothUniformlyConvexDomain U → ∀ {Λ : ℝ}, 0 < Λ →
      ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ ∞ g →
      ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w (closure U) ∧
        ConvexOn ℝ (closure U) w ∧ (∀ x ∈ U, (fderiv ℝ (gradient w) x).det = Λ) ∧
        (∀ x ∈ frontier U, w x = g x) ∧
        ∀ w' : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w' (closure U) →
          ConvexOn ℝ (closure U) w' → (∀ x ∈ U, (fderiv ℝ (gradient w') x).det = Λ) →
          (∀ x ∈ frontier U, w' x = g x) → EqOn w' w (closure U))
    {ε : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hH : IsNearUnitSolution ε Ω u)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : IsModelSolution Ω w) {CP : ℝ → ℝ} (hwb : HasModelHessianBound CP Ω w)
    (hCP : ∀ ρ : ℝ, 0 < ρ → 1 ≤ CP ρ) :
    (∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
      (volume ({x ∈ Ω | ρ < infDist x (frontier Ω)} \
          {x ∈ Ω | convexEnvelopeOnClosure Ω (fun y => u y - w y / 2) x = u x - w x / 2})).toReal /
        (volume {x ∈ Ω | ρ < infDist x (frontier Ω)}).toReal ≤
      lem6Const CP n ρ * Real.sqrt ε) ∧
    1 - (2 * n) ^ n * lem6Const CP n (1 / 2) * Real.sqrt ε ≤
      (volume ({x ∈ Ω | convexEnvelopeOnClosure Ω (fun y => u y - w y / 2) x = u x - w x / 2} ∩
          ball 0 (1 / 2))).toReal /
        (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))).toReal := by
  have hδ0 : ∀ ρ : ℝ, 0 < ρ → 0 ≤ lem6Const CP n ρ * Real.sqrt ε := fun ρ hρ => by
    have := unifConvConst_pos (n := n) (hCP ρ hρ)
    unfold lem6Const
    positivity
  have hmain : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
      (volume ({x ∈ Ω | ρ < infDist x (frontier Ω)} \
          {x ∈ Ω | convexEnvelopeOnClosure Ω (fun y => u y - w y / 2) x = u x - w x / 2})).toReal ≤
        lem6Const CP n ρ * Real.sqrt ε * (volume {x ∈ Ω | ρ < infDist x (frontier Ω)}).toReal := by
    intro ρ hρ0 hρ1
    obtain ⟨h1, h2⟩ := lem6_step5 hF3 hF7 hH hw hwb hCP hρ0 hρ1 rfl
    exact h1.trans (mul_le_mul_of_nonneg_right h2 ENNReal.toReal_nonneg)
  refine ⟨fun ρ hρ0 hρ1 => div_le_of_le_mul₀ ENNReal.toReal_nonneg (hδ0 ρ hρ0)
    (hmain ρ hρ0 hρ1), ?_⟩
  obtain ⟨hn, hε0, hε1, hΩo, hΩc, hB1, hBn, hu, huc, hu0, hGE, hLE⟩ := hH
  have : NeZero n := ⟨by omega⟩
  have hb : Bornology.IsBounded Ω := isBounded_ball.subset hBn
  have hne : Ω ≠ univ := MongeAmpere.ne_univ_of_isBounded hb
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω := hB1 (mem_ball_self one_pos)
  have hfr : (frontier Ω).Nonempty := MongeAmpere.frontier_nonempty_of_ne_univ hne h0
  set P := {x ∈ Ω | (1 / 2 : ℝ) < infDist x (frontier Ω)} with hP
  set Γ := convexEnvelopeOnClosure Ω (fun y => u y - w y / 2) with hΓ
  set C := {x ∈ Ω | Γ x = u x - w x / 2} with hC
  set B := ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) with hB
  set δ := lem6Const CP n (1 / 2) * Real.sqrt ε with hδ
  have hv₀ : ContinuousOn (fun y => u y - w y / 2) (closure Ω) := hu.sub (hw.1.div_const 2)
  have hΓc : ContinuousOn Γ Ω :=
    ((convexOn_convexEnvelopeOnClosure hΩc hb hv₀).subset subset_closure hΩc).continuousOn hΩo
  have hCm : MeasurableSet C := measurableSet_setOf_mem_eq hΩo hΓc (hv₀.mono subset_closure)
  -- `B_{1/2} ⊆ Ω_{1/2} ⊆ Bₙ`
  have hBP : B ⊆ P := by
    intro x hx
    have hx' : ‖x‖ < 1 / 2 := mem_ball_zero_iff.1 hx
    have hsub : ball x (1 - ‖x‖) ⊆ Ω := (ball_subset_ball' (by
      rw [dist_zero_right]; linarith)).trans hB1
    exact ⟨hsub (mem_ball_self (by linarith)),
      lt_of_lt_of_le (by linarith) (le_infDist_frontier_of_ball_subset hΩo hfr hsub)⟩
  have hPn : P ⊆ ball 0 n := fun x hx => hBn hx.1
  have hBfin : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hBpos : 0 < (volume B).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 (by norm_num)).ne' hBfin
  have hball : ∀ r : ℝ, 0 ≤ r → (volume (ball (0 : EuclideanSpace ℝ (Fin n)) r)).toReal =
      r ^ n * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
    intro r hr
    rw [Measure.addHaar_ball volume 0 hr, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have hBn' : (volume (ball (0 : EuclideanSpace ℝ (Fin n)) n)).toReal =
      (2 * n) ^ n * (volume B).toReal := by
    rw [hB, hball (n : ℝ) (Nat.cast_nonneg n), hball (1 / 2) (by norm_num), ← mul_assoc,
      ← mul_pow, show 2 * (n : ℝ) * (1 / 2) = n by ring]
  have h1 : (volume (B \ C)).toReal ≤ (volume (P \ C)).toReal :=
    ENNReal.toReal_mono (volume_lt_top_of_subset hBn
      (sdiff_subset.trans fun x (hx : x ∈ P) => hx.1)).ne
      (measure_mono (sdiff_subset_sdiff_left hBP))
  have h2 := hmain (1 / 2) (by norm_num) le_rfl
  have h3 : (volume P).toReal ≤ (volume (ball (0 : EuclideanSpace ℝ (Fin n)) n)).toReal :=
    ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono hPn)
  have hsplit : (volume (B ∩ C)).toReal + (volume (B \ C)).toReal = (volume B).toReal := by
    rw [← ENNReal.toReal_add (volume_lt_top_of_subset hBn (inter_subset_left.trans
      (hBP.trans fun x hx => hx.1))).ne (volume_lt_top_of_subset hBn (sdiff_subset.trans
      (hBP.trans fun x hx => hx.1))).ne, measure_inter_add_sdiff B hCm]
  rw [inter_comm, le_div_iff₀ hBpos]
  have hδ0' : 0 ≤ δ := hδ0 (1 / 2) (by norm_num)
  have h4 : δ * (volume P).toReal ≤ δ * ((2 * n) ^ n * (volume B).toReal) := by
    rw [← hBn']; exact mul_le_mul_of_nonneg_left h3 hδ0'
  nlinarith [h1, h2, h4, hsplit]

end MongeAmpere

end
