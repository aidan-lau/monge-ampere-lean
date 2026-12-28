/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.W2p.NormalizedSectionBounds
public import MongeAmpere.W2p.BallCover
public import MongeAmpere.W2p.ContactSet.ModelComparison
public import MongeAmpere.Statements.StrictConvexity.ExistsForallDiamSectionLe
public import Mathlib.Order.Filter.Basic
import MongeAmpere.Convex.BoundaryConvexEnvelope

/-!
# Theorem 1(b): interior `W^{2,q}` estimate for a continuous positive right-hand side

Theorem 1(b) (`w2p:thm:1b`).

## Route

Step 1 (`w2p:thm1b:step1`): Lemma A(d) gives `λ₁ ≤ det D²u ≤ λ₂`; Lemma 4(a), (b) give
`-M₀ ≤ u ≤ -λ₁^{1/n} dist(·, ∂Ω)/(2n)`; the 1990 Corollary 2(b) (the public
`MongeAmpere.exists_forall_diam_section_le`, with boundary data `0`) gives the uniform smallness of
sections at points of `Ω_{ρ/2}`.

Step 2 (`w2p:thm1b:step2`): `exists_normalized_section_of_diam` (`W2p/NormalizedSectionBounds.lean`)
normalizes the section `S_{h₁}(x₀)` to a pair `(T(S), ũ)` satisfying `(H_{ε₀})` with minimum point
`T x₀`.

Step 3 (`w2p:thm1b:step3`): instead of transporting the weak Hessian bound of part (a) through the
affine change of variables (left implicit in the source), we transport the *opening function* of
part (a) (`exists_opening_bound`, Steps 1–2 of (a) with `ρ₂` in place of `ρ`): on `B_{r₃}(x₀)`,
`|u(x+z) - u(x) - Du(x) z| ≤ c₀⁻¹ ‖A‖² Θ̃(T x) |z|²` for `|z| < ρ₂/(2‖A‖)`, and
`∫_{B_{r₃}(x₀)} (c₀⁻¹ ‖A‖² Θ̃ ∘ T)^q ≤ (c₀⁻¹ ‖A‖²)^q |det A|⁻¹ ∫_{Ω̃_{ρ₂}} Θ̃^q`. The minimum point
and Lemma N(b) give `T(B_{r₃}(x₀)) ⊆ B_{ρ₂}(T x₀) ⊆ Ω̃_{ρ₂}`.

Step 4 (`w2p:thm1b:step4`): a maximal `r₃`-separated subset of `Ω_ρ` (`exists_finset_cover`)
glues the local opening functions into one `Θ` on `Ω_ρ` with `∫_{Ω_ρ} Θ^q ≤ N C₃`, and one
application of Step 3 of part (a) (`hasW2qBound_of_opening`: Lemma W, `|u| ≤ M₀`,
`|Du| ≤ M₀/ρ`) gives the bound. This avoids patching weak derivatives (left implicit in
`w2p:thm1b:step4`); `u ∈ C¹` near `Ω_ρ` comes from the local normalizations (Lemma N(a) for `ũ`)
instead of the 1990 Corollary 1.

The proved inputs (F3)(ii), (F7), (F8a), (F8b), (F8c), (F9) are explicit hypotheses, their public
statements verbatim; they are consumed through Lemma M and the opening bound of part (a), with one
shared model family `C_P`.

## Main results

* `exists_local_opening`: Step 3 at one point.
* `exists_hasW2qBound_of_continuous_of_inputs`: Theorem 1(b).
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal ContDiff Pointwise

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- **Theorem 1(b), Step 3** (`w2p:thm1b:step3`) at one point, in the form used here. Let
`u = c⁻¹ ũ ∘ T + (affine)` with `T x = A x + b`, `‖A‖ ≤ Ā`, let `(T(S), ũ)` satisfy `(H_ε)`, let
`B_{r₃}(x₀) ⊆ S` with `T(B_{r₃}(x₀)) ⊆ Ω̃_{ρ̃}`, and let `Θ̃` be an opening function of `ũ` on
`Ω̃_{ρ̃}` (radius `ρ̃/2`). Then `u ∈ C¹(S)`, and `Φ = c⁻¹ ‖A‖² Θ̃ ∘ T` is an opening function of `u`
on `B_{r₃}(x₀)` for `|z| < r_z` (`r_z Ā ≤ ρ̃/2`) with
`∫_{B_{r₃}(x₀)} Φ^q ≤ (c⁻¹ ‖A‖²)^q |det A|⁻¹ ∫_{Ω̃_{ρ̃}} Θ̃^q`. Graph dependencies:
`w2p:thm1b:step2`, `w2p:thm:1a` (through its Steps 1–2, as the hypotheses on `Θ̃`),
`w2p:lem:N.a` (for `ũ`). -/
theorem exists_local_opening (hn : 2 ≤ n) {u v : (E n) → ℝ} {S : Set (E n)}
    {A : (E n) ≃L[ℝ] (E n)} {b p x₀ : E n} {c a ε ρ' Abar r₃ rz q : ℝ}
    (hc : 0 < c) (hrep : ∀ x, u x = c⁻¹ * v (A x + b) + (⟪p, x⟫ + a))
    (hH : IsNearUnitSolution ε ((fun x => A x + b) '' S) v) (hA : ‖(A : (E n) →L[ℝ] (E n))‖ ≤ Abar)
    (hAbar : 0 < Abar) (hrz : rz * Abar ≤ ρ' / 2) (hq : 0 < q) (hBS : ball x₀ r₃ ⊆ S)
    (hTB : ∀ x ∈ ball x₀ r₃, A x + b ∈
      {X ∈ (fun x => A x + b) '' S | ρ' < infDist X (frontier ((fun x => A x + b) '' S))})
    {Θ : (E n) → ℝ≥0∞} (hΘm : Measurable Θ) {K : ℝ≥0∞}
    (hΘK : ∫⁻ X in {X ∈ (fun x => A x + b) '' S |
      ρ' < infDist X (frontier ((fun x => A x + b) '' S))}, Θ X ^ q ≤ K)
    (hΘ : ∀ X ∈ {X ∈ (fun x => A x + b) '' S |
        ρ' < infDist X (frontier ((fun x => A x + b) '' S))}, ∀ Z : E n, ‖Z‖ < ρ' / 2 →
      ENNReal.ofReal |v (X + Z) - v X - fderiv ℝ v X Z| ≤ Θ X * ENNReal.ofReal (‖Z‖ ^ 2)) :
    ContDiffOn ℝ 1 u S ∧
      Measurable (fun x => ENNReal.ofReal (c⁻¹ * ‖(A : (E n) →L[ℝ] (E n))‖ ^ 2) * Θ (A x + b)) ∧
      ∫⁻ x in ball x₀ r₃,
          (ENNReal.ofReal (c⁻¹ * ‖(A : (E n) →L[ℝ] (E n))‖ ^ 2) * Θ (A x + b)) ^ q ≤
        ENNReal.ofReal (c⁻¹ * ‖(A : (E n) →L[ℝ] (E n))‖ ^ 2) ^ q * (affineJac A * K) ∧
      ∀ x ∈ ball x₀ r₃, ∀ z : E n, ‖z‖ < rz →
        ENNReal.ofReal |u (x + z) - u x - fderiv ℝ u x z| ≤
          ENNReal.ofReal (c⁻¹ * ‖(A : (E n) →L[ℝ] (E n))‖ ^ 2) * Θ (A x + b) *
            ENNReal.ofReal (‖z‖ ^ 2) := by
  set T : (E n) → (E n) := fun x => A x + b with hT
  set L : (E n) →L[ℝ] (E n) := (A : (E n) →L[ℝ] (E n)) with hL
  have hTc : Continuous T := A.continuous.add continuous_const
  have hv1 : ContDiffOn ℝ 1 v (T '' S) := (hH.sectHyp.lemN_a hn).2
  have hTSo : IsOpen (T '' S) := hH.2.2.2.1
  have hueq : u = fun x => c⁻¹ * v (T x) + (⟪p, x⟫ + a) := funext hrep
  have hTd : ∀ x, HasFDerivAt T L x := fun x => by
    simpa [hT, hL] using (A : (E n) →L[ℝ] (E n)).hasFDerivAt.add_const b
  have hfd : ∀ x ∈ S, ∀ z, fderiv ℝ u x z = c⁻¹ * fderiv ℝ v (T x) (L z) + ⟪p, z⟫ := by
    intro x hx z
    have hvd : HasFDerivAt v (fderiv ℝ v (T x)) (T x) :=
      ((hv1.differentiableOn one_ne_zero (T x) ⟨x, hx, rfl⟩).differentiableAt
        (hTSo.mem_nhds ⟨x, hx, rfl⟩)).hasFDerivAt
    have h1 : HasFDerivAt (fun y => c⁻¹ * v (T y) + (⟪p, y⟫ + a))
        (c⁻¹ • (fderiv ℝ v (T x)).comp L + innerSL ℝ p) x :=
      ((hvd.comp x (hTd x)).const_mul c⁻¹).add ((innerSL ℝ p).hasFDerivAt.add_const a)
    rw [hueq, h1.fderiv]
    simp [innerSL_apply_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hueq]
    have hTcd : ContDiff ℝ 1 T := A.contDiff.add contDiff_const
    exact (contDiffOn_const.mul (hv1.comp hTcd.contDiffOn fun x hx => ⟨x, hx, rfl⟩)).add
      (((innerSL ℝ p).contDiff).add contDiff_const).contDiffOn
  · exact measurable_const.mul (hΘm.comp hTc.measurable)
  · have hmeas : Measurable fun X => Θ X ^ q := hΘm.pow_const q
    calc ∫⁻ x in ball x₀ r₃, (ENNReal.ofReal (c⁻¹ * ‖L‖ ^ 2) * Θ (T x)) ^ q
        = ENNReal.ofReal (c⁻¹ * ‖L‖ ^ 2) ^ q * ∫⁻ x in ball x₀ r₃, Θ (T x) ^ q := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
          exact lintegral_const_mul _ (hmeas.comp hTc.measurable)
      _ = ENNReal.ofReal (c⁻¹ * ‖L‖ ^ 2) ^ q *
          (affineJac A * ∫⁻ X in T '' ball x₀ r₃, Θ X ^ q) := by
          congr 1
          set e := (affineImageHomeomorph A b).toMeasurableEquiv
          have he : ⇑e = T := rfl
          have h := lintegral_map_equiv (fun X => Θ X ^ q) e (μ := volume.restrict (ball x₀ r₃))
          rw [he, map_restrict_affine, lintegral_smul_measure] at h
          exact h.symm
      _ ≤ ENNReal.ofReal (c⁻¹ * ‖L‖ ^ 2) ^ q * (affineJac A * K) := by
          gcongr
          refine (lintegral_mono_set ?_).trans hΘK
          rintro _ ⟨x, hx, rfl⟩
          exact hTB x hx
  · intro x hx z hz
    have hxS : x ∈ S := hBS hx
    have hAz : ‖L z‖ < ρ' / 2 := by
      calc ‖L z‖ ≤ ‖L‖ * ‖z‖ := L.le_opNorm z
        _ ≤ Abar * ‖z‖ := mul_le_mul_of_nonneg_right hA (norm_nonneg _)
        _ < Abar * rz := mul_lt_mul_of_pos_left hz hAbar
        _ = rz * Abar := mul_comm _ _
        _ ≤ ρ' / 2 := hrz
    have hb := hΘ (T x) (hTB x hx) (L z) hAz
    have hTxz : T (x + z) = T x + L z := by
      simp only [hT, hL, map_add, ContinuousLinearEquiv.coe_coe]; abel
    have hid : u (x + z) - u x - fderiv ℝ u x z =
        c⁻¹ * (v (T x + L z) - v (T x) - fderiv ℝ v (T x) (L z)) := by
      rw [hfd x hxS z, hrep (x + z), hrep x]
      change c⁻¹ * v (T (x + z)) + _ - _ - _ = _
      rw [hTxz, inner_add_right]
      ring
    have hcinv : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
    rw [hid, abs_mul, abs_of_nonneg hcinv, ENNReal.ofReal_mul hcinv]
    calc ENNReal.ofReal c⁻¹ * ENNReal.ofReal |v (T x + L z) - v (T x) - fderiv ℝ v (T x) (L z)|
        ≤ ENNReal.ofReal c⁻¹ * (Θ (T x) * ENNReal.ofReal (‖L z‖ ^ 2)) := by gcongr
      _ ≤ ENNReal.ofReal c⁻¹ * (Θ (T x) * ENNReal.ofReal (‖L‖ ^ 2 * ‖z‖ ^ 2)) := by
          gcongr
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm z) 2
      _ = ENNReal.ofReal (c⁻¹ * ‖L‖ ^ 2) * Θ (T x) * ENNReal.ofReal (‖z‖ ^ 2) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hcinv]
          ring

/-- **Theorem 1(b)** (`w2p:thm:1b`), with the proved inputs (F3)(ii) (`hF3`), (F7) (`hF7`),
(F8a) (`hF8a`), (F8b) (`hF8b`), (F8c) (`hF8c`), (F9) (`hF9`) as explicit hypotheses, their public
statements verbatim (consumed through Lemma M and Steps 1–2 of Theorem 1(a)). Let `n ≥ 2`, `0 < λ₁`,
`ω` a modulus of continuity, `1 < q < ∞`, `ρ ∈ (0, 1/2]`. There is `C = C(n, q, ρ, λ₁, λ₂, ω)` such
that: if `Ω` is a normalized domain, `f ∈ C(closure Ω)` with `λ₁ ≤ f ≤ λ₂` and modulus `ω`, and
`u ∈ C(closure Ω)` convex is a viscosity solution of `det D²u = f` in `Ω` with `u = 0` on `∂Ω`, then
`‖u‖_{W^{2,q}(Ω_ρ)} ≤ C`. See the module docstring for the route. Graph dependencies:
`w2p:thm1b:step4` (`exists_finset_cover`, `hasW2qBound_of_opening`), `w2p:thm1b:step3`
(`exists_local_opening`), `w2p:thm1b:step2` (`exists_normalized_section_of_diam`), `w2p:thm1b:step1`
(Lemma A(d), Lemma 4(a), (b), the 1990 Corollary 2(b)), `w2p:thm:1a` (through
`exists_opening_bound`), `w2p:lem:N.b`, `w2p:def:visc.S1`, `w2p:def:visc.S2`, `w2p:thm:1.w2q`,
`w2p:notation#omega-rho`, `w2p:def:normalized`. -/
theorem exists_hasW2qBound_of_continuous_of_inputs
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
    (hF8a : ∀ {n : ℕ} [NeZero n] {M : ℝ}, 1 ≤ M →
      ∃ C : ℝ, ∀ (U : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n) → ℝ),
        MongeAmpere.IsSmoothUniformlyConvexDomain U → ContDiffOn ℝ 4 v (closure U) →
        ConvexOn ℝ (closure U) v → (∀ x ∈ U, (fderiv ℝ (gradient v) x).det = 1) →
        (∀ x ∈ frontier U, v x = 0) → (∀ x ∈ U, |v x| + ‖gradient v x‖ ≤ M) →
        ∀ x ∈ U, |v x| * ‖fderiv ℝ (gradient v) x‖ ≤ C)
    (hF8b : ∀ {n : ℕ} [NeZero n] {lam Lam : ℝ}, 0 < lam → lam ≤ Lam →
      ∃ αbar C : ℝ, 0 < αbar ∧ αbar < 1 ∧
        ∀ (F : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → ℝ)
          (v : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ),
          ConcaveOn ℝ {A | IsSelfAdjoint A} F →
          (∀ A P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n), IsSelfAdjoint A →
            P.IsPositive → lam * ‖P‖ ≤ F (A + P) - F A ∧ F (A + P) - F A ≤ Lam * ‖P‖) →
          ContDiffOn ℝ 4 v (Metric.ball 0 1) →
          (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
            F (fderiv ℝ (gradient v) x) = 0) →
          (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, |v x| ≤ M) →
          ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
            ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
              ‖fderiv ℝ (gradient v) x - fderiv ℝ (gradient v) y‖ ≤
                C * (M + |F 0|) * dist x y ^ αbar)
    (hF8c : ∀ {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}, IsOpen U →
      U.Nonempty → Convex ℝ U → Bornology.IsBounded U →
      ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn w (closure U) ∧ ConvexOn ℝ U w ∧
        MongeAmpere.IsAlexandrovMeasure U w (volume.restrict U) ∧
          (∀ x ∈ frontier U, w x = 0) ∧
        ∀ w' : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn w' (closure U) → ConvexOn ℝ U w' →
          MongeAmpere.IsAlexandrovMeasure U w' (volume.restrict U) →
            (∀ x ∈ frontier U, w' x = 0) → EqOn w' w (closure U))
    (hF9 : ∀ {n : ℕ} [NeZero n] {β θ : ℝ}, 0 < β → β < 1 → 0 < θ →
      ∃ C : ℝ, ∀ (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
        (g : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ),
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4), (a x).IsSymm) →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
          ∀ ξ : EuclideanSpace ℝ (Fin n),
            θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j ∧
              ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ θ⁻¹ * ‖ξ‖ ^ 2) →
        (∀ i j, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
          ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
            ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
              |a x i j| + |a y i j - a z i j| / dist y z ^ β ≤ θ⁻¹) →
        (∀ r : ℝ, r < 3 / 4 → ∃ C' : ℝ, MongeAmpere.HasC2AlphaBound (Metric.ball 0 r) g β C') →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
          ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) = 0) →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4), |g x| ≤ M) →
        MongeAmpere.HasC2AlphaBound (Metric.ball 0 (1 / 2)) g β (C * M))
    {n : ℕ} (hn : 2 ≤ n) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) {«ω» : ℝ → ℝ} (hω_mono : MonotoneOn «ω» (Ici 0))
    (hω_lim : Tendsto «ω» (𝓝[>] 0) (𝓝 0)) {q ρ : ℝ} (hq : 1 < q) (hρ₀ : 0 < ρ)
    (hρ₁ : ρ ≤ 1 / 2) :
    ∃ C : ℝ, ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) (f u : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen Ω → Convex ℝ Ω → Metric.ball 0 1 ⊆ Ω → Ω ⊆ Metric.ball 0 n →
      ContinuousOn f (closure Ω) → (∀ x ∈ closure Ω, lam₁ ≤ f x ∧ f x ≤ lam₂) →
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |f x - f y| ≤ «ω» (dist x y)) →
      ContinuousOn u (closure Ω) → ConvexOn ℝ Ω u →
      MongeAmpere.DetHessianGEFun Ω u f → MongeAmpere.DetHessianLEFun Ω u f →
      (∀ x ∈ frontier Ω, u x = 0) →
      MongeAmpere.HasW2qBound {x ∈ Ω | ρ < Metric.infDist x (frontier Ω)} u q C := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hq0 : 0 < q := by linarith
  -- if `λ₂ < λ₁` there is nothing to prove
  by_cases hlam : lam₁ ≤ lam₂
  swap
  · refine ⟨0, fun Ω f u _ _ hB1 _ _ hf => ?_⟩
    have := hf 0 (subset_closure (hB1 (mem_ball_self one_pos)))
    exact absurd (this.1.trans this.2) hlam
  have hlam₂ : 0 < lam₂ := hlam₁.trans_le hlam
  -- the constants
  obtain ⟨CP, hCP⟩ := exists_model_bounds hF7 hF8a hF8b hF8c hF9 hn
  obtain ⟨ε₀, hε₀, hε₀2, hKρ⟩ := exists_opening_bound hF3 hF7 hn hCP hq
  set ρ' := sectRho₂ n with hρ'
  have hρ'0 : 0 < ρ' := sectRho₂_pos n
  have hρ'4 : ρ' ≤ 1 / 4 := sectRho₂_le_quarter n
  obtain ⟨K₂, hK₂, hΘ₂⟩ := hKρ ρ' hρ'0 (by linarith)
  set M₀ : ℝ := lam₂ ^ (1 / (n : ℝ)) * (n : ℝ) ^ 2 / 2 with hM₀
  have hM₀0 : 0 < M₀ := by positivity
  set d : ℝ := ρ / 2 with hd
  have hd0 : 0 < d := by positivity
  set δ : ℝ := lam₁ ^ (1 / (n : ℝ)) * d / (2 * n) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨t₀, ht₀w, ht₀⟩ := ((hω_lim.eventually (gt_mem_nhds (by positivity :
    (0 : ℝ) < lam₁ * ε₀))).and self_mem_nhdsWithin).exists
  have ht₀0 : 0 < t₀ := ht₀
  set η : ℝ := min (ρ / 8) t₀ with hη
  have hη0 : 0 < η := lt_min (by positivity) ht₀0
  have hηd : η < d := lt_of_le_of_lt (min_le_left _ _) (by rw [hd]; linarith)
  obtain ⟨ρ₀, hρ₀c, hcor⟩ := _root_.MongeAmpere.exists_forall_diam_section_le (n := n)
    (R := n) hn0 hlam₁ hlam hδ0 («ω» := fun _ => 0) monotoneOn_const (fun _ _ => le_rfl) hη0
  set h₁ : ℝ := ρ₀ / 2 with hh₁
  have hh₁0 : 0 < h₁ := by positivity
  set r₁ : ℝ := min (d / 2) (h₁ * d / (4 * M₀)) with hr₁
  have hr₁0 : 0 < r₁ := lt_min (by positivity) (by positivity)
  set Abar : ℝ := 2 * n / r₁ with hAbar
  have hAbar0 : 0 < Abar := by positivity
  set r₃ : ℝ := ρ' / Abar with hr₃
  have hr₃0 : 0 < r₃ := by positivity
  have hr₃r₁ : r₃ ≤ r₁ := by
    rw [hr₃, hAbar, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    have : ρ' ≤ 2 * n := by linarith
    nlinarith
  set rz : ℝ := ρ' / (2 * Abar) with hrz
  have hrz0 : 0 < rz := by positivity
  have hrzA : rz * Abar ≤ ρ' / 2 := by
    rw [hrz]; field_simp; rfl
  set r : ℝ := min (ρ / 2) rz with hr
  have hr0 : 0 < r := lt_min (by positivity) hrz0
  set C₃ : ℝ≥0∞ := ENNReal.ofReal (lam₂ ^ (1 / (n : ℝ)) * η ^ 2 * Abar ^ 2) ^ q *
    (ENNReal.ofReal (η ^ n) * K₂) with hC₃
  set K : ℝ≥0∞ := ENNReal.ofReal (((2 * n + r₃) / r₃) ^ n) * C₃ with hK
  have hKtop : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK₂))
  refine ⟨thm1Const n q M₀ (M₀ / ρ) K, fun Ω f u hΩo hΩc hB1 hBn hfc hf hfω hu huc hGE hLE hu0 =>
    ?_⟩
  -- Step 1: bounds
  have hΩb : Bornology.IsBounded Ω := isBounded_ball.subset hBn
  have hfΩ : ∀ x ∈ Ω, lam₁ ≤ f x ∧ f x ≤ lam₂ := fun x hx => hf x (subset_closure hx)
  have hGEc : DetHessianGE Ω u lam₁ := detHessianGE_of_detHessianGEFun hGE fun x hx => (hfΩ x hx).1
  have hLEc : DetHessianLE Ω u lam₂ := detHessianLE_of_detHessianLEFun hLE fun x hx => (hfΩ x hx).2
  obtain ⟨w, hw⟩ := ((hCP.2 Ω hΩo hΩc hB1 hBn).1)
  have h4a := rpow_mul_model_le_and_le hn hΩo hΩc hB1 hBn hw hu huc hu0 hlam₁ hlam hGEc hLEc
  have h4b := model_quadratic_bounds hn hΩo hΩc hB1 hBn hw
  have hu_lo : ∀ x ∈ Ω, -M₀ ≤ u x := fun x hx => by
    have h1 := (h4a x hx).1
    have h2 := (h4b x hx).1
    have h3 : lam₂ ^ (1 / (n : ℝ)) * ((‖x‖ ^ 2 - (n : ℝ) ^ 2) / 2) ≤
        lam₂ ^ (1 / (n : ℝ)) * w x := mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : 0 ≤ lam₂ ^ (1 / (n : ℝ)) * ‖x‖ ^ 2 := by positivity
    rw [hM₀]; nlinarith
  have hu_dist : ∀ x ∈ Ω, u x ≤ -(lam₁ ^ (1 / (n : ℝ)) * infDist x (frontier Ω) / (2 * n)) :=
    fun x hx => by
      have h1 := (h4a x hx).2
      have h3 := mul_le_mul_of_nonneg_left (h4b x hx).2.2
        (by positivity : (0 : ℝ) ≤ lam₁ ^ (1 / (n : ℝ)))
      have : lam₁ ^ (1 / (n : ℝ)) * (-infDist x (frontier Ω) / (2 * n)) =
          -(lam₁ ^ (1 / (n : ℝ)) * infDist x (frontier Ω) / (2 * n)) := by ring
      linarith
  have hu_hi : ∀ x ∈ Ω, u x ≤ 0 := fun x hx => (hu_dist x hx).trans (by
    have : 0 ≤ infDist x (frontier Ω) := infDist_nonneg
    rw [neg_nonpos]; positivity)
  -- the local construction at points of `Ω_{ρ/2}`
  set W := {x ∈ Ω | d < infDist x (frontier Ω)} with hW
  set V := {x ∈ Ω | ρ < infDist x (frontier Ω)} with hV
  have hloc : ∀ x₀, ∃ Φ : (E n) → ℝ≥0∞, x₀ ∈ W →
      (∃ U, IsOpen U ∧ x₀ ∈ U ∧ ContDiffOn ℝ 1 u U) ∧ Measurable Φ ∧
      ∫⁻ x in ball x₀ r₃, Φ x ^ q ≤ C₃ ∧
      ∀ x ∈ ball x₀ r₃, ∀ z : E n, ‖z‖ < rz →
        ENNReal.ofReal |u (x + z) - u x - fderiv ℝ u x z| ≤ Φ x * ENNReal.ofReal (‖z‖ ^ 2) := by
    intro x₀
    by_cases hx₀ : x₀ ∈ W
    swap
    · exact ⟨0, fun h => absurd h hx₀⟩
    have hx₀Ω : x₀ ∈ Ω := hx₀.1
    have hx₀b : ball x₀ d ⊆ Ω := ball_subset_of_isOpen_of_lt_infDist_frontier hΩo hx₀Ω hx₀.2
    obtain ⟨p, hp⟩ := exists_isSupportingAt hΩo huc hx₀Ω
    have henv : ((u x₀ + δ : ℝ) : EReal) ≤ convexEnvelope Ω (fun _ => (0 : ℝ)) x₀ := by
      refine le_trans ?_ (le_convexEnvelope_of_forall_le (m := 0) (fun _ _ => le_rfl) x₀)
      have h1 := hu_dist x₀ hx₀Ω
      have h2 : lam₁ ^ (1 / (n : ℝ)) * d / (2 * n) ≤
          lam₁ ^ (1 / (n : ℝ)) * infDist x₀ (frontier Ω) / (2 * n) := by
        gcongr; exact hx₀.2.le
      exact_mod_cast (by linarith : u x₀ + δ ≤ 0)
    have hdiam := hcor Ω (fun _ => 0) u x₀ p hΩo ⟨0, hB1 (mem_ball_self one_pos)⟩ hΩc hBn
      continuousOn_const (fun _ _ _ _ => by simp) hu huc hGEc hLEc hu0 hx₀Ω henv hp h₁
      ⟨hh₁0, by rw [hh₁]; linarith⟩
    have hosc : ∀ x ∈ Ω, dist x x₀ ≤ η → |f x - f x₀| ≤ ε₀ * f x₀ := fun x hx hxd => by
      have h1 := hfω x (subset_closure hx) x₀ (subset_closure hx₀Ω)
      have h2 : «ω» (dist x x₀) ≤ «ω» t₀ := hω_mono (mem_Ici.2 dist_nonneg) (mem_Ici.2 ht₀0.le)
        (hxd.trans (min_le_right _ _))
      have h3 : lam₁ * ε₀ ≤ f x₀ * ε₀ := mul_le_mul_of_nonneg_right (hfΩ x₀ hx₀Ω).1 hε₀.le
      have h4 : «ω» t₀ < lam₁ * ε₀ := ht₀w
      linarith
    obtain ⟨S, A, b, c, a, v, hSo, hball, hSΩ, hc, hrep, hH, hmin, hA, hAinv, hcinv, hjac⟩ :=
      exists_normalized_section_of_diam hn hΩo hΩb (fun x hx => hlam₁.trans_le (hfΩ x hx).1)
        hu huc hGE hLE hM₀0 hd0 hηd hh₁0 hε₀ hε₀2 (fun x hx => (hfΩ x hx).2) hu_lo hu_hi hx₀b
        hp hdiam hosc
    set T : (E n) → (E n) := fun x => A x + b with hT
    obtain ⟨Θ, hΘm, hΘK, hΘb⟩ := hΘ₂ (T '' S) v ε₀ hH le_rfl
    -- `T x₀` is the minimum point, and Lemma N(b)
    obtain ⟨hεv, hεv2, hTSo, hTSc, hB1', hBn', hvc, hvconv, hv0, hvGE, hvLE⟩ := hH.2
    obtain ⟨-, xs, hxsΩ, hxsmin, hxsuniq, -, -, hxsd⟩ :=
      exists_unique_minimum_of_nearUnit hn hTSo hTSc hB1' hBn' hvc hvconv hv0 hεv hεv2 hvGE hvLE
    have hx₀S : x₀ ∈ S := hball (mem_ball_self hr₁0)
    have hTx₀ : T x₀ = xs := hxsuniq (T x₀) (subset_closure ⟨x₀, hx₀S, rfl⟩)
      (le_antisymm (hmin xs (subset_closure hxsΩ)) (hxsmin _ (subset_closure ⟨x₀, hx₀S, rfl⟩)))
    have hTB : ∀ x ∈ ball x₀ r₃, T x ∈
        {X ∈ T '' S | ρ' < infDist X (frontier (T '' S))} := by
      intro x hx
      have hdist : dist (T x) xs < ρ' := by
        rw [← hTx₀, dist_eq_norm]
        have : T x - T x₀ = (A : (E n) →L[ℝ] (E n)) (x - x₀) := by
          simp only [hT, map_sub, ContinuousLinearEquiv.coe_coe]; abel
        rw [this]
        calc ‖(A : (E n) →L[ℝ] (E n)) (x - x₀)‖
            ≤ ‖(A : (E n) →L[ℝ] (E n))‖ * ‖x - x₀‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ Abar * ‖x - x₀‖ := mul_le_mul_of_nonneg_right hA (norm_nonneg _)
          _ < Abar * r₃ := mul_lt_mul_of_pos_left (by rw [← dist_eq_norm]; exact hx) hAbar0
          _ = ρ' := by rw [hr₃]; field_simp
      refine ⟨ball_subset_of_isOpen_of_lt_infDist_frontier hTSo hxsΩ (by linarith) hdist, ?_⟩
      have := infDist_le_infDist_add_dist (x := xs) (y := T x) (s := frontier (T '' S))
      rw [dist_comm] at this
      linarith
    obtain ⟨hC1, hΦm, hΦK, hΦb⟩ := exists_local_opening hn hc hrep hH hA hAbar0 hrzA hq0
      ((ball_subset_ball hr₃r₁).trans hball) hTB hΘm hΘK hΘb
    refine ⟨_, fun _ => ⟨⟨S, hSo, hx₀S, hC1⟩, hΦm, hΦK.trans ?_, hΦb⟩⟩
    have hcinv0 : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
    have hAi0 : 0 ≤ ‖(A.symm : (E n) →L[ℝ] (E n))‖ := norm_nonneg _
    have e1 : c⁻¹ * ‖(A : (E n) →L[ℝ] (E n))‖ ^ 2 ≤ lam₂ ^ (1 / (n : ℝ)) * η ^ 2 * Abar ^ 2 := by
      calc c⁻¹ * ‖(A : (E n) →L[ℝ] (E n))‖ ^ 2
          ≤ (lam₂ ^ (1 / (n : ℝ)) * ‖(A.symm : (E n) →L[ℝ] (E n))‖ ^ 2) * Abar ^ 2 :=
            mul_le_mul hcinv (pow_le_pow_left₀ (norm_nonneg _) hA 2) (by positivity)
              (by positivity)
        _ ≤ lam₂ ^ (1 / (n : ℝ)) * η ^ 2 * Abar ^ 2 := by
            gcongr
    have e2 : affineJac A ≤ ENNReal.ofReal (η ^ n) :=
      hjac.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hAi0 hAinv n))
    rw [hC₃]
    gcongr
  choose Φ hΦ using hloc
  -- `u ∈ C¹(Ω_{ρ/2})`
  have hWo : IsOpen W := isOpen_innerParallel hΩo d
  have hC1W : ContDiffOn ℝ 1 u W := contDiffOn_of_locally_contDiffOn fun x hx => by
    obtain ⟨U, hU, hxU, hC⟩ := (hΦ x hx).1
    exact ⟨U, hU, hxU, hC.mono inter_subset_right⟩
  have hVW : V ⊆ W := fun x hx => ⟨hx.1, by rw [hd]; linarith [hx.2]⟩
  have hVΩ : V ⊆ Ω := fun x hx => hx.1
  -- Step 4: the covering and the global opening function
  obtain ⟨F, hFV, hFcard, hcov⟩ := exists_finset_cover hn0 hr₃0 V
    (hVΩ.trans hBn)
  set Θ : (E n) → ℝ≥0∞ := fun x => ⨆ i ∈ (F : Set (E n)), (ball i r₃).indicator (Φ i) x with hΘ
  have hΘm : Measurable Θ := Measurable.biSup _ F.countable_toSet fun i hi =>
    ((hΦ i (hVW (hFV i hi))).2.1).indicator measurableSet_ball
  have hΘle : ∀ i ∈ F, ∀ x ∈ ball i r₃, Φ i x ≤ Θ x := fun i hi x hx => by
    have : (ball i r₃).indicator (Φ i) x = Φ i x := indicator_of_mem hx _
    rw [← this]
    exact le_iSup₂ (f := fun j (_ : j ∈ (F : Set (E n))) => (ball j r₃).indicator (Φ j) x) i
      (Finset.mem_coe.2 hi)
  have hpt : ∀ x, Θ x ^ q ≤ ∑ i ∈ F, (ball i r₃).indicator (fun y => Φ i y ^ q) x := by
    intro x
    set Sx := ∑ i ∈ F, (ball i r₃).indicator (fun y => Φ i y ^ q) x
    have hle : Θ x ≤ Sx ^ q⁻¹ := by
      refine iSup₂_le fun i hi => ?_
      by_cases hx : x ∈ ball i r₃
      · rw [indicator_of_mem hx]
        have h1 : Φ i x ^ q ≤ Sx := by
          have := Finset.single_le_sum (f := fun j => (ball j r₃).indicator
            (fun y => Φ j y ^ q) x) (fun _ _ => bot_le) (Finset.mem_coe.1 hi)
          simpa [indicator_of_mem hx] using this
        calc Φ i x = (Φ i x ^ q) ^ q⁻¹ := (ENNReal.rpow_rpow_inv hq0.ne' _).symm
          _ ≤ Sx ^ q⁻¹ := ENNReal.rpow_le_rpow h1 (by positivity)
      · rw [indicator_of_notMem hx]; exact bot_le
    calc Θ x ^ q ≤ (Sx ^ q⁻¹) ^ q := ENNReal.rpow_le_rpow hle hq0.le
      _ = Sx := ENNReal.rpow_inv_rpow hq0.ne' _
  have hΘK : ∫⁻ x in V, Θ x ^ q ≤ K := by
    calc ∫⁻ x in V, Θ x ^ q
        ≤ ∫⁻ x, ∑ i ∈ F, (ball i r₃).indicator (fun y => Φ i y ^ q) x :=
          (setLIntegral_le_lintegral _ _).trans (lintegral_mono hpt)
      _ = ∑ i ∈ F, ∫⁻ x in ball i r₃, Φ i x ^ q := by
          rw [lintegral_finsetSum _ fun i hi =>
            (((hΦ i (hVW (hFV i hi))).2.1).pow_const q).indicator measurableSet_ball]
          exact Finset.sum_congr rfl fun i _ => lintegral_indicator measurableSet_ball _
      _ ≤ ∑ _i ∈ F, C₃ := Finset.sum_le_sum fun i hi => (hΦ i (hVW (hFV i hi))).2.2.1
      _ = (F.card : ℝ≥0∞) * C₃ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ K := by
          rw [hK, ← ENNReal.ofReal_natCast]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hFcard) _
  -- Step 3 of part (a) on `V = Ω_ρ`
  have hVo : IsOpen V := isOpen_innerParallel hΩo ρ
  refine hasW2qBound_of_opening hVo (hVΩ.trans hBn) hr0 (hC1W.mono ?_)
    (fun x hx => ?_) (fun x hx => ?_) hΘm hKtop hq hΘK (fun x hx z hz => ?_)
  · rintro _ ⟨x, hx, z, hz, rfl⟩
    rw [mem_ball_zero_iff] at hz
    have hzr : ‖z‖ < ρ / 2 := lt_of_lt_of_le hz (min_le_left _ _)
    refine ⟨ball_subset_of_isOpen_of_lt_infDist_frontier hΩo hx.1 (by linarith [hx.2] : ρ / 2 < _)
      (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hzr), ?_⟩
    have := infDist_le_infDist_add_dist (x := x) (y := x + z) (s := frontier Ω)
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg] at this
    rw [hd]; linarith [hx.2]
  · rw [abs_le]
    exact ⟨hu_lo x hx.1, (hu_hi x hx.1).trans hM₀0.le⟩
  · have hxW := hVW hx
    refine norm_fderiv_le_of_convexOn huc hx.1 ((hC1W.differentiableOn one_ne_zero x
      hxW).differentiableAt (hWo.mem_nhds hxW)) hρ₀
      (ball_subset_of_isOpen_of_lt_infDist_frontier hΩo hx.1 hx.2) fun y hy => ?_
    have hyΩ := ball_subset_of_isOpen_of_lt_infDist_frontier hΩo hx.1 hx.2 hy
    linarith [hu_hi y hyΩ, hu_lo x hx.1]
  · obtain ⟨i, hi, hxi⟩ : ∃ i ∈ F, x ∈ ball i r₃ := by
      have := hcov hx
      simp only [mem_iUnion] at this
      obtain ⟨i, hi, h⟩ := this
      exact ⟨i, hi, h⟩
    refine ((hΦ i (hVW (hFV i hi))).2.2.2 x hxi z (lt_of_lt_of_le hz (min_le_right _ _))).trans ?_
    exact mul_le_mul_left (hΘle i hi x hxi) _

end MongeAmpere

end
