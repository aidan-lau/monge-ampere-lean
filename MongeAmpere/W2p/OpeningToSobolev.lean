/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.W2p.OpeningFunction
public import MongeAmpere.W2p.Sobolev.PointwiseParaboloid
public import MongeAmpere.W2p.Sobolev.WeakDerivative
public import MongeAmpere.Section.NearUnitDensity.ModelNearMinimum
public import MongeAmpere.Convex.ClosureConvexEnvelope

/-!
# Theorem 1(a): interior `W^{2,q}` estimate for `det D²u` close to `1`

Step 3 and the conclusion of Theorem 1(a) (`w2p:thm1a:step3`, `w2p:thm:1a`).

* `norm_le_of_isSupportingAt`, `norm_fderiv_le_of_convexOn`: the gradient bound (F1)
  (`ext:w2p:F:convex`) `|∇u(x)| ≤ osc / dist`.
* `hasW2qBound_of_opening`: Step 3 in general form. If `u ∈ C¹(V + B_r)` with `|u| ≤ M`,
  `|Du| ≤ M'` on `V ⊆ B_n` and a measurable `Θ` with `∫_V Θ^q ≤ K` dominates the opening of `u`,
  then `‖u‖_{W^{2,q}(V)} ≤ C(n, q, M, M', K)`: Lemma W (`w2p:lem:W`) for the second derivatives,
  the classical first derivatives as weak derivatives, and the sup bounds for the lower orders
  (a routine point left implicit in `w2p:thm1a:step3`).
* `exists_hasW2qBound_of_detHessian_near_one_of_inputs`: Theorem 1(a) with the proved inputs
  (F3)(ii), (F7), (F8a), (F8b), (F8c), (F9) as explicit hypotheses, verbatim.

The public statement takes `ε ≤ ε₀` with no lower bound on `ε`: since `1 - ε₀ ≤ 1 - ε` and
`1 + ε ≤ 1 + ε₀`, the hypotheses imply `(H_{ε₀})` (monotonicity of (V1)/(V2) in the constant), and
the estimate for `(H_{ε₀})` is used (the second point left implicit in `w2p:thm1a:step3`).
-/

@[expose] public section

namespace MongeAmpere

open Set Metric MeasureTheory

variable {n : ℕ}

/-- The derivatives of order `≤ 2` used in Step 3 of Theorem 1(a): `u`, the classical first
derivatives, and given functions `H i j` for the second derivatives. -/
noncomputable def openingDeriv (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (H : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) :
    (k : Fin 3) → (Fin k → Fin n) → EuclideanSpace ℝ (Fin n) → ℝ
  | ⟨0, _⟩, _ => u
  | ⟨1, _⟩, α => fun x => fderiv ℝ u x (EuclideanSpace.single (α 0) 1)
  | ⟨2, _⟩, α => H (α 0) (α 1)

/-- The constant of Step 3 of Theorem 1(a):
`max {|B_n|^{1/q} M, |B_n|^{1/q} M', 2 K^{1/q}}`. -/
noncomputable def thm1Const (n : ℕ) (q M M' : ℝ) (K : ENNReal) : ℝ :=
  max (max ((volume (ball (0 : EuclideanSpace ℝ (Fin n)) n)).toReal ^ (1 / q) * M)
    ((volume (ball (0 : EuclideanSpace ℝ (Fin n)) n)).toReal ^ (1 / q) * M'))
    (2 * K.toReal ^ (1 / q))

end MongeAmpere

end

public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal ContDiff Pointwise

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-! ### The gradient bound (F1) -/

/-- (F1) (`ext:w2p:F:convex`): a supporting slope `p` at `x` with `B_d(x) ⊆ Ω` and
`u - u(x) ≤ M` on `B_d(x)` satisfies `|p| ≤ M/d`. -/
theorem norm_le_of_isSupportingAt {Ω : Set (E n)} {u : (E n) → ℝ} {x p : E n}
    (hp : IsSupportingAt Ω u x p) {d M : ℝ} (hd : 0 < d) (hball : ball x d ⊆ Ω)
    (hosc : ∀ y ∈ ball x d, u y - u x ≤ M) : ‖p‖ ≤ M / d := by
  have hM : 0 ≤ M := by simpa using hosc x (mem_ball_self hd)
  rw [le_div_iff₀ hd]
  by_contra hlt
  push Not at hlt
  have hp0 : 0 < ‖p‖ := by
    by_contra h0
    push Not at h0
    nlinarith [norm_nonneg p]
  set t := (M / ‖p‖ + d) / 2 with ht
  have hMp : M / ‖p‖ < d := by rw [div_lt_iff₀ hp0]; linarith
  have htd : t < d := by rw [ht]; linarith
  have htM : M < t * ‖p‖ := by
    have : M / ‖p‖ < t := by rw [ht]; linarith
    rwa [div_lt_iff₀ hp0] at this
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  set y := x + (t / ‖p‖) • p with hy
  have hyx : y - x = (t / ‖p‖) • p := by rw [hy]; abel
  have hyb : y ∈ ball x d := by
    rw [mem_ball, dist_eq_norm, hyx, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hp0.ne']
    exact htd
  have h1 := hp y (hball hyb)
  rw [hyx, real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
  have h2 := hosc y hyb
  have : t / ‖p‖ * ‖p‖ ^ 2 = t * ‖p‖ := by field_simp
  linarith

/-- (F1) for the derivative of a convex function at a point of differentiability. -/
theorem norm_fderiv_le_of_convexOn {Ω : Set (E n)} {u : (E n) → ℝ} (hu : ConvexOn ℝ Ω u)
    {x : E n} (hx : x ∈ Ω) (hd : DifferentiableAt ℝ u x) {d M : ℝ} (hd0 : 0 < d)
    (hball : ball x d ⊆ Ω) (hosc : ∀ y ∈ ball x d, u y - u x ≤ M) :
    ‖fderiv ℝ u x‖ ≤ M / d := by
  have h := norm_le_of_isSupportingAt (isSupportingAt_gradient_of_convexOn hu hx hd) hd0 hball
    hosc
  rwa [gradient, LinearIsometryEquiv.norm_map] at h

/-! ### Step 3: from the opening bound to the `W^{2,q}` bound -/

/-- A function bounded by `C` on `V ⊆ B_n` has `‖g‖_{L^q(V)} ≤ |B_n|^{1/q} C`. -/
theorem eLpNorm_le_of_forall_abs_le {V : Set (E n)} (hV : MeasurableSet V)
    (hVb : V ⊆ ball 0 n) {g : (E n) → ℝ} (hg : AEStronglyMeasurable g (volume.restrict V))
    {C : ℝ} (hC : ∀ x ∈ V, |g x| ≤ C) {q : ℝ} (hq : 0 < q) :
    MemLp g (ENNReal.ofReal q) (volume.restrict V) ∧
      eLpNorm g (ENNReal.ofReal q) (volume.restrict V) ≤
        ENNReal.ofReal ((volume (ball (0 : E n) n)).toReal ^ (1 / q) * C) := by
  have hae : ∀ᵐ x ∂(volume.restrict V), ‖g x‖ ≤ C :=
    (ae_restrict_iff' hV).2 (ae_of_all _ fun x hx => by rw [Real.norm_eq_abs]; exact hC x hx)
  have : IsFiniteMeasure (volume.restrict V) :=
    isFiniteMeasure_restrict.2 ((measure_mono hVb).trans_lt measure_ball_lt_top).ne
  refine ⟨MemLp.of_bound hg C hae, (eLpNorm_le_of_ae_bound hg hae).trans ?_⟩
  by_cases hVe : V = ∅
  · subst hVe
    simp [ENNReal.toReal_ofReal hq.le, ENNReal.zero_rpow_of_pos (inv_pos.2 hq)]
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hVe
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x hx)
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hq.le, ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
    ENNReal.ofReal_toReal measure_ball_lt_top.ne, one_div]
  exact mul_le_mul_left (ENNReal.rpow_le_rpow (measure_mono hVb) (by positivity)) _

/-- **Theorem 1(a), Step 3** (`w2p:thm1a:step3`), general form. Let `V ⊆ B_n` be open, `r > 0`,
`u ∈ C¹(V + B_r)` with `|u| ≤ M` and `‖Du‖ ≤ M'` on `V`, and let `Θ` be measurable with
`∫_V Θ^q ≤ K < ∞` and `|u(x + z) - u(x) - Du(x) z| ≤ Θ(x) |z|²` for `x ∈ V`, `|z| < r`. Then
`‖u‖_{W^{2,q}(V)} ≤ thm1Const n q M M' K`. Graph dependencies: `w2p:lem:W`, `w2p:thm:1.w2q`. -/
theorem hasW2qBound_of_opening {V : Set (E n)} (hV : IsOpen V) (hVb : V ⊆ ball 0 n) {r : ℝ}
    (hr : 0 < r) {u : (E n) → ℝ} (hu : ContDiffOn ℝ 1 u (V + ball 0 r)) {M M' : ℝ}
    (hM : ∀ x ∈ V, |u x| ≤ M) (hM' : ∀ x ∈ V, ‖fderiv ℝ u x‖ ≤ M') {Θ : (E n) → ℝ≥0∞}
    (hΘm : Measurable Θ) {K : ℝ≥0∞} (hK : K ≠ ⊤) {q : ℝ} (hq : 1 < q)
    (hΘK : ∫⁻ x in V, Θ x ^ q ≤ K)
    (hΘ : ∀ x ∈ V, ∀ z : E n, ‖z‖ < r →
      ENNReal.ofReal |u (x + z) - u x - fderiv ℝ u x z| ≤ Θ x * ENNReal.ofReal (‖z‖ ^ 2)) :
    MongeAmpere.HasW2qBound V u q (thm1Const n q M M' K) := by
  have hq0 : 0 < q := by linarith
  have hVm : MeasurableSet V := hV.measurableSet
  have hVsub : V ⊆ V + ball 0 r := fun x hx => ⟨x, hx, 0, mem_ball_self hr, add_zero x⟩
  have hO : IsOpen (V + ball (0 : E n) r) := hV.add_right
  have hu1 : ContDiffOn ℝ 1 u V := hu.mono hVsub
  -- the `L^q` norm of `Θ`
  have hΘn : eLpNorm Θ (ENNReal.ofReal q) (volume.restrict V) ≤
      ENNReal.ofReal (K.toReal ^ (1 / q)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top
      hΘm.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
    simp only [eNorm_eq_self]
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal hK]
    exact ENNReal.rpow_le_rpow hΘK (by positivity)
  have hΘq : MemLp Θ (ENNReal.ofReal q) (volume.restrict V) :=
    (memLp_iff_eLpNorm_of_ne_zero (by simpa using hq0)).2 (hΘn.trans_lt ENNReal.ofReal_lt_top)
  choose H hHw hHm hHn using exists_hasWeakDerivOn_of_pointwise_paraboloid hV hr hu hΘ hq hΘq
  have hCM : (volume (ball (0 : E n) n)).toReal ^ (1 / q) * M ≤ thm1Const n q M M' K :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hCM' : (volume (ball (0 : E n) n)).toReal ^ (1 / q) * M' ≤ thm1Const n q M M' K :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hCK : 2 * K.toReal ^ (1 / q) ≤ thm1Const n q M M' K := le_max_right _ _
  have hDc : ∀ i : Fin n, ContinuousOn (fun x => fderiv ℝ u x (EuclideanSpace.single i 1)) V :=
    fun i => (hu1.continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply continuousOn_const
  refine ⟨openingDeriv u H, fun k α => ?_⟩
  rcases k with ⟨_ | _ | _ | k, hk⟩
  · -- order zero: `u` itself
    obtain ⟨hm, hn⟩ := eLpNorm_le_of_forall_abs_le hVm hVb
      (hu1.continuousOn.aestronglyMeasurable hVm) hM hq0
    refine ⟨⟨hu1.continuousOn.locallyIntegrableOn hVm, hu1.continuousOn.locallyIntegrableOn hVm,
      fun φ _ _ _ => by simp [openingDeriv]⟩, hm, hn.trans (ENNReal.ofReal_le_ofReal hCM)⟩
  · -- order one: the classical first derivatives
    have hb : ∀ x ∈ V, |fderiv ℝ u x (EuclideanSpace.single (α 0) 1)| ≤ M' := fun x hx => by
      rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      simpa using hM' x hx
    obtain ⟨hm, hn⟩ := eLpNorm_le_of_forall_abs_le hVm hVb
      ((hDc (α 0)).aestronglyMeasurable hVm) hb hq0
    refine ⟨⟨hu1.continuousOn.locallyIntegrableOn hVm, (hDc (α 0)).locallyIntegrableOn hVm,
      fun φ hφ hc hs => ?_⟩, hm, hn.trans (ENNReal.ofReal_le_ofReal hCM')⟩
    change ∫ x in V, u x * iteratedFDeriv ℝ 1 φ x _ =
      (-1) ^ 1 * ∫ x in V, fderiv ℝ u x (EuclideanSpace.single (α 0) 1) * φ x
    simp only [iteratedFDeriv_one_apply, pow_one, neg_one_mul]
    exact integral_mul_fderiv_eq_neg_of_contDiffOn hV hu1 hφ hc hs _
  · -- order two: Lemma W
    have hα : α = ![α 0, α 1] := by
      ext i; fin_cases i <;> rfl
    refine ⟨?_, hHm (α 0) (α 1), (hHn (α 0) (α 1)).trans ?_⟩
    · change MongeAmpere.HasWeakDerivOn V u α (H (α 0) (α 1))
      conv_lhs => rw [hα]
      exact hHw (α 0) (α 1)
    · calc 2 * eLpNorm Θ (ENNReal.ofReal q) (volume.restrict V)
          ≤ 2 * ENNReal.ofReal (K.toReal ^ (1 / q)) := mul_le_mul_right hΘn _
        _ = ENNReal.ofReal (2 * K.toReal ^ (1 / q)) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        _ ≤ ENNReal.ofReal (thm1Const n q M M' K) := ENNReal.ofReal_le_ofReal hCK
  · omega

/-- **Theorem 1(a)** (`w2p:thm:1a`), with the proved inputs (F3)(ii) (`hF3`), (F7) (`hF7`),
(F8a) (`hF8a`), (F8b) (`hF8b`), (F8c) (`hF8c`), (F9) (`hF9`) as explicit hypotheses, their public
statements verbatim (all consumed through Lemma M and the decay lemma). Let `n ≥ 2` and `1 < q < ∞`.
There is `ε₀ = ε(n, q) > 0` such that for every `ρ ∈ (0, 1/2]` there is `C = C(n, q, ρ)` with: if
`Ω` is a normalized domain, `u ∈ C(closure Ω)` is convex, `u = 0` on `∂Ω` and
`1 - ε ≤ det D²u ≤ 1 + ε` in `Ω` in the viscosity sense with `ε ≤ ε₀`, then
`‖u‖_{W^{2,q}(Ω_ρ)} ≤ C`. Graph dependencies: `w2p:thm1a:step3` (`hasW2qBound_of_opening`, with
`w2p:lem:W`, `w2p:lem:N.a`, `w2p:lem:4.d` in the form `-n² ≤ u ≤ 0`, `ext:w2p:F:convex`),
`w2p:thm1a:step1`, `w2p:thm1a:step2` (`exists_opening_bound`), `w2p:thm:1.w2q`, `w2p:def:H`,
`w2p:notation#omega-rho`. -/
theorem exists_hasW2qBound_of_detHessian_near_one_of_inputs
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
    {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : 1 < q) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → ∃ C : ℝ,
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ),
        IsOpen Ω → Convex ℝ Ω → Metric.ball 0 1 ⊆ Ω → Ω ⊆ Metric.ball 0 n →
        ContinuousOn u (closure Ω) → ConvexOn ℝ Ω u → (∀ x ∈ frontier Ω, u x = 0) →
        ε ≤ ε₀ → DetHessianGE Ω u (1 - ε) → DetHessianLE Ω u (1 + ε) →
        MongeAmpere.HasW2qBound {x ∈ Ω | ρ < Metric.infDist x (frontier Ω)} u q C := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨CP, hCP⟩ := exists_model_bounds hF7 hF8a hF8b hF8c hF9 hn
  obtain ⟨ε₀, hε₀, hε₀2, hK⟩ := exists_opening_bound hF3 hF7 hn hCP hq
  refine ⟨ε₀, hε₀, fun ρ hρ hρ2 => ?_⟩
  obtain ⟨K, hKtop, hΘ⟩ := hK ρ hρ hρ2
  refine ⟨thm1Const n q ((n : ℝ) ^ 2) ((n : ℝ) ^ 2 / ρ) K,
    fun Ω u ε hΩo hΩc hB1 hBn hu huc hu0 hε hGE hLE => ?_⟩
  have hH : IsNearUnitSolution ε₀ Ω u := ⟨hn, hε₀, hε₀2, hΩo, hΩc, hB1, hBn, hu, huc, hu0,
    fun x hx φ hφ hmax => (by linarith : 1 - ε₀ ≤ 1 - ε).trans (hGE x hx φ hφ hmax),
    fun x hx φ hφ hc hmin => (hLE x hx φ hφ hc hmin).trans (by linarith)⟩
  obtain ⟨Θ, hΘm, hΘK, hΘb⟩ := hΘ Ω u ε₀ hH le_rfl
  have hS := hH.sectHyp
  have hC1 : ContDiffOn ℝ 1 u Ω := (hS.lemN_a hn).2
  have hlo : ∀ x ∈ Ω, -((n : ℝ) ^ 2) ≤ u x := fun x hx => hS.neg_sectM₂_le (subset_closure hx)
  have hhi : ∀ x ∈ Ω, u x ≤ 0 := fun x hx => hS.nonpos x (subset_closure hx)
  have hVΩ : {x ∈ Ω | ρ < infDist x (frontier Ω)} ⊆ Ω := fun x hx => hx.1
  refine hasW2qBound_of_opening (isOpen_innerParallel hΩo ρ) (hVΩ.trans hBn)
    (half_pos hρ) (hC1.mono ?_) (fun x hx => ?_) (fun x hx => ?_) hΘm hKtop hq hΘK hΘb
  · rintro _ ⟨x, hx, z, hz, rfl⟩
    refine ball_subset_of_isOpen_of_lt_infDist_frontier hΩo hx.1 (by linarith [hx.2] : ρ / 2 < _) ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    simpa using hz
  · rw [abs_le]
    exact ⟨hlo x hx.1, (hhi x hx.1).trans (by positivity)⟩
  · refine norm_fderiv_le_of_convexOn huc hx.1 (hS.differentiableAt hn hx.1) hρ
      (ball_subset_of_isOpen_of_lt_infDist_frontier hΩo hx.1 hx.2) fun y hy => ?_
    have hyΩ := ball_subset_of_isOpen_of_lt_infDist_frontier hΩo hx.1 hx.2 hy
    linarith [hhi y hyΩ, hlo x hx.1]

end MongeAmpere

end
