/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.EvansKrylov.ParaboloidContactMeasure
public import MongeAmpere.Elliptic.EvansKrylov.DistributionDecay
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Evans–Krylov: decay of the non-contact set (one-sided `W^{2,δ}`)

Decay of the non-contact set ([CC, Lemmas 7.6–7.8 and Prop. 7.4], ball
version, one side): there are `M > 1`, `c > 0`, `η > 0`, depending only on `n`, `lam`, `Lam`, such
that every `u ∈ C²(B₉)` with `|u| ≤ 1` and `M⁻(D²u) ≤ η` in `B₉` satisfies
`(1 + c)ᵏ |B₁ \ G_{Mᵏ}(u, B₉)| ≤ |B₁|`, where `G_t(u, Ω) = paraTouch Ω u t` is the set of points at
which `u` is touched from below on `Ω` by a concave paraboloid of opening `t`.

Proof: as for `volume_superlevel_decay`, by the covering lemma `ink_spots_volume`. Base: the measure
lemma with contact paraboloids (`exists_volume_paraContact_ge`) for `(u + 1) / 2`. Dense step
(`dense_step_touch`): if `y ∈ B̄_{2r}(x) ∩ B₁` is touched by the paraboloid `P_y` of opening `Mᵏ`,
then `ũ(ξ) = (u - P_y)(z + 4r ξ) / (K Mᵏ (4r)²)` satisfies the hypotheses of
`exists_volume_paraContact_ge` on the preimage of `B₉`; its contact points give
(`mem_paraTouch_of_rescale`) contact points of `u` of opening `(1 + M₁ K) Mᵏ ≤ Mᵏ⁺¹` filling a fixed
proportion of `B̄_r(x)`.

## Main results

* `paraTouch`, `paraTouch_mono`, `paraTouch_eq_paraContact`, `measurableSet_paraTouch`.
* `mem_paraTouch_of_rescale`, `mem_paraTouch_const_mul_add`.
* `dense_step_touch`, `volume_noncontact_decay`: decay of the non-contact set.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory InnerProductSpace
open scoped InnerProductSpace RealInnerProductSpace ENNReal

variable {n : ℕ}

/-- The set `G_t(u, Ω)` of points of `Ω` at which `u` is touched from below on `Ω` by some
concave paraboloid of opening `t`. -/
def paraTouch (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x ∈ Ω ∧ ∃ p : EuclideanSpace ℝ (Fin n),
    ∀ y ∈ Ω, u x + ⟪p, y - x⟫ - t / 2 * ‖y - x‖ ^ 2 ≤ u y}

theorem paraTouch_mono {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {t t' : ℝ} (htt' : t ≤ t') : paraTouch Ω u t ⊆ paraTouch Ω u t' := by
  rintro x ⟨hx, p, hp⟩
  refine ⟨hx, p, fun y hy => le_trans ?_ (hp y hy)⟩
  have : t / 2 * ‖y - x‖ ^ 2 ≤ t' / 2 * ‖y - x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

theorem paraContact_subset_paraTouch (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) : paraContact Ω u t ⊆ paraTouch Ω u t :=
  fun _ hx => ⟨hx.1, _, hx.2⟩

/-- In an open set, the slope of a touching paraboloid is the gradient. -/
theorem paraTouch_eq_paraContact {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsOpen Ω) (hu : ∀ x ∈ Ω, DifferentiableAt ℝ u x)
    (t : ℝ) : paraTouch Ω u t = paraContact Ω u t := by
  refine Subset.antisymm ?_ (paraContact_subset_paraTouch Ω u t)
  rintro x ⟨hx, p, hp⟩
  refine ⟨hx, ?_⟩
  set h : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y => u y - (u x + ⟪p, y - x⟫ - t / 2 * ‖y - x‖ ^ 2) with hh
  have hmin : IsLocalMin h x := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    have := hp y hy
    simp only [hh, sub_self, inner_zero_right, norm_zero]
    norm_num
    linarith
  have hq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) =>
      u x + ⟪p, y - x⟫ - t / 2 * ‖y - x‖ ^ 2) (innerSL ℝ p) x := by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => ⟪p, y - x⟫) (innerSL ℝ p) x := by
      have := ((innerSL ℝ p).hasFDerivAt (x := x)).sub_const ⟪p, x⟫
      convert this using 1
      funext y; simp [inner_sub_right]
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => t / 2 * ‖y - x‖ ^ 2)
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x := by
      have := (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x).norm_sq).const_mul (t / 2)
      simpa using this
    convert (h1.const_add (u x)).sub h2 using 1
    simp
  have hd : HasFDerivAt h (fderiv ℝ u x - innerSL ℝ p) x :=
    (hu x hx).hasFDerivAt.sub hq
  have h0 := hmin.hasFDerivAt_eq_zero hd
  have hgrad : gradient u x = p := by
    refine ext_inner_right ℝ fun v => ?_
    rw [inner_gradient_left]
    have := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L v) h0
    simp only [sub_apply, innerSL_apply_apply, zero_apply] at this
    linarith
  rw [hgrad]
  exact hp

/-- `G_t(u, Ω)` is measurable for `Ω` open and `u ∈ C²(Ω)`. -/
theorem measurableSet_paraTouch {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) (t : ℝ) :
    MeasurableSet (paraTouch Ω u t) := by
  rw [paraTouch_eq_paraContact hΩ (fun x hx =>
    (hu.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)) t]
  have hU : IsOpen (⋃ y ∈ Ω,
      {x | x ∈ Ω ∧ u y < u x + ⟪gradient u x, y - x⟫ - t / 2 * ‖y - x‖ ^ 2}) := by
    refine isOpen_biUnion fun y _ => isOpen_iff_mem_nhds.2 fun x hx => ?_
    have hux : ContDiffAt ℝ 2 u x := hu.contDiffAt (hΩ.mem_nhds hx.1)
    have hc : ContinuousAt
        (fun z => u z + ⟪gradient u z, y - z⟫ - t / 2 * ‖y - z‖ ^ 2) x :=
      (hux.continuousAt.add ((continuousAt_gradient_of_contDiffAt hux).inner
        (continuousAt_const.sub continuousAt_id))).sub
        (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).norm.pow 2))
    filter_upwards [hΩ.mem_nhds hx.1, hc.eventually (isOpen_Ioi.mem_nhds hx.2)] with z h1 h2
    exact ⟨h1, h2⟩
  have heq : paraContact Ω u t = Ω \ ⋃ y ∈ Ω,
      {x | x ∈ Ω ∧ u y < u x + ⟪gradient u x, y - x⟫ - t / 2 * ‖y - x‖ ^ 2} := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun hU => ?_⟩
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hU
      exact absurd (h2 y hy) (not_le.2 hxy.2)
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun y hy => ?_⟩
      by_contra hc
      exact h2 (mem_iUnion₂.2 ⟨y, hy, h1, lt_of_not_ge hc⟩)
  rw [heq]
  exact hΩ.measurableSet.diff hU.measurableSet

/-- Rescaling a touching paraboloid: if `ũ(ξ) = c (u(z + s ξ) - P(z + s ξ))` with
`P(ζ) = u y + ⟪p, ζ - y⟫ - t₀ / 2 |ζ - y|²` is touched at `ξ` on the preimage of `Ω` by a
paraboloid of opening `t₁`, then `u` is touched at `z + s ξ` on `Ω` with opening
`t₀ + t₁ / (c s²)`. -/
theorem mem_paraTouch_of_rescale {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {z y p ξ q : EuclideanSpace ℝ (Fin n)} {s c t₀ t₁ : ℝ}
    (hs : 0 < s) (hc : 0 < c) (hξΩ : z + s • ξ ∈ Ω)
    (hξ : ∀ ξ' ∈ (fun ξ => z + s • ξ) ⁻¹' Ω,
      c * (u (z + s • ξ) - (u y + ⟪p, z + s • ξ - y⟫ - t₀ / 2 * ‖z + s • ξ - y‖ ^ 2)) +
        ⟪q, ξ' - ξ⟫ - t₁ / 2 * ‖ξ' - ξ‖ ^ 2 ≤
      c * (u (z + s • ξ') - (u y + ⟪p, z + s • ξ' - y⟫ - t₀ / 2 * ‖z + s • ξ' - y‖ ^ 2))) :
    z + s • ξ ∈ paraTouch Ω u (t₀ + t₁ / (c * s ^ 2)) := by
  set x' := z + s • ξ with hx'
  refine ⟨hξΩ, (1 / (c * s)) • q + (p - t₀ • (x' - y)), fun ζ hζ => ?_⟩
  set ξ' := s⁻¹ • (ζ - z) with hξ'
  have hzξ' : z + s • ξ' = ζ := by
    rw [hξ', smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_sub_cancel]
  have hdiff : ξ' - ξ = s⁻¹ • (ζ - x') := by
    rw [hξ', hx', show ζ - (z + s • ξ) = (ζ - z) - s • ξ by abel, smul_sub (s⁻¹) (ζ - z),
      smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  have h := hξ ξ' (by simp only [mem_preimage]; rw [hzξ']; exact hζ)
  rw [hzξ', hdiff, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs,
    mul_pow] at h
  -- abstract the geometry
  set a := ζ - x' with ha
  set b := x' - y with hb
  have hζy : ζ - y = a + b := by rw [ha, hb]; abel
  rw [hζy] at h
  rw [inner_add_left, inner_smul_left, inner_sub_left, inner_smul_left]
  simp only [RCLike.conj_to_real]
  rw [inner_add_right, norm_add_sq_real] at h
  set A1 := ⟪q, a⟫
  set A2 := ⟪p, a⟫
  set A3 := ⟪a, b⟫
  set N := ‖a‖ ^ 2
  have hA3 : ⟪b, a⟫ = A3 := real_inner_comm _ _
  rw [hA3]
  have hcs : 0 < c * s ^ 2 := by positivity
  have hkey : u x' + (1 / (c * s) * A1 + (A2 - t₀ * A3)) - (t₀ + t₁ / (c * s ^ 2)) / 2 * N -
      u ζ = (c * (u x' - (u y + ⟪p, b⟫ - t₀ / 2 * ‖b‖ ^ 2)) + s⁻¹ * A1 - t₁ / 2 * (s⁻¹ ^ 2 * N) -
      c * (u ζ - (u y + (A2 + ⟪p, b⟫) - t₀ / 2 * (N + 2 * A3 + ‖b‖ ^ 2)))) / c := by
    field_simp
    ring
  have : (c * (u x' - (u y + ⟪p, b⟫ - t₀ / 2 * ‖b‖ ^ 2)) + s⁻¹ * A1 - t₁ / 2 * (s⁻¹ ^ 2 * N) -
      c * (u ζ - (u y + (A2 + ⟪p, b⟫) - t₀ / 2 * (N + 2 * A3 + ‖b‖ ^ 2)))) / c ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le
  linarith

/-- Scaling a touching paraboloid by a positive factor and adding a constant. -/
theorem mem_paraTouch_const_mul_add {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {a b t : ℝ} (ha : 0 < a) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ paraTouch Ω (fun y => a * u y + b) t) : x ∈ paraTouch Ω u (t / a) := by
  obtain ⟨hxΩ, p, hp⟩ := hx
  refine ⟨hxΩ, a⁻¹ • p, fun y hy => ?_⟩
  have h := hp y hy
  rw [inner_smul_left, RCLike.conj_to_real]
  have : a * (u x + a⁻¹ * ⟪p, y - x⟫ - t / a / 2 * ‖y - x‖ ^ 2) =
      a * u x + b + ⟪p, y - x⟫ - t / 2 * ‖y - x‖ ^ 2 - b := by
    field_simp
    ring
  nlinarith

/-- The dense-ball step of the decay of the non-contact set: if `B̄_r(x)` is almost covered by
`G_{Mᵏ⁺¹}` but some `y ∈ B̄_{2r}(x) ∩ B₁` lies in `G_{Mᵏ}`,
`MongeAmpere.exists_volume_paraContact_ge` applied to
the rescaled `u - P_y` gives a contradiction. -/
theorem dense_step_touch [NeZero n] {lam Lam M₁ μ η₀ : ℝ}
    (hB6b : ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))),
      closedBall 0 2 ⊆ Ω → ContDiffOn ℝ 2 u (ball 0 2) → ContinuousOn u (closedBall 0 2) →
      (∀ x ∈ Ω, 0 ≤ u x) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 2, PucciSuper lam Lam (hessian u x) η₀) →
      (∃ x₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, u x₀ ≤ 1) →
      ENNReal.ofReal μ ≤
        volume {x | x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8) ∧ x ∈ paraContact Ω u M₁})
    {K M δ : ℝ} (hη₀ : 0 < η₀) (hM₁ : 0 < M₁) (hK0 : 0 < K)
    (hK : (η₀ + n * |Lam|) / K ≤ η₀) (hM : 1 + M₁ * K ≤ M) (hM1 : 1 ≤ M)
    (hδ : δ * (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal ≤ μ * 4 ^ n)
    (hδ0 : 0 ≤ δ) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u (ball 0 9))
    (hsuper : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 9, PucciSuper lam Lam (hessian u x) η₀)
    (k : ℕ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hlt : volume ((closedBall x r ∩ ball 0 1) \
        (ball 0 1 \ paraTouch (ball 0 9) u (M ^ (k + 1)))) <
      ENNReal.ofReal δ * volume (closedBall x r)) :
    closedBall x (2 * r) ∩ ball 0 1 ⊆ ball 0 1 \ paraTouch (ball 0 9) u (M ^ k) := by
  intro y ⟨hy, hy1⟩
  refine ⟨hy1, fun hyG => ?_⟩
  obtain ⟨hyΩ, p, hp⟩ := hyG
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
  have hnx : 0 ≤ ‖x‖ := norm_nonneg x
  set z : EuclideanSpace ℝ (Fin n) := (1 - r / 2) • x with hz
  have hzx : ‖z - x‖ ≤ r / 2 * ‖x‖ := by
    rw [hz, sub_smul, one_smul, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have hz1 : ‖z‖ ≤ (1 - r / 2) * ‖x‖ := by
    rw [hz, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  set s : ℝ := 4 * r with hs
  have hs0 : 0 < s := by positivity
  have hMk : 1 ≤ M ^ k := one_le_pow₀ hM1
  have hMk0 : 0 < M ^ k := by linarith
  set cc : ℝ := 1 / (K * M ^ k * s ^ 2) with hcc
  have hcc0 : 0 < cc := by positivity
  set T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun ξ => z + s • ξ with hT
  have hTc : ContDiff ℝ 2 T := contDiff_const.add (contDiff_id.const_smul s)
  have hTnorm : ∀ ξ, ‖T ξ‖ ≤ ‖z‖ + s * ‖ξ‖ := fun ξ => by
    calc ‖T ξ‖ ≤ ‖z‖ + ‖s • ξ‖ := norm_add_le _ _
      _ = ‖z‖ + s * ‖ξ‖ := by rw [norm_smul s ξ, Real.norm_eq_abs, abs_of_pos hs0]
  have hTcb : ∀ ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 2,
      T ξ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 9 := fun ξ hξ => by
    rw [mem_closedBall_zero_iff] at hξ
    rw [mem_ball_zero_iff]
    have := hTnorm ξ
    nlinarith
  set Q : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun ζ => M ^ k / 2 * ‖ζ - y‖ ^ 2 + ⟪-p, ζ⟫ + (⟪p, y⟫ - u y) with hQ
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun ζ => u ζ + Q ζ with hg
  have hQc : ContDiff ℝ 2 Q := contDiff_quadratic _ _ _ _
  have hgP : ∀ ζ, g ζ = u ζ - (u y + ⟪p, ζ - y⟫ - M ^ k / 2 * ‖ζ - y‖ ^ 2) := fun ζ => by
    simp only [hg, hQ, inner_neg_left, inner_sub_right]; ring
  set ũ : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ => cc * g (T ξ) + 0 with hũ
  set Ωt := T ⁻¹' ball (0 : EuclideanSpace ℝ (Fin n)) 9 with hΩt
  have hgC : ContDiffOn ℝ 2 g (ball 0 9) := hu.add hQc.contDiffOn
  have hũC : ContDiffOn ℝ 2 ũ (ball 0 2) :=
    (contDiffOn_const.mul (hgC.comp hTc.contDiffOn
      fun ξ hξ => hTcb ξ (ball_subset_closedBall hξ))).add contDiffOn_const
  have hũcont : ContinuousOn ũ (closedBall 0 2) :=
    (continuousOn_const.mul (hgC.continuousOn.comp hTc.continuous.continuousOn
      fun ξ hξ => hTcb ξ hξ)).add continuousOn_const
  have hũ0 : ∀ ξ ∈ Ωt, 0 ≤ ũ ξ := fun ξ hξ => by
    simp only [hũ, add_zero]
    refine mul_nonneg hcc0.le ?_
    rw [hgP]
    linarith [hp (T ξ) hξ]
  have hũsuper : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 2,
      PucciSuper lam Lam (hessian ũ ξ) η₀ := by
    intro ξ hξ
    have hTξ := hTcb ξ (ball_subset_closedBall hξ)
    obtain ⟨a, ha, htr⟩ := hsuper _ hTξ
    refine ⟨a, ha, ?_⟩
    have hux : ContDiffAt ℝ 2 u (z + s • ξ) := hu.contDiffAt (isOpen_ball.mem_nhds hTξ)
    have hgx : ContDiffAt ℝ 2 g (z + s • ξ) := hux.add hQc.contDiffAt
    have hgT : ContDiffAt ℝ 2 (fun ξ => g (z + s • ξ)) ξ :=
      ContDiffAt.comp (g := g) (f := T) ξ hgx hTc.contDiffAt
    rw [hũ, hessian_const_mul_add_const hgT, hessian_comp_affine_smul z s hgx, hg,
      hessian_add hux hQc.contDiffAt, hQ, hessian_quadratic, traceComp_smul_right,
      traceComp_smul_right, traceComp_add_right, traceComp_smul_right]
    have htrid := traceComp_id_le ha
    have hL : (n : ℝ) * Lam ≤ n * |Lam| :=
      mul_le_mul_of_nonneg_left (le_abs_self Lam) (by positivity)
    have hccs : cc * s ^ 2 = 1 / (K * M ^ k) := by rw [hcc]; field_simp
    rw [← mul_assoc, hccs]
    have h1 : traceComp a (hessian u (z + s • ξ)) +
        M ^ k * traceComp a (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) ≤
        M ^ k * (η₀ + n * |Lam|) := by nlinarith
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    have h2 : M ^ k * (η₀ + n * |Lam|) ≤ K * M ^ k * η₀ := by
      have := (div_le_iff₀ hK0).1 hK
      nlinarith
    linarith
  have hy0 : ∃ ξ₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ũ ξ₀ ≤ 1 := by
    refine ⟨s⁻¹ • (y - z), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs0]
      rw [inv_mul_le_iff₀ hs0, mul_one]
      rw [mem_closedBall, dist_eq_norm] at hy
      calc ‖y - z‖ ≤ ‖y - x‖ + ‖x - z‖ := norm_sub_le_norm_sub_add_norm_sub y x z
        _ ≤ s := by rw [norm_sub_rev x z, hs]; nlinarith
    · simp only [hũ, hT, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul, add_sub_cancel, add_zero]
      rw [hgP]
      simp
  have hB := hB6b ũ Ωt (fun ξ hξ => hTcb ξ hξ) hũC hũcont hũ0 hũsuper hy0
  set St := {ξ | ξ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8) ∧ ξ ∈ paraContact Ωt ũ M₁}
    with hSt
  have himg : T '' St ⊆ (closedBall x r ∩ ball 0 1) \
      (ball 0 1 \ paraTouch (ball 0 9) u (M ^ (k + 1))) := by
    rintro _ ⟨ξ, ⟨hξ8, hξΩ, hξc⟩, rfl⟩
    rw [mem_ball_zero_iff] at hξ8
    have hTx : ‖T ξ - x‖ ≤ r := by
      calc ‖T ξ - x‖ = ‖s • ξ + (z - x)‖ := by
            rw [show T ξ - x = s • ξ + (z - x) by simp only [hT]; abel]
        _ ≤ s * ‖ξ‖ + ‖z - x‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
        _ ≤ r := by rw [hs]; nlinarith
    have hT1 : ‖T ξ‖ < 1 := by
      have := hTnorm ξ
      rw [hs] at this
      nlinarith
    refine ⟨⟨mem_closedBall_iff_norm.2 hTx, mem_ball_zero_iff.2 hT1⟩, fun h => h.2 ?_⟩
    have hmem := mem_paraTouch_of_rescale (Ω := ball 0 9) (u := u) (z := z) (y := y) (p := p)
      (q := gradient ũ ξ) (t₀ := M ^ k) (t₁ := M₁) hs0 hcc0 hξΩ (fun ξ' hξ' => by
        have e : ∀ η, ũ η = cc * (u (z + s • η) -
            (u y + ⟪p, z + s • η - y⟫ - M ^ k / 2 * ‖z + s • η - y‖ ^ 2)) := fun η => by
          simp only [hũ, add_zero, hgP]
          rfl
        have := hξc ξ' hξ'
        rw [e ξ, e ξ'] at this
        exact this)
    refine paraTouch_mono ?_ hmem
    have hccs : M₁ / (cc * s ^ 2) = M₁ * K * M ^ k := by rw [hcc]; field_simp
    rw [hccs, pow_succ]
    nlinarith
  -- volume of the image
  have hT' : T '' St = AffineMap.homothety z s '' ((fun ξ => ξ + z) '' St) := by
    rw [image_image]
    congr 1
    funext ξ
    simp [hT, AffineMap.homothety_apply, add_comm]
  have hvol : volume (T '' St) = ENNReal.ofReal (s ^ n) * volume St := by
    rw [hT', Measure.addHaar_image_homothety, image_add_right, measure_preimage_add_right,
      finrank_euclideanSpace_fin, abs_of_pos (by positivity)]
  have h3 : ENNReal.ofReal (μ * s ^ n) < ENNReal.ofReal δ * volume (closedBall x r) := by
    calc ENNReal.ofReal (μ * s ^ n) = ENNReal.ofReal (s ^ n) * ENNReal.ofReal μ := by
          rw [mul_comm, ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (s ^ n) * volume St := by gcongr
      _ = volume (T '' St) := hvol.symm
      _ ≤ _ := measure_mono himg
      _ < _ := hlt
  rw [volume_closedBall_eq_ofReal _ hr.le, ← ENNReal.ofReal_mul hδ0] at h3
  replace h3 := (ENNReal.ofReal_lt_ofReal_iff'.1 h3).1
  have h4 : δ * (r ^ n * (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal) ≤
      μ * s ^ n := by
    rw [hs, mul_pow]
    have hrn : 0 ≤ r ^ n := by positivity
    calc δ * (r ^ n * (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal)
        = r ^ n * (δ * (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal) := by ring
      _ ≤ r ^ n * (μ * 4 ^ n) := mul_le_mul_of_nonneg_left hδ hrn
      _ = μ * (4 ^ n * r ^ n) := by ring
  linarith

/-- **Decay of the measure of the non-contact set** ( [CC, Lemmas 7.6–7.8], ball
version, one-sided): `(1 + c)ᵏ |B₁ \ G_{Mᵏ}(u, B₉)| ≤ |B₁|` for `|u| ≤ 1`, `M⁻(D²u) ≤ η` in
`B₉`. -/
theorem volume_noncontact_decay [NeZero n] {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ (M : ℝ) (c : ℝ≥0∞) (η : ℝ), 1 < M ∧ 0 < c ∧ 0 < η ∧ ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 2 u (ball 0 9) → (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 9, |u x| ≤ 1) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 9, PucciSuper lam Lam (hessian u x) η) →
      ∀ k : ℕ, (1 + c) ^ k * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1 \
        paraTouch (ball 0 9) u (M ^ k)) ≤ volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  obtain ⟨M₁, μ, η₀, hM₁, hμ, hη₀, hB6b⟩ := exists_volume_paraContact_ge (n := n) (Lam := Lam) hlam
  set ω := (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal with hω
  have hω0 : 0 < ω := volume_closedBall_one_toReal_pos
  set δ : ℝ := μ / (2 ^ n * ω) with hδ
  have hδ0 : 0 < δ := by positivity
  set L : ℝ := n * |Lam| with hL
  have hL0 : 0 ≤ L := by positivity
  set K : ℝ := (η₀ + L) / η₀ with hK
  have hK1 : 1 ≤ K := by rw [hK, le_div_iff₀ hη₀]; linarith
  have hK0 : 0 < K := by linarith
  set M : ℝ := 2 * M₁ + M₁ * K + 2 with hM
  have hM1 : 1 < M := by rw [hM]; nlinarith
  have hM0 : 0 < M := by linarith
  refine ⟨M, ENNReal.ofReal δ / 4 ^ n, η₀, hM1, ENNReal.div_pos (by simpa using hδ0)
    (ENNReal.pow_ne_top (by norm_num)), hη₀, fun u hu hu1 hsuper => ?_⟩
  set Ω := ball (0 : EuclideanSpace ℝ (Fin n)) 9 with hΩ
  set S : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun k => ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ paraTouch Ω u (M ^ k) with hS
  have hSmeas : ∀ k, MeasurableSet (S k) := fun k =>
    measurableSet_ball.diff (measurableSet_paraTouch isOpen_ball hu _)
  have hmemS : ∀ k x, x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 → x ∈ paraTouch Ω u (M ^ k) →
      x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ S k := fun k x h1 h2 => ⟨h1, fun h => h.2 h2⟩
  -- the base estimate
  have hbase : ∀ k, ENNReal.ofReal δ * volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 2) ≤
      volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ S (k + 1)) := by
    intro k
    set ũ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => (1 / 2) * u x + 1 / 2 with hũ
    have hsub2 : closedBall (0 : EuclideanSpace ℝ (Fin n)) 2 ⊆ Ω :=
      closedBall_subset_ball (by norm_num)
    have h := hB6b ũ Ω hsub2
      (((contDiffOn_const.mul hu).add contDiffOn_const).mono (ball_subset_ball (by norm_num)))
      ((((contDiffOn_const.mul hu).add contDiffOn_const).continuousOn).mono hsub2)
      (fun x hx => by
        have := (abs_le.1 (hu1 x hx)).1
        simp only [hũ]; linarith)
      (fun x hx => by
        have hx9 : x ∈ Ω := ball_subset_ball (by norm_num) hx
        obtain ⟨a, ha, htr⟩ := hsuper x hx9
        refine ⟨a, ha, ?_⟩
        rw [hũ, hessian_const_mul_add_const (hu.contDiffAt (isOpen_ball.mem_nhds hx9)),
          traceComp_smul_right]
        linarith)
      ⟨0, mem_closedBall_self zero_le_one, by
        have := (abs_le.1 (hu1 0 (mem_ball_self (by norm_num)))).2
        simp only [hũ]; linarith⟩
    rw [volume_closedBall_eq_ofReal _ (by norm_num), ← ENNReal.ofReal_mul hδ0.le]
    have hδe : δ * (2 ^ n * ω) = μ := by rw [hδ]; field_simp
    rw [hδe]
    refine h.trans (measure_mono ?_)
    rintro x ⟨hx1, hx2⟩
    refine hmemS _ x (ball_subset_ball (by norm_num) hx1) ?_
    have h1 := mem_paraTouch_const_mul_add (by norm_num : (0 : ℝ) < 1 / 2)
      (paraContact_subset_paraTouch _ _ _ hx2)
    refine paraTouch_mono ?_ h1
    have : M ^ 1 ≤ M ^ (k + 1) := pow_le_pow_right₀ hM1.le (by omega)
    rw [pow_one] at this
    have : M₁ / (1 / 2) = 2 * M₁ := by field_simp
    rw [this]
    nlinarith
  have hK' : (η₀ + n * |Lam|) / K ≤ η₀ := by
    have hL' : (η₀ + n * |Lam|) = η₀ + L := rfl
    rw [hK, hL', div_div_eq_mul_div]
    have hpos : 0 < η₀ + L := by linarith
    exact le_of_eq (by field_simp)
  have hM' : 1 + M₁ * K ≤ M := by rw [hM]; linarith
  have hδ' : δ * ω ≤ μ * 4 ^ n := by
    have h1 : δ * ω = μ / 2 ^ n := by rw [hδ]; field_simp
    rw [h1, div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ 4 ^ n * 2 ^ n := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ (by norm_num))
    nlinarith
  intro k
  induction k with
  | zero =>
    simp only [pow_zero, one_mul]
    exact measure_mono sdiff_subset
  | succ k ih =>
    have hAB : S (k + 1) ⊆ S k := fun x hx =>
      ⟨hx.1, fun h => hx.2 (paraTouch_mono (pow_le_pow_right₀ hM1.le (Nat.le_succ k)) h)⟩
    have hstep := ink_spots_volume hδ0 (hSmeas (k + 1)) (hSmeas k) hAB (fun x hx => hx.1)
      (hbase k) (fun x hx r hr hr1 hlt =>
        dense_step_touch hB6b hη₀ hM₁ hK0 hK' hM' hM1.le hδ' hδ0.le hu hsuper k hx hr hr1 hlt)
    calc (1 + ENNReal.ofReal δ / 4 ^ n) ^ (k + 1) * volume (S (k + 1))
        = (1 + ENNReal.ofReal δ / 4 ^ n) ^ k *
            ((1 + ENNReal.ofReal δ / 4 ^ n) * volume (S (k + 1))) := by
          rw [pow_succ, mul_assoc]
      _ ≤ (1 + ENNReal.ofReal δ / 4 ^ n) ^ k * volume (S k) := by gcongr
      _ ≤ _ := ih

end MongeAmpere

end
