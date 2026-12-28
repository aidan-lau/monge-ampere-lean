/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Convex.ClosureConvexEnvelope
public import MongeAmpere.W2p.Envelope.LipschitzInverse
public import MongeAmpere.Basic.Hessian
public import MongeAmpere.Statements.InteriorC1Alpha.SubgradientImage
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Lemma 5: the standing context, Step 2, and the local maps `X`, `Π`

The standing hypotheses LEM5-CTX of Lemma 5 (`w2p:lem:5`) are bundled in `EnvelopeSetting`. This
file proves Step 2 (`w2p:lem5:step2`: `ψ = Γ + v` is convex, `ψ ≤ u`, `ψ = u` on `C`, and Lemma S at
contact points) and, for a ball `K = closedBall c₀ r₀` with `closedBall c₀ (2 r₀) ⊆ Ω`, sets up the
maps of Step 3: the strong convexity of `ψ` on `K`, the Lipschitz inverse `X` and the Lipschitz map
`Π(q) = q - ∇v(X(q))`.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped InnerProductSpace NNReal

variable {n : ℕ}

/-- The standing hypotheses LEM5-CTX of Lemma 5 (`w2p:lem:5`): `Ω` a bounded convex domain,
`Λ > 0`, `u ∈ C(closure Ω)` convex with `MA_u ≤ Λ` (in the form of Definition 0.2), and
`v ∈ C(closure Ω) ∩ C²(Ω)` with `D²v > 0` in `Ω`. -/
structure EnvelopeSetting (Ω : Set (EuclideanSpace ℝ (Fin n))) (Λ : ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  isOpen : IsOpen Ω
  convex : Convex ℝ Ω
  isBounded : Bornology.IsBounded Ω
  pos : 0 < Λ
  u_cont : ContinuousOn u (closure Ω)
  u_convex : ConvexOn ℝ Ω u
  u_ma : ∀ G : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet G → G ⊆ Ω →
    volume (MongeAmpere.subgradientImage Ω u G) ≤ ENNReal.ofReal Λ * volume G
  v_cont : ContinuousOn v (closure Ω)
  v_c2 : ContDiffOn ℝ 2 v Ω
  v_pos : ∀ x ∈ Ω, ∀ h : EuclideanSpace ℝ (Fin n), h ≠ 0 →
    0 < ⟪fderiv ℝ (gradient v) x h, h⟫_ℝ

namespace EnvelopeSetting

variable {Ω : Set (EuclideanSpace ℝ (Fin n))} {Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
  (hc : EnvelopeSetting Ω Λ u v)
include hc

/-- `Γ = Γ(u - v)`. -/
noncomputable abbrev Γ (_hc : EnvelopeSetting Ω Λ u v) : EuclideanSpace ℝ (Fin n) → ℝ :=
  convexEnvelopeOnClosure Ω (u - v)

theorem v₀_cont : ContinuousOn (u - v) (closure Ω) := hc.u_cont.sub hc.v_cont

theorem contDiffAt_v {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) : ContDiffAt ℝ 2 v x :=
  hc.v_c2.contDiffAt (hc.isOpen.mem_nhds hx)

theorem Γ_convexOn : ConvexOn ℝ Ω hc.Γ :=
  (convexOn_convexEnvelopeOnClosure hc.convex hc.isBounded hc.v₀_cont).subset subset_closure
    hc.convex

theorem Γ_le {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω) : hc.Γ x ≤ u x - v x :=
  convexEnvelopeOnClosure_le hc.isBounded hc.v₀_cont hx

/-- `v` is convex on `Ω` (`D²v > 0`; `w2p:lem5:step2`). -/
theorem v_convexOn : ConvexOn ℝ Ω v :=
  convexOn_of_hessian_nonneg hc.isOpen hc.convex hc.v_c2 fun x hx h => by
    rcases eq_or_ne h 0 with rfl | h0
    · simp
    · exact (hc.v_pos x hx h h0).le

/-- `ψ = Γ + v` is convex on `Ω` (`w2p:lem5:step2`). -/
theorem ψ_convexOn : ConvexOn ℝ Ω (fun x => hc.Γ x + v x) := hc.Γ_convexOn.add hc.v_convexOn

/-- **Lemma 5, Step 2** (`w2p:lem5:step2`), first part: `ψ ≤ u` on `Ω`, and at a contact point
`x ∈ C`, `∂ψ(x) ⊆ ∂u(x)`. -/
theorem isSupportingAt_u {x q : EuclideanSpace ℝ (Fin n)}
    (hxC : hc.Γ x = u x - v x) (hq : IsSupportingAt Ω (fun y => hc.Γ y + v y) x q) :
    IsSupportingAt Ω u x q := fun z hz => by
  have h1 := hq z hz
  have h2 := hc.Γ_le (subset_closure hz)
  simp only at h1
  linarith

/-- **Lemma 5, Step 2** (`w2p:lem5:step2`), Lemma S (`w2p:lem:sum`): `q ∈ ∂ψ(x)` implies
`q - ∇v(x) ∈ ∂Γ(x)`. -/
theorem isSupportingAt_Γ {x q : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    (hq : IsSupportingAt Ω (fun y => hc.Γ y + v y) x q) :
    IsSupportingAt Ω hc.Γ x (q - gradient v x) :=
  isSupportingAt_sub_gradient hc.Γ_convexOn hx
    ((hc.contDiffAt_v hx).differentiableAt (by norm_num)) fun z hz => by
      have := hq z hz; simp only at this; linarith

/-- **Lemma 5, Step 2** (`w2p:lem5:step2`), Lemma S converse (`w2p:lem:sum`): `p ∈ ∂Γ(x)`
implies `p + ∇v(x) ∈ ∂ψ(x)`. -/
theorem isSupportingAt_ψ {x p : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    (hp : IsSupportingAt Ω hc.Γ x p) :
    IsSupportingAt Ω (fun y => hc.Γ y + v y) x (p + gradient v x) :=
  isSupportingAt_add_gradient hc.v_convexOn hx
    ((hc.contDiffAt_v hx).differentiableAt (by norm_num)) hp

/-- **Lemma 5, Step 2** (`w2p:lem5:step2`), combined: `ψ = Γ + v` is convex on `Ω`, `ψ ≤ u` on
`closure Ω`, and at a contact point `x ∈ C`: `ψ(x) = u(x)`, `∂ψ(x) ⊆ ∂u(x)`, and
`∂ψ(x) = ∂Γ(x) + ∇v(x)` (Lemma S, `w2p:lem:sum`, both directions). -/
theorem step2 {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hxC : hc.Γ x = u x - v x) :
    ConvexOn ℝ Ω (fun y => hc.Γ y + v y) ∧ (∀ y ∈ closure Ω, hc.Γ y + v y ≤ u y) ∧
      hc.Γ x + v x = u x ∧
      (∀ q, IsSupportingAt Ω (fun y => hc.Γ y + v y) x q → IsSupportingAt Ω u x q) ∧
      ∀ q, IsSupportingAt Ω (fun y => hc.Γ y + v y) x q ↔
        IsSupportingAt Ω hc.Γ x (q - gradient v x) := by
  refine ⟨hc.ψ_convexOn, fun y hy => by linarith [hc.Γ_le hy], by linarith,
    fun q hq => hc.isSupportingAt_u hxC hq, fun q => ⟨hc.isSupportingAt_Γ hx, fun h => ?_⟩⟩
  simpa using hc.isSupportingAt_ψ hx h

/-- The Hessian of `v` is continuous on `Ω`. -/
theorem continuousOn_hessian : ContinuousOn (fun x => fderiv ℝ (gradient v) x) Ω := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ v) Ω := hc.v_c2.fderiv_of_isOpen hc.isOpen (by norm_num)
  have h2 : ContDiffOn ℝ 1 (gradient v) Ω := by
    have : gradient v = fun x => (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ v x) := rfl
    rw [this]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp_contDiffOn h1
  exact h2.continuousOn_fderiv_of_isOpen hc.isOpen le_rfl

/-- **Lemma 5, Step 4** (`w2p:lem5:step4`), display (push): if every `q ∈ F'` supports `u` at a
point `X(q) ∈ Ω`, then `|F'| ≤ |∂u(G)| ≤ Λ |G| = Λ |X(F')|` for a Borel `G ⊇ X(F')` in `Ω` of
the same measure. (Only the outer measure of `X(F')` is used, so the measurability clause of
(F3)(ii) is not needed here.) -/
theorem volume_le_mul_volume_image {F' : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ q ∈ F', X q ∈ Ω ∧ IsSupportingAt Ω u (X q) q) :
    volume F' ≤ ENNReal.ofReal Λ * volume (X '' F') := by
  set G := toMeasurable volume (X '' F') ∩ Ω
  have hGm : MeasurableSet G := (measurableSet_toMeasurable _ _).inter hc.isOpen.measurableSet
  have hXG : X '' F' ⊆ G := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨subset_toMeasurable _ _ ⟨q, hq, rfl⟩, (hX q hq).1⟩
  have hG : volume G = volume (X '' F') :=
    le_antisymm ((measure_mono inter_subset_left).trans (measure_toMeasurable _).le)
      (measure_mono hXG)
  calc volume F' ≤ volume (MongeAmpere.subgradientImage Ω u G) := by
        refine measure_mono fun q hq => ⟨X q, ⟨hXG ⟨q, hq, rfl⟩, (hX q hq).1⟩, (hX q hq).2⟩
    _ ≤ ENNReal.ofReal Λ * volume G := hc.u_ma G hGm inter_subset_right
    _ = ENNReal.ofReal Λ * volume (X '' F') := by rw [hG]

omit hc in
private theorem hessian_sub' {φ Q : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ x) (hQ : ContDiffAt ℝ 2 Q x) :
    fderiv ℝ (gradient (φ - Q)) x = fderiv ℝ (gradient φ) x - fderiv ℝ (gradient Q) x := by
  have hev : gradient (φ - Q) =ᶠ[𝓝 x] fun y => gradient φ y - gradient Q y := by
    filter_upwards [eventually_differentiableAt hφ, eventually_differentiableAt hQ]
      with y hy1 hy2
    have h1 : fderiv ℝ (φ - Q) y = fderiv ℝ φ y - fderiv ℝ Q y := fderiv_sub hy1 hy2
    simp only [gradient, h1, map_sub]
  rw [hev.fderiv_eq]
  exact ((differentiableAt_gradient hφ).hasFDerivAt.sub
    (differentiableAt_gradient hQ).hasFDerivAt).fderiv

variable {c₀ : EuclideanSpace ℝ (Fin n)} {r₀ : ℝ}

/-- Strong convexity of `ψ = Γ + v` on `K = closedBall c₀ r₀` (`w2p:lem5:step3`: `2c` is a lower
bound for the smallest eigenvalue of `D²v` near `K`). -/
theorem exists_convexOn_sub_mul_norm_sq [NeZero n] (hr₀ : 0 < r₀)
    (hball : closedBall c₀ (2 * r₀) ⊆ Ω) :
    ∃ c > 0, ConvexOn ℝ (closedBall c₀ r₀) (fun y => (hc.Γ y + v y) - c * ‖y‖ ^ 2) := by
  set Kb := closedBall c₀ (2 * r₀) ×ˢ sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  have hKb : IsCompact Kb := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hKbne : Kb.Nonempty := by
    obtain ⟨h, hh⟩ := (NormedSpace.sphere_nonempty.2 zero_le_one :
      (sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty)
    exact ⟨(c₀, h), mem_closedBall_self (by positivity), hh⟩
  set f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p => ⟪fderiv ℝ (gradient v) p.1 p.2, p.2⟫_ℝ
  have hf : ContinuousOn f Kb := by
    have hH : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        fderiv ℝ (gradient v) p.1) Kb :=
      hc.continuousOn_hessian.comp continuousOn_fst (fun p hp => hball hp.1)
    exact (hH.clm_apply continuousOn_snd).inner continuousOn_snd
  obtain ⟨p₀, hp₀, hmin⟩ := hKb.exists_isMinOn hKbne hf
  set m := f p₀
  have hm : 0 < m := by
    refine hc.v_pos _ (hball hp₀.1) _ fun h0 => ?_
    have := hp₀.2
    rw [mem_sphere_zero_iff_norm, h0, norm_zero] at this
    exact zero_ne_one this
  have hform : ∀ x ∈ closedBall c₀ (2 * r₀), ∀ h,
      m * ‖h‖ ^ 2 ≤ ⟪fderiv ℝ (gradient v) x h, h⟫_ℝ := by
    intro x hx h
    rcases eq_or_ne h 0 with rfl | h0
    · simp
    have hn : 0 < ‖h‖ := norm_pos_iff.2 h0
    have := hmin (show (x, ‖h‖⁻¹ • h) ∈ Kb from
      ⟨hx, by simp [norm_smul, hn.ne']⟩)
    simp only [f, mem_ofPred_eq, map_smul, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real] at this
    have e : ‖h‖⁻¹ * (‖h‖⁻¹ * ⟪fderiv ℝ (gradient v) x h, h⟫_ℝ) =
        ⟪fderiv ℝ (gradient v) x h, h⟫_ℝ / ‖h‖ ^ 2 := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨m / 2, by positivity, ?_⟩
  set Q : EuclideanSpace ℝ (Fin n) → ℝ := fun x => m / 2 * ‖x - 0‖ ^ 2 + ⟪(0 : _), x⟫_ℝ + 0
  have hQ : ContDiff ℝ 2 Q := contDiff_quadratic m 0 0 0
  have hball' : ball c₀ (2 * r₀) ⊆ Ω := ball_subset_closedBall.trans hball
  have hconv : ConvexOn ℝ (ball c₀ (2 * r₀)) (v - Q) := by
    refine convexOn_of_hessian_nonneg isOpen_ball (convex_ball _ _)
      ((hc.v_c2.mono hball').sub hQ.contDiffOn) fun x hx h => ?_
    rw [hessian_def, hessian_sub' (hc.contDiffAt_v (hball' hx)) hQ.contDiffAt]
    have hq := hessian_quadratic m 0 0 0 x
    rw [hessian_def] at hq
    rw [hq]
    simp only [sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    linarith [hform x (ball_subset_closedBall hx) h]
  have hK : closedBall c₀ r₀ ⊆ ball c₀ (2 * r₀) := closedBall_subset_ball (by linarith)
  have := (hc.Γ_convexOn.subset (hK.trans hball') (convex_closedBall _ _)).add
    (hconv.subset hK (convex_closedBall _ _))
  convert this using 1
  ext y
  simp only [Q, Pi.sub_apply, Pi.add_apply, sub_zero, inner_zero_left, add_zero]
  ring

/-- `∇v` is Lipschitz on `K = closedBall c₀ r₀` (`w2p:lem5:step6#apply-area`, left implicit in the
source: `v` is `C²` near `K`). -/
theorem exists_norm_gradient_sub_le (hr₀ : 0 < r₀) (hball : closedBall c₀ (2 * r₀) ⊆ Ω) :
    ∃ L, 0 ≤ L ∧ ∀ x ∈ closedBall c₀ r₀, ∀ y ∈ closedBall c₀ r₀,
      ‖gradient v x - gradient v y‖ ≤ L * ‖x - y‖ := by
  have hK : closedBall c₀ r₀ ⊆ Ω :=
    (closedBall_subset_closedBall (by linarith)).trans hball
  obtain ⟨C, hC⟩ := (isCompact_closedBall c₀ r₀).exists_bound_of_continuousOn
    (hc.continuousOn_hessian.mono hK)
  refine ⟨max C 0, le_max_right _ _, fun x hx y hy => ?_⟩
  refine (convex_closedBall c₀ r₀).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := fun z => fderiv ℝ (gradient v) z) (fun z hz => ?_)
    (fun z hz => (hC z hz).trans (le_max_left _ _)) hy hx
  exact (differentiableAt_gradient (hc.contDiffAt_v (hK hz))).hasFDerivAt.hasFDerivWithinAt

end EnvelopeSetting

end MongeAmpere

end
