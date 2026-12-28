/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import MongeAmpere.Convex.SupportingPlane
public import MongeAmpere.AlexandrovMeasure.CompactConjugate
import Mathlib.Topology.Bases
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The convex envelope over `closure Ω` and subdifferential facts (Section 2)

Section 2 and helpers for Lemma 5 (`w2p:lem:5`).

* `convexEnvelopeOnClosure Ω v₀`: the convex envelope `Γ(v₀)(x) = sup {ℓ(x) : ℓ affine, ℓ ≤ v₀ on
  closure Ω}` (`w2p:sec:2#convex-envelope`), with `convexEnvelopeOnClosure_le`,
  `convexOn_convexEnvelopeOnClosure`, `le_convexEnvelopeOnClosure_of_convexOn`, and the combined
  `convexEnvelopeOnClosure_spec`.
* `inner_sub_nonneg_of_isSupportingAt`: monotonicity of the subdifferential.
* `isSupportingAt_sub_gradient`, `isSupportingAt_add_gradient`: the two directions of Lemma S
  (`w2p:lem:sum`), in the form used by Lemma 5, Step 2.
* `exists_seq_closedBall_subset`: a countable cover of an open set by balls whose closed doubles
  lie in the set.
* `volume_setOf_isSupportingAt_two_eq_zero`: the set `Z_u` of slopes supporting a convex function
  at two distinct points is null ((F2), `ext:w2p:F:ma`).
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped InnerProductSpace

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-! ### The convex envelope over `closure Ω` -/

/-- The convex envelope over `closure Ω` (`w2p:sec:2#convex-envelope`):
`Γ(v₀)(x) = sup {ℓ(x) : ℓ affine, ℓ ≤ v₀ on closure Ω}`, an affine function being
`ℓ(y) = ⟪p, y⟫ + c`. -/
noncomputable def convexEnvelopeOnClosure (Ω : Set (E n)) (v₀ : (E n) → ℝ) (x : E n) : ℝ :=
  sSup {t | ∃ p : E n, ∃ c : ℝ, (∀ y ∈ closure Ω, ⟪p, y⟫_ℝ + c ≤ v₀ y) ∧ ⟪p, x⟫_ℝ + c = t}

section Envelope

variable {Ω : Set (E n)} {v₀ : (E n) → ℝ}

theorem affineMinorants_nonempty (hΩb : Bornology.IsBounded Ω)
    (hv₀ : ContinuousOn v₀ (closure Ω)) (x : E n) :
    {t | ∃ p : E n, ∃ c : ℝ, (∀ y ∈ closure Ω, ⟪p, y⟫_ℝ + c ≤ v₀ y) ∧
      ⟪p, x⟫_ℝ + c = t}.Nonempty := by
  obtain ⟨m, hm⟩ := (hΩb.isCompact_closure.bddBelow_image hv₀)
  exact ⟨_, 0, m, fun y hy => by simpa using hm (mem_image_of_mem v₀ hy), rfl⟩

theorem affineMinorants_bddAbove {x : E n} (hx : x ∈ closure Ω) :
    BddAbove {t | ∃ p : E n, ∃ c : ℝ, (∀ y ∈ closure Ω, ⟪p, y⟫_ℝ + c ≤ v₀ y) ∧
      ⟪p, x⟫_ℝ + c = t} := by
  refine ⟨v₀ x, ?_⟩
  rintro t ⟨p, c, h, rfl⟩
  exact h x hx

/-- An affine minorant of `v₀` on `closure Ω` lies below `Γ(v₀)` on `closure Ω`. -/
theorem le_convexEnvelopeOnClosure {p : E n} {c : ℝ}
    (h : ∀ y ∈ closure Ω, ⟪p, y⟫_ℝ + c ≤ v₀ y) {x : E n} (hx : x ∈ closure Ω) :
    ⟪p, x⟫_ℝ + c ≤ convexEnvelopeOnClosure Ω v₀ x :=
  le_csSup (affineMinorants_bddAbove hx) ⟨p, c, h, rfl⟩

/-- `Γ(v₀) ≤ v₀` on `closure Ω` (`w2p:sec:2#convex-envelope`). -/
theorem convexEnvelopeOnClosure_le (hΩb : Bornology.IsBounded Ω)
    (hv₀ : ContinuousOn v₀ (closure Ω)) {x : E n} (hx : x ∈ closure Ω) :
    convexEnvelopeOnClosure Ω v₀ x ≤ v₀ x := by
  refine csSup_le (affineMinorants_nonempty hΩb hv₀ x) ?_
  rintro t ⟨p, c, h, rfl⟩
  exact h x hx

/-- `Γ(v₀)` is convex on `closure Ω` (`w2p:sec:2#convex-envelope`). -/
theorem convexOn_convexEnvelopeOnClosure (hΩc : Convex ℝ Ω) (hΩb : Bornology.IsBounded Ω)
    (hv₀ : ContinuousOn v₀ (closure Ω)) :
    ConvexOn ℝ (closure Ω) (convexEnvelopeOnClosure Ω v₀) := by
  refine ⟨hΩc.closure, fun x hx y hy a b ha hb hab => ?_⟩
  refine csSup_le (affineMinorants_nonempty hΩb hv₀ _) ?_
  rintro t ⟨p, c, h, rfl⟩
  have h1 := le_convexEnvelopeOnClosure h hx
  have h2 := le_convexEnvelopeOnClosure h hy
  simp only [smul_eq_mul, inner_add_right, inner_smul_right]
  have : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  nlinarith

/-- A convex `φ` on the open set `Ω`, continuous on `closure Ω`, with `φ ≤ v₀` on `closure Ω`,
satisfies `φ ≤ Γ(v₀)` on `Ω` (`w2p:sec:2#convex-envelope`). -/
theorem le_convexEnvelopeOnClosure_of_convexOn (hΩo : IsOpen Ω) {φ : (E n) → ℝ}
    (hφc : ConvexOn ℝ Ω φ)
    (hφ : ContinuousOn φ (closure Ω)) (hφv : ∀ y ∈ closure Ω, φ y ≤ v₀ y) {x : E n}
    (hx : x ∈ Ω) : φ x ≤ convexEnvelopeOnClosure Ω v₀ x := by
  obtain ⟨p, hp⟩ := exists_isSupportingAt hΩo hφc hx
  have hadm : ∀ z ∈ Ω, ⟪p, z⟫_ℝ + (φ x - ⟪p, x⟫_ℝ) ≤ φ z := fun z hz => by
    have := hp z hz
    rw [inner_sub_right] at this
    linarith
  have h := le_convexEnvelopeOnClosure (p := p) (c := φ x - ⟪p, x⟫_ℝ)
    (fun z hz => (le_on_closure hadm (by fun_prop) hφ hz).trans (hφv z hz)) (subset_closure hx)
  linarith

/-- The convex envelope over `closure Ω` (`w2p:sec:2#convex-envelope`): for a bounded convex
domain `Ω` and `v₀ ∈ C(closure Ω)`, `Γ(v₀)` is convex (on `closure Ω`, hence on `Ω`), finite
(real-valued by construction, the supremum being of a nonempty bounded set), `Γ(v₀) ≤ v₀`, and
`Γ(v₀) ≥ φ` in `Ω` for every convex `φ ∈ C(closure Ω)` with `φ ≤ v₀`. -/
theorem convexEnvelopeOnClosure_spec (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hΩb : Bornology.IsBounded Ω) (hv₀ : ContinuousOn v₀ (closure Ω)) :
    ConvexOn ℝ (closure Ω) (convexEnvelopeOnClosure Ω v₀) ∧
      (∀ x ∈ closure Ω, convexEnvelopeOnClosure Ω v₀ x ≤ v₀ x) ∧
      ∀ φ : (E n) → ℝ, ConvexOn ℝ Ω φ → ContinuousOn φ (closure Ω) →
        (∀ y ∈ closure Ω, φ y ≤ v₀ y) → ∀ x ∈ Ω, φ x ≤ convexEnvelopeOnClosure Ω v₀ x :=
  ⟨convexOn_convexEnvelopeOnClosure hΩc hΩb hv₀,
    fun _ hx => convexEnvelopeOnClosure_le hΩb hv₀ hx,
    fun _ hφc hφ hφv _ hx => le_convexEnvelopeOnClosure_of_convexOn hΩo hφc hφ hφv hx⟩

end Envelope

/-! ### Subdifferentials -/

section Subdiff

variable {Ω : Set (E n)}

/-- Monotonicity of the subdifferential relative to `Ω`. -/
theorem inner_sub_nonneg_of_isSupportingAt {u : (E n) → ℝ} {x₁ x₂ p₁ p₂ : E n} (hx₁ : x₁ ∈ Ω)
    (hx₂ : x₂ ∈ Ω) (h₁ : IsSupportingAt Ω u x₁ p₁) (h₂ : IsSupportingAt Ω u x₂ p₂) :
    0 ≤ ⟪p₁ - p₂, x₁ - x₂⟫_ℝ := by
  have a := h₁ x₂ hx₂
  have b := h₂ x₁ hx₁
  have : ⟪p₁, x₂ - x₁⟫_ℝ = -⟪p₁, x₁ - x₂⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  rw [inner_sub_left]
  linarith

/-- The key one-sided limit behind Lemma S (`w2p:lem:sum`): if `G` is convex on the convex set
`Ω`, `h` is differentiable at `x ∈ Ω`, and `G + h - ⟪q, ·⟫` is minimal on `Ω` at `x`, then
`q - ∇h(x)` is a subgradient of `G` at `x` relative to `Ω`. -/
theorem isSupportingAt_sub_gradient {G h : (E n) → ℝ} (hG : ConvexOn ℝ Ω G) {x q : E n}
    (hx : x ∈ Ω) (hh : DifferentiableAt ℝ h x)
    (hmin : ∀ z ∈ Ω, G x + h x + ⟪q, z - x⟫_ℝ ≤ G z + h z) :
    IsSupportingAt Ω G x (q - gradient h x) := by
  intro y hy
  set d := y - x
  -- the slope of `h` along the segment
  have hd : HasDerivAt (fun t : ℝ => h (x + t • d)) ⟪gradient h x, d⟫_ℝ 0 := by
    have h1 : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
    have h2 : HasFDerivAt h (fderiv ℝ h x) (x + (0 : ℝ) • d) := by
      simpa using hh.hasFDerivAt
    have := h2.comp_hasDerivAt (0 : ℝ) h1
    rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply] at this
    exact this
  have hslope := hd.tendsto_slope_zero_right
  -- the inequality for `t ∈ (0, 1]`
  have hineq : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ⟪q, d⟫_ℝ - t⁻¹ • (h (x + t • d) - h (x + (0 : ℝ) • d)) ≤ G y - G x := by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have hxt : x + t • d ∈ Ω := by
      have := hG.1 hx hy (sub_nonneg.2 ht.2) ht.1.le (by ring)
      convert this using 1
      simp only [d, smul_sub, sub_smul, one_smul]
      abel
    have hconv : G (x + t • d) ≤ (1 - t) * G x + t * G y := by
      have := hG.2 hx hy (sub_nonneg.2 ht.2) ht.1.le (by ring)
      convert this using 2
      simp only [d, smul_sub, sub_smul, one_smul]
      abel
    have hm := hmin _ hxt
    simp only [add_sub_cancel_left, inner_smul_right, zero_smul, add_zero] at hm ⊢
    rw [smul_eq_mul]
    have key : t * (⟪q, d⟫_ℝ - t⁻¹ * (h (x + t • d) - h x)) ≤ t * (G y - G x) := by
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ ht.1.ne', one_mul]
      nlinarith
    exact le_of_mul_le_mul_left key ht.1
  have hlim : Tendsto (fun t : ℝ => ⟪q, d⟫_ℝ - t⁻¹ • (h (x + t • d) - h (x + (0 : ℝ) • d)))
      (𝓝[>] 0) (𝓝 (⟪q, d⟫_ℝ - ⟪gradient h x, d⟫_ℝ)) := by
    refine tendsto_const_nhds.sub ?_
    refine hslope.congr' (Eventually.of_forall fun t => ?_)
    simp
  have := le_of_tendsto hlim hineq
  rw [inner_sub_left]
  linarith

/-- A convex function on a convex set lies above its tangent plane at a point of
differentiability. -/
theorem isSupportingAt_gradient_of_convexOn {φ : (E n) → ℝ} (hφ : ConvexOn ℝ Ω φ) {x : E n}
    (hx : x ∈ Ω) (hd : DifferentiableAt ℝ φ x) : IsSupportingAt Ω φ x (gradient φ x) := by
  have hneg : DifferentiableAt ℝ (fun y => -φ y) x := hd.neg
  have := isSupportingAt_sub_gradient (q := 0) hφ hx hneg (fun z _ => by simp)
  have hg : gradient (fun y => -φ y) x = -gradient φ x := by
    simp only [gradient, fderiv_fun_neg, map_neg]
  rwa [hg, zero_sub, neg_neg] at this

/-- Lemma S (`w2p:lem:sum`), the converse direction: if `q` is convex and differentiable at `x`
and `p'` is a subgradient of `G` at `x`, then `p' + ∇q(x)` is a subgradient of `G + q`. -/
theorem isSupportingAt_add_gradient {G q : (E n) → ℝ} (hq : ConvexOn ℝ Ω q) {x p' : E n}
    (hx : x ∈ Ω) (hd : DifferentiableAt ℝ q x) (hp : IsSupportingAt Ω G x p') :
    IsSupportingAt Ω (fun y => G y + q y) x (p' + gradient q x) := by
  intro y hy
  have a := hp y hy
  have b := isSupportingAt_gradient_of_convexOn hq hx hd y hy
  simp only [inner_add_left]
  linarith

end Subdiff

/-! ### A countable cover by balls -/

/-- An open set is covered by countably many open balls `B(c i, r i)` whose closed balls
`closedBall (c i) (2 * r i)` lie in the set. -/
theorem exists_seq_closedBall_subset {Ω : Set (E n)} (hΩo : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ c : ℕ → E n, ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧ (∀ i, closedBall (c i) (2 * r i) ⊆ Ω) ∧
      Ω ⊆ ⋃ i, ball (c i) (r i) := by
  have hr : ∀ x : Ω, ∃ r > 0, closedBall (x : E n) (2 * r) ⊆ Ω := fun x => by
    obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 hΩo x x.2
    exact ⟨ε / 4, by positivity, (closedBall_subset_ball (by linarith)).trans hεs⟩
  choose r hrpos hrsub using hr
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : Ω => ball (x : E n) (r x)) (fun _ => isOpen_ball)
  have hTne : T.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    have : x ∈ ⋃ i ∈ T, ball ((i : Ω) : E n) (r i) := by
      rw [hTU]; exact mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hrpos _)⟩
    obtain ⟨i, hi, -⟩ := mem_iUnion₂.1 this
    exact ⟨i, hi⟩
  obtain ⟨f, hf⟩ := hTc.exists_eq_range hTne
  refine ⟨fun i => (f i : E n), fun i => r (f i), fun i => hrpos _, fun i => hrsub _, ?_⟩
  intro x hx
  have : x ∈ ⋃ i ∈ T, ball ((i : Ω) : E n) (r i) := by
    rw [hTU]; exact mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hrpos _)⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 this
  rw [hf] at hi
  obtain ⟨k, rfl⟩ := hi
  exact mem_iUnion.2 ⟨k, hxi⟩

/-! ### The null set `Z_u` ((F2)) -/

/-- (F2) (`ext:w2p:F:ma`), the null set `Z_u`: for `u` convex on an open set `Ω`, the slopes `p`
supporting `u` at two distinct points of `Ω` form a Lebesgue null set. -/
theorem volume_setOf_isSupportingAt_two_eq_zero {Ω : Set (E n)} {u : (E n) → ℝ}
    (hΩo : IsOpen Ω) (hu : ConvexOn ℝ Ω u) :
    volume {p : E n | ∃ x ∈ Ω, ∃ y ∈ Ω, x ≠ y ∧ IsSupportingAt Ω u x p ∧
      IsSupportingAt Ω u y p} = 0 := by
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨c, r, hr, hsub, hcov⟩ := exists_seq_closedBall_subset hΩo hne
  set K : ℕ → ℕ → Set (E n) := fun i j => closedBall (c i) (2 * r i) ∪ closedBall (c j) (2 * r j)
  have hKc : ∀ i j, IsCompact (K i j) := fun i j =>
    (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  have hKne : ∀ i j, (K i j).Nonempty := fun i j =>
    ⟨c i, Or.inl (mem_closedBall_self (by linarith [hr i]))⟩
  have hKsub : ∀ i j, K i j ⊆ Ω := fun i j => union_subset (hsub i) (hsub j)
  have hcont : ∀ i j, ContinuousOn u (K i j) := fun i j =>
    (hu.continuousOn hΩo).mono (hKsub i j)
  have hae : ∀ᵐ p ∂(volume : Measure (E n)), ∀ i j,
      DifferentiableAt ℝ (MongeAmpere.compactConjugate (K i j) u) p := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    exact MongeAmpere.ae_differentiableAt_compactConjugate (hKc i j) (hKne i j) (hcont i j)
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [hae] with p hp
  rintro ⟨x, hx, y, hy, hxy, hpx, hpy⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hy)
  have hxK : x ∈ K i j :=
    Or.inl (closedBall_subset_closedBall (by linarith [hr i]) (ball_subset_closedBall hi))
  have hyK : y ∈ K i j :=
    Or.inr (closedBall_subset_closedBall (by linarith [hr j]) (ball_subset_closedBall hj))
  have h1 := MongeAmpere.eq_gradient_compactConjugate_of_isMaxOn (hKc i j) (hcont i j) hxK
    (MongeAmpere.isMaxOn_of_support (hKsub i j) hpx) (hp i j)
  have h2 := MongeAmpere.eq_gradient_compactConjugate_of_isMaxOn (hKc i j) (hcont i j) hyK
    (MongeAmpere.isMaxOn_of_support (hKsub i j) hpy) (hp i j)
  exact hxy (h1.trans h2.symm)

end MongeAmpere

end
