/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Convex.ClosureConvexEnvelope
public import MongeAmpere.Statements.InteriorC1Alpha.SubgradientImage
import MongeAmpere.Convex.ExposedPointsDense

/-!
# Lemma 5, Step 1: `MA_Γ` is carried by the contact set

Step 1 of the proof of Lemma 5 (`w2p:lem5:step1`): for `Γ = Γ(v₀)` the convex envelope of
`v₀ ∈ C(closure Ω)` over `closure Ω`, every slope `p ∈ ∂Γ(x)` at a non-contact point `x ∈ Ω`
(`Γ(x) < v₀(x)`) also supports `Γ` at a second point of `Ω`, so `∂Γ(Ω ∖ C) ⊆ Z_Γ` and
`MA_Γ(Ω ∖ C) = 0`.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped InnerProductSpace

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- The core of Lemma 5, Step 1 (`w2p:lem5:step1`): at a point `x ∈ Ω` off the contact set
(`Γ(x) ≠ v₀(x)`), every subgradient `p ∈ ∂Γ(x)` is also a subgradient at some `y ∈ Ω`, `y ≠ x`. -/
theorem exists_ne_isSupportingAt_convexEnvelopeOnClosure {Ω : Set (E n)} {v₀ : (E n) → ℝ}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩb : Bornology.IsBounded Ω)
    (hv₀ : ContinuousOn v₀ (closure Ω)) {x p : E n} (hx : x ∈ Ω)
    (hxC : convexEnvelopeOnClosure Ω v₀ x ≠ v₀ x)
    (hp : IsSupportingAt Ω (convexEnvelopeOnClosure Ω v₀) x p) :
    ∃ y ∈ Ω, y ≠ x ∧ IsSupportingAt Ω (convexEnvelopeOnClosure Ω v₀) y p := by
  set Γ := convexEnvelopeOnClosure Ω v₀ with hΓ_def
  have hΓc : ConvexOn ℝ Ω Γ := (convexOn_convexEnvelopeOnClosure hΩc hΩb hv₀).subset
    subset_closure hΩc
  set ℓ : (E n) → ℝ := fun y => Γ x + ⟪p, y - x⟫_ℝ with hℓ_def
  have hℓc : Continuous ℓ := by fun_prop
  have hℓΩ : ∀ y ∈ Ω, ℓ y ≤ Γ y := fun y hy => hp y hy
  have hℓv : ∀ y ∈ closure Ω, ℓ y ≤ v₀ y := fun y hy =>
    le_on_closure (fun z hz => (hℓΩ z hz).trans
      (convexEnvelopeOnClosure_le hΩb hv₀ (subset_closure hz))) hℓc.continuousOn hv₀ hy
  have hcl : IsCompact (closure Ω) := hΩb.isCompact_closure
  -- the contact set of `ℓ`
  set Z := {y ∈ closure Ω | v₀ y = ℓ y} with hZ_def
  have hZcl : IsClosed Z := by
    have : Z = closure Ω ∩ (fun y => v₀ y - ℓ y) ⁻¹' {0} := by
      ext y; simp [Z, sub_eq_zero]
    rw [this]
    exact (hv₀.sub hℓc.continuousOn).preimage_isClosed_of_isClosed isClosed_closure
      isClosed_singleton
  have hZc : IsCompact Z := hcl.of_isClosed_subset hZcl (fun y hy => hy.1)
  -- `x ∈ conv Z`
  have hxZ : x ∈ convexHull ℝ Z := by
    by_contra hxZ
    obtain ⟨f, c, hfx, hfZ⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ Z)
      (isCompact_convexHull_of_isCompact hZc).isClosed hxZ
    -- `a = c - f`: `a(x) > 0`, `a < 0` on `Z`
    set a : (E n) → ℝ := fun y => c - f y with ha_def
    have hac : Continuous a := by fun_prop
    have hax : 0 < a x := by simp only [a]; linarith
    have haZ : ∀ z ∈ Z, a z < 0 := fun z hz => by
      have := hfZ z (subset_convexHull ℝ Z hz); simp only [a]; linarith
    set A := {y ∈ closure Ω | 0 ≤ a y} with hA_def
    have hAc : IsCompact A := hcl.of_isClosed_subset
      (hac.continuousOn.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici)
      (fun y hy => hy.1)
    obtain ⟨η, hη, hηA⟩ : ∃ η > 0, ∀ y ∈ A, η ≤ v₀ y - ℓ y := by
      rcases A.eq_empty_or_nonempty with hAe | hAne
      · exact ⟨1, one_pos, by simp [hAe]⟩
      obtain ⟨y₀, hy₀, hmin⟩ := hAc.exists_isMinOn hAne
        ((hv₀.sub hℓc.continuousOn).mono fun y hy => hy.1)
      refine ⟨v₀ y₀ - ℓ y₀, ?_, fun y hy => hmin hy⟩
      rcases (sub_nonneg.2 (hℓv y₀ hy₀.1)).lt_or_eq with h | h
      · exact h
      · exact absurd hy₀.2 (not_le.2 (haZ y₀ ⟨hy₀.1, by linarith⟩))
    obtain ⟨M, hM⟩ := hcl.bddAbove_image hac.continuousOn
    set M' := max M 1
    have hM' : 0 < M' := lt_max_of_lt_right one_pos
    have haM : ∀ y ∈ closure Ω, a y ≤ M' := fun y hy =>
      (hM (mem_image_of_mem a hy)).trans (le_max_left _ _)
    set t := η / M'
    have ht : 0 < t := div_pos hη hM'
    -- `ℓ + t a` is an affine minorant of `v₀` on `closure Ω`
    have hmin : ∀ y ∈ closure Ω, ℓ y + t * a y ≤ v₀ y := by
      intro y hy
      by_cases hay : 0 ≤ a y
      · have h1 : t * a y ≤ η := by
          calc t * a y ≤ t * M' := mul_le_mul_of_nonneg_left (haM y hy) ht.le
            _ = η := div_mul_cancel₀ η hM'.ne'
        linarith [hηA y ⟨hy, hay⟩]
      · have : t * a y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.le (not_le.1 hay).le
        linarith [hℓv y hy]
    set q : E n := p - t • (InnerProductSpace.toDual ℝ (E n)).symm f
    set c' : ℝ := Γ x - ⟪p, x⟫_ℝ + t * c
    have hrep : ∀ y, ⟪q, y⟫_ℝ + c' = ℓ y + t * a y := fun y => by
      simp only [q, c', ℓ, a, inner_sub_left, inner_smul_left, inner_sub_right,
        InnerProductSpace.toDual_symm_apply, RCLike.conj_to_real]
      ring
    have := le_convexEnvelopeOnClosure (Ω := Ω) (v₀ := v₀) (p := q) (c := c')
      (fun y hy => (hrep y).symm ▸ hmin y hy) (subset_closure hx)
    rw [hrep] at this
    simp only [ℓ, sub_self, inner_zero_right, add_zero] at this
    nlinarith
  -- a point `z ∈ Z`, necessarily `z ≠ x`
  obtain ⟨z, hz⟩ : Z.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp [h] at hxZ
  have hzx : z ≠ x := by
    rintro rfl
    apply hxC
    have := hz.2
    simp only [ℓ, sub_self, inner_zero_right, add_zero] at this
    exact this.symm
  -- a point `y = x + s (z - x) ∈ Ω`, `0 < s ≤ 1/2`
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩo x hx
  have hzx' : 0 < ‖z - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hzx)
  set s := min (1 / 2) (ε / (2 * ‖z - x‖))
  have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
  have hs1 : s ≤ 1 := (min_le_left _ _).trans (by norm_num)
  set y := x + s • (z - x)
  have hyΩ : y ∈ Ω := by
    apply hεΩ
    rw [mem_ball, dist_eq_norm, show y - x = s • (z - x) by simp [y], norm_smul,
      Real.norm_eq_abs, abs_of_pos hs0]
    calc s * ‖z - x‖ ≤ ε / (2 * ‖z - x‖) * ‖z - x‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hzx'.le
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  have hyx : y ≠ x := by
    intro h
    have : s • (z - x) = 0 := by simpa [y] using h
    rcases smul_eq_zero.1 this with h | h
    · exact hs0.ne' h
    · exact hzx (sub_eq_zero.1 h)
  have hyZ : y ∈ convexHull ℝ Z :=
    (convex_convexHull ℝ Z).add_smul_sub_mem hxZ (subset_convexHull ℝ Z hz) ⟨hs0.le, hs1⟩
  -- `Γ = ℓ` at `y`
  have hΓy : Γ y = ℓ y := by
    refine le_antisymm ?_ (hℓΩ y hyΩ)
    obtain ⟨q, hq⟩ := exists_isSupportingAt hΩo hΓc hyΩ
    set ℓ' : (E n) → ℝ := fun w => Γ y + ⟪q, w - y⟫_ℝ
    have hℓ'v : ∀ w ∈ closure Ω, ℓ' w ≤ v₀ w := fun w hw =>
      le_on_closure (fun z hz => (hq z hz).trans
        (convexEnvelopeOnClosure_le hΩb hv₀ (subset_closure hz))) (by fun_prop) hv₀ hw
    have hH : convexHull ℝ Z ⊆ {w | ⟪q - p, w⟫_ℝ ≤ Γ x - ⟪p, x⟫_ℝ - Γ y + ⟪q, y⟫_ℝ} := by
      refine convexHull_min ?_ (convex_halfSpace_le
        ((innerSL ℝ (q - p)).toLinearMap.isLinear) _)
      intro w hw
      have h1 := hℓ'v w hw.1
      rw [hw.2] at h1
      simp only [ℓ', ℓ, inner_sub_right] at h1
      simp only [mem_ofPred_eq, inner_sub_left]
      linarith
    have := hH hyZ
    simp only [mem_ofPred_eq, inner_sub_left] at this
    simp only [ℓ, inner_sub_right]
    linarith
  refine ⟨y, hyΩ, hyx, fun w hw => ?_⟩
  rw [hΓy]
  have := hp w hw
  simp only [ℓ, inner_sub_right] at this ⊢
  linarith

/-- **Lemma 5, Step 1** (`w2p:lem5:step1`): for a bounded convex domain `Ω`, `v₀ ∈ C(closure Ω)`
(in Lemma 5, `v₀ = u - v`), `Γ = Γ(v₀)` and the contact set `C = {x ∈ Ω | Γ(x) = v₀(x)}`,
`∂Γ(Ω ∖ C) ⊆ Z_Γ`, hence `MA_Γ(Ω ∖ C) = |∂Γ(Ω ∖ C)| = 0`. -/
theorem volume_subgradientImage_diff_contact_eq_zero {Ω : Set (E n)} {v₀ : (E n) → ℝ}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩb : Bornology.IsBounded Ω)
    (hv₀ : ContinuousOn v₀ (closure Ω)) :
    volume (MongeAmpere.subgradientImage Ω (convexEnvelopeOnClosure Ω v₀)
      (Ω \ {x ∈ Ω | convexEnvelopeOnClosure Ω v₀ x = v₀ x})) = 0 := by
  have hΓc : ConvexOn ℝ Ω (convexEnvelopeOnClosure Ω v₀) :=
    (convexOn_convexEnvelopeOnClosure hΩc hΩb hv₀).subset subset_closure hΩc
  refine measure_mono_null ?_ (volume_setOf_isSupportingAt_two_eq_zero hΩo hΓc)
  rintro p ⟨x, ⟨⟨hx, hxC⟩, -⟩, hp⟩
  have hxC' : convexEnvelopeOnClosure Ω v₀ x ≠ v₀ x := fun h => hxC ⟨hx, h⟩
  obtain ⟨y, hy, hyx, hpy⟩ :=
    exists_ne_isSupportingAt_convexEnvelopeOnClosure hΩo hΩc hΩb hv₀ hx hxC' hp
  exact ⟨x, hx, y, hy, hyx.symm, hp, hpy⟩

end MongeAmpere

end
