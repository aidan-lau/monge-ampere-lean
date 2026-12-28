/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pogorelov.FaceBarrier
import MongeAmpere.Convex.ClosureConvexEnvelope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# [S] Prop. 6.1, Step 1: the Lipschitz bound near the centre of the face

Source: O. Savin, JAMS 2013 (arXiv 1101.5436), §6, proof of Prop. 6.1, Step 1 (p. 24–25):
"From the values of `u` on `{x_n = 0}` and the inclusion above we obtain a lower bound on `u_n`
… and using the convexity of `u` … an upper bound for `u_n` and all `|u_i|`". We prove the part
of Step 1 that Step 2 uses, near the centre of the face: `|∇u| ≤ C(n, k)` on `Ω̄ ∩ B̄_{k/2}`.

For `x ∈ Ω`, `|x| < 3k/4` and a unit vector `v`, follow the segment `x + s v`, `0 ≤ s ≤ k/8`:

* if it stays in `B^δ`, it stays in `B_k ∩ B^δ ⊆ Ω`, and convexity gives
  `Du(x) v ≤ (u(x + k/8 v) - u(x)) / (k/8) ≤ 8(2 + M₀)/k` (`u ≤ 2`, `u ≥ -M₀`);
* otherwise it meets the face at `z = x + s v`, `|z| < k`, and convexity with the Step 1
  barrier at `z` (`faceTangent_sub_le`) give `s Du(x) v ≤ u(z) - u(x) ≤ (2k + A K) s`.

Main results: `neg_le_of_mem_closure` (`u ≥ -A K / k` on `Ω̄`, the barrier at `x₀ = 0`) and
`norm_gradient_le` (the Lipschitz bound on `Ω̄ ∩ B̄_{k/2}`).
-/

public section

open Set Metric Filter Topology
open scoped InnerProductSpace

namespace MongeAmpere.HalfDomainPogorelov

open MongeAmpere

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The lower bound `M₀ = A K / k` (`u ≥ -M₀` on `Ω̄`). -/
@[expose] noncomputable def lowerBound (n : ℕ) (k : ℝ) : ℝ := barrierA n k * barrierK k / k

/-- The Lipschitz constant `C = 8(2 + M₀)/k + 2k + A K` near the centre of the face. -/
@[expose] noncomputable def lipConst (n : ℕ) (k : ℝ) : ℝ :=
  8 * (2 + lowerBound n k) / k + 2 * k + barrierA n k * barrierK k

namespace HalfDomainSetting

variable {δ k : ℝ} {e : EuclideanSpace ℝ (Fin n)} {Ω V : Set (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → ℝ}

theorem barrierK_pos (h : HalfDomainSetting δ k e Ω V u) : 0 < barrierK k := by
  have := h.k_pos; unfold barrierK; positivity

theorem lowerBound_nonneg (h : HalfDomainSetting δ k e Ω V u) : 0 ≤ lowerBound n k := by
  have := h.k_pos; have := h.barrierK_pos; have := one_le_barrierA n h.k_pos
  unfold lowerBound; positivity

/-- **`u ≥ -A K / k` on `Ω̄`** (the Step 1 barrier at the face point `0`). -/
theorem neg_le_of_mem_closure (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2) {y : E}
    (hy : y ∈ closure Ω) : -lowerBound n k ≤ u y := by
  have h0 : rhoDelta δ e (0 : E) = 0 := by simp [rhoDelta_def]
  have key := faceTangent_sub_le (n := n) h hδ2 h0 (by rw [norm_zero]; exact h.k_pos.le) hy
  have hT : faceTangent e 0 y = 0 := by simp [faceTangent_def, faceQuad_def]
  have hν : faceNormal δ e (0 : E) = e := by simp [faceNormal_def]
  rw [hT, hν, sub_zero] at key
  have h1 : ⟪y, e⟫_ℝ ≤ 1 / k := by
    calc ⟪y, e⟫_ℝ ≤ ‖y‖ * ‖e‖ := real_inner_le_norm _ _
      _ = ‖y‖ := by rw [h.norm_e, mul_one]
      _ ≤ 1 / k := h.norm_le_of_mem_closure hy
  have hA := one_le_barrierA n h.k_pos
  have hK := h.barrierK_pos
  have h2 : barrierA n k * barrierK k * ⟪y, e⟫_ℝ ≤ barrierA n k * barrierK k * (1 / k) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : 0 ≤ barrierEps k * ‖y‖ ^ 2 := by have := barrierEps_pos h.k_pos; positivity
  have h4 : lowerBound n k = barrierA n k * barrierK k * (1 / k) := by
    unfold lowerBound; ring
  linarith

/-- The one-sided slope bound: for `x ∈ Ω`, `|x| < 3k/4` and `|v| = 1`, `Du(x) v ≤ C`. -/
theorem fderiv_apply_le (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2) {x : E}
    (hx : x ∈ Ω) (hxk : ‖x‖ < 3 * k / 4) {v : E} (hv : ‖v‖ = 1) :
    fderiv ℝ u x v ≤ lipConst n k := by
  have hk := h.k_pos
  have hK := h.barrierK_pos
  have hA := one_le_barrierA n hk
  have hM := h.lowerBound_nonneg (n := n)
  have hxc : x ∈ closure Ω := subset_closure hx
  have hd : DifferentiableAt ℝ u x := (h.contDiffAt hxc).differentiableAt (by norm_num)
  have hsupp := MongeAmpere.isSupportingAt_gradient_of_convexOn h.convexOn hxc hd
  have hgrad : ∀ y, fderiv ℝ u x (y - x) = ⟪gradient u x, y - x⟫_ℝ := fun y => by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  have hsl : ∀ s : ℝ, x + s • v ∈ closure Ω → u x + s * fderiv ℝ u x v ≤ u (x + s • v) := by
    intro s hs
    have := hsupp _ hs
    rw [← hgrad, show x + s • v - x = s • v by abel, map_smul, smul_eq_mul] at this
    exact this
  have hC1 : 8 * (2 + lowerBound n k) / k ≤ lipConst n k := by
    unfold lipConst; have : 0 ≤ barrierA n k * barrierK k := by positivity
    linarith
  have hC2 : 2 * k + barrierA n k * barrierK k ≤ lipConst n k := by
    unfold lipConst; have : 0 ≤ 8 * (2 + lowerBound n k) / k := by positivity
    linarith
  set t₁ := k / 8 with ht₁
  have ht₁0 : 0 < t₁ := by positivity
  have hnorm : ∀ s, 0 ≤ s → s ≤ t₁ → ‖x + s • v‖ < k := by
    intro s hs0 hs1
    calc ‖x + s • v‖ ≤ ‖x‖ + ‖s • v‖ := norm_add_le _ _
      _ = ‖x‖ + s := by rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg hs0]
      _ < k := by linarith
  set f : ℝ → ℝ := fun s => rhoDelta δ e (x + s • v) with hf
  have hfc : Continuous f := (continuous_rhoDelta δ e).comp (by fun_prop)
  have hf0 : f 0 < 0 := by simp only [hf, zero_smul, add_zero]; exact h.rhoDelta_neg x hx
  by_cases hcase : f t₁ < 0
  · -- the segment stays in `Ω`
    have hy : x + t₁ • v ∈ Ω := h.mem_of_lt _ (hnorm t₁ ht₁0.le le_rfl) hcase
    have h1 := hsl t₁ (subset_closure hy)
    have h2 := h.le_two (subset_closure hy)
    have h3 := h.neg_le_of_mem_closure (n := n) hδ2 hxc
    have h4 : t₁ * fderiv ℝ u x v ≤ 2 + lowerBound n k := by linarith
    have h5 : fderiv ℝ u x v ≤ (2 + lowerBound n k) / t₁ := by
      rw [le_div_iff₀ ht₁0]; linarith
    have h6 : (2 + lowerBound n k) / t₁ = 8 * (2 + lowerBound n k) / k := by
      rw [ht₁]; field_simp
    linarith
  · -- the segment meets the face at `z = x + s v`
    push Not at hcase
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc ht₁0.le hfc.continuousOn
      (show (0 : ℝ) ∈ Icc (f 0) (f t₁) from ⟨hf0.le, hcase⟩)
    have hs0 : 0 < s := by
      rcases hs.1.eq_or_lt with h0 | h0
      · rw [← h0] at hfs; linarith
      · exact h0
    set z := x + s • v with hz
    have hzk : ‖z‖ < k := hnorm s hs.1 hs.2
    have hz0 : rhoDelta δ e z = 0 := hfs
    have hzf : z ∈ frontier Ω := h.mem_frontier_of_rhoDelta_eq_zero hzk hz0
    have hzc : z ∈ closure Ω := frontier_subset_closure hzf
    have huz : u z = faceQuad e z := h.face_of_lt hzf hzk
    have h1 := hsl s hzc
    have h2 := faceTangent_sub_le (n := n) h hδ2 hz0 hzk.le hxc
    -- bound the tangent plane at `z` from below
    have hxz : x - z = -(s • v) := by rw [hz]; abel
    have hnxz : ‖x - z‖ = s := by
      rw [hxz, norm_neg, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos hs0]
    have hT : u z - 2 * k * s ≤ faceTangent e z x := by
      rw [faceTangent_def, ← huz]
      have e1 : |⟪z, x - z⟫_ℝ| ≤ k * s := by
        calc |⟪z, x - z⟫_ℝ| ≤ ‖z‖ * ‖x - z‖ := abs_real_inner_le_norm _ _
          _ ≤ k * s := by rw [hnxz]; exact mul_le_mul_of_nonneg_right hzk.le hs0.le
      have e2 : |⟪z, e⟫_ℝ * ⟪x - z, e⟫_ℝ| ≤ k * s := by
        rw [abs_mul]
        have f1 : |⟪z, e⟫_ℝ| ≤ k := by
          calc |⟪z, e⟫_ℝ| ≤ ‖z‖ * ‖e‖ := abs_real_inner_le_norm _ _
            _ ≤ k := by rw [h.norm_e, mul_one]; exact hzk.le
        have f2 : |⟪x - z, e⟫_ℝ| ≤ s := by
          calc |⟪x - z, e⟫_ℝ| ≤ ‖x - z‖ * ‖e‖ := abs_real_inner_le_norm _ _
            _ = s := by rw [h.norm_e, mul_one, hnxz]
        exact mul_le_mul f1 f2 (abs_nonneg _) hk.le
      have := (abs_le.1 e1).1
      have := (abs_le.1 e2).2
      linarith
    have hdn : ⟪x - z, faceNormal δ e z⟫_ℝ ≤ s := by
      calc ⟪x - z, faceNormal δ e z⟫_ℝ ≤ ‖x - z‖ * ‖faceNormal δ e z‖ := real_inner_le_norm _ _
        _ = s := by rw [norm_faceNormal h.norm_e hz0, mul_one, hnxz]
    have hAK : barrierA n k * barrierK k * ⟪x - z, faceNormal δ e z⟫_ℝ ≤
        barrierA n k * barrierK k * s := mul_le_mul_of_nonneg_left hdn (by positivity)
    have hε : 0 ≤ barrierEps k * ‖x - z‖ ^ 2 := by have := barrierEps_pos hk; positivity
    have key : s * fderiv ℝ u x v ≤ s * (2 * k + barrierA n k * barrierK k) := by
      nlinarith
    have := le_of_mul_le_mul_left key hs0
    linarith

/-- **[S] Prop. 6.1, Step 1, near the centre of the face**: `|∇u| ≤ C(n, k)` on
`Ω̄ ∩ B̄_{k/2}`, for `0 ≤ δ ≤ 1/2`. -/
theorem norm_gradient_le (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2) {x : E}
    (hx : x ∈ closure Ω) (hxk : ‖x‖ ≤ k / 2) : ‖gradient u x‖ ≤ lipConst n k := by
  have hk := h.k_pos
  -- interior points with `|y| < 3k/4`
  have hint : ∀ y ∈ Ω, ‖y‖ < 3 * k / 4 → ‖gradient u y‖ ≤ lipConst n k := by
    intro y hy hyk
    by_cases h0 : gradient u y = 0
    · rw [h0, norm_zero]
      have := h.fderiv_apply_le hδ2 hy hyk (v := (‖e‖⁻¹) • e) (by
        rw [norm_smul, norm_inv, norm_norm, h.norm_e]; norm_num)
      have hd : fderiv ℝ u y = 0 := by
        have : fderiv ℝ u y = InnerProductSpace.toDual ℝ E (gradient u y) := by
          rw [gradient, LinearIsometryEquiv.apply_symm_apply]
        rw [this, h0, map_zero]
      rw [hd] at this; simpa using this
    · set g := gradient u y
      have hgn : 0 < ‖g‖ := norm_pos_iff.2 h0
      have hv : ‖‖g‖⁻¹ • g‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm]; field_simp
      have := h.fderiv_apply_le hδ2 hy hyk hv
      have hfd : fderiv ℝ u y (‖g‖⁻¹ • g) = ‖g‖ := by
        rw [show fderiv ℝ u y (‖g‖⁻¹ • g) = ⟪gradient u y, ‖g‖⁻¹ • g⟫_ℝ by
          rw [gradient, InnerProductSpace.toDual_symm_apply], real_inner_smul_right,
          real_inner_self_eq_norm_sq]
        field_simp
        rfl
      linarith
  -- pass to the closure by continuity of `∇u`
  have hcont : ContinuousAt (gradient u) x :=
    (contDiffAt_gradient ((h.contDiffAt hx).of_le (by norm_num))).continuousAt
  have hT : Tendsto (fun y => ‖gradient u y‖) (𝓝[Ω] x) (𝓝 ‖gradient u x‖) :=
    (hcont.norm).tendsto.mono_left nhdsWithin_le_nhds
  have : (𝓝[Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  refine le_of_tendsto hT ?_
  have hball : ∀ᶠ y in 𝓝[Ω] x, ‖y‖ < 3 * k / 4 := by
    have : ∀ᶠ y in 𝓝 x, ‖y‖ < 3 * k / 4 :=
      (continuous_norm.tendsto x).eventually (eventually_lt_nhds (by linarith))
    exact this.filter_mono nhdsWithin_le_nhds
  filter_upwards [hball, self_mem_nhdsWithin] with y hy1 hy2
  exact hint y hy2 hy1

end HalfDomainSetting

end MongeAmpere.HalfDomainPogorelov

end
