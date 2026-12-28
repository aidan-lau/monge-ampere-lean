/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.LinearDirichlet.BoundaryLift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Tangential decay at the flat boundary

Part of step L5c of the linear Schauder theory used in the continuity method for (F7). If
`|w| ≤ A t` (`t = ⟪x, e⟫`) on the half ball and `Dw` is `β`-Hölder with constant `H`, then
tangential derivatives decay: `|Dw x τ| ≤ H t^β` for `τ ⊥ e`, `|τ| ≤ 1`. Proof: at the point
`x' = x - (t - s²) e` (height `s²`) the mean value theorem on `[x', x' + s τ]` gives
`|Dw x' τ| ≤ 2 A s + H s^β`; Hölder continuity moves back to `x`; then `s → 0`.

## Main results

* `abs_fderiv_tangential_le`.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

theorem convex_unitHalfBall (e : E n) : Convex ℝ (unitHalfBall e) := by
  have hlin : IsLinearMap ℝ (fun z : E n => inner ℝ z e) :=
    ⟨fun a b => inner_add_left a b e, fun c a => real_inner_smul_left a e c⟩
  exact (convex_ball 0 1).inter (convex_halfSpace_gt hlin 0)

/-- **Tangential decay**. -/
theorem abs_fderiv_tangential_le {e : E n} (he : ‖e‖ = 1) {ρ A H β : ℝ}
    (hρ1 : ρ ≤ 1) (hβ₀ : 0 < β) (hH : 0 ≤ H) {w : (E n) → ℝ}
    (hd : ∀ z ∈ unitHalfBall e ∩ ball 0 ρ, DifferentiableAt ℝ w z)
    (hw : ∀ z ∈ unitHalfBall e ∩ ball 0 ρ, |w z| ≤ A * inner ℝ z e)
    (hHol : ∀ z ∈ unitHalfBall e ∩ ball 0 ρ, ∀ z' ∈ unitHalfBall e ∩ ball 0 ρ,
      ‖fderiv ℝ w z - fderiv ℝ w z'‖ ≤ H * ‖z - z'‖ ^ β)
    {x : E n} (hx : x ∈ unitHalfBall e) (hxρ : ‖x‖ < ρ / 4) {τ : E n} (hτ : inner ℝ τ e = 0)
    (hτ1 : ‖τ‖ ≤ 1) :
    |fderiv ℝ w x τ| ≤ H * inner ℝ x e ^ β := by
  set t := inner ℝ x e with htdef
  have ht : 0 < t := hx.2
  have htx : t ≤ ‖x‖ := by
    have := real_inner_le_norm x e; rwa [he, mul_one] at this
  have hΩc : Convex ℝ (unitHalfBall e ∩ ball (0 : E n) ρ) := (convex_unitHalfBall e).inter
      (convex_ball 0 ρ)
  have hxΩ : x ∈ unitHalfBall e ∩ ball 0 ρ := ⟨hx, by rw [mem_ball, dist_zero_right]; linarith⟩
  have hA : 0 ≤ A := by
    have := (abs_nonneg _).trans (hw x hxΩ)
    exact nonneg_of_mul_nonneg_left this ht
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have key : ∀ s : ℝ, 0 < s → s ≤ ρ / 4 → s ^ 2 ≤ t →
      |fderiv ℝ w x τ| ≤ H * t ^ β + 2 * A * s + H * s ^ β := by
    intro s hs hsρ hst
    set x' := x - (t - s ^ 2) • e with hx'
    set y := x' + s • τ with hy
    have hx'e : inner ℝ x' e = s ^ 2 := by
      rw [hx', inner_sub_left, real_inner_smul_left, hee]; ring
    have hye : inner ℝ y e = s ^ 2 := by
      rw [hy, inner_add_left, real_inner_smul_left, hτ, hx'e]; ring
    have hx'n : ‖x'‖ ≤ 2 * ‖x‖ := by
      calc ‖x'‖ ≤ ‖x‖ + ‖(t - s ^ 2) • e‖ := norm_sub_le _ _
        _ = ‖x‖ + |t - s ^ 2| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
        _ ≤ 2 * ‖x‖ := by rw [abs_of_nonneg (by linarith)]; nlinarith
    have hyn : ‖y‖ < ρ := by
      calc ‖y‖ ≤ ‖x'‖ + ‖s • τ‖ := norm_add_le _ _
        _ ≤ 2 * ‖x‖ + s := by
          rw [norm_smul, Real.norm_of_nonneg hs.le]; nlinarith
        _ < ρ := by linarith
    have hs2 : 0 < s ^ 2 := by positivity
    have hx'Ω : x' ∈ unitHalfBall e ∩ ball 0 ρ :=
      ⟨⟨by rw [mem_ball, dist_zero_right]; linarith, by
        change 0 < inner ℝ x' e; rw [hx'e]; exact hs2⟩,
        by rw [mem_ball, dist_zero_right]; linarith⟩
    have hyΩ : y ∈ unitHalfBall e ∩ ball 0 ρ :=
      ⟨⟨by rw [mem_ball, dist_zero_right]; linarith, by
        change 0 < inner ℝ y e; rw [hye]; exact hs2⟩, by rw [mem_ball, dist_zero_right]; exact hyn⟩
    have hseg : segment ℝ x' y ⊆ unitHalfBall e ∩ ball 0 ρ := hΩc.segment_subset hx'Ω hyΩ
    have hyx' : y - x' = s • τ := by rw [hy]; abel
    have hmv := (convex_segment x' y).norm_image_sub_le_of_norm_fderiv_le'
      (f := w) (φ := fderiv ℝ w x') (C := H * s ^ β)
      (fun z hz => hd z (hseg hz)) (fun z hz => by
        refine (hHol z (hseg hz) x' hx'Ω).trans ?_
        gcongr
        refine (norm_sub_le_of_mem_segment hz).trans ?_
        rw [hyx', norm_smul, Real.norm_of_nonneg hs.le]
        nlinarith [norm_nonneg τ])
      (left_mem_segment ℝ x' y) (right_mem_segment ℝ x' y)
    rw [hyx', map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg hs.le, Real.norm_eq_abs]
      at hmv
    have hwy := hw y hyΩ
    have hwx' := hw x' hx'Ω
    rw [hye] at hwy
    rw [hx'e] at hwx'
    -- `|D w x' τ| ≤ 2 A s + H s^β`
    have h1 : s * |fderiv ℝ w x' τ| ≤ s * (2 * A * s + H * s ^ β) := by
      have e1 : s * fderiv ℝ w x' τ = (w y - w x') - (w y - w x' - s * fderiv ℝ w x' τ) := by
        ring
      have h3 : |s * fderiv ℝ w x' τ| ≤ |w y| + |w x'| + H * s ^ β * (s * ‖τ‖) := by
        rw [e1]
        calc _ ≤ |w y - w x'| + |w y - w x' - s * fderiv ℝ w x' τ| := abs_sub _ _
          _ ≤ (|w y| + |w x'|) + H * s ^ β * (s * ‖τ‖) := add_le_add (abs_sub _ _) hmv
      rw [abs_mul, abs_of_pos hs] at h3
      have h6 : H * s ^ β * (s * ‖τ‖) ≤ H * s ^ β * s := by
        have : 0 ≤ H * s ^ β := by positivity
        have := mul_le_mul_of_nonneg_left hτ1 hs.le
        nlinarith
      have e2 : s * (2 * A * s + H * s ^ β) = A * s ^ 2 + A * s ^ 2 + H * s ^ β * s := by ring
      rw [e2]
      linarith
    have h2 : |fderiv ℝ w x' τ| ≤ 2 * A * s + H * s ^ β := le_of_mul_le_mul_left h1 hs
    -- back to `x`
    have h5 : |fderiv ℝ w x τ - fderiv ℝ w x' τ| ≤ H * t ^ β := by
      rw [← sub_apply, ← Real.norm_eq_abs]
      refine (le_trans (ContinuousLinearMap.le_opNorm _ _) ?_)
      have hxx' : x - x' = (t - s ^ 2) • e := by rw [hx']; abel
      have := hHol x hxΩ x' hx'Ω
      rw [hxx', norm_smul, he, mul_one, Real.norm_of_nonneg (by linarith)] at this
      calc ‖fderiv ℝ w x - fderiv ℝ w x'‖ * ‖τ‖ ≤ ‖fderiv ℝ w x - fderiv ℝ w x'‖ * 1 := by
            gcongr
        _ ≤ H * (t - s ^ 2) ^ β := by rw [mul_one]; exact this
        _ ≤ H * t ^ β := by
          gcongr
          linarith
    have := abs_sub_abs_le_abs_sub (fderiv ℝ w x τ) (fderiv ℝ w x' τ)
    linarith
  -- let `s → 0`
  have hlim : Tendsto (fun s : ℝ => H * t ^ β + 2 * A * s + H * s ^ β) (𝓝[>] 0)
      (𝓝 (H * t ^ β)) := by
    have hc : Continuous fun s : ℝ => H * t ^ β + 2 * A * s + H * s ^ β := by
      have := Real.continuous_rpow_const (q := β) hβ₀.le
      fun_prop
    have := hc.tendsto 0
    rw [Real.zero_rpow hβ₀.ne'] at this
    simpa using this.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  have hm : 0 < min (ρ / 4) (Real.sqrt t) := lt_min (by linarith) (Real.sqrt_pos.2 ht)
  filter_upwards [Ioo_mem_nhdsGT hm] with s hs
  obtain ⟨hs0, hs1⟩ := hs
  refine key s hs0 ((hs1.trans_le (min_le_left _ _)).le) ?_
  have : s < Real.sqrt t := hs1.trans_le (min_le_right _ _)
  have := (Real.lt_sqrt hs0.le).1 this
  linarith

/-- A Hölder function on `A` has a limit at every point of `closure A`. -/
theorem exists_tendsto_of_holder {G : Type*} [NormedAddCommGroup G] [CompleteSpace G]
    {A : Set (E n)} {F : (E n) → G} {H β : ℝ} (hβ : 0 < β)
    (hF : ∀ x ∈ A, ∀ y ∈ A, ‖F x - F y‖ ≤ H * ‖x - y‖ ^ β) {p : E n} (hp : p ∈ closure A) :
    ∃ L, Tendsto F (𝓝[A] p) (𝓝 L) := by
  have : NeBot (𝓝[A] p) := mem_closure_iff_nhdsWithin_neBot.1 hp
  have hc : Cauchy (map F (𝓝[A] p)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    have hlim : Tendsto (fun δ : ℝ => |H| * (2 * δ) ^ β) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun δ : ℝ => |H| * (2 * δ) ^ β := by
        have := Real.continuous_rpow_const (q := β) hβ.le
        fun_prop
      have := hc.tendsto 0
      rw [mul_zero, Real.zero_rpow hβ.ne', mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨δ, hδε, hδ0⟩ := ((hlim.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
    refine ⟨F '' (A ∩ ball p δ), image_mem_map (inter_mem_nhdsWithin A (ball_mem_nhds p hδ0)),
      ?_⟩
    rintro _ ⟨a, ⟨haA, hap⟩, rfl⟩ _ ⟨b, ⟨hbA, hbp⟩, rfl⟩
    rw [dist_eq_norm]
    have hab : ‖a - b‖ ≤ 2 * δ := by
      rw [mem_ball, dist_eq_norm] at hap hbp
      calc ‖a - b‖ ≤ ‖a - p‖ + ‖p - b‖ := norm_sub_le_norm_sub_add_norm_sub a p b
        _ ≤ 2 * δ := by rw [norm_sub_rev p b]; linarith
    calc ‖F a - F b‖ ≤ H * ‖a - b‖ ^ β := hF a haA b hbA
      _ ≤ |H| * ‖a - b‖ ^ β := by gcongr; exact le_abs_self H
      _ ≤ |H| * (2 * δ) ^ β := by gcongr
      _ < ε := hδε
  obtain ⟨L, hL⟩ := CompleteSpace.complete hc
  exact ⟨L, hL⟩

theorem mem_closure_halfSpace {e : E n} (he : e ≠ 0) {r : ℝ} {p y : E n}
    (hy : y ∈ ball p r) (hye : 0 ≤ inner ℝ y e) :
    y ∈ closure (ball p r ∩ {x | 0 < inner ℝ x e}) := by
  have hee : 0 < inner ℝ e e := real_inner_self_pos.2 he
  have ht : Tendsto (fun ε : ℝ => y + ε • e) (𝓝[>] 0) (𝓝 y) := by
    have : Continuous fun ε : ℝ => y + ε • e := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  have hb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), y + ε • e ∈ ball p r :=
    ht.eventually (isOpen_ball.mem_nhds hy)
  filter_upwards [hb, self_mem_nhdsWithin] with ε hε hε0
  refine ⟨hε, ?_⟩
  change 0 < inner ℝ (y + ε • e) e
  rw [inner_add_left, real_inner_smul_left]
  have : 0 < ε * inner ℝ e e := mul_pos hε0 hee
  linarith

/-- **Gluing derivatives across a hyperplane**: a function continuous on a ball around a point of
`{⟪x, e⟫ = 0}`, differentiable off the hyperplane, whose derivative has a limit `L` at `p` from
off the hyperplane, has derivative `L` at `p`. -/
theorem hasFDerivAt_of_tendsto_offHyperplane {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {e : E n} (he : e ≠ 0) {F : (E n) → G} {p : E n} {ρ : ℝ} (hρ : 0 < ρ)
    (hF : ContinuousOn F (ball p ρ))
    (hd : ∀ x ∈ ball p ρ, inner ℝ x e ≠ 0 → DifferentiableAt ℝ F x) {L : (E n) →L[ℝ] G}
    (hlim : Tendsto (fderiv ℝ F) (𝓝[{x | inner ℝ x e ≠ 0}] p) (𝓝 L)) :
    HasFDerivAt F L p := by
  have hlin : IsLinearMap ℝ (fun z : E n => inner ℝ z e) :=
    ⟨fun a b => inner_add_left a b e, fun c a => real_inner_smul_left a e c⟩
  have hcont : Continuous fun z : E n => inner ℝ z e := continuous_id.inner continuous_const
  set sP := ball p (ρ / 2) ∩ {x : E n | 0 < inner ℝ x e}
  set sM := ball p (ρ / 2) ∩ {x : E n | inner ℝ x e < 0}
  have hsub : ∀ {s : Set (E n)}, s ⊆ ball p (ρ / 2) → ∀ y ∈ closure s,
      ContinuousWithinAt F s y := by
    intro s hs y hy
    have hy' : y ∈ ball p ρ := closedBall_subset_ball (by linarith)
      (closure_minimal (hs.trans ball_subset_closedBall) isClosed_closedBall hy)
    exact ((hF y hy').continuousAt (isOpen_ball.mem_nhds hy')).continuousWithinAt
  have hdiff : ∀ {s : Set (E n)}, s ⊆ ball p (ρ / 2) → s ⊆ {x | inner ℝ x e ≠ 0} →
      DifferentiableOn ℝ F s := fun hs hs' x hx =>
    (hd x (ball_subset_ball (by linarith) (hs hx)) (hs' hx)).differentiableWithinAt
  have hP : HasFDerivWithinAt F L (closure sP) p :=
    hasFDerivWithinAt_closure_of_tendsto_fderiv (hdiff inter_subset_left
      (fun x hx => (ne_of_gt hx.2)))
      ((convex_ball p _).inter (convex_halfSpace_gt hlin 0))
      (isOpen_ball.inter (isOpen_lt continuous_const hcont)) (hsub inter_subset_left)
      (hlim.mono_left (nhdsWithin_mono _ (fun x hx => ne_of_gt hx.2)))
  have hM : HasFDerivWithinAt F L (closure sM) p :=
    hasFDerivWithinAt_closure_of_tendsto_fderiv (hdiff inter_subset_left
      (fun x hx => (ne_of_lt hx.2)))
      ((convex_ball p _).inter (convex_halfSpace_lt hlin 0))
      (isOpen_ball.inter (isOpen_lt hcont continuous_const)) (hsub inter_subset_left)
      (hlim.mono_left (nhdsWithin_mono _ (fun x hx => ne_of_lt hx.2)))
  refine (hP.union hM).hasFDerivAt (Filter.mem_of_superset (ball_mem_nhds p (half_pos hρ)) ?_)
  intro y hy
  rcases le_total 0 (inner ℝ y e) with h | h
  · exact Or.inl (mem_closure_halfSpace he hy h)
  · right
    have h' : 0 ≤ inner ℝ y (-e) := by rw [inner_neg_right]; linarith
    have := mem_closure_halfSpace (neg_ne_zero.2 he) hy h'
    convert this using 3
    ext x
    simp [inner_neg_right]

end MongeAmpere

end
