/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Section.VitaliCovering
public import Mathlib.Analysis.Convex.Measure

/-!
# Growing ink spots for sections

The growing ink spots lemma ([Le] Lemma 2.16, after [IS] Lemma 2.1; template
`MongeAmpere.ink_spots`, `Elliptic/EvansKrylov/InkSpots.lean`). Standing setting: `Ω` open convex,
`u` convex and `C²` on `Ω`, `λ ≤ det D²u ≤ Λ`; `S(y, t) = mongeAmpereSection Ω u y t`,
`S₀ = S(x₀, h)`.

* `iInter_mongeAmpereSection_diff_subset_frontier`, `tendsto_volume_mongeAmpereSection_inter`
  (no premises): `⋂_{r > s} S(x, r) \ S(x, s)` lies in the frontier of the convex set `S(x, s)`,
  hence is null (`Convex.addHaar_frontier`), so `r ↦ |S(x, r) ∩ P|` is right-continuous;
* `exists_stopping_height` (no premises): the least non-dense height of the sections at `x`;
* `exists_growing_ink_spots` (premises `h28` = `exists_abs_pow_le_volume_subdifferentialImage`,
  `h46` = `exists_volume_section_bounds`, `h338` = `exists_section_half_subset_homothety_image`,
  verbatim): universal `θ > 2`, `K̂ ≥ 2`, `C_b, C_d > 0` such that, if `S(x₀, K̂h) ⋐ Ω`, `A ⊆ S₀` is
  open, `B` is measurable, `|S₀ \ A| ≥ C_b δ |S₀|`, and every section `S(x, t)`, `x ∈ A`,
  `0 < t ≤ θh`, with `|(S(x, t) ∩ S₀) \ A| < δ |S(x, t)|` has `S(x, t) ∩ S₀ ⊆ B`, then
  `δ |A| ≤ C_d |B \ A|`, and `(1 + δ/C_d) |A| ≤ |B|` if `A ⊆ B`.

Proof: for `x ∈ A`, small sections lie in `A` (`A` open; sections shrink to their centre) and are
dense; `S(x, θh) ⊇ S₀` (engulfing) is not dense by the base condition; the least non-dense height
`s(x)` exists by right-continuity, and `S(x, s(x)) ∩ S₀ ⊆ B` (union of the dense sections below
`s(x)`), so `δ |S(x, s(x))| ≤ |S(x, s(x)) ∩ (B \ A)|`. The Vitali lemma
(`exists_vitali_covering`) and the doubling `|S(y, K s)| ≤ C_d |S(y, s)|` (volume estimate)
conclude. No differentiation theorem for sections is needed (`A` is open).

**Deviation from [Le] Lemma 2.16 (statement).** [Le] assumes: (i) every section
`S(x, t) ⊆ S(0, h)` with `|S(x, t) ∩ E| > (1 - δ) |S(x, t)|` has `S(x, t) ⊆ F`; (ii)
`|E| ≤ (1 - δ) |S(0, h)|`; and concludes `|E| ≤ (1 - c₂δ) |F|`. Its proof selects, for `x ∈ F`, a
"maximal section contained in `F` containing `x`" and enlarges it slightly inside `S(0, h)`;
for sections (unlike balls, [IS]) such an enlargement inside `S(0, h)` is not justified when the
maximal section is limited by `∂S(0, h)` rather than by `∂F` (CANDIDATE LITERATURE GAP in the
proof; the statement is not refuted). The version here is the Caffarelli–Cabré / EK form:
centred sections not required to lie in `S₀`, density measured by `|(S(x, t) ∩ S₀) \ A|` against
`|S(x, t)|`, conclusion on `S(x, t) ∩ S₀`, heights `≤ θh`, base condition with a universal
factor `C_b`. A consumer ([Le] Thm 5.3) must supply the density hypothesis in this form (as
`volume_superlevel_decay` does for balls).
-/

public section

open Set Metric MeasureTheory Filter Topology
open scoped ENNReal

namespace MongeAmpere.SectionGeometry

open MongeAmpere.Compat

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The points of `⋂_{r > s} S(x, r)` outside `S(x, s)` lie in the frontier of `S(x, s)`
(`u` convex on `Ω`, `x ∈ Ω`, `s > 0`): they are limits of the segment from `x`. -/
theorem iInter_mongeAmpereSection_diff_subset_frontier {Ω : Set E} {u : E → ℝ}
    (hu : ConvexOn ℝ Ω u) {x : E} (hx : x ∈ Ω) {s : ℝ} (hs : 0 < s) :
    (⋂ r > s, mongeAmpereSection Ω u x r) \ mongeAmpereSection Ω u x s ⊆
      frontier (mongeAmpereSection Ω u x s) := by
  rintro y ⟨hy, hyn⟩
  have hy' := mem_iInter₂.1 hy
  have hyΩ : y ∈ Ω := (hy' (s + 1) (by linarith)).1
  have hyle : u y ≤ u x + fderiv ℝ u x (y - x) + s := by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have := (hy' (s + ε) (by linarith)).2
    linarith
  refine ⟨?_, fun hint => hyn (interior_subset hint)⟩
  have hlim : Tendsto (fun τ : ℝ => AffineMap.lineMap x y τ) (𝓝[<] (1 : ℝ)) (𝓝 y) := by
    have hc : Continuous (fun τ : ℝ => (AffineMap.lineMap x y τ : E)) :=
      AffineMap.lineMap_continuous
    have h := hc.tendsto 1
    rw [AffineMap.lineMap_apply_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with τ hτ
  obtain ⟨hτ0, hτ1⟩ := hτ
  rw [AffineMap.lineMap_apply_module]
  have hconv := hu.2 hx hyΩ (show (0 : ℝ) ≤ 1 - τ by linarith) hτ0.le (by ring)
  simp only [smul_eq_mul] at hconv
  have hlin : fderiv ℝ u x ((1 - τ) • x + τ • y - x) = τ * fderiv ℝ u x (y - x) := by
    rw [show (1 - τ) • x + τ • y - x = τ • (y - x) by module, map_smul, smul_eq_mul]
  refine ⟨hu.1 hx hyΩ (show (0 : ℝ) ≤ 1 - τ by linarith) hτ0.le (by ring), ?_⟩
  rw [hlin]
  have := mul_le_mul_of_nonneg_left hyle hτ0.le
  nlinarith

/-- **Right-continuity of the volume of sections**: for `u` convex and continuous on the open
`Ω`, `x ∈ Ω`, `0 < s < T` with `|S(x, T)| < ∞` and `P` measurable,
`|S(x, r) ∩ P| → |S(x, s) ∩ P|` as `r → s⁺`. -/
theorem tendsto_volume_mongeAmpereSection_inter {Ω : Set E} {u : E → ℝ} (hΩo : IsOpen Ω)
    (hu : ConvexOn ℝ Ω u) (huc : ContinuousOn u Ω) {x : E} (hx : x ∈ Ω) {s T : ℝ}
    (hs : 0 < s) (hsT : s < T) (hT : volume (mongeAmpereSection Ω u x T) ≠ ∞) {P : Set E}
    (hP : MeasurableSet P) :
    Tendsto (fun r => volume (mongeAmpereSection Ω u x r ∩ P)) (𝓝[>] s)
      (𝓝 (volume (mongeAmpereSection Ω u x s ∩ P))) := by
  have h := tendsto_measure_biInter_gt (μ := volume)
    (s := fun r => mongeAmpereSection Ω u x r ∩ P) (a := s)
    (fun r _ => ((isOpen_mongeAmpereSection hΩo huc x r).measurableSet.inter hP).nullMeasurableSet)
    (fun i j _ hij => inter_subset_inter_left _ (mongeAmpereSection_mono hij))
    ⟨T, hsT, ne_top_of_le_ne_top hT (measure_mono inter_subset_left)⟩
  have heq : volume (mongeAmpereSection Ω u x s ∩ P) =
      volume (⋂ r > s, mongeAmpereSection Ω u x r ∩ P) := by
    refine le_antisymm (measure_mono fun y hy => mem_iInter₂.2 fun r hr =>
      ⟨mongeAmpereSection_mono hr.le hy.1, hy.2⟩) ?_
    calc volume (⋂ r > s, mongeAmpereSection Ω u x r ∩ P)
        ≤ volume ((mongeAmpereSection Ω u x s ∩ P) ∪ frontier (mongeAmpereSection Ω u x s)) := by
          refine measure_mono fun y hy => ?_
          have hy' := mem_iInter₂.1 hy
          by_cases hys : y ∈ mongeAmpereSection Ω u x s
          · exact Or.inl ⟨hys, (hy' (s + 1) (by linarith)).2⟩
          · refine Or.inr (iInter_mongeAmpereSection_diff_subset_frontier hu hx hs ⟨?_, hys⟩)
            exact mem_iInter₂.2 fun r hr => (hy' r hr).1
      _ ≤ volume (mongeAmpereSection Ω u x s ∩ P) +
            volume (frontier (mongeAmpereSection Ω u x s)) := measure_union_le _ _
      _ = volume (mongeAmpereSection Ω u x s ∩ P) := by
          rw [Convex.addHaar_frontier volume (convex_mongeAmpereSection hu x s), add_zero]
  rw [heq]
  exact h

/-- `X ≤ ofReal b * Y` from `X.toReal ≤ b * Y.toReal` (`X, Y` finite, `b ≥ 0`). -/
theorem le_ofReal_mul_of_toReal_le {X Y : ℝ≥0∞} {b : ℝ} (hb : 0 ≤ b) (hX : X ≠ ∞)
    (hY : Y ≠ ∞) (h : X.toReal ≤ b * Y.toReal) : X ≤ ENNReal.ofReal b * Y := by
  calc X = ENNReal.ofReal X.toReal := (ENNReal.ofReal_toReal hX).symm
    _ ≤ ENNReal.ofReal (b * Y.toReal) := ENNReal.ofReal_le_ofReal h
    _ = ENNReal.ofReal b * Y := by rw [ENNReal.ofReal_mul hb, ENNReal.ofReal_toReal hY]

/-- **The stopping height** (no premises). Let `u` be convex and continuous on the open `Ω`,
`x ∈ Ω`, `0 < t₁`, `0 < T`, `|S(x, T)| < ∞`, and call `t` *dense* if
`|S(x, t) ∩ (S₀ \ A)| < δ |S(x, t)|`. If all `t ∈ (0, t₁]` are dense, `T` is not dense, and every
dense `t ∈ (0, T]` has `S(x, t) ∩ S₀ ⊆ B`, then some `s ∈ (0, T]` has
`δ |S(x, s)| ≤ |S(x, s) ∩ (B \ A)|` (the least non-dense height, by right-continuity). -/
theorem exists_stopping_height {Ω : Set E} {u : E → ℝ} (hΩo : IsOpen Ω) (hu : ConvexOn ℝ Ω u)
    (huc : ContinuousOn u Ω) {x : E} (hxΩ : x ∈ Ω) {S₀ A B : Set E}
    (hPm : MeasurableSet (S₀ \ A)) {δ T t₁ : ℝ} (ht₁ : 0 < t₁) (hT0 : 0 < T)
    (hfin : volume (mongeAmpereSection Ω u x T) ≠ ∞)
    (hsmall : ∀ t, 0 < t → t ≤ t₁ → volume (mongeAmpereSection Ω u x t ∩ (S₀ \ A)) <
      ENNReal.ofReal δ * volume (mongeAmpereSection Ω u x t))
    (hTnd : ¬ volume (mongeAmpereSection Ω u x T ∩ (S₀ \ A)) <
      ENNReal.ofReal δ * volume (mongeAmpereSection Ω u x T))
    (hdense : ∀ t : ℝ, 0 < t → t ≤ T →
      volume ((mongeAmpereSection Ω u x t ∩ S₀) \ A) <
        ENNReal.ofReal δ * volume (mongeAmpereSection Ω u x t) →
      mongeAmpereSection Ω u x t ∩ S₀ ⊆ B) :
    ∃ s, 0 < s ∧ s ≤ T ∧ ENNReal.ofReal δ * volume (mongeAmpereSection Ω u x s) ≤
      volume (mongeAmpereSection Ω u x s ∩ (B \ A)) := by
  set dense : ℝ → Prop := fun t => volume (mongeAmpereSection Ω u x t ∩ (S₀ \ A)) <
    ENNReal.ofReal δ * volume (mongeAmpereSection Ω u x t) with hdensedef
  -- the least non-dense height
  set N : Set ℝ := {t | 0 < t ∧ t ≤ T ∧ ¬ dense t} with hN
  have hTN : T ∈ N := ⟨hT0, le_rfl, hTnd⟩
  have hNbdd : BddBelow N := ⟨0, fun t ht => ht.1.le⟩
  set s := sInf N with hsdef
  have hsT : s ≤ T := csInf_le hNbdd hTN
  have ht₁s : t₁ ≤ s := le_csInf ⟨T, hTN⟩ fun t ht => by
    by_contra hlt
    exact ht.2.2 (hsmall t ht.1 (not_le.1 hlt).le)
  have hs0 : 0 < s := lt_of_lt_of_le ht₁ ht₁s
  have hbelow : ∀ t, 0 < t → t < s → dense t := by
    intro t ht hts
    by_contra hnd
    exact absurd (csInf_le hNbdd ⟨ht, hts.le.trans hsT, hnd⟩) (not_le.2 hts)
  have hsnd : ¬ dense s := by
    intro hds
    rcases eq_or_lt_of_le hsT with hsT' | hsT'
    · exact hTnd (hsT' ▸ hds)
    have hf := tendsto_volume_mongeAmpereSection_inter hΩo hu huc hxΩ hs0 hsT' hfin hPm
    have hg0 := tendsto_volume_mongeAmpereSection_inter hΩo hu huc hxΩ hs0 hsT' hfin
      MeasurableSet.univ
    simp only [inter_univ] at hg0
    have hg := ENNReal.Tendsto.const_mul hg0 (Or.inr ENNReal.ofReal_ne_top)
      (a := ENNReal.ofReal δ)
    have hev := hf.eventually_lt hg hds
    obtain ⟨w, hw, hwsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    have hws : w ≤ s := le_csInf ⟨T, hTN⟩ fun t ht => by
      by_contra hlt
      rcases lt_trichotomy t s with h1 | h1 | h1
      · exact ht.2.2 (hbelow t ht.1 h1)
      · exact ht.2.2 (h1 ▸ hds)
      · exact ht.2.2 (hwsub ⟨h1, not_le.1 hlt⟩)
    exact absurd hw (not_lt.2 hws)
  -- `S(x, s) ∩ S₀ ⊆ B`
  have hinB : mongeAmpereSection Ω u x s ∩ S₀ ⊆ B := by
    rintro y ⟨hy, hy0⟩
    set v := u y - (u x + fderiv ℝ u x (y - x)) with hv
    have hvs : v < s := by have := hy.2; rw [hv]; linarith
    have ht0 : 0 < max (s / 2) ((s + v) / 2) := lt_max_of_lt_left (by linarith)
    have hts : max (s / 2) ((s + v) / 2) < s := max_lt (by linarith) (by linarith)
    have hyt : y ∈ mongeAmpereSection Ω u x (max (s / 2) ((s + v) / 2)) := by
      refine ⟨hy.1, ?_⟩
      have := le_max_right (s / 2) ((s + v) / 2)
      rw [hv] at this
      linarith
    have hdt := hbelow _ ht0 hts
    rw [hdensedef] at hdt
    refine hdense _ ht0 (hts.le.trans hsT) ?_ ⟨hyt, hy0⟩
    rwa [inter_sdiff_assoc]
  refine ⟨s, hs0, hsT, (not_lt.1 hsnd).trans (measure_mono ?_)⟩
  rintro y ⟨hy, hy0, hyA⟩
  exact ⟨hy, hinB ⟨hy, hy0⟩, hyA⟩

/-- **Growing ink spots for sections** ([Le] Lemma 2.16 in the Caffarelli–Cabré / EK form; see
the module docstring for the deviation), conditional on
`exists_abs_pow_le_volume_subdifferentialImage` (`h28`),
`exists_volume_section_bounds` (`h46`), `exists_section_half_subset_homothety_image` (`h338`),
verbatim: there are `θ > 2`,
`K̂ ≥ 2` (named `Kh`), `C_b > 0`, `C_d > 0`, depending only on `d, λ, Λ`, such that for
`S₀ = S(x₀, h)` with `S(x₀, K̂ h) ⋐ Ω`, `δ > 0`, `A ⊆ S₀` open and `B` measurable: if
`C_b δ |S₀| ≤ |S₀ \ A|` and every section `S(x, t)`, `x ∈ A`, `0 < t ≤ θ h`, with
`|(S(x, t) ∩ S₀) \ A| < δ |S(x, t)|` has `S(x, t) ∩ S₀ ⊆ B`, then `δ |A| ≤ C_d |B \ A|`, and
`(1 + δ / C_d) |A| ≤ |B|` when `A ⊆ B`. -/
theorem exists_growing_ink_spots
    (h28 : ∀ {d : ℕ}, 1 ≤ d →
      ∃ C : ℝ, ∀ (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ),
        IsOpen Ω → Bornology.IsBounded Ω → Convex ℝ Ω →
        ConvexOn ℝ Ω u → ContinuousOn u (closure Ω) → (∀ x ∈ frontier Ω, u x = 0) →
        ∀ x ∈ Ω, ENNReal.ofReal (|u x| ^ d) ≤
          ENNReal.ofReal (C * Metric.diam Ω ^ (d - 1) * Metric.infDist x (frontier Ω)) *
            volume (subdifferentialImage Ω u Ω))
    (h46 : ∀ {d : ℕ} {lam Λ : ℝ}, 0 < lam → lam ≤ Λ →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ (G : Set (EuclideanSpace ℝ (Fin d))) (V : EuclideanSpace ℝ (Fin d) → ℝ)
          (x : EuclideanSpace ℝ (Fin d)) (t : ℝ),
          IsOpen G → Convex ℝ G → ConvexOn ℝ G V → ContDiffOn ℝ 2 V G →
          (∀ y ∈ G, lam ≤ (hessianMatrix V y).det ∧ (hessianMatrix V y).det ≤ Λ) →
          x ∈ G → 0 < t → Bornology.IsBounded (mongeAmpereSection G V x t) →
          closure (mongeAmpereSection G V x t) ⊆ G →
          c * t ^ ((d : ℝ) / 2) ≤ (volume (mongeAmpereSection G V x t)).toReal ∧
            (volume (mongeAmpereSection G V x t)).toReal ≤ C * t ^ ((d : ℝ) / 2))
    (h338 : ∀ {d : ℕ} {lam Λ D : ℝ}, 0 < lam → lam ≤ Λ →
      ∃ δ t_g : ℝ, δ ∈ Ioo 0 1 ∧ t_g ∈ Ioc 0 1 ∧
        ∀ (G : Set (EuclideanSpace ℝ (Fin d))) (V : EuclideanSpace ℝ (Fin d) → ℝ),
          IsOpen G → Convex ℝ G → Metric.ball 0 1 ⊆ G → G ⊆ Metric.ball 0 D →
          ConvexOn ℝ G V → ContDiffOn ℝ 2 V G → ContinuousOn V (closure G) →
          (∀ y ∈ frontier G, V y = 0) →
          (∀ y ∈ G, lam ≤ (hessianMatrix V y).det ∧ (hessianMatrix V y).det ≤ Λ) →
          ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ∀ t : ℝ, 0 < t → t ≤ t_g →
            closure (mongeAmpereSection G V x t) ⊆ G ∧
              mongeAmpereSection G V x (t / 2) ⊆
                AffineMap.homothety x (1 - δ) '' mongeAmpereSection G V x t)
    (hd : 1 ≤ d) {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    ∃ θ Kh Cb Cd : ℝ, 2 < θ ∧ 2 ≤ Kh ∧ 0 < Cb ∧ 0 < Cd ∧
      ∀ (Ω : Set E) (u : E → ℝ),
        IsOpen Ω → Convex ℝ Ω → ConvexOn ℝ Ω u → ContDiffOn ℝ 2 u Ω →
        (∀ y ∈ Ω, lam ≤ (hessianMatrix u y).det ∧ (hessianMatrix u y).det ≤ Λ) →
        ∀ (x₀ : E) (h δ : ℝ) (A B : Set E), x₀ ∈ Ω → 0 < h → 0 < δ →
          Bornology.IsBounded (mongeAmpereSection Ω u x₀ (Kh * h)) →
          closure (mongeAmpereSection Ω u x₀ (Kh * h)) ⊆ Ω →
          IsOpen A → A ⊆ mongeAmpereSection Ω u x₀ h → MeasurableSet B →
          ENNReal.ofReal (Cb * δ) * volume (mongeAmpereSection Ω u x₀ h) ≤
            volume (mongeAmpereSection Ω u x₀ h \ A) →
          (∀ x ∈ A, ∀ t : ℝ, 0 < t → t ≤ θ * h →
            volume ((mongeAmpereSection Ω u x t ∩ mongeAmpereSection Ω u x₀ h) \ A) <
              ENNReal.ofReal δ * volume (mongeAmpereSection Ω u x t) →
            mongeAmpereSection Ω u x t ∩ mongeAmpereSection Ω u x₀ h ⊆ B) →
          ENNReal.ofReal δ * volume A ≤ ENNReal.ofReal Cd * volume (B \ A) ∧
            (A ⊆ B → (1 + ENNReal.ofReal (δ / Cd)) * volume A ≤ volume B) := by
  obtain ⟨θ, K₀, K, hθ, hK₀, hK₀K, h2θK, hV⟩ := exists_vitali_covering h28 h46 h338 hd hlam hlamΛ
  obtain ⟨σ, hσ, -, hcomp⟩ := exists_section_compact_of_mem h28 h46 h338 hd hlam hlamΛ
  obtain ⟨c, C, hc, hC, hvol⟩ := h46 (d := d) hlam hlamΛ
  obtain ⟨hθ0, hK1, hK0⟩ : 0 < θ ∧ 1 ≤ K ∧ 0 < K := ⟨by linarith, by linarith, by linarith⟩
  set p : ℝ := (d : ℝ) / 2 with hp
  set M : ℝ := K * θ with hMdef
  have hM : 0 < M := by positivity
  set Cb : ℝ := C * θ ^ p / c with hCb
  set Cd : ℝ := C * K ^ p / c with hCd
  obtain ⟨hCb0, hCd0⟩ : 0 < Cb ∧ 0 < Cd := ⟨by positivity, by positivity⟩
  refine ⟨θ, max 2 (M / σ), Cb, Cd, hθ, le_max_left _ _, hCb0, hCd0,
    fun Ω u hΩo hΩc hu hu2 hdet x₀ h δ A B hx₀ hh hδ hb hcl hAo hAS hBm hbase hdense => ?_⟩
  set Kh := max 2 (M / σ) with hKh
  have hK2 : 2 ≤ Kh := le_max_left _ _
  obtain ⟨hE, hvit⟩ := hV Ω u hΩo hΩc hu hu2 hdet
  have huc : ContinuousOn u Ω := hu2.continuousOn
  set S₀ := mongeAmpereSection Ω u x₀ h with hS₀
  have hS₀m : MeasurableSet S₀ := (isOpen_mongeAmpereSection hΩo huc x₀ h).measurableSet
  -- compact containment of the sections of height `≤ M h` centred in `S₀`
  have hcpt : ∀ x ∈ S₀, ∀ t, t ≤ M * h →
      Bornology.IsBounded (mongeAmpereSection Ω u x t) ∧
        closure (mongeAmpereSection Ω u x t) ⊆ Ω := by
    intro x hx t ht
    obtain ⟨hbx, hclx⟩ := hcomp M hM Ω u x₀ h hΩo hΩc hu hu2 hdet hx₀ hh hb hcl x hx
    have hle : mongeAmpereSection Ω u x t ⊆ mongeAmpereSection Ω u x (M * h) :=
      mongeAmpereSection_mono ht
    exact ⟨hbx.subset hle,
      (closure_mono hle).trans (hclx.trans (mongeAmpereSection_subset _ _ _ _))⟩
  have hle2 : mongeAmpereSection Ω u x₀ (2 * h) ⊆ mongeAmpereSection Ω u x₀ (Kh * h) :=
    mongeAmpereSection_mono (by nlinarith)
  have hleh : S₀ ⊆ mongeAmpereSection Ω u x₀ (Kh * h) := mongeAmpereSection_mono (by nlinarith)
  have hb₀ : Bornology.IsBounded S₀ := hb.subset hleh
  have hcl₀ : closure S₀ ⊆ Ω := (closure_mono hleh).trans hcl
  have hvol₀ := (hvol Ω u x₀ h hΩo hΩc hu hu2 hdet hx₀ hh hb₀ hcl₀).1
  have hθM : θ * h ≤ M * h := by
    calc θ * h = 1 * (θ * h) := by ring
      _ ≤ K * (θ * h) := by gcongr
      _ = M * h := by rw [hMdef]; ring
  -- the stopping height at each `x ∈ A`
  have hstop : ∀ x ∈ A, ∃ s, 0 < s ∧ s ≤ θ * h ∧
      ENNReal.ofReal δ * volume (mongeAmpereSection Ω u x s) ≤
        volume (mongeAmpereSection Ω u x s ∩ (B \ A)) := by
    intro x hxA
    have hxS : x ∈ S₀ := hAS hxA
    have hxΩ : x ∈ Ω := hxS.1
    set T := θ * h with hT
    have hT0 : 0 < T := by positivity
    have hPm : MeasurableSet (S₀ \ A) := hS₀m.diff hAo.measurableSet
    -- `dense t`: `|S(x, t) ∩ (S₀ \ A)| < δ |S(x, t)|`
    set dense : ℝ → Prop := fun t => volume (mongeAmpereSection Ω u x t ∩ (S₀ \ A)) <
      ENNReal.ofReal δ * volume (mongeAmpereSection Ω u x t) with hdensedef
    -- the top height is not dense
    have hTnd : ¬ dense T := by
      intro hlt
      have hsub := hE x₀ h hx₀ hh (hb.subset hle2) ((closure_mono hle2).trans hcl) x hxS
      have heq : mongeAmpereSection Ω u x T ∩ (S₀ \ A) = S₀ \ A :=
        inter_eq_right.2 (sdiff_subset.trans hsub)
      obtain ⟨hbT, hclT⟩ := hcpt x hxS T hθM
      have hvT := (hvol Ω u x T hΩo hΩc hu hu2 hdet hxΩ hT0 hbT hclT).2
      have hreal : (volume (mongeAmpereSection Ω u x T)).toReal ≤ Cb * (volume S₀).toReal := by
        calc (volume (mongeAmpereSection Ω u x T)).toReal ≤ C * T ^ p := hvT
          _ = C * θ ^ p / c * (c * h ^ p) := by
              rw [hT, Real.mul_rpow hθ0.le hh.le]; field_simp
          _ ≤ Cb * (volume S₀).toReal := by rw [hCb]; gcongr
      have hle := le_ofReal_mul_of_toReal_le hCb0.le hbT.measure_lt_top.ne
        hb₀.measure_lt_top.ne hreal
      have : ENNReal.ofReal δ * volume (mongeAmpereSection Ω u x T) ≤ volume (S₀ \ A) := by
        calc ENNReal.ofReal δ * volume (mongeAmpereSection Ω u x T)
            ≤ ENNReal.ofReal δ * (ENNReal.ofReal Cb * volume S₀) := by gcongr
          _ = ENNReal.ofReal (Cb * δ) * volume S₀ := by
              rw [ENNReal.ofReal_mul hCb0.le]; ring
          _ ≤ volume (S₀ \ A) := hbase
      rw [hdensedef, heq] at hlt
      exact absurd this (not_le.2 hlt)
    -- small heights are dense (`A` open)
    obtain ⟨t₁, ht₁, ht₁A⟩ := exists_section_subset_of_mem_nhds h28 h46 h338 hd hlam
      hlamΛ hΩo hΩc hu hu2 hdet hxΩ (t := M * h) (by positivity) (hcpt x hxS _ le_rfl).1
      (hcpt x hxS _ le_rfl).2 (hAo.mem_nhds hxA)
    have hsmall : ∀ t, 0 < t → t ≤ t₁ → dense t := by
      intro t ht htt
      have h0 : mongeAmpereSection Ω u x t ∩ (S₀ \ A) = ∅ := by
        refine eq_empty_of_forall_notMem fun y hy => hy.2.2 ?_
        exact ht₁A (mongeAmpereSection_mono htt hy.1)
      simp only [hdensedef, h0, measure_empty]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 hδ).ne' ((isOpen_mongeAmpereSection hΩo huc x
        t).measure_pos volume ⟨x, mem_mongeAmpereSection_self hxΩ ht⟩).ne'
    have hfin : volume (mongeAmpereSection Ω u x T) ≠ ∞ :=
      (hcpt x hxS T hθM).1.measure_lt_top.ne
    exact exists_stopping_height hΩo hu huc hxΩ hPm ht₁ hT0 hfin hsmall hTnd
      (fun t ht htT hlt => hdense x hxA t ht htT hlt)
  choose! s hs0 hsT hsm using hstop
  -- Vitali selection among the stopping sections
  have hK₀s : ∀ x ∈ A, K₀ * s x ≤ M * h := fun x hx => by
    have := hsT x hx
    rw [hMdef]
    calc K₀ * s x ≤ K * (θ * h) := mul_le_mul hK₀K this (hs0 x hx).le hK0.le
      _ = K * θ * h := by ring
  obtain ⟨v, hvA, hvc, hdisj, hcov⟩ := hvit A s (θ * h) (fun x hx => (hAS hx).1) hs0 hsT
    (fun x hx => (hcpt x (hAS hx) _ (hK₀s x hx)).1)
    (fun x hx => (hcpt x (hAS hx) _ (hK₀s x hx)).2)
  have hcover : A ⊆ ⋃ y ∈ v, mongeAmpereSection Ω u y (K * s y) := fun x hx => by
    obtain ⟨y, hy, hsub⟩ := hcov x hx
    exact mem_biUnion hy (hsub (mem_mongeAmpereSection_self (hAS hx).1 (hs0 x hx)))
  -- doubling of the selected sections
  have hdoub : ∀ y ∈ A, volume (mongeAmpereSection Ω u y (K * s y)) ≤
      ENNReal.ofReal Cd * volume (mongeAmpereSection Ω u y (s y)) := by
    intro y hy
    have hyS := hAS hy
    have hKs : K * s y ≤ M * h := by
      rw [hMdef]; have := hsT y hy
      calc K * s y ≤ K * (θ * h) := by gcongr
        _ = K * θ * h := by ring
    have hsM : s y ≤ M * h := (hsT y hy).trans hθM
    obtain ⟨hb1, hcl1⟩ := hcpt y hyS _ hKs
    obtain ⟨hb2, hcl2⟩ := hcpt y hyS _ hsM
    have hup := (hvol Ω u y (K * s y) hΩo hΩc hu hu2 hdet hyS.1 (by nlinarith [hs0 y hy])
      hb1 hcl1).2
    have hlo := (hvol Ω u y (s y) hΩo hΩc hu hu2 hdet hyS.1 (hs0 y hy) hb2 hcl2).1
    refine le_ofReal_mul_of_toReal_le hCd0.le hb1.measure_lt_top.ne hb2.measure_lt_top.ne ?_
    calc (volume (mongeAmpereSection Ω u y (K * s y))).toReal ≤ C * (K * s y) ^ p := hup
      _ = C * K ^ p / c * (c * s y ^ p) := by
          rw [Real.mul_rpow hK0.le (hs0 y hy).le]; field_simp
      _ ≤ Cd * (volume (mongeAmpereSection Ω u y (s y))).toReal := by rw [hCd]; gcongr
  have hmain : ENNReal.ofReal δ * volume A ≤ ENNReal.ofReal Cd * volume (B \ A) := by
    calc ENNReal.ofReal δ * volume A
        ≤ ENNReal.ofReal δ * ∑' y : v, volume (mongeAmpereSection Ω u y (K * s y)) := by
          gcongr
          exact (measure_mono hcover).trans (measure_biUnion_le volume hvc _)
      _ ≤ ENNReal.ofReal δ *
            ∑' y : v, ENNReal.ofReal Cd * volume (mongeAmpereSection Ω u y (s y)) := by
          gcongr with y
          exact hdoub _ (hvA y.prop)
      _ = ENNReal.ofReal Cd *
            ∑' y : v, ENNReal.ofReal δ * volume (mongeAmpereSection Ω u y (s y)) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, mul_left_comm]
      _ ≤ ENNReal.ofReal Cd * ∑' y : v, volume (mongeAmpereSection Ω u y (s y) ∩ (B \ A)) := by
          gcongr with y
          exact hsm _ (hvA y.prop)
      _ = ENNReal.ofReal Cd * volume (⋃ y ∈ v, mongeAmpereSection Ω u y (s y) ∩ (B \ A)) := by
          rw [measure_biUnion hvc (hdisj.mono fun y => inter_subset_left) fun y _ =>
            (isOpen_mongeAmpereSection hΩo huc y (s y)).measurableSet.inter
              (hBm.diff hAo.measurableSet)]
      _ ≤ ENNReal.ofReal Cd * volume (B \ A) := by
          gcongr
          exact iUnion₂_subset fun y _ => inter_subset_right
  refine ⟨hmain, fun hAB => ?_⟩
  have hfrac : ENNReal.ofReal (δ / Cd) * volume A ≤ volume (B \ A) := by
    have hinv : 0 ≤ Cd⁻¹ := inv_nonneg.2 hCd0.le
    calc ENNReal.ofReal (δ / Cd) * volume A
        = ENNReal.ofReal Cd⁻¹ * (ENNReal.ofReal δ * volume A) := by
          rw [div_eq_inv_mul, ENNReal.ofReal_mul hinv, mul_assoc]
      _ ≤ ENNReal.ofReal Cd⁻¹ * (ENNReal.ofReal Cd * volume (B \ A)) := by gcongr
      _ = volume (B \ A) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hinv, inv_mul_cancel₀ hCd0.ne',
            ENNReal.ofReal_one, one_mul]
  calc (1 + ENNReal.ofReal (δ / Cd)) * volume A
      = volume A + ENNReal.ofReal (δ / Cd) * volume A := by rw [add_mul, one_mul]
    _ ≤ volume A + volume (B \ A) := by gcongr
    _ = volume B := by
        rw [measure_add_sdiff hAo.measurableSet.nullMeasurableSet, union_eq_right.2 hAB]

end MongeAmpere.SectionGeometry

end
