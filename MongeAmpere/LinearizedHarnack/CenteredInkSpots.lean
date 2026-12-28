/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Section.SectionCoverings
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Facts for the power decay

Facts F1–F3, F6 of the shrinking-sections route for [Le] (N. Q. Le, arXiv:1603.04763) Thm 5.3: the
decay is proved with sections **centred in** the bad set and allowed to stick out of the reference
section, so no fraction property `|S(x, t) ∩ S₀| ≥ c |S(x, t)|` is needed (this avoids the gap in
the proof of [Le] Lemma 2.16, pp. 9–10).

* `homothety_image_subset_mongeAmpereSection`, `ofReal_pow_mul_volume_le` (F1, no premises):
  `x + λ(S(x, s) - x) ⊆ S(x, λs)`, hence `λ^d |S(x, s)| ≤ |S(x, λs)|` for `0 < λ ≤ 1`;
* `ofReal_one_sub_mul_lt_volume_inter` (no premises): `|S \ P| < δ|S|` gives
  `(1 - δ)|S| < |S ∩ P|`;
* `exists_centered_ink_spots` (premises `h28`, `h46`, `h338`, verbatim; F2, F3, F6): a growing
  ink-spots lemma for **full** centred sections. There are `θ > 2`, `K̄ ≥ 2`, `C_d > 0` with
  `Engulfs Ω u θ` and: if `S(x₀, K̄t₀) ⋐ Ω`, then every `S(x, t)`, `x ∈ S(x₀, t₀)`, `t ≤ 4θt₀`, is
  bounded with closure in `S(x₀, K̄t₀)`; and for `E ⊆ S(x₀, t₀)` open, `F` measurable, `0 < δ ≤ 1`:
  if no `S(x, θt₀)`, `x ∈ E`, is `δ`-dense in `E` (`|S(x, θt₀) \ E| < δ |S(x, θt₀)|` fails) and
  every `δ`-dense `S(x, t)`, `x ∈ E`, `0 < t ≤ θt₀`, lies in `F`, then `δ |E| ≤ C_d |F \ E|`, and
  `(1 + δ/C_d)|E| ≤ |F|` if `E ⊆ F`. The proof is that of `SectionGeometry.exists_growing_ink_spots`
  with `S₀ = univ` (stopping heights `SectionGeometry.exists_stopping_height`, which uses the
  right-continuity F2; small sections lie in the open `E`, F3; Vitali and the volume doubling, F6).
-/

public section

open Set Metric MeasureTheory Filter Topology
open scoped ENNReal

namespace MongeAmpere.LinearizedHarnack

open MongeAmpere.Compat MongeAmpere.SectionGeometry

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **F1**: `x + λ(S(x, s) - x) ⊆ S(x, λs)` for `0 < λ ≤ 1` (`u` convex, `Ω` convex). -/
theorem homothety_image_subset_mongeAmpereSection {Ω : Set E} {u : E → ℝ} (hΩc : Convex ℝ Ω)
    (hu : ConvexOn ℝ Ω u) {x : E} (hx : x ∈ Ω) {l s : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) :
    AffineMap.homothety x l '' mongeAmpereSection Ω u x s ⊆ mongeAmpereSection Ω u x (l * s) := by
  rintro _ ⟨y, ⟨hyΩ, hy⟩, rfl⟩
  have hz : AffineMap.homothety x l y = (1 - l) • x + l • y := by
    rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]; module
  rw [hz]
  have hmem : (1 - l) • x + l • y ∈ Ω := hΩc hx hyΩ (by linarith) hl0.le (by ring)
  refine ⟨hmem, ?_⟩
  have hconv := hu.2 hx hyΩ (show (0 : ℝ) ≤ 1 - l by linarith) hl0.le (by ring)
  simp only [smul_eq_mul] at hconv
  have hlin : fderiv ℝ u x ((1 - l) • x + l • y - x) = l * fderiv ℝ u x (y - x) := by
    rw [show (1 - l) • x + l • y - x = l • (y - x) by module, map_smul, smul_eq_mul]
  rw [hlin]
  have := mul_lt_mul_of_pos_left hy hl0
  nlinarith

/-- **F1 (volume form)**: `λ^d |S(x, s)| ≤ |S(x, λs)|` for `0 < λ ≤ 1`. -/
theorem ofReal_pow_mul_volume_le {Ω : Set E} {u : E → ℝ} (hΩc : Convex ℝ Ω)
    (hu : ConvexOn ℝ Ω u) {x : E} (hx : x ∈ Ω) {l s : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) :
    ENNReal.ofReal (l ^ d) * volume (mongeAmpereSection Ω u x s) ≤
      volume (mongeAmpereSection Ω u x (l * s)) := by
  have h := Measure.addHaar_image_homothety (μ := volume) x l (mongeAmpereSection Ω u x s)
  rw [finrank_euclideanSpace_fin, abs_of_nonneg (pow_nonneg hl0.le d)] at h
  rw [← h]
  exact measure_mono (homothety_image_subset_mongeAmpereSection hΩc hu hx hl0 hl1)

/-- `|S \ P| < δ |S|` with `δ ≤ 1` gives `(1 - δ) |S| < |S ∩ P|` (`|S| < ∞`, `P` measurable). -/
theorem ofReal_one_sub_mul_lt_volume_inter {S P : Set E} (hP : MeasurableSet P)
    (hS : volume S ≠ ∞) {δ : ℝ} (hδ1 : δ ≤ 1)
    (h : volume (S \ P) < ENNReal.ofReal δ * volume S) :
    ENNReal.ofReal (1 - δ) * volume S < volume (S ∩ P) := by
  have hsum := measure_inter_add_sdiff (μ := volume) S hP
  have h1 : volume (S ∩ P) ≠ ∞ := ne_top_of_le_ne_top hS (measure_mono inter_subset_left)
  have h2 : volume (S \ P) ≠ ∞ := ne_top_of_le_ne_top hS (measure_mono sdiff_subset)
  have hδ0 : 0 ≤ δ := by
    by_contra hneg
    rw [ENNReal.ofReal_of_nonpos (not_le.1 hneg).le, zero_mul] at h
    exact absurd h (not_lt.2 (zero_le))
  have hr : (volume (S \ P)).toReal < δ * (volume S).toReal := by
    have := (ENNReal.toReal_lt_toReal h2 (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS)).2 h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ0] at this
  have hsumr : (volume (S ∩ P)).toReal + (volume (S \ P)).toReal = (volume S).toReal := by
    rw [← ENNReal.toReal_add h1 h2, hsum]
  rw [← ENNReal.ofReal_toReal h1, ← ENNReal.ofReal_toReal hS, ← ENNReal.ofReal_mul (by linarith)]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by
    have := ENNReal.toReal_nonneg (a := volume S); nlinarith)).2 (by nlinarith)

set_option linter.unusedVariables false in
/-- **Growing ink spots for full centred sections** (F2, F3, F6), conditional on
`exists_abs_pow_le_volume_subdifferentialImage` (`h28`), `exists_volume_section_bounds` (`h46`),
`exists_section_half_subset_homothety_image` (`h338`), verbatim;
see the module docstring. -/
theorem exists_centered_ink_spots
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
    ∃ θ Kb Cd : ℝ, 2 < θ ∧ 2 ≤ Kb ∧ 0 < Cd ∧
      ∀ (Ω : Set E) (u : E → ℝ),
        IsOpen Ω → Convex ℝ Ω → ConvexOn ℝ Ω u → ContDiffOn ℝ 2 u Ω →
        (∀ y ∈ Ω, lam ≤ (hessianMatrix u y).det ∧ (hessianMatrix u y).det ≤ Λ) →
        Engulfs Ω u θ ∧
        ∀ (x₀ : E) (t₀ : ℝ), x₀ ∈ Ω → 0 < t₀ →
          Bornology.IsBounded (mongeAmpereSection Ω u x₀ (Kb * t₀)) →
          closure (mongeAmpereSection Ω u x₀ (Kb * t₀)) ⊆ Ω →
          (∀ x ∈ mongeAmpereSection Ω u x₀ t₀, ∀ t : ℝ, t ≤ 4 * θ * t₀ →
            Bornology.IsBounded (mongeAmpereSection Ω u x t) ∧
              closure (mongeAmpereSection Ω u x t) ⊆ mongeAmpereSection Ω u x₀ (Kb * t₀)) ∧
          ∀ (δ : ℝ) (A B : Set E), 0 < δ → δ ≤ 1 → IsOpen A →
            A ⊆ mongeAmpereSection Ω u x₀ t₀ → MeasurableSet B →
            (∀ x ∈ A, ¬ volume (mongeAmpereSection Ω u x (θ * t₀) \ A) <
              ENNReal.ofReal δ * volume (mongeAmpereSection Ω u x (θ * t₀))) →
            (∀ x ∈ A, ∀ t : ℝ, 0 < t → t ≤ θ * t₀ →
              volume (mongeAmpereSection Ω u x t \ A) <
                ENNReal.ofReal δ * volume (mongeAmpereSection Ω u x t) →
              mongeAmpereSection Ω u x t ⊆ B) →
            ENNReal.ofReal δ * volume A ≤ ENNReal.ofReal Cd * volume (B \ A) ∧
              (A ⊆ B → (1 + ENNReal.ofReal (δ / Cd)) * volume A ≤ volume B) := by
  obtain ⟨θ, K₀, K, hθ, hK₀, hK₀K, h2θK, hV⟩ := exists_vitali_covering h28 h46 h338 hd hlam hlamΛ
  obtain ⟨σ, hσ, -, hcomp⟩ := exists_section_compact_of_mem h28 h46 h338 hd hlam hlamΛ
  obtain ⟨c, C, hc, hC, hvol⟩ := h46 (d := d) hlam hlamΛ
  obtain ⟨hθ0, hK1, hK0⟩ : 0 < θ ∧ 1 ≤ K ∧ 0 < K := ⟨by linarith, by linarith, by linarith⟩
  set p : ℝ := (d : ℝ) / 2 with hp
  set M : ℝ := K * θ with hMdef
  have hM : 0 < M := by positivity
  have h4θM : 4 * θ ≤ M := by rw [hMdef]; nlinarith
  have hθM : θ ≤ M := by linarith
  set Cd : ℝ := C * K ^ p / c with hCd
  have hCd0 : 0 < Cd := by positivity
  refine ⟨θ, max 2 (M / σ), Cd, hθ, le_max_left _ _, hCd0,
    fun Ω u hΩo hΩc hu hu2 hdet => ?_⟩
  obtain ⟨hE, hvit⟩ := hV Ω u hΩo hΩc hu hu2 hdet
  refine ⟨hE, fun x₀ h hx₀ hh hb hcl => ?_⟩
  set Kh := max 2 (M / σ) with hKh
  have huc : ContinuousOn u Ω := hu2.continuousOn
  set S₀ := mongeAmpereSection Ω u x₀ h with hS₀
  have hcpt : ∀ x ∈ S₀, ∀ t, t ≤ M * h →
      Bornology.IsBounded (mongeAmpereSection Ω u x t) ∧
        closure (mongeAmpereSection Ω u x t) ⊆ mongeAmpereSection Ω u x₀ (Kh * h) := by
    intro x hx t ht
    obtain ⟨hbx, hclx⟩ := hcomp M hM Ω u x₀ h hΩo hΩc hu hu2 hdet hx₀ hh hb hcl x hx
    have hle : mongeAmpereSection Ω u x t ⊆ mongeAmpereSection Ω u x (M * h) :=
      mongeAmpereSection_mono ht
    exact ⟨hbx.subset hle, (closure_mono hle).trans hclx⟩
  have hcptΩ : ∀ x ∈ S₀, ∀ t, t ≤ M * h →
      Bornology.IsBounded (mongeAmpereSection Ω u x t) ∧
        closure (mongeAmpereSection Ω u x t) ⊆ Ω := fun x hx t ht =>
    ⟨(hcpt x hx t ht).1, (hcpt x hx t ht).2.trans (mongeAmpereSection_subset _ _ _ _)⟩
  refine ⟨fun x hx t ht => hcpt x hx t (ht.trans (by nlinarith)),
    fun δ A B hδ hδ1 hAo hAS hBm hTnd hdense => ?_⟩
  -- the stopping height at each `x ∈ A`
  have hstop : ∀ x ∈ A, ∃ s, 0 < s ∧ s ≤ θ * h ∧
      ENNReal.ofReal δ * volume (mongeAmpereSection Ω u x s) ≤
        volume (mongeAmpereSection Ω u x s ∩ (B \ A)) := by
    intro x hxA
    have hxS : x ∈ S₀ := hAS hxA
    have hxΩ : x ∈ Ω := hxS.1
    have hT0 : 0 < θ * h := by positivity
    have hThM : θ * h ≤ M * h := by nlinarith
    have hPm : MeasurableSet (univ \ A) := MeasurableSet.univ.diff hAo.measurableSet
    obtain ⟨t₁, ht₁, ht₁A⟩ := exists_section_subset_of_mem_nhds h28 h46 h338 hd hlam
      hlamΛ hΩo hΩc hu hu2 hdet hxΩ (t := M * h) (by positivity) (hcptΩ x hxS _ le_rfl).1
      (hcptΩ x hxS _ le_rfl).2 (hAo.mem_nhds hxA)
    have hsmall : ∀ t, 0 < t → t ≤ t₁ → volume (mongeAmpereSection Ω u x t ∩ (univ \ A)) <
        ENNReal.ofReal δ * volume (mongeAmpereSection Ω u x t) := by
      intro t ht htt
      have h0 : mongeAmpereSection Ω u x t ∩ (univ \ A) = ∅ := by
        refine eq_empty_of_forall_notMem fun y hy => hy.2.2 ?_
        exact ht₁A (mongeAmpereSection_mono htt hy.1)
      simp only [h0, measure_empty]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 hδ).ne' ((isOpen_mongeAmpereSection hΩo huc x
        t).measure_pos volume ⟨x, mem_mongeAmpereSection_self hxΩ ht⟩).ne'
    have hfin : volume (mongeAmpereSection Ω u x (θ * h)) ≠ ∞ :=
      (hcptΩ x hxS _ hThM).1.measure_lt_top.ne
    have hTnd' : ¬ volume (mongeAmpereSection Ω u x (θ * h) ∩ (univ \ A)) <
        ENNReal.ofReal δ * volume (mongeAmpereSection Ω u x (θ * h)) := by
      rw [← inter_sdiff_assoc, inter_univ]; exact hTnd x hxA
    have h := exists_stopping_height hΩo hu huc hxΩ hPm ht₁ hT0 hfin hsmall hTnd'
      (B := B) (fun t ht htT hlt => by
        rw [inter_univ]
        refine hdense x hxA t ht htT ?_
        rwa [inter_univ] at hlt)
    exact h
  choose! s hs0 hsT hsm using hstop
  -- Vitali selection among the stopping sections
  have hK₀s : ∀ x ∈ A, K₀ * s x ≤ M * h := fun x hx => by
    have := hsT x hx
    rw [hMdef]
    calc K₀ * s x ≤ K * (θ * h) := mul_le_mul hK₀K this (hs0 x hx).le hK0.le
      _ = K * θ * h := by ring
  obtain ⟨v, hvA, hvc, hdisj, hcov⟩ := hvit A s (θ * h) (fun x hx => (hAS hx).1) hs0 hsT
    (fun x hx => (hcptΩ x (hAS hx) _ (hK₀s x hx)).1)
    (fun x hx => (hcptΩ x (hAS hx) _ (hK₀s x hx)).2)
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
    have hsM : s y ≤ M * h := (hsT y hy).trans (by nlinarith)
    obtain ⟨hb1, hcl1⟩ := hcptΩ y hyS _ hKs
    obtain ⟨hb2, hcl2⟩ := hcptΩ y hyS _ hsM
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

end MongeAmpere.LinearizedHarnack

end
