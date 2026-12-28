/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Section.InclusionOfSections

/-!
# Overlapping sections: [Le] Lemma 2.14(i) without extra hypotheses

`Engulfs.subset_of_inter` ([Le] Lemma 2.14(i)) takes the compact containment of `S(z, 4θh₁)`
(`z ∈ S(x₁, h₁) ∩ S(x₂, h₂)`) as hypotheses `hbz`, `hclz`. Here they are discharged by the inclusion
property (`exists_closure_section_subset` with `r = 1/2`). All results are conditional on
`exists_abs_pow_le_volume_subdifferentialImage` (`h28`), `exists_volume_section_bounds` (`h46`) and
`exists_section_half_subset_homothety_image` (`h338`), verbatim; constants depend only on `d, λ, Λ`.

* `exists_section_compact_of_mem`: universal `σ ∈ (0, 1)`; for `M > 0` and `K = max 2 (M/σ)`:
  `z ∈ S(x, h)` and `S(x, K h)` bounded with closure in `Ω` give `S(z, M h)` bounded with closure in
  `Ω` (with `M = 4θ` this discharges `hbz`, `hclz`);
* `exists_subset_of_inter` ([Le] Lemma 2.14(i)): universal `θ > 2`, `K₀ ≥ 2` with `Engulfs Ω u θ`
  and: `z ∈ S(x₁, h₁) ∩ S(x₂, h₂)`, `h₂ ≤ 2h₁`, `S(xᵢ, K₀hᵢ)` bounded with closure in `Ω` ⇒
  `S(x₂, h₂) ⊆ S(x₁, 2θ²h₁)`. `K₀ = max 2 (4θ/σ)`; [Le] states the lemma with `K₀ = 40`, which its
  proof does not justify (see `Section/Engulfing.lean`); `K₀` here is universal but not explicit;
* `exists_subset_of_mem`: universal `θ > 2`, `K₁ ≥ 2` with `S(x, h) ⊆ S(x₀, 2θ²h)` for
  `x ∈ S(x₀, h)` when `S(x₀, K₁h)` is bounded with closure in `Ω`.
-/

public section

open Set Metric MeasureTheory

namespace MongeAmpere.SectionGeometry

open MongeAmpere.Compat

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Compact containment of sections centred in a section**, conditional on
`exists_abs_pow_le_volume_subdifferentialImage`
(`h28`), `exists_volume_section_bounds` (`h46`), `exists_section_half_subset_homothety_image`
(`h338`), verbatim: there is
`σ ∈ (0, 1)`, depending only on `d, λ, Λ`, such that for every `M > 0`, with `K = max 2 (M/σ)`:
if `S(x, K h)` is bounded with closure in `Ω` and `z ∈ S(x, h)`, then `S(z, M h)` is bounded
with closure in `S(x, K h) ⊆ Ω`. -/
theorem exists_section_compact_of_mem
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
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ ∀ M : ℝ, 0 < M →
      ∀ (Ω : Set E) (u : E → ℝ) (x : E) (h : ℝ),
        IsOpen Ω → Convex ℝ Ω → ConvexOn ℝ Ω u → ContDiffOn ℝ 2 u Ω →
        (∀ y ∈ Ω, lam ≤ (hessianMatrix u y).det ∧ (hessianMatrix u y).det ≤ Λ) →
        x ∈ Ω → 0 < h → Bornology.IsBounded (mongeAmpereSection Ω u x (max 2 (M / σ) * h)) →
        closure (mongeAmpereSection Ω u x (max 2 (M / σ) * h)) ⊆ Ω →
        ∀ z ∈ mongeAmpereSection Ω u x h,
          Bornology.IsBounded (mongeAmpereSection Ω u z (M * h)) ∧
            closure (mongeAmpereSection Ω u z (M * h)) ⊆
              mongeAmpereSection Ω u x (max 2 (M / σ) * h) := by
  obtain ⟨σ', hσ', hincl⟩ := exists_closure_section_subset h28 h46 h338 hd hlam hlamΛ
    (r := 1 / 2) (by norm_num) (by norm_num)
  -- shrinking `σ'` keeps the conclusion; `σ < 1` is convenient for the users
  set σ := min σ' (1 / 2) with hσdef
  have hσ : 0 < σ := lt_min hσ' (by norm_num)
  refine ⟨σ, hσ, (min_le_right _ _).trans_lt (by norm_num),
    fun M hM Ω u x h hΩo hΩc hu hu2 hdet hx hh hSb hScl z hz => ?_⟩
  set K := max 2 (M / σ) with hK
  have hK2 : 2 ≤ K := le_max_left _ _
  have hKM : M ≤ σ * K := by
    have := le_max_right 2 (M / σ)
    rw [← hK, div_le_iff₀ hσ] at this
    linarith
  have hKh : 0 < K * h := by positivity
  have hz' : z ∈ mongeAmpereSection Ω u x (1 / 2 * (K * h)) :=
    mongeAmpereSection_mono (by nlinarith) hz
  obtain ⟨hb, hcl⟩ := hincl Ω u x (K * h) hΩo hΩc hu hu2 hdet hx hKh hSb hScl z hz'
  have hle : mongeAmpereSection Ω u z (M * h) ⊆ mongeAmpereSection Ω u z (σ' * (K * h)) :=
    mongeAmpereSection_mono (by nlinarith [min_le_left σ' (1 / 2)])
  exact ⟨hb.subset hle, (closure_mono hle).trans hcl⟩

/-- **[Le] Lemma 2.14(i)** without extra hypotheses, conditional on
`exists_abs_pow_le_volume_subdifferentialImage` (`h28`),
`exists_volume_section_bounds` (`h46`), `exists_section_half_subset_homothety_image` (`h338`),
verbatim: there are `θ > 2` and
`K₀ ≥ 2`, depending only on `d, λ, Λ`, such that `Engulfs Ω u θ` and: if
`z ∈ S(x₁, h₁) ∩ S(x₂, h₂)`, `h₂ ≤ 2h₁`, and `S(x₁, K₀h₁)`, `S(x₂, K₀h₂)` are bounded with
closure in `Ω`, then `S(x₂, h₂) ⊆ S(x₁, 2θ²h₁)`. -/
theorem exists_subset_of_inter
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
    ∃ θ K₀ : ℝ, 2 < θ ∧ 2 ≤ K₀ ∧
      ∀ (Ω : Set E) (u : E → ℝ),
        IsOpen Ω → Convex ℝ Ω → ConvexOn ℝ Ω u → ContDiffOn ℝ 2 u Ω →
        (∀ y ∈ Ω, lam ≤ (hessianMatrix u y).det ∧ (hessianMatrix u y).det ≤ Λ) →
        Engulfs Ω u θ ∧
        ∀ (x₁ x₂ z : E) (h₁ h₂ : ℝ), x₁ ∈ Ω → x₂ ∈ Ω → 0 < h₁ → 0 < h₂ → h₂ ≤ 2 * h₁ →
          Bornology.IsBounded (mongeAmpereSection Ω u x₁ (K₀ * h₁)) →
          closure (mongeAmpereSection Ω u x₁ (K₀ * h₁)) ⊆ Ω →
          Bornology.IsBounded (mongeAmpereSection Ω u x₂ (K₀ * h₂)) →
          closure (mongeAmpereSection Ω u x₂ (K₀ * h₂)) ⊆ Ω →
          z ∈ mongeAmpereSection Ω u x₁ h₁ → z ∈ mongeAmpereSection Ω u x₂ h₂ →
          mongeAmpereSection Ω u x₂ h₂ ⊆ mongeAmpereSection Ω u x₁ (2 * θ ^ 2 * h₁) := by
  obtain ⟨θ, hθ, hE⟩ := exists_engulfing h28 h46 hd hlam hlamΛ
  obtain ⟨σ, hσ, -, hcomp⟩ := exists_section_compact_of_mem h28 h46 h338 hd hlam hlamΛ
  have hM : 0 < 4 * θ := by linarith
  refine ⟨θ, max 2 (4 * θ / σ), hθ, le_max_left _ _, fun Ω u hΩo hΩc hu hu2 hdet =>
    ⟨hE Ω u hΩo hΩc hu hu2 hdet, fun x₁ x₂ z h₁ h₂ hx₁ hx₂ hh₁ hh₂ h21 hb₁ hcl₁ hb₂ hcl₂ hz₁ hz₂ =>
      ?_⟩⟩
  set K₀ := max 2 (4 * θ / σ) with hK₀
  have hK₀2 : 2 ≤ K₀ := le_max_left _ _
  have hle₁ : mongeAmpereSection Ω u x₁ (2 * h₁) ⊆ mongeAmpereSection Ω u x₁ (K₀ * h₁) :=
    mongeAmpereSection_mono (by nlinarith)
  have hle₂ : mongeAmpereSection Ω u x₂ (2 * h₂) ⊆ mongeAmpereSection Ω u x₂ (K₀ * h₂) :=
    mongeAmpereSection_mono (by nlinarith)
  obtain ⟨hbz, hclz⟩ :=
    hcomp (4 * θ) hM Ω u x₁ h₁ hΩo hΩc hu hu2 hdet hx₁ hh₁ hb₁ hcl₁ z hz₁
  have hrw : 2 * (2 * θ * h₁) = 4 * θ * h₁ := by ring
  exact (hE Ω u hΩo hΩc hu hu2 hdet).subset_of_inter (by linarith) hx₁ hx₂ hh₁ hh₂ h21
    (hb₁.subset hle₁) ((closure_mono hle₁).trans hcl₁) (hb₂.subset hle₂)
    ((closure_mono hle₂).trans hcl₂) (hrw ▸ hbz)
    (hrw ▸ hclz.trans (mongeAmpereSection_subset _ _ _ _)) hz₁ hz₂

/-- **Sections centred in a section**, conditional on
`exists_abs_pow_le_volume_subdifferentialImage` (`h28`),
`exists_volume_section_bounds` (`h46`), `exists_section_half_subset_homothety_image` (`h338`),
verbatim: there are `θ > 2` and
`K₁ ≥ 2`, depending only on `d, λ, Λ`, such that `x ∈ S(x₀, h)` and `S(x₀, K₁h)` bounded with
closure in `Ω` give `S(x, h) ⊆ S(x₀, 2θ²h)`. -/
theorem exists_subset_of_mem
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
    ∃ θ K₁ : ℝ, 2 < θ ∧ 2 ≤ K₁ ∧
      ∀ (Ω : Set E) (u : E → ℝ),
        IsOpen Ω → Convex ℝ Ω → ConvexOn ℝ Ω u → ContDiffOn ℝ 2 u Ω →
        (∀ y ∈ Ω, lam ≤ (hessianMatrix u y).det ∧ (hessianMatrix u y).det ≤ Λ) →
        ∀ (x₀ x : E) (h : ℝ), x₀ ∈ Ω → 0 < h →
          Bornology.IsBounded (mongeAmpereSection Ω u x₀ (K₁ * h)) →
          closure (mongeAmpereSection Ω u x₀ (K₁ * h)) ⊆ Ω →
          x ∈ mongeAmpereSection Ω u x₀ h →
          mongeAmpereSection Ω u x h ⊆ mongeAmpereSection Ω u x₀ (2 * θ ^ 2 * h) := by
  obtain ⟨θ, K₀, hθ, hK₀, h214⟩ := exists_subset_of_inter h28 h46 h338 hd hlam hlamΛ
  obtain ⟨σ, hσ, -, hcomp⟩ := exists_section_compact_of_mem h28 h46 h338 hd hlam hlamΛ
  have hK₀0 : 0 < K₀ := by linarith
  refine ⟨θ, max K₀ (max 2 (K₀ / σ)), hθ, hK₀.trans (le_max_left _ _),
    fun Ω u hΩo hΩc hu hu2 hdet x₀ x h hx₀ hh hb hcl hx => ?_⟩
  set K₁ := max K₀ (max 2 (K₀ / σ)) with hK₁
  have hleK : mongeAmpereSection Ω u x₀ (max 2 (K₀ / σ) * h) ⊆
      mongeAmpereSection Ω u x₀ (K₁ * h) :=
    mongeAmpereSection_mono (mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le)
  have hle0 : mongeAmpereSection Ω u x₀ (K₀ * h) ⊆ mongeAmpereSection Ω u x₀ (K₁ * h) :=
    mongeAmpereSection_mono (mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le)
  obtain ⟨hbx, hclx⟩ := hcomp K₀ hK₀0 Ω u x₀ h hΩo hΩc hu hu2 hdet hx₀ hh (hb.subset hleK)
    ((closure_mono hleK).trans hcl) x hx
  exact (h214 Ω u hΩo hΩc hu hu2 hdet).2 x₀ x x h h hx₀ hx.1 hh hh (by linarith)
    (hb.subset hle0) ((closure_mono hle0).trans hcl) hbx
    (hclx.trans (mongeAmpereSection_subset _ _ _ _)) hx (mem_mongeAmpereSection_self hx.1 hh)

end MongeAmpere.SectionGeometry

end
