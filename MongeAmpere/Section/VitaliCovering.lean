/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Section.SectionInclusion
public import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Vitali covering by sections

The Vitali covering lemma ([Le] Lemma 2.15) and [Le] Lemma 2.14(ii). Standing setting: `Ω` open
convex, `u` convex and `C²` on `Ω`, `λ ≤ det D²u ≤ Λ`; `S(y, t) = mongeAmpereSection Ω u y t`.
"`S ⋐ Ω`" is spelled "`S` bounded with `closure S ⊆ Ω`".

* `exists_disjoint_subfamily_sections` (no premises): the Vitali selection for a family of
  sections `S(c a, r a)`, `a ∈ t`, with bounded heights, given an enlargement property of
  overlapping sections (the form of [Le] Lemma 2.14(i)); from Mathlib's
  `Vitali.exists_disjoint_subfamily_covering_enlargement` with `τ = 2`;
* `exists_vitali_covering` ([Le] Lemma 2.15(i)), conditional on
  `exists_abs_pow_le_volume_subdifferentialImage` (`h28`), `exists_volume_section_bounds` (`h46`),
  `exists_section_half_subset_homothety_image` (`h338`), verbatim: universal `θ > 2`, `K₀ ≥ 2`,
  `K ≥ max K₀ (2θ²)` with `Engulfs Ω u θ` and: a family of sections `S(c a, r a)` with
  `S(c a, K₀ r a) ⋐ Ω` and bounded heights has a countable disjoint subfamily whose `K`-dilates
  contain every member of the family;
* `exists_finite_vitali_covering` ([Le] Lemma 2.15(ii)), same premises: for a compact `D ⊆ Ω` and
  sections `S(x, h x) ⋐ Ω`, `x ∈ D`, finitely many `S(xᵢ, h xᵢ)` cover `D` with `S(xᵢ, K⁻¹ h xᵢ)`
  pairwise disjoint;
* `exists_closure_enlarged_section_subset` ([Le] Lemma 2.14(ii)), same premises: for every `K' > 0`
  a universal `K̂ ≥ 2` with: `S(x, t) ⊆ S(y, h)` and `S(y, K̂ h) ⋐ Ω` give
  `S(x, K' t) ⋐ S(y, K̂ h)`;
* `ncard_mul_le_of_pairwiseDisjoint` (premise `h46`): a finite family of disjoint sections
  `S(xᵢ, t) ⋐ Ω` inside a set `A` has `m · c t^{d/2} ≤ |A|` (the count of [Le] §6).

**Deviations from [Le].** (1) Lemma 2.15(i): [Le] assumes `S(x, 4θ₀h(x)) ⋐ Ω` and derives
bounded heights from the volume estimate and the boundedness of `Ω`; here the compact
containment is `S(x, K₀h(x)) ⋐ Ω` with the universal `K₀` (see `Section/OverlappingSections.lean`:
[Le]'s proof of Lemma 2.14(i) needs more than `4θ₀`), and the heights are bounded by hypothesis (`Ω`
is not assumed bounded). (2) `K` is enlarged to `max K₀ (2θ²)` (any `K ≥ 2θ²` serves as [Le]'s `K`)
so that `K₀ K⁻¹ ≤ 1`: Lemma 2.15(ii) then holds with [Le]'s hypothesis `S(x, h(x)) ⋐ Ω`.
(3) Lemma 2.14(ii) is stated for every enlargement `K' > 0` (with `K' = K` it is [Le]'s); the
conclusion is the stronger compact containment.
-/

public section

open Set Metric MeasureTheory

namespace MongeAmpere.SectionGeometry

open MongeAmpere.Compat

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Vitali selection for sections** (no premises). Let `Ω` be open and `u` continuous on `Ω`,
and assume the enlargement property of overlapping sections with constants `K₀, K`: if
`z ∈ S(x₁, h₁) ∩ S(x₂, h₂)`, `h₂ ≤ 2h₁` and `S(xᵢ, K₀hᵢ) ⋐ Ω`, then `S(x₂, h₂) ⊆ S(x₁, K h₁)`.
Then every family of sections `S(c a, r a)`, `a ∈ t`, with `0 < r a ≤ H`, `c a ∈ Ω` and
`S(c a, K₀ r a) ⋐ Ω` has a countable pairwise disjoint subfamily `v ⊆ t` such that each member of
the family lies in `S(c b, K r b)` for some `b ∈ v`. -/
theorem exists_disjoint_subfamily_sections {ι : Type*} {Ω : Set E} {u : E → ℝ}
    (hΩo : IsOpen Ω) (huc : ContinuousOn u Ω) {K₀ K : ℝ}
    (hK : ∀ (x₁ x₂ z : E) (h₁ h₂ : ℝ), x₁ ∈ Ω → x₂ ∈ Ω → 0 < h₁ → 0 < h₂ → h₂ ≤ 2 * h₁ →
      Bornology.IsBounded (mongeAmpereSection Ω u x₁ (K₀ * h₁)) →
      closure (mongeAmpereSection Ω u x₁ (K₀ * h₁)) ⊆ Ω →
      Bornology.IsBounded (mongeAmpereSection Ω u x₂ (K₀ * h₂)) →
      closure (mongeAmpereSection Ω u x₂ (K₀ * h₂)) ⊆ Ω →
      z ∈ mongeAmpereSection Ω u x₁ h₁ → z ∈ mongeAmpereSection Ω u x₂ h₂ →
      mongeAmpereSection Ω u x₂ h₂ ⊆ mongeAmpereSection Ω u x₁ (K * h₁))
    (t : Set ι) (c : ι → E) (r : ι → ℝ) (H : ℝ) (hc : ∀ a ∈ t, c a ∈ Ω)
    (hr : ∀ a ∈ t, 0 < r a) (hrH : ∀ a ∈ t, r a ≤ H)
    (hb : ∀ a ∈ t, Bornology.IsBounded (mongeAmpereSection Ω u (c a) (K₀ * r a)))
    (hcl : ∀ a ∈ t, closure (mongeAmpereSection Ω u (c a) (K₀ * r a)) ⊆ Ω) :
    ∃ v ⊆ t, v.Countable ∧ v.PairwiseDisjoint (fun a => mongeAmpereSection Ω u (c a) (r a)) ∧
      ∀ a ∈ t, ∃ b ∈ v,
        mongeAmpereSection Ω u (c a) (r a) ⊆ mongeAmpereSection Ω u (c b) (K * r b) := by
  obtain ⟨v, hvt, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun a => mongeAmpereSection Ω u (c a) (r a)) t r 2 (by norm_num)
    (fun a ha => (hr a ha).le) H hrH
    (fun a ha => ⟨c a, mem_mongeAmpereSection_self (hc a ha) (hr a ha)⟩)
  refine ⟨v, hvt, hdisj.countable_of_isOpen
    (fun a _ => isOpen_mongeAmpereSection hΩo huc _ _)
    (fun a ha => ⟨c a, mem_mongeAmpereSection_self (hc a (hvt ha)) (hr a (hvt ha))⟩),
    hdisj, fun a ha => ?_⟩
  obtain ⟨b, hbv, ⟨z, hza, hzb⟩, hab⟩ := hcov a ha
  have hbt := hvt hbv
  exact ⟨b, hbv, hK (c b) (c a) z (r b) (r a) (hc b hbt) (hc a ha) (hr b hbt) (hr a ha) hab
    (hb b hbt) (hcl b hbt) (hb a ha) (hcl a ha) hzb hza⟩

/-- **Vitali covering lemma for sections** ([Le] Lemma 2.15(i)), conditional on
`exists_abs_pow_le_volume_subdifferentialImage` (`h28`), `exists_volume_section_bounds` (`h46`),
`exists_section_half_subset_homothety_image` (`h338`), verbatim:
there are `θ > 2`, `K₀ ≥ 2` and `K ≥ max K₀ (2θ²)`, depending only on `d, λ, Λ`, such that
`Engulfs Ω u θ` and: for every family of sections `S(x, r x)`, `x ∈ t ⊆ Ω`, with
`0 < r x ≤ H` and `S(x, K₀ r x) ⋐ Ω`, there is a countable subset `v ⊆ t` with the sections
`S(y, r y)`, `y ∈ v`, pairwise disjoint and every `S(x, r x)`, `x ∈ t`, contained in some
`S(y, K r y)`, `y ∈ v`. -/
theorem exists_vitali_covering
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
    ∃ θ K₀ K : ℝ, 2 < θ ∧ 2 ≤ K₀ ∧ K₀ ≤ K ∧ 2 * θ ^ 2 ≤ K ∧
      ∀ (Ω : Set E) (u : E → ℝ),
        IsOpen Ω → Convex ℝ Ω → ConvexOn ℝ Ω u → ContDiffOn ℝ 2 u Ω →
        (∀ y ∈ Ω, lam ≤ (hessianMatrix u y).det ∧ (hessianMatrix u y).det ≤ Λ) →
        Engulfs Ω u θ ∧
        ∀ (t : Set E) (r : E → ℝ) (H : ℝ), t ⊆ Ω → (∀ x ∈ t, 0 < r x) → (∀ x ∈ t, r x ≤ H) →
          (∀ x ∈ t, Bornology.IsBounded (mongeAmpereSection Ω u x (K₀ * r x))) →
          (∀ x ∈ t, closure (mongeAmpereSection Ω u x (K₀ * r x)) ⊆ Ω) →
          ∃ v ⊆ t, v.Countable ∧ v.PairwiseDisjoint (fun x => mongeAmpereSection Ω u x (r x)) ∧
            ∀ x ∈ t, ∃ y ∈ v,
              mongeAmpereSection Ω u x (r x) ⊆ mongeAmpereSection Ω u y (K * r y) := by
  obtain ⟨θ, K₀, hθ, hK₀, h214⟩ := exists_subset_of_inter h28 h46 h338 hd hlam hlamΛ
  refine ⟨θ, K₀, max K₀ (2 * θ ^ 2), hθ, hK₀, le_max_left _ _, le_max_right _ _,
    fun Ω u hΩo hΩc hu hu2 hdet => ?_⟩
  obtain ⟨hE, hov⟩ := h214 Ω u hΩo hΩc hu hu2 hdet
  refine ⟨hE, fun t r H htΩ hr hrH hb hcl => ?_⟩
  exact exists_disjoint_subfamily_sections hΩo hu2.continuousOn (K₀ := K₀)
    (K := max K₀ (2 * θ ^ 2))
    (fun x₁ x₂ z h₁ h₂ hx₁ hx₂ hh₁ hh₂ h21 hb₁ hcl₁ hb₂ hcl₂ hz₁ hz₂ =>
      (hov x₁ x₂ z h₁ h₂ hx₁ hx₂ hh₁ hh₂ h21 hb₁ hcl₁ hb₂ hcl₂ hz₁ hz₂).trans
        (mongeAmpereSection_mono (mul_le_mul_of_nonneg_right (le_max_right _ _) hh₁.le)))
    t id r H htΩ hr hrH hb hcl

/-- **Finite Vitali covering of a compact set** ([Le] Lemma 2.15(ii)), conditional on
`exists_abs_pow_le_volume_subdifferentialImage` (`h28`), `exists_volume_section_bounds` (`h46`),
`exists_section_half_subset_homothety_image` (`h338`), verbatim:
there is `K ≥ 1`, depending only on `d, λ, Λ` (the `K` of `exists_vitali_covering`), such that
for every compact `D ⊆ Ω` and sections `S(x, r x) ⋐ Ω`, `r x > 0`, `x ∈ D`, there is a finite
`s ⊆ D` with `D ⊆ ⋃_{x ∈ s} S(x, r x)` and the sections `S(x, K⁻¹ r x)`, `x ∈ s`, pairwise
disjoint. -/
theorem exists_finite_vitali_covering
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
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ (Ω : Set E) (u : E → ℝ),
        IsOpen Ω → Convex ℝ Ω → ConvexOn ℝ Ω u → ContDiffOn ℝ 2 u Ω →
        (∀ y ∈ Ω, lam ≤ (hessianMatrix u y).det ∧ (hessianMatrix u y).det ≤ Λ) →
        ∀ (D : Set E) (r : E → ℝ), IsCompact D → D ⊆ Ω → (∀ x ∈ D, 0 < r x) →
          (∀ x ∈ D, Bornology.IsBounded (mongeAmpereSection Ω u x (r x))) →
          (∀ x ∈ D, closure (mongeAmpereSection Ω u x (r x)) ⊆ Ω) →
          ∃ s ⊆ D, s.Finite ∧ D ⊆ ⋃ x ∈ s, mongeAmpereSection Ω u x (r x) ∧
            s.PairwiseDisjoint (fun x => mongeAmpereSection Ω u x (K⁻¹ * r x)) := by
  obtain ⟨θ, K₀, K, hθ, hK₀, hK₀K, -, hV⟩ := exists_vitali_covering h28 h46 h338 hd hlam hlamΛ
  have hKpos : 0 < K := by linarith
  refine ⟨K, by linarith, fun Ω u hΩo hΩc hu hu2 hdet D r hD hDΩ hr hb hcl => ?_⟩
  have hr' : ∀ x ∈ D, 0 < K⁻¹ * r x := fun x hx => mul_pos (inv_pos.2 hKpos) (hr x hx)
  obtain ⟨b, hbD, hbfin, hbcov⟩ := hD.elim_finite_subcover_image
    (b := D) (c := fun x => mongeAmpereSection Ω u x (K⁻¹ * r x))
    (fun x _ => isOpen_mongeAmpereSection hΩo hu2.continuousOn x _)
    (fun x hx => mem_biUnion hx (mem_mongeAmpereSection_self (hDΩ hx) (hr' x hx)))
  obtain ⟨H, hH⟩ := (hbfin.image (fun x => K⁻¹ * r x)).bddAbove
  have hKK : K₀ * K⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]; exact (div_le_one hKpos).2 hK₀K
  have hle : ∀ x ∈ D, mongeAmpereSection Ω u x (K₀ * (K⁻¹ * r x)) ⊆
      mongeAmpereSection Ω u x (r x) := fun x hx => mongeAmpereSection_mono (by
    rw [← mul_assoc]; exact mul_le_of_le_one_left (hr x hx).le hKK)
  obtain ⟨v, hvb, -, hdisj, hcov⟩ := (hV Ω u hΩo hΩc hu hu2 hdet).2 b (fun x => K⁻¹ * r x) H
    (hbD.trans hDΩ) (fun x hx => hr' x (hbD hx)) (fun x hx => hH (mem_image_of_mem _ hx))
    (fun x hx => (hb x (hbD hx)).subset (hle x (hbD hx)))
    (fun x hx => (closure_mono (hle x (hbD hx))).trans (hcl x (hbD hx)))
  refine ⟨v, hvb.trans hbD, hbfin.subset hvb, fun y hy => ?_, hdisj⟩
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hbcov hy)
  obtain ⟨w, hwv, hsub⟩ := hcov x hx
  have hyw := hsub hyx
  rw [← mul_assoc, mul_inv_cancel₀ hKpos.ne', one_mul] at hyw
  exact mem_biUnion hwv hyw

/-- `(t^{d/2})^{2/d} = t` for `t ≥ 0`, `d ≥ 1`. -/
theorem rpow_half_rpow_two_div {t : ℝ} (ht : 0 ≤ t) (hd : 1 ≤ d) :
    (t ^ ((d : ℝ) / 2)) ^ (2 / (d : ℝ)) = t := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [← Real.rpow_mul ht, show (d : ℝ) / 2 * (2 / d) = 1 by field_simp, Real.rpow_one]

/-- **[Le] Lemma 2.14(ii)**, conditional on `exists_abs_pow_le_volume_subdifferentialImage` (`h28`),
`exists_volume_section_bounds` (`h46`),
`exists_section_half_subset_homothety_image` (`h338`), verbatim: for every `K' > 0` there is `K̂ ≥
2`, depending only on
`d, λ, Λ, K'`, such that `S(x, t) ⊆ S(y, h)` and `S(y, K̂ h) ⋐ Ω` (bounded, closure in `Ω`) give
`S(x, K' t)` bounded with `closure S(x, K' t) ⊆ S(y, K̂ h)`.

Proof ([Le]): the volume estimate gives `t ≤ A h`, `A = (C/c)^{2/d}`; the inclusion property at
`x ∈ S(y, h) ⊆ S(y, K̂h/2)` gives `closure S(x, σ K̂ h) ⊆ S(y, K̂ h)`; take
`K̂ = max 2 (K' A/σ)` (named `Kh` in the statement). -/
theorem exists_closure_enlarged_section_subset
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
    (hd : 1 ≤ d) {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) {K' : ℝ} (hK' : 0 < K') :
    ∃ Kh : ℝ, 2 ≤ Kh ∧
      ∀ (Ω : Set E) (u : E → ℝ),
        IsOpen Ω → Convex ℝ Ω → ConvexOn ℝ Ω u → ContDiffOn ℝ 2 u Ω →
        (∀ y ∈ Ω, lam ≤ (hessianMatrix u y).det ∧ (hessianMatrix u y).det ≤ Λ) →
        ∀ (x y : E) (t h : ℝ), x ∈ Ω → y ∈ Ω → 0 < t → 0 < h →
          mongeAmpereSection Ω u x t ⊆ mongeAmpereSection Ω u y h →
          Bornology.IsBounded (mongeAmpereSection Ω u y (Kh * h)) →
          closure (mongeAmpereSection Ω u y (Kh * h)) ⊆ Ω →
          Bornology.IsBounded (mongeAmpereSection Ω u x (K' * t)) ∧
            closure (mongeAmpereSection Ω u x (K' * t)) ⊆ mongeAmpereSection Ω u y (Kh * h) := by
  obtain ⟨c, C, hc, hC, hvol⟩ := h46 (d := d) hlam hlamΛ
  obtain ⟨σ, hσ, hincl⟩ := exists_closure_section_subset h28 h46 h338 hd hlam hlamΛ
    (r := 1 / 2) (by norm_num) (by norm_num)
  set A : ℝ := (C / c) ^ (2 / (d : ℝ)) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨max 2 (K' * A / σ), le_max_left _ _,
    fun Ω u hΩo hΩc hu hu2 hdet x y t h hx hy ht hh hsub hb hcl => ?_⟩
  set Kh := max 2 (K' * A / σ) with hKh
  have hK2 : 2 ≤ Kh := le_max_left _ _
  have hhK : mongeAmpereSection Ω u y h ⊆ mongeAmpereSection Ω u y (Kh * h) :=
    mongeAmpereSection_mono (by nlinarith)
  have hby : Bornology.IsBounded (mongeAmpereSection Ω u y h) := hb.subset hhK
  have hcly : closure (mongeAmpereSection Ω u y h) ⊆ Ω := (closure_mono hhK).trans hcl
  have hbx : Bornology.IsBounded (mongeAmpereSection Ω u x t) := hby.subset hsub
  have hclx : closure (mongeAmpereSection Ω u x t) ⊆ Ω := (closure_mono hsub).trans hcly
  have h1 := (hvol Ω u x t hΩo hΩc hu hu2 hdet hx ht hbx hclx).1
  have h2 := (hvol Ω u y h hΩo hΩc hu hu2 hdet hy hh hby hcly).2
  have h3 : (volume (mongeAmpereSection Ω u x t)).toReal ≤
      (volume (mongeAmpereSection Ω u y h)).toReal :=
    ENNReal.toReal_mono hby.measure_lt_top.ne (measure_mono hsub)
  have key : t ^ ((d : ℝ) / 2) ≤ C / c * h ^ ((d : ℝ) / 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]; nlinarith
  have htA : t ≤ A * h := by
    calc t = (t ^ ((d : ℝ) / 2)) ^ (2 / (d : ℝ)) := (rpow_half_rpow_two_div ht.le hd).symm
      _ ≤ (C / c * h ^ ((d : ℝ) / 2)) ^ (2 / (d : ℝ)) :=
          Real.rpow_le_rpow (by positivity) key (by positivity)
      _ = A * h := by
          rw [Real.mul_rpow (by positivity) (by positivity), rpow_half_rpow_two_div hh.le hd]
  have hxy : x ∈ mongeAmpereSection Ω u y (1 / 2 * (Kh * h)) :=
    mongeAmpereSection_mono (by nlinarith) (hsub (mem_mongeAmpereSection_self hx ht))
  obtain ⟨hbz, hclz⟩ := hincl Ω u y (Kh * h) hΩo hΩc hu hu2 hdet hy (by positivity) hb hcl x hxy
  have hle : mongeAmpereSection Ω u x (K' * t) ⊆ mongeAmpereSection Ω u x (σ * (Kh * h)) := by
    refine mongeAmpereSection_mono ?_
    have hKA : K' * A ≤ σ * Kh := by
      have := le_max_right 2 (K' * A / σ)
      rw [← hKh, div_le_iff₀ hσ] at this; linarith
    calc K' * t ≤ K' * (A * h) := by gcongr
      _ = K' * A * h := by ring
      _ ≤ σ * Kh * h := by gcongr
      _ = σ * (Kh * h) := by ring
  exact ⟨hbz.subset hle, (closure_mono hle).trans hclz⟩

/-- **Counting disjoint sections** (the count of [Le] §6), conditional on
`exists_volume_section_bounds`
(`h46`), verbatim: there is `c > 0`, depending only on `d, λ, Λ`, such that a finite set `s ⊆ Ω`
of centres with the sections `S(x, t) ⋐ Ω`, `x ∈ s`, pairwise disjoint and contained in `A`
satisfies `#s · c t^{d/2} ≤ |A|`. -/
theorem ncard_mul_le_of_pairwiseDisjoint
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
    {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (Ω : Set E) (u : E → ℝ),
        IsOpen Ω → Convex ℝ Ω → ConvexOn ℝ Ω u → ContDiffOn ℝ 2 u Ω →
        (∀ y ∈ Ω, lam ≤ (hessianMatrix u y).det ∧ (hessianMatrix u y).det ≤ Λ) →
        ∀ (s : Set E) (t : ℝ) (A : Set E), s.Finite → s ⊆ Ω → 0 < t →
          s.PairwiseDisjoint (fun x => mongeAmpereSection Ω u x t) →
          (∀ x ∈ s, Bornology.IsBounded (mongeAmpereSection Ω u x t)) →
          (∀ x ∈ s, closure (mongeAmpereSection Ω u x t) ⊆ Ω) →
          (∀ x ∈ s, mongeAmpereSection Ω u x t ⊆ A) →
          ENNReal.ofReal (s.ncard * (c * t ^ ((d : ℝ) / 2))) ≤ volume A := by
  obtain ⟨c, C, hc, hC, hvol⟩ := h46 (d := d) hlam hlamΛ
  refine ⟨c, hc, fun Ω u hΩo hΩc hu hu2 hdet s t A hs hsΩ ht hdisj hb hcl hA => ?_⟩
  have hterm : ∀ x ∈ hs.toFinset,
      ENNReal.ofReal (c * t ^ ((d : ℝ) / 2)) ≤ volume (mongeAmpereSection Ω u x t) := by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    have := (hvol Ω u x t hΩo hΩc hu hu2 hdet (hsΩ hx) ht (hb x hx) (hcl x hx)).1
    calc ENNReal.ofReal (c * t ^ ((d : ℝ) / 2))
        ≤ ENNReal.ofReal (volume (mongeAmpereSection Ω u x t)).toReal :=
          ENNReal.ofReal_le_ofReal this
      _ = _ := ENNReal.ofReal_toReal (hb x hx).measure_lt_top.ne
  calc ENNReal.ofReal (s.ncard * (c * t ^ ((d : ℝ) / 2)))
      = ∑ x ∈ hs.toFinset, ENNReal.ofReal (c * t ^ ((d : ℝ) / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card s hs,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ ≤ ∑ x ∈ hs.toFinset, volume (mongeAmpereSection Ω u x t) := Finset.sum_le_sum hterm
    _ = volume (⋃ x ∈ hs.toFinset, mongeAmpereSection Ω u x t) :=
        (measure_biUnion_finset (by simpa using hdisj) fun x _ =>
          (isOpen_mongeAmpereSection hΩo hu2.continuousOn x t).measurableSet).symm
    _ ≤ volume A := measure_mono (iUnion₂_subset fun x hx => hA x (by simpa using hx))

end MongeAmpere.SectionGeometry

end
