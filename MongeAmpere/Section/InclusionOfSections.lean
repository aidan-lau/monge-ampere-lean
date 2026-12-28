/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Section.SectionsAtDeepPoints

/-!
# Inclusion of sections

The inclusion property ([Le] Thm 2.12, inclusion part; [G] Thm 3.3.10). Standing setting: `Ω` open
convex, `u` convex and `C²` on `Ω`, `λ ≤ det D²u ≤ Λ`; `S(y, t) = mongeAmpereSection Ω u y t`. All
results are conditional on the proved inputs `exists_abs_pow_le_volume_subdifferentialImage`
(`h28`), `exists_volume_section_bounds` (`h46`) and `exists_section_half_subset_homothety_image`
(`h338`), stated verbatim as premises; constants depend only on `d, λ, Λ` (and the explicit
parameters `r`, `s`).

* `mongeAmpereSection_eq_of_closure_subset` (no premises): a section of a convex function in a
  convex `D'` whose part in an open `D ⊆ D'` has closure in `D` lies in `D`;
* `exists_normalized_inclusion`: in the John coordinates of a compactly contained `S(x, t)`, for
  `z ∈ S(x, r t)` (`r < 1`), `closure S(z, σ t) ⊆ S(x, t)` and `Φ⁻¹ S(z, t h) ⊆ B(Φ⁻¹ z, C h^μ)` for
  `h ≤ σ` (`#size`, from `exists_deep_section` with the depth `c₁ (1 - r)^d` of `Φ⁻¹ z`,
  `exists_depth_section`);
* `exists_closure_section_subset`: the same without coordinates;
* `exists_inclusion_rpow` ([Le] Thm 2.12): universal `c₀, p₁ > 0` with
  `S(x, c₀ (s - r)^{p₁} t) ⊆ S(x₀, s t)` for `x ∈ S(x₀, r t)`, `0 ≤ r < s ≤ 1`, when `S(x₀, 2t) ⋐ Ω`
  is bounded. Here `p₁ = 1/μ` with `μ` the size exponent at depth `c₁ 2^{-d}`;
* `exists_section_subset_of_mem_nhds`: every neighbourhood of `z` contains a section `S(z, h)` when
  some `S(z, t)` is bounded with closure in `Ω` (sections shrink to their centre);
* `exists_closure_section_subset_double` (the `τ`-fact of [Le] §6): universal `τ ∈ (0, 1/8)` with
  `closure S(x, 8τh) ⊆ S(x₀, 2h)` for `x ∈ closure S(x₀, h)`, when `S(x₀, 2h) ⋐ Ω` is bounded.
-/

public section

open Set Metric MeasureTheory

namespace MongeAmpere.SectionGeometry

open MongeAmpere.Compat

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- **Restriction of a section to a smaller domain**: if `u` is convex on `D'`, `D ⊆ D'` is open,
`u` is continuous on `D`, `y ∈ D`, `s > 0`, and the section of `u` at `y` in `D` has closure in
`D`, then the section in `D'` is the section in `D`. (The section in `D'` is convex, hence
connected, and the section in `D` is relatively clopen in it.) -/
theorem mongeAmpereSection_eq_of_closure_subset {D D' : Set E} (hD : IsOpen D) (hDD' : D ⊆ D')
    {u : E → ℝ} (hu : ConvexOn ℝ D' u) (huc : ContinuousOn u D) {y : E} (hy : y ∈ D) {s : ℝ}
    (hs : 0 < s) (hcl : closure (mongeAmpereSection D u y s) ⊆ D) :
    mongeAmpereSection D' u y s = mongeAmpereSection D u y s := by
  refine Subset.antisymm ?_ (fun w hw => ⟨hDD' hw.1, hw.2⟩)
  refine (convex_mongeAmpereSection hu y s).isPreconnected.subset_of_closure_inter_subset
    (isOpen_mongeAmpereSection hD huc y s) ⟨y, mem_mongeAmpereSection_self (hDD' hy) hs,
      mem_mongeAmpereSection_self hy hs⟩ ?_
  rintro w ⟨hw1, hw2⟩
  exact ⟨hcl hw1, hw2.2⟩

/-- A point `Φ z ∈ Ω` with `Ŵ z < s - 1` lies in `S(x, s t)`. -/
theorem mem_preimage_section_of_normalizedFn_lt {Ω : Set E} {u : E → ℝ} {x : E} {t : ℝ}
    (ht : 0 < t) {c : E} {A : Mat} {s : ℝ} {z : E} (hzΩ : johnMap c A z ∈ Ω)
    (hz : normalizedFn u x t c A z < s - 1) :
    z ∈ johnMap c A ⁻¹' mongeAmpereSection Ω u x (s * t) := by
  refine ⟨hzΩ, ?_⟩
  rw [normalizedFn] at hz
  have h := (inv_mul_lt_iff₀ ht).1 hz
  nlinarith

/-- `B(ζ, η) ⊆ G` when `η ≤ dist(ζ, Gᶜ)`. -/
theorem ball_subset_of_le_infDist {G : Set E} {ζ : E} {η : ℝ} (h : η ≤ infDist ζ Gᶜ) :
    ball ζ η ⊆ G := fun y hy => by
  by_contra hyG
  have := infDist_le_dist_of_mem (x := ζ) (mem_compl hyG)
  rw [mem_ball, dist_comm] at hy
  linarith

/-- The normalized pair of a compactly contained section: `(Φ⁻¹ S(x, t), Ŵ)` is a normalized
pair with outer radius `d`, given determinant bounds `λ' ≤ det D²Ŵ ≤ Λ'` on `Φ⁻¹ S(x, t)`. -/
theorem isNormalizedPair_normalizedFn {Ω : Set E} {u : E → ℝ} (hΩo : IsOpen Ω)
    (hu : ConvexOn ℝ Ω u) (hu2 : ContDiffOn ℝ 2 u Ω) {x : E} {t : ℝ} (ht : 0 < t)
    (hScl : closure (mongeAmpereSection Ω u x t) ⊆ Ω) {c : E} {A : Mat}
    (hJ : IsJohnNormalization (mongeAmpereSection Ω u x t) c A) {lam' Λ' : ℝ}
    (hW : ∀ z ∈ johnMap c A ⁻¹' mongeAmpereSection Ω u x t,
      lam' ≤ (hessianMatrix (normalizedFn u x t c A) z).det ∧
        (hessianMatrix (normalizedFn u x t c A) z).det ≤ Λ') :
    IsNormalizedPair (johnMap c A ⁻¹' mongeAmpereSection Ω u x t) (normalizedFn u x t c A)
      d lam' Λ' := by
  have hA := hJ.det_ne_zero
  have huc : ContinuousOn u Ω := hu2.continuousOn
  have hGΩ : johnMap c A ⁻¹' mongeAmpereSection Ω u x t ⊆ johnMap c A ⁻¹' Ω :=
    preimage_mono (mongeAmpereSection_subset _ _ _ _)
  have hGc := convex_preimage_section hu x t c A
  exact ⟨isOpen_preimage_section hΩo huc x t c A, hGc, hJ.2.2,
    (convexOn_normalizedFn hu x ht c A).subset hGΩ hGc,
    (contDiffOn_normalizedFn hu2 x t c A).mono hGΩ,
    (continuousOn_normalizedFn huc x t c A).mono (closure_preimage_section_subset hScl c hA),
    fun z hz => normalizedFn_eq_zero_of_mem_frontier hΩo huc hScl hA hz, hW⟩

/-- **Inclusion and size of sections at interior points, in John coordinates** ([Le] Thms 2.11,
2.12; [G] Thms 3.3.8, 3.3.10), conditional on `exists_abs_pow_le_volume_subdifferentialImage`
(`h28`), `exists_volume_section_bounds`
(`h46`) and `exists_section_half_subset_homothety_image` (`h338`), all verbatim. For `0 ≤ r < 1`
there are
`σ, C, μ > 0`, depending only on `d, λ, Λ, r`, such that for every compactly contained bounded
section `S(x, t)` with John normalization `(c, A)` and every `z ∈ S(x, r t)`:
`closure S(z, σ t) ⊆ S(x, t)`, and `Φ⁻¹ S(z, t h) ⊆ B(Φ⁻¹ z, C h^μ)` for `0 < h ≤ σ`. -/
theorem exists_normalized_inclusion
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
    (hd : 1 ≤ d) {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    ∃ σ C μ : ℝ, 0 < σ ∧ 0 < C ∧ 0 < μ ∧
      ∀ (Ω : Set E) (u : E → ℝ) (x : E) (t : ℝ) (c : E) (A : Mat),
        IsOpen Ω → Convex ℝ Ω → ConvexOn ℝ Ω u → ContDiffOn ℝ 2 u Ω →
        (∀ y ∈ Ω, lam ≤ (hessianMatrix u y).det ∧ (hessianMatrix u y).det ≤ Λ) →
        x ∈ Ω → 0 < t → Bornology.IsBounded (mongeAmpereSection Ω u x t) →
        closure (mongeAmpereSection Ω u x t) ⊆ Ω →
        IsJohnNormalization (mongeAmpereSection Ω u x t) c A →
        ∀ z ∈ mongeAmpereSection Ω u x (r * t),
          closure (mongeAmpereSection Ω u z (σ * t)) ⊆ mongeAmpereSection Ω u x t ∧
            ∀ h : ℝ, 0 < h → h ≤ σ →
              johnMap c A ⁻¹' mongeAmpereSection Ω u z (t * h) ⊆
                ball (johnCenter c A z) (C * h ^ μ) := by
  have hd0 : 0 < d := hd
  obtain ⟨c₁, hc₁, hdepth⟩ := exists_depth_section h28 h46 hd hlam hlamΛ
  obtain ⟨lam', Λ', hlam', hlam'Λ', hW⟩ :=
    exists_det_hessian_normalizedFn_bounds h46 hd0 hlam hlamΛ
  have hη : 0 < c₁ * (1 - r) ^ d := mul_pos hc₁ (pow_pos (by linarith) d)
  obtain ⟨σ, C, μ, hσ, hC, hμ, hdeep⟩ :=
    exists_deep_section h338 (d := d) hlam' hlam'Λ' (R := d)
      (by exact_mod_cast hd0) hη
  refine ⟨σ, C, μ, hσ, hC, hμ, fun Ω u x t c A hΩo hΩc hu hu2 hdet hx ht hSb hScl hJ z hz => ?_⟩
  set S := mongeAmpereSection Ω u x t with hSdef
  set G := johnMap c A ⁻¹' S with hGdef
  have hA := hJ.det_ne_zero
  have huc : ContinuousOn u Ω := hu2.continuousOn
  have hP := isNormalizedPair_normalizedFn hΩo hu hu2 ht hScl hJ
    (hW Ω u x t c A hΩo hΩc hu hu2 hdet hx ht hSb hScl hJ)
  have hzS : z ∈ S := mongeAmpereSection_mono (by nlinarith) hz
  have hzΩ : z ∈ Ω := hz.1
  set ζ := johnCenter c A z with hζdef
  have hΦζ : johnMap c A ζ = z := johnMap_johnCenter c hA z
  have hζr : ζ ∈ johnMap c A ⁻¹' mongeAmpereSection Ω u x (r * t) := by
    rw [mem_preimage, hΦζ]; exact hz
  have hball : ball ζ (c₁ * (1 - r) ^ d) ⊆ G := ball_subset_of_le_infDist
    ((hdepth Ω u x t c A hΩo hΩc hu hu2 hdet hx ht hSb hScl hJ).2 r hr0 hr1.le ζ hζr)
  obtain ⟨hcl, hsize⟩ := hdeep G _ hP ζ hball
  have hdz : DifferentiableAt ℝ u (johnMap c A ζ) := by
    rw [hΦζ]
    exact (hu2.differentiableOn (by norm_num)).differentiableAt (hΩo.mem_nhds hzΩ)
  -- the sections of `Ŵ` in `G` are the preimages of the sections of `u` in `S`
  have hcorr : ∀ h, mongeAmpereSection G (normalizedFn u x t c A) ζ h =
      johnMap c A ⁻¹' mongeAmpereSection S u z (t * h) := fun h => by
    rw [hGdef, mongeAmpereSection_normalizedFn S ht c A hdz, hΦζ]
  have hsurj : Function.Surjective (johnMap c A) := fun y =>
    ⟨johnCenter c A y, johnMap_johnCenter c hA y⟩
  have hclS : closure (mongeAmpereSection S u z (t * σ)) ⊆ S := by
    rw [hcorr, hGdef, preimage_closure_johnMap c hA] at hcl
    exact (preimage_subset_preimage_iff (by rw [hsurj.range_eq]; exact subset_univ _)).1 hcl
  have hSo : IsOpen S := isOpen_mongeAmpereSection hΩo huc x t
  have hts : 0 < t * σ := mul_pos ht hσ
  have heq : mongeAmpereSection Ω u z (t * σ) = mongeAmpereSection S u z (t * σ) :=
    mongeAmpereSection_eq_of_closure_subset hSo (mongeAmpereSection_subset _ _ _ _) hu
      (huc.mono (mongeAmpereSection_subset _ _ _ _)) hzS hts hclS
  refine ⟨?_, fun h hh hhσ => ?_⟩
  · rw [mul_comm σ t, heq]; exact hclS
  · have hsub : mongeAmpereSection Ω u z (t * h) ⊆ S :=
      (mongeAmpereSection_mono (by nlinarith)).trans
        (heq ▸ mongeAmpereSection_subset S u z (t * σ))
    rw [← mongeAmpereSection_eq_of_subset (mongeAmpereSection_subset _ _ _ _) hsub, ← hcorr]
    exact hsize h hh hhσ

/-- **Inclusion of small sections** ([Le] Thm 2.12, qualitative form), conditional on
`exists_abs_pow_le_volume_subdifferentialImage` (`h28`), `exists_volume_section_bounds` (`h46`),
`exists_section_half_subset_homothety_image` (`h338`), verbatim:
for `0 ≤ r < 1` there is `σ > 0`, depending only on `d, λ, Λ, r`, such that for every bounded
`S(x, t)` with `closure S(x, t) ⊆ Ω` and every `z ∈ S(x, r t)`, `S(z, σ t)` is bounded and
`closure S(z, σ t) ⊆ S(x, t)`. -/
theorem exists_closure_section_subset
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
    (hd : 1 ≤ d) {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (Ω : Set E) (u : E → ℝ) (x : E) (t : ℝ),
        IsOpen Ω → Convex ℝ Ω → ConvexOn ℝ Ω u → ContDiffOn ℝ 2 u Ω →
        (∀ y ∈ Ω, lam ≤ (hessianMatrix u y).det ∧ (hessianMatrix u y).det ≤ Λ) →
        x ∈ Ω → 0 < t → Bornology.IsBounded (mongeAmpereSection Ω u x t) →
        closure (mongeAmpereSection Ω u x t) ⊆ Ω →
        ∀ z ∈ mongeAmpereSection Ω u x (r * t),
          Bornology.IsBounded (mongeAmpereSection Ω u z (σ * t)) ∧
            closure (mongeAmpereSection Ω u z (σ * t)) ⊆ mongeAmpereSection Ω u x t := by
  obtain ⟨σ, C, μ, hσ, -, -, hincl⟩ :=
    exists_normalized_inclusion h28 h46 h338 hd hlam hlamΛ hr0 hr1
  refine ⟨σ, hσ, fun Ω u x t hΩo hΩc hu hu2 hdet hx ht hSb hScl z hz => ?_⟩
  obtain ⟨c, A, hJ⟩ := exists_isJohnNormalization_section hd hΩo hu hu2.continuousOn hx ht hSb
  have hcl := (hincl Ω u x t c A hΩo hΩc hu hu2 hdet hx ht hSb hScl hJ z hz).1
  exact ⟨hSb.subset (subset_closure.trans hcl), hcl⟩

/-- The closure of a compactly contained section lies in every larger section:
`closure S(x, h) ⊆ S(x, s)` for `h < s`, when `closure S(x, h) ⊆ Ω`. -/
theorem closure_mongeAmpereSection_subset {Ω : Set E} {u : E → ℝ} (hΩo : IsOpen Ω)
    (huc : ContinuousOn u Ω) {x : E} {h s : ℝ} (hhs : h < s)
    (hcl : closure (mongeAmpereSection Ω u x h) ⊆ Ω) :
    closure (mongeAmpereSection Ω u x h) ⊆ mongeAmpereSection Ω u x s := by
  intro y hy
  have hyΩ : y ∈ Ω := hcl hy
  refine ⟨hyΩ, ?_⟩
  by_contra hlt
  rw [not_lt] at hlt
  set f : E → ℝ := fun w => u w - (u x + fderiv ℝ u x (w - x)) with hf
  have hfc : ContinuousAt f y :=
    (huc.continuousAt (hΩo.mem_nhds hyΩ)).sub (by fun_prop)
  have hfy : h < f y := by simp only [hf]; linarith
  obtain ⟨w, hw1, hw2⟩ := mem_closure_iff_nhds.1 hy _ (hfc.eventually (lt_mem_nhds hfy))
  have := hw2.2
  simp only [hf, mem_ofPred_eq] at hw1
  linarith

/-- **The `τ`-fact of [Le] §6**, conditional on `exists_abs_pow_le_volume_subdifferentialImage`
(`h28`), `exists_volume_section_bounds`
(`h46`), `exists_section_half_subset_homothety_image` (`h338`), verbatim: there is `τ ∈ (0, 1/8)`,
depending only on
`d, λ, Λ`, such that for every bounded `S(x₀, 2h)` with `closure S(x₀, 2h) ⊆ Ω` and every
`x ∈ closure S(x₀, h)`, `S(x, 8τh)` is bounded and `closure S(x, 8τh) ⊆ S(x₀, 2h)`. -/
theorem exists_closure_section_subset_double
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
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 8 ∧
      ∀ (Ω : Set E) (u : E → ℝ) (x₀ : E) (h : ℝ),
        IsOpen Ω → Convex ℝ Ω → ConvexOn ℝ Ω u → ContDiffOn ℝ 2 u Ω →
        (∀ y ∈ Ω, lam ≤ (hessianMatrix u y).det ∧ (hessianMatrix u y).det ≤ Λ) →
        x₀ ∈ Ω → 0 < h → Bornology.IsBounded (mongeAmpereSection Ω u x₀ (2 * h)) →
        closure (mongeAmpereSection Ω u x₀ (2 * h)) ⊆ Ω →
        ∀ x ∈ closure (mongeAmpereSection Ω u x₀ h),
          Bornology.IsBounded (mongeAmpereSection Ω u x (8 * τ * h)) ∧
            closure (mongeAmpereSection Ω u x (8 * τ * h)) ⊆ mongeAmpereSection Ω u x₀ (2 * h) := by
  obtain ⟨σ, hσ, hincl⟩ := exists_closure_section_subset h28 h46 h338 hd hlam hlamΛ
    (r := 3 / 4) (by norm_num) (by norm_num)
  refine ⟨min (σ / 4) (1 / 16), lt_min (by positivity) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num),
    fun Ω u x₀ h hΩo hΩc hu hu2 hdet hx₀ hh hSb hScl x hx => ?_⟩
  have hcl1 : closure (mongeAmpereSection Ω u x₀ h) ⊆ Ω :=
    (closure_mono (mongeAmpereSection_mono (by linarith))).trans hScl
  have hx' : x ∈ mongeAmpereSection Ω u x₀ (3 / 4 * (2 * h)) :=
    closure_mongeAmpereSection_subset hΩo hu2.continuousOn (by linarith) hcl1 hx
  obtain ⟨hb, hc⟩ := hincl Ω u x₀ (2 * h) hΩo hΩc hu hu2 hdet hx₀ (by positivity) hSb hScl x hx'
  have hle : mongeAmpereSection Ω u x (8 * min (σ / 4) (1 / 16) * h) ⊆
      mongeAmpereSection Ω u x (σ * (2 * h)) :=
    mongeAmpereSection_mono (by nlinarith [min_le_left (σ / 4) (1 / 16)])
  exact ⟨hb.subset hle, (closure_mono hle).trans hc⟩

/-- **Inclusion with a power law** ([Le] Thm 2.12, inclusion part; [G] Thm 3.3.10), conditional
on `exists_abs_pow_le_volume_subdifferentialImage` (`h28`), `exists_volume_section_bounds` (`h46`),
`exists_section_half_subset_homothety_image` (`h338`),
verbatim: there are `c₀, p₁ > 0`, depending only on `d, λ, Λ`, such that for every bounded
`S(x₀, 2t)` with `closure S(x₀, 2t) ⊆ Ω`, every `0 ≤ r < s ≤ 1` and every `x ∈ S(x₀, r t)`,
`S(x, c₀ (s - r)^{p₁} t) ⊆ S(x₀, s t)`.

Proof: normalize `S(x₀, 2t)`; `ξ = Φ⁻¹ x` has depth `η = c₁ 2^{-d}`, so `|DŴ| ≤ 2/η` on
`B(ξ, η/2)` ([Le] Lemma 2.6) and `B(ξ, η (s - r)/4) ⊆ Φ⁻¹ S(x₀, s t)`; the size estimate
`Φ⁻¹ S(x, 2t h) ⊆ B(ξ, C h^μ)` with `h = c (s - r)^{1/μ}` concludes (`p₁ = 1/μ`). -/
theorem exists_inclusion_rpow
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
    ∃ c₀ p₁ : ℝ, 0 < c₀ ∧ 0 < p₁ ∧
      ∀ (Ω : Set E) (u : E → ℝ) (x₀ : E) (t : ℝ),
        IsOpen Ω → Convex ℝ Ω → ConvexOn ℝ Ω u → ContDiffOn ℝ 2 u Ω →
        (∀ y ∈ Ω, lam ≤ (hessianMatrix u y).det ∧ (hessianMatrix u y).det ≤ Λ) →
        x₀ ∈ Ω → 0 < t → Bornology.IsBounded (mongeAmpereSection Ω u x₀ (2 * t)) →
        closure (mongeAmpereSection Ω u x₀ (2 * t)) ⊆ Ω →
        ∀ r s : ℝ, 0 ≤ r → r < s → s ≤ 1 → ∀ x ∈ mongeAmpereSection Ω u x₀ (r * t),
          mongeAmpereSection Ω u x (c₀ * (s - r) ^ p₁ * t) ⊆ mongeAmpereSection Ω u x₀ (s * t) := by
  obtain ⟨c₁, hc₁, hdepth⟩ := exists_depth_section h28 h46 hd hlam hlamΛ
  obtain ⟨σ, C, μ, hσ, hC, hμ, hincl⟩ :=
    exists_normalized_inclusion h28 h46 h338 hd hlam hlamΛ (r := 1 / 2) (by norm_num)
      (by norm_num)
  set η := c₁ * (1 - 1 / 2) ^ d with hηdef
  have hη : 0 < η := by positivity
  set a := (η / (4 * C)) ^ μ⁻¹ with ha
  have ha0 : 0 < a := by positivity
  set κ := min σ a with hκ
  have hκ0 : 0 < κ := lt_min hσ ha0
  refine ⟨2 * κ, μ⁻¹, by positivity, inv_pos.2 hμ,
    fun Ω u x₀ t hΩo hΩc hu hu2 hdet hx₀ ht hSb hScl r s hr hrs hs1 x hx => ?_⟩
  have hT : 0 < 2 * t := by positivity
  obtain ⟨c, A, hJ⟩ := exists_isJohnNormalization_section hd hΩo hu hu2.continuousOn hx₀ hT hSb
  have hA := hJ.det_ne_zero
  have hdiff : ∀ w ∈ Ω, DifferentiableAt ℝ u w := fun w hw =>
    (hu2.differentiableOn (by norm_num)).differentiableAt (hΩo.mem_nhds hw)
  set G := johnMap c A ⁻¹' mongeAmpereSection Ω u x₀ (2 * t) with hGdef
  have hGΩ : G ⊆ johnMap c A ⁻¹' Ω := preimage_mono (mongeAmpereSection_subset _ _ _ _)
  have hWconv : ConvexOn ℝ G (normalizedFn u x₀ (2 * t) c A) :=
    (convexOn_normalizedFn hu x₀ hT c A).subset hGΩ (convex_preimage_section hu x₀ _ c A)
  have hΦξ : johnMap c A (johnCenter c A x) = x := johnMap_johnCenter c hA x
  have hxr : x ∈ mongeAmpereSection Ω u x₀ (r / 2 * (2 * t)) := by
    rw [show r / 2 * (2 * t) = r * t by ring]; exact hx
  have hxh : x ∈ mongeAmpereSection Ω u x₀ (1 / 2 * (2 * t)) :=
    mongeAmpereSection_mono (by nlinarith) hxr
  have hξr : johnCenter c A x ∈ johnMap c A ⁻¹' mongeAmpereSection Ω u x₀ (r / 2 * (2 * t)) := by
    rw [mem_preimage, hΦξ]; exact hxr
  have hξh : johnCenter c A x ∈ johnMap c A ⁻¹' mongeAmpereSection Ω u x₀ (1 / 2 * (2 * t)) := by
    rw [mem_preimage, hΦξ]; exact hxh
  have hξd : η ≤ infDist (johnCenter c A x) Gᶜ :=
    (hdepth Ω u x₀ (2 * t) c A hΩo hΩc hu hu2 hdet hx₀ hT hSb hScl hJ).2 (1 / 2) (by norm_num)
      (by norm_num) _ hξh
  have hξG : johnCenter c A x ∈ G := ball_subset_of_le_infDist hξd (mem_ball_self hη)
  have hWξ : normalizedFn u x₀ (2 * t) c A (johnCenter c A x) < r / 2 - 1 :=
    normalizedFn_lt_of_mem_section hT hξr
  set ρ := η * (s - r) / 4 with hρ
  have hsr : 0 < s - r := by linarith
  have hρη : ρ ≤ η / 4 := by rw [hρ]; nlinarith
  -- `B(ξ, ρ) ⊆ Φ⁻¹ S(x₀, s t)`
  have hballρ : ball (johnCenter c A x) ρ ⊆
      johnMap c A ⁻¹' mongeAmpereSection Ω u x₀ (s / 2 * (2 * t)) := by
    intro y hy
    have hyξ : dist y (johnCenter c A x) < ρ := hy
    have hyG : y ∈ G := ball_subset_of_le_infDist hξd (mem_ball.2 (by linarith))
    have hyΩ : johnMap c A y ∈ Ω := hGΩ hyG
    have hinf : η / 2 ≤ infDist y Gᶜ := by
      have := infDist_le_infDist_add_dist (x := johnCenter c A x) (y := y) (s := Gᶜ)
      rw [dist_comm] at this
      linarith
    have hgrad := norm_fderiv_normalizedFn_mul_infDist_le hu hx₀ (hdiff x₀ hx₀) hT hyG
      (hdiff _ hyΩ)
    set N := ‖fderiv ℝ (normalizedFn u x₀ (2 * t) c A) y‖ with hN
    have hN0 : 0 ≤ N := norm_nonneg _
    have hNη : N * (η / 2) ≤ 1 := (mul_le_mul_of_nonneg_left hinf hN0).trans hgrad
    have hWd : DifferentiableAt ℝ (normalizedFn u x₀ (2 * t) c A) y := by
      rw [normalizedFn_eq_comp]
      exact (((hdiff _ hyΩ).sub (by fun_prop)).const_mul _).comp y
        (hasFDerivAt_johnMap c A y).differentiableAt
    have hsupp := add_fderiv_le_of_convexOn hWconv hyG hξG hWd
    have hlin : |fderiv ℝ (normalizedFn u x₀ (2 * t) c A) y (johnCenter c A x - y)| ≤ N * ρ := by
      rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ hN0)
      rw [← dist_eq_norm, dist_comm]; exact hyξ.le
    have hNρ : N * ρ ≤ (s - r) / 2 := by
      have : N * ρ = N * (η / 2) * ((s - r) / 2) := by rw [hρ]; ring
      rw [this]
      nlinarith
    refine mem_preimage_section_of_normalizedFn_lt hT hyΩ ?_
    have := (abs_le.1 hlin).1
    linarith
  -- the size estimate at `x` with `h₀ = κ (s - r)^{1/μ}`
  set h₀ := κ * (s - r) ^ μ⁻¹ with hh₀
  have hpow1 : (s - r) ^ μ⁻¹ ≤ 1 :=
    Real.rpow_le_one hsr.le (by linarith) (inv_pos.2 hμ).le
  have hh₀0 : 0 < h₀ := by positivity
  have hh₀σ : h₀ ≤ σ :=
    (mul_le_of_le_one_right hκ0.le hpow1).trans (min_le_left _ _)
  have hsize := (hincl Ω u x₀ (2 * t) c A hΩo hΩc hu hu2 hdet hx₀ hT hSb hScl hJ x hxh).2 h₀
    hh₀0 hh₀σ
  have hCh : C * h₀ ^ μ ≤ ρ := by
    have h1 : h₀ ^ μ = κ ^ μ * (s - r) := by
      rw [hh₀, Real.mul_rpow hκ0.le (by positivity), ← Real.rpow_mul hsr.le,
        inv_mul_cancel₀ hμ.ne', Real.rpow_one]
    have h2 : κ ^ μ ≤ η / (4 * C) := by
      calc κ ^ μ ≤ a ^ μ := Real.rpow_le_rpow hκ0.le (min_le_right _ _) hμ.le
        _ = η / (4 * C) := by rw [ha, Real.rpow_inv_rpow (by positivity) hμ.ne']
    rw [h1, hρ]
    calc C * (κ ^ μ * (s - r)) ≤ C * (η / (4 * C) * (s - r)) := by gcongr
      _ = η * (s - r) / 4 := by field_simp
  intro y hy
  have hyc : johnCenter c A y ∈ johnMap c A ⁻¹' mongeAmpereSection Ω u x (2 * t * h₀) := by
    rw [mem_preimage, johnMap_johnCenter c hA y, show 2 * t * h₀ = 2 * κ * (s - r) ^ μ⁻¹ * t by
      rw [hh₀]; ring]
    exact hy
  have hmem := hballρ (ball_subset_ball hCh (hsize hyc))
  rw [mem_preimage, johnMap_johnCenter c hA y, show s / 2 * (2 * t) = s * t by ring] at hmem
  exact hmem

/-- **Sections shrink to their centre** (qualitative `#size`), conditional on
`exists_abs_pow_le_volume_subdifferentialImage`
(`h28`), `exists_volume_section_bounds` (`h46`), `exists_section_half_subset_homothety_image`
(`h338`), verbatim: if `S(z, t)` is
bounded with closure in `Ω`, every neighbourhood of `z` contains a section `S(z, h)`, `h > 0`. -/
theorem exists_section_subset_of_mem_nhds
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
    (hd : 1 ≤ d) {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ)
    {Ω : Set E} {u : E → ℝ} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hu : ConvexOn ℝ Ω u)
    (hu2 : ContDiffOn ℝ 2 u Ω)
    (hdet : ∀ y ∈ Ω, lam ≤ (hessianMatrix u y).det ∧ (hessianMatrix u y).det ≤ Λ)
    {z : E} (hz : z ∈ Ω) {t : ℝ} (ht : 0 < t)
    (hSb : Bornology.IsBounded (mongeAmpereSection Ω u z t))
    (hScl : closure (mongeAmpereSection Ω u z t) ⊆ Ω) {U : Set E} (hU : U ∈ nhds z) :
    ∃ h : ℝ, 0 < h ∧ mongeAmpereSection Ω u z h ⊆ U := by
  obtain ⟨σ, C, μ, hσ, hC, hμ, hincl⟩ :=
    exists_normalized_inclusion h28 h46 h338 hd hlam hlamΛ (r := 1 / 2) (by norm_num)
      (by norm_num)
  obtain ⟨c, A, hJ⟩ := exists_isJohnNormalization_section hd hΩo hu hu2.continuousOn hz ht hSb
  have hA := hJ.det_ne_zero
  have hΦζ : johnMap c A (johnCenter c A z) = z := johnMap_johnCenter c hA z
  have hU' : johnMap c A ⁻¹' U ∈ nhds (johnCenter c A z) :=
    (continuous_johnMap c A).continuousAt.preimage_mem_nhds (by rw [hΦζ]; exact hU)
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU'
  set h := min σ ((ε / (2 * C)) ^ μ⁻¹) with hhdef
  have hh : 0 < h := lt_min hσ (by positivity)
  have hCh : C * h ^ μ < ε := by
    have h1 : h ^ μ ≤ ε / (2 * C) := by
      calc h ^ μ ≤ ((ε / (2 * C)) ^ μ⁻¹) ^ μ :=
            Real.rpow_le_rpow hh.le (min_le_right _ _) hμ.le
        _ = ε / (2 * C) := Real.rpow_inv_rpow (by positivity) hμ.ne'
    calc C * h ^ μ ≤ C * (ε / (2 * C)) := by gcongr
      _ < ε := by field_simp; linarith
  have hzr : z ∈ mongeAmpereSection Ω u z (1 / 2 * t) :=
    mem_mongeAmpereSection_self hz (by positivity)
  have hsize := (hincl Ω u z t c A hΩo hΩc hu hu2 hdet hz ht hSb hScl hJ z hzr).2 h hh
    (min_le_left _ _)
  refine ⟨t * h, by positivity, fun y hy => ?_⟩
  have hyc : johnCenter c A y ∈ johnMap c A ⁻¹' mongeAmpereSection Ω u z (t * h) := by
    rw [mem_preimage, johnMap_johnCenter c hA y]; exact hy
  have := hεU (ball_subset_ball hCh.le (hsize hyc))
  rwa [mem_preimage, johnMap_johnCenter c hA y] at this

end MongeAmpere.SectionGeometry

end
