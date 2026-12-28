/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Section.JohnDeterminantBounds

/-!
# Depth of normalized sections

The depth estimate ([Le] Thm 2.7, [G] Thm 1.4.2). Aleksandrov's maximum principle is the proved
input `exists_abs_pow_le_volume_subdifferentialImage`, a verbatim premise (`h28`) of every result
here:

* `exists_depth` (premise `h28`): for a convex `C²` function `w` on an open convex `G ⊆ B_R`,
  continuous on `Ḡ`, `w = 0` on `∂G`, `det D²w ≤ Λ`: `c |w(z)|^d ≤ dist(z, ∂G)`,
  `c = c(d, R, Λ) > 0` (the Monge–Ampère mass is `|∂w(G)| = ∫_G det D²w ≤ Λ |B_R|`,
  `volume_subdifferentialImage`);
* `infDist_compl_eq_infDist_frontier`: for open `G ≠ univ`, `dist(z, Gᶜ) = dist(z, ∂G)`;
* `exists_depth_section` (premises `h28`, `h46`): for a John normalization of a compactly contained
  section `S_t(u, x)`, `c₁ |Ŵ(z)|^d ≤ dist(z, (Φ⁻¹ S_t)ᶜ)` and, for `0 ≤ s ≤ 1`,
  `dist(Φ⁻¹ S_{st}(u, x), (Φ⁻¹ S_t(u, x))ᶜ) ≥ c₁ (1 - s)^d`, with `c₁` depending only on `d, λ, Λ`.
-/

public section

open Set Metric MeasureTheory
open scoped ENNReal

namespace MongeAmpere.SectionGeometry

open MongeAmpere.Compat

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- For an open `G ≠ univ` and `z ∈ G`, the distance to the complement is the distance to the
frontier. -/
theorem infDist_compl_eq_infDist_frontier {G : Set E} (hG : IsOpen G) (hne : G ≠ univ) {z : E}
    (hz : z ∈ G) : infDist z Gᶜ = infDist z (frontier G) := by
  obtain ⟨y, hy, hyd⟩ := exists_mem_frontier_infDist_compl_eq_dist hz hne
  refine le_antisymm ?_ (hyd ▸ infDist_le_dist_of_mem hy)
  refine infDist_le_infDist_of_subset (fun w hw => ?_) ⟨y, hy⟩
  rw [hG.frontier_eq] at hw
  exact hw.2

/-- A set contained in a ball is not the whole space (`d ≥ 1`). -/
theorem ne_univ_of_subset_ball (hd : 1 ≤ d) {G : Set E} {R : ℝ} (hG : G ⊆ ball 0 R) :
    G ≠ univ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rintro rfl
  exact NormedSpace.unbounded_univ ℝ E (isBounded_ball.subset hG)

/-- **Depth estimate** on a domain `G ⊆ B_R`, conditional on the proved input
`exists_abs_pow_le_volume_subdifferentialImage` (premise `h28`, verbatim):
`c |w(z)|^d ≤ dist(z, ∂G)` with `c = c(d, R, Λ) > 0`. -/
theorem exists_depth
    (h28 : ∀ {d : ℕ}, 1 ≤ d →
      ∃ C : ℝ, ∀ (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ),
        IsOpen Ω → Bornology.IsBounded Ω → Convex ℝ Ω →
        ConvexOn ℝ Ω u → ContinuousOn u (closure Ω) → (∀ x ∈ frontier Ω, u x = 0) →
        ∀ x ∈ Ω, ENNReal.ofReal (|u x| ^ d) ≤
          ENNReal.ofReal (C * Metric.diam Ω ^ (d - 1) * Metric.infDist x (frontier Ω)) *
            volume (subdifferentialImage Ω u Ω))
    (hd : 1 ≤ d) {R Λ : ℝ} (hR : 0 < R) (hΛ : 0 ≤ Λ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (G : Set E) (w : E → ℝ),
      IsOpen G → Convex ℝ G → G ⊆ ball 0 R → ConvexOn ℝ G w → ContDiffOn ℝ 2 w G →
      ContinuousOn w (closure G) → (∀ z ∈ frontier G, w z = 0) →
      (∀ z ∈ G, (hessianMatrix w z).det ≤ Λ) →
      ∀ z ∈ G, c * |w z| ^ d ≤ infDist z (frontier G) := by
  obtain ⟨C, hC⟩ := h28 hd
  set V := volume.real (ball (0 : E) R) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  set K := max C 0 * (2 * R) ^ (d - 1) * (Λ * V) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨1 / (K + 1), by positivity, fun G w hGo hGc hGR hw hw2 hwc hfr hdet z hz => ?_⟩
  have hGb : Bornology.IsBounded G := isBounded_ball.subset hGR
  have h := hC G w hGo hGb hGc hw hwc hfr z hz
  -- the Monge–Ampère mass
  have hmass : volume (subdifferentialImage G w G) ≤ ENNReal.ofReal (Λ * V) := by
    rw [volume_subdifferentialImage hGo hGc hw hw2 subset_rfl hGo.measurableSet]
    calc ∫⁻ x in G, ENNReal.ofReal (hessianMatrix w x).det ≤ ∫⁻ _ in G, ENNReal.ofReal Λ :=
          setLIntegral_mono' hGo.measurableSet fun x hx => ENNReal.ofReal_le_ofReal (hdet x hx)
      _ = ENNReal.ofReal Λ * volume G := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal Λ * volume (ball (0 : E) R) := by gcongr
      _ = ENNReal.ofReal (Λ * V) := by
          rw [ENNReal.ofReal_mul hΛ, hV, measureReal_def,
            ENNReal.ofReal_toReal isBounded_ball.measure_lt_top.ne]
  -- the geometric factor
  have hdist0 : 0 ≤ infDist z (frontier G) := infDist_nonneg
  have hdiam : diam G ≤ 2 * R := (diam_mono hGR isBounded_ball).trans (diam_ball hR.le)
  have hgeo : C * diam G ^ (d - 1) * infDist z (frontier G) ≤
      max C 0 * (2 * R) ^ (d - 1) * infDist z (frontier G) := by
    refine mul_le_mul_of_nonneg_right ?_ hdist0
    calc C * diam G ^ (d - 1) ≤ max C 0 * diam G ^ (d - 1) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg diam_nonneg _)
      _ ≤ max C 0 * (2 * R) ^ (d - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ diam_nonneg hdiam _) (le_max_right _ _)
  have hg0 : 0 ≤ max C 0 * (2 * R) ^ (d - 1) * infDist z (frontier G) := by positivity
  have hmain : ENNReal.ofReal (|w z| ^ d) ≤
      ENNReal.ofReal (max C 0 * (2 * R) ^ (d - 1) * infDist z (frontier G) * (Λ * V)) := by
    rw [ENNReal.ofReal_mul hg0]
    exact h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hgeo) hmass)
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hmain
  have hK' : max C 0 * (2 * R) ^ (d - 1) * infDist z (frontier G) * (Λ * V) =
      K * infDist z (frontier G) := by rw [hK]; ring
  rw [hK'] at hreal
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  calc |w z| ^ d ≤ K * infDist z (frontier G) := hreal
    _ ≤ (K + 1) * infDist z (frontier G) := by nlinarith

/-- **Depth of normalized sections**, conditional on `exists_abs_pow_le_volume_subdifferentialImage`
(`h28`) and
`exists_volume_section_bounds` (`h46`), both verbatim: there is `c₁ > 0` depending only on `d, λ, Λ`
such that
for every John normalization `(c, A)` of a compactly contained section `S = S_t(u, x)`, with
`G = Φ⁻¹(S)`: `c₁ |Ŵ(z)|^d ≤ dist(z, Gᶜ)` on `G`, and `c₁ (1 - s)^d ≤ dist(z, Gᶜ)` for
`z ∈ Φ⁻¹(S_{st}(u, x))`, `0 ≤ s ≤ 1`. -/
theorem exists_depth_section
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
    (hd : 1 ≤ d) {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ (Ω : Set E) (u : E → ℝ) (x : E) (t : ℝ) (c : E) (A : Mat),
        IsOpen Ω → Convex ℝ Ω → ConvexOn ℝ Ω u → ContDiffOn ℝ 2 u Ω →
        (∀ y ∈ Ω, lam ≤ (hessianMatrix u y).det ∧ (hessianMatrix u y).det ≤ Λ) →
        x ∈ Ω → 0 < t → Bornology.IsBounded (mongeAmpereSection Ω u x t) →
        closure (mongeAmpereSection Ω u x t) ⊆ Ω →
        IsJohnNormalization (mongeAmpereSection Ω u x t) c A →
        (∀ z ∈ johnMap c A ⁻¹' mongeAmpereSection Ω u x t,
          c₁ * |normalizedFn u x t c A z| ^ d ≤
            infDist z (johnMap c A ⁻¹' mongeAmpereSection Ω u x t)ᶜ) ∧
        (∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ z ∈ johnMap c A ⁻¹' mongeAmpereSection Ω u x (s * t),
          c₁ * (1 - s) ^ d ≤ infDist z (johnMap c A ⁻¹' mongeAmpereSection Ω u x t)ᶜ) := by
  have hd0 : 0 < d := hd
  obtain ⟨lam', Λ', hlam', hlam'Λ', hW⟩ :=
    exists_det_hessian_normalizedFn_bounds h46 hd0 hlam hlamΛ
  obtain ⟨c₁, hc₁, hdepth⟩ := exists_depth h28 hd (R := d) (by exact_mod_cast hd0)
    (hlam'.le.trans hlam'Λ')
  refine ⟨c₁, hc₁, fun Ω u x t c A hΩo hΩc hu hu2 hdet hx ht hSb hScl hJ => ?_⟩
  set G := johnMap c A ⁻¹' mongeAmpereSection Ω u x t with hGdef
  have hA := hJ.det_ne_zero
  have huc : ContinuousOn u Ω := hu2.continuousOn
  have hGo : IsOpen G := isOpen_preimage_section hΩo huc x t c A
  have hGΩ : G ⊆ johnMap c A ⁻¹' Ω := preimage_mono (mongeAmpereSection_subset _ _ _ _)
  have hGc : Convex ℝ G := convex_preimage_section hu x t c A
  have hconv : ConvexOn ℝ G (normalizedFn u x t c A) :=
    (convexOn_normalizedFn hu x ht c A).subset hGΩ hGc
  have hcd : ContDiffOn ℝ 2 (normalizedFn u x t c A) G :=
    (contDiffOn_normalizedFn hu2 x t c A).mono hGΩ
  have hcont : ContinuousOn (normalizedFn u x t c A) (closure G) :=
    (continuousOn_normalizedFn huc x t c A).mono (closure_preimage_section_subset hScl c hA)
  have hfr : ∀ z ∈ frontier G, normalizedFn u x t c A z = 0 := fun z hz =>
    normalizedFn_eq_zero_of_mem_frontier hΩo huc hScl hA hz
  have hdetW : ∀ z ∈ G, (hessianMatrix (normalizedFn u x t c A) z).det ≤ Λ' := fun z hz =>
    (hW Ω u x t c A hΩo hΩc hu hu2 hdet hx ht hSb hScl hJ z hz).2
  have hne : G ≠ univ := ne_univ_of_subset_ball hd hJ.2.2
  have hfirst : ∀ z ∈ G, c₁ * |normalizedFn u x t c A z| ^ d ≤ infDist z Gᶜ := fun z hz => by
    rw [infDist_compl_eq_infDist_frontier hGo hne hz]
    exact hdepth G _ hGo hGc hJ.2.2 hconv hcd hcont hfr hdetW z hz
  refine ⟨hfirst, fun s hs0 hs1 z hz => ?_⟩
  have hzG : z ∈ G :=
    preimage_mono (mongeAmpereSection_mono (by nlinarith)) hz
  have hlt := normalizedFn_lt_of_mem_section ht hz
  have habs : 1 - s ≤ |normalizedFn u x t c A z| := by
    rw [abs_of_neg (normalizedFn_neg ht hzG)]; linarith
  calc c₁ * (1 - s) ^ d ≤ c₁ * |normalizedFn u x t c A z| ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) habs d) hc₁.le
    _ ≤ _ := hfirst z hzG

end MongeAmpere.SectionGeometry

end
