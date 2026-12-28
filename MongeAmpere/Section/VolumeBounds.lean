/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Section.NormalizedBoundaryEstimate

/-!
# Volume of sections (Figalli, Lemma 4.6) from the `MongeAmpere` library

Adapter for `exists_volume_section_bounds`. For `S = S_t(V, x) ⋐ G` take a John normalization
`(c₀, A)` of `S` and the normalized function `Ŵ` on `U = Φ⁻¹(S)` (`B₁ ⊆ U ⊆ B_d`). The library's
boundary estimate (`exists_normalized_boundary_estimate`) gives `c ≤ |∂Ŵ(U)| ≤ C`, while the C² mass
formula gives `κλ|U| ≤ |∂Ŵ(U)| ≤ κΛ|U|` with `κ = t^{-d} (det A)²`. Since `|S| = det A · |U|`,
`|S|² = κ|U| · |U| · t^d ∈ [c|B₁|/Λ, C|B_d|/λ] · t^d`.

* `rpow_half_eq_sqrt`: `t^{d/2} = √(t^d)`;
* `volume_univ_fin_zero`: the volume of `ℝ⁰` is `1` (the case `d = 0`);
* `volume_section_bounds_pos`, `volume_section_bounds`: the statement of
  `exists_volume_section_bounds`.
-/

public section

open Set Metric MeasureTheory
open scoped ENNReal

namespace MongeAmpere.SectionVolume

open MongeAmpere.SectionGeometry MongeAmpere.Compat MongeAmpere.NormalizedDomain

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `t^{d/2} = √(t^d)` for `t ≥ 0`. -/
theorem rpow_half_eq_sqrt {t : ℝ} (ht : 0 ≤ t) (d : ℕ) : t ^ ((d : ℝ) / 2) = √(t ^ d) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht]
  ring_nf

/-- The volume of `ℝ⁰` is `1`. -/
theorem volume_univ_fin_zero : volume (univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
  have h := (PiLp.volume_preserving_ofLp (ι := Fin 0)).measure_preimage
    (s := univ) nullMeasurableSet_univ
  rw [preimage_univ] at h
  rw [h]
  rw [MeasureTheory.volume_pi, Measure.pi_univ, Fin.prod_univ_zero]

/-- **Volume of sections**, `d ≥ 1`. -/
theorem volume_section_bounds_pos (hd : 0 < d) {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (G : Set (EuclideanSpace ℝ (Fin d))) (V : EuclideanSpace ℝ (Fin d) → ℝ)
        (x : EuclideanSpace ℝ (Fin d)) (t : ℝ),
        IsOpen G → Convex ℝ G → ConvexOn ℝ G V → ContDiffOn ℝ 2 V G →
        (∀ y ∈ G, lam ≤ (hessianMatrix V y).det ∧ (hessianMatrix V y).det ≤ Λ) →
        x ∈ G → 0 < t → Bornology.IsBounded (mongeAmpereSection G V x t) →
        closure (mongeAmpereSection G V x t) ⊆ G →
        c * t ^ ((d : ℝ) / 2) ≤ (volume (mongeAmpereSection G V x t)).toReal ∧
          (volume (mongeAmpereSection G V x t)).toReal ≤ C * t ^ ((d : ℝ) / 2) := by
  have hΛ : 0 < Λ := hlam.trans_le hlamΛ
  obtain ⟨c, C, hc, hC, hbe⟩ := exists_normalized_boundary_estimate hd hlam hlamΛ
  have hvol (r : ℝ) (hr : 0 < r) : 0 < volume.real (ball (0 : E) r) :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos _ ⟨0, mem_ball_self hr⟩).ne'
      isBounded_ball.measure_lt_top.ne
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set ω₁ := volume.real (ball (0 : E) 1) with hω₁def
  set ωd := volume.real (ball (0 : E) (d : ℝ)) with hωddef
  have hω₁ : 0 < ω₁ := hvol 1 one_pos
  have hωd : 0 < ωd := hvol _ hd'
  refine ⟨√(c * ω₁ / Λ), √(C * ωd / lam), by positivity, by positivity,
    fun G V x t hGo hGc hV hV2 hdet hx ht hSb hcl => ?_⟩
  set S := mongeAmpereSection G V x t with hSdef
  obtain ⟨c₀, A, hJ⟩ := exists_isJohnNormalization_section hd hGo hV hV2.continuousOn hx ht hSb
  obtain ⟨h1, h2, -⟩ := hbe G V x t c₀ A hGo hGc hV hV2 hdet hx ht hcl hJ
  set U := johnMap c₀ A ⁻¹' S with hUdef
  have hUo : IsOpen U := isOpen_preimage_section hGo hV2.continuousOn x t c₀ A
  have hSo : IsOpen S := isOpen_mongeAmpereSection hGo hV2.continuousOn x t
  obtain ⟨h3, h4⟩ := mass_normalizedFn_bounds hGo hV hV2 hdet ht hJ subset_rfl hUo.measurableSet
  set m := volume (MongeAmpere.subgradientImage U (normalizedFn V x t c₀ A) U) with hmdef
  set κ := t⁻¹ ^ d * A.det ^ 2 with hκdef
  have hκ : 0 ≤ κ := by positivity
  set u := volume.real U with hudef
  have hUfin : volume U ≠ ⊤ := (measure_mono hJ.2.2).trans_lt measure_ball_lt_top |>.ne
  have hu1 : ω₁ ≤ u := measureReal_mono hJ.2.1 hUfin
  have hu2 : u ≤ ωd := measureReal_mono hJ.2.2 measure_ball_lt_top.ne
  have hmfin : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2
  have r1 : c ≤ m.toReal := (ENNReal.ofReal_le_iff_le_toReal hmfin).1 h1
  have r2 : m.toReal ≤ C := ENNReal.toReal_le_of_le_ofReal hC.le h2
  have r3 : κ * lam * u ≤ m.toReal := by
    have := ENNReal.toReal_mono hmfin h3
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  have r4 : m.toReal ≤ κ * Λ * u := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hUfin) h4
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  have hS : volume.real S = A.det * u := volume_eq_det_mul hJ hSo.measurableSet
  have hsq : (A.det * u) ^ 2 = κ * u * u * t ^ d := by
    rw [hκdef, inv_pow]
    field_simp
  have hS0 : 0 ≤ volume.real S := measureReal_nonneg
  have hSsq : (volume (mongeAmpereSection G V x t)).toReal = √((A.det * u) ^ 2) := by
    rw [← hS, Real.sqrt_sq hS0]
    rfl
  have htd : 0 ≤ t ^ d := by positivity
  rw [hSsq, hsq, rpow_half_eq_sqrt ht.le, ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_mul (by positivity)]
  have hu0 : 0 < u := hω₁.trans_le hu1
  constructor
  · refine Real.sqrt_le_sqrt ?_
    have hκu : c / Λ ≤ κ * u := by
      rw [div_le_iff₀ hΛ]; nlinarith
    calc c * ω₁ / Λ * t ^ d = c / Λ * ω₁ * t ^ d := by ring
      _ ≤ κ * u * u * t ^ d := by gcongr
  · refine Real.sqrt_le_sqrt ?_
    have hκu : κ * u ≤ C / lam := by
      rw [le_div_iff₀ hlam]; nlinarith
    calc κ * u * u * t ^ d ≤ C / lam * ωd * t ^ d := by
          gcongr
      _ = C * ωd / lam * t ^ d := by ring

/-- Figalli, Lemma 4.6 (volume of sections), the statement of `exists_volume_section_bounds`.
For
`d = 0` every section containing `x` is the whole one-point space, of volume `1 = t^0`. -/
theorem volume_section_bounds {d : ℕ} {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (G : Set (EuclideanSpace ℝ (Fin d))) (V : EuclideanSpace ℝ (Fin d) → ℝ)
        (x : EuclideanSpace ℝ (Fin d)) (t : ℝ),
        IsOpen G → Convex ℝ G → ConvexOn ℝ G V → ContDiffOn ℝ 2 V G →
        (∀ y ∈ G, lam ≤ (hessianMatrix V y).det ∧ (hessianMatrix V y).det ≤ Λ) →
        x ∈ G → 0 < t → Bornology.IsBounded (mongeAmpereSection G V x t) →
        closure (mongeAmpereSection G V x t) ⊆ G →
        c * t ^ ((d : ℝ) / 2) ≤ (volume (mongeAmpereSection G V x t)).toReal ∧
          (volume (mongeAmpereSection G V x t)).toReal ≤ C * t ^ ((d : ℝ) / 2) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, 1, one_pos, one_pos, fun G V x t _ _ _ _ _ hx ht _ _ => ?_⟩
    have hS : mongeAmpereSection G V x t = univ := eq_univ_of_forall fun y => by
      rw [Subsingleton.elim y x]
      exact mem_mongeAmpereSection_self hx ht
    rw [hS, volume_univ_fin_zero]
    simp
  · exact volume_section_bounds_pos hd hlam hlamΛ

end MongeAmpere.SectionVolume

end
