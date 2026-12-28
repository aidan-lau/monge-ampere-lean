/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Section.JohnMapCovariance
public import MongeAmpere.Convex.JohnEllipsoid.Volume

/-!
# Determinant bounds of the normalized section

The rescaling part of the section normalization. The volume bound
(`c t^{d/2} ≤ |S_t(u, x)| ≤ C t^{d/2}`) is the proved input `exists_volume_section_bounds`, which
enters every result here as a verbatim premise (`h46`):

* `exists_det_john_bounds`: for a John normalization `(c, A)` of a compactly contained section,
  `c₀ t^{d/2} ≤ det A ≤ C₀ t^{d/2}` (the volume of `S` is between `det A |B₁|` and `det A |B_d|`,
  `det_bounds_of_ball_image_subset`);
* `exists_det_hessian_normalizedFn_bounds`: the normalized function `Ŵ` has `λ' ≤ det D²Ŵ ≤ Λ'` on
  `Φ⁻¹(S)` with `λ', Λ'` depending only on `d, λ, Λ` (`det D²Ŵ = t^{-d} (det A)² det D²u`,
  `det_hessianMatrix_normalizedFn`).

The universal constants are produced before the data (`∃ constants, ∀ data`).
-/

public section

open Set Metric MeasureTheory

namespace MongeAmpere.SectionGeometry

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- **Determinant of the John matrix** of a section, conditional on the proved input
`exists_volume_section_bounds` (premise `h46`, verbatim): `c₀ t^{d/2} ≤ det A ≤ C₀ t^{d/2}`,
`c₀ ≤ C₀`, with `c₀, C₀` depending only on `d, λ, Λ`. -/
theorem exists_det_john_bounds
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
    (hd : 0 < d) {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
      ∀ (Ω : Set E) (u : E → ℝ) (x : E) (t : ℝ) (c : E) (A : Mat),
        IsOpen Ω → Convex ℝ Ω → ConvexOn ℝ Ω u → ContDiffOn ℝ 2 u Ω →
        (∀ y ∈ Ω, lam ≤ (hessianMatrix u y).det ∧ (hessianMatrix u y).det ≤ Λ) →
        x ∈ Ω → 0 < t → Bornology.IsBounded (mongeAmpereSection Ω u x t) →
        closure (mongeAmpereSection Ω u x t) ⊆ Ω →
        IsJohnNormalization (mongeAmpereSection Ω u x t) c A →
        c₀ * t ^ ((d : ℝ) / 2) ≤ A.det ∧ A.det ≤ C₀ * t ^ ((d : ℝ) / 2) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hvol⟩ := h46 (d := d) hlam hlamΛ
  have hv (r : ℝ) (hr : 0 < r) : 0 < volume.real (ball (0 : E) r) :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos _ ⟨0, mem_ball_self hr⟩).ne'
      isBounded_ball.measure_lt_top.ne
  have hvd := hv (d : ℝ) (by exact_mod_cast hd)
  have hv₁ := hv 1 one_pos
  refine ⟨c₁ / volume.real (ball (0 : E) (d : ℝ)),
    max (c₁ / volume.real (ball (0 : E) (d : ℝ))) (C₁ / volume.real (ball (0 : E) 1)),
    div_pos hc₁ hvd, le_max_left _ _,
    fun Ω u x t c A hΩo hΩc hu hu2 hdet hx ht hSb hScl hJ => ?_⟩
  obtain ⟨hlo, hhi⟩ := hvol Ω u x t hΩo hΩc hu hu2 hdet hx ht hSb hScl
  obtain ⟨hlower, hupper⟩ := det_bounds_of_ball_image_subset hd hJ.1 hSb hJ.image_ball_subset
    hJ.subset_image_ball
  have htd : 0 ≤ t ^ ((d : ℝ) / 2) := by positivity
  refine ⟨?_, ?_⟩
  · rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right hlo hvd.le).trans hlower
  · refine hupper.trans ?_
    calc volume.real (mongeAmpereSection Ω u x t) / volume.real (ball (0 : E) 1)
        ≤ C₁ * t ^ ((d : ℝ) / 2) / volume.real (ball (0 : E) 1) :=
          div_le_div_of_nonneg_right hhi hv₁.le
      _ = C₁ / volume.real (ball (0 : E) 1) * t ^ ((d : ℝ) / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) htd

/-- `(t^{d/2})² = t^d`. -/
theorem rpow_half_sq {t : ℝ} (ht : 0 ≤ t) (d : ℕ) : (t ^ ((d : ℝ) / 2)) ^ 2 = t ^ d := by
  rw [← Real.rpow_natCast (t ^ ((d : ℝ) / 2)), ← Real.rpow_mul ht, ← Real.rpow_natCast]
  congr 1
  push_cast
  ring

/-- **Determinant bounds of the normalized function**, conditional on `exists_volume_section_bounds`
(premise `h46`, verbatim): there are `0 < λ' ≤ Λ'` depending only on `d, λ, Λ` such that for every
John normalization `(c, A)` of a compactly contained section `S_t(u, x)`,
`λ' ≤ det D²Ŵ ≤ Λ'` on `Φ⁻¹(S_t(u, x))`. -/
theorem exists_det_hessian_normalizedFn_bounds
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
    (hd : 0 < d) {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    ∃ lam' Λ' : ℝ, 0 < lam' ∧ lam' ≤ Λ' ∧
      ∀ (Ω : Set E) (u : E → ℝ) (x : E) (t : ℝ) (c : E) (A : Mat),
        IsOpen Ω → Convex ℝ Ω → ConvexOn ℝ Ω u → ContDiffOn ℝ 2 u Ω →
        (∀ y ∈ Ω, lam ≤ (hessianMatrix u y).det ∧ (hessianMatrix u y).det ≤ Λ) →
        x ∈ Ω → 0 < t → Bornology.IsBounded (mongeAmpereSection Ω u x t) →
        closure (mongeAmpereSection Ω u x t) ⊆ Ω →
        IsJohnNormalization (mongeAmpereSection Ω u x t) c A →
        ∀ z ∈ johnMap c A ⁻¹' mongeAmpereSection Ω u x t,
          lam' ≤ (hessianMatrix (normalizedFn u x t c A) z).det ∧
            (hessianMatrix (normalizedFn u x t c A) z).det ≤ Λ' := by
  obtain ⟨c₀, C₀, hc₀, hc₀C₀, hJdet⟩ := exists_det_john_bounds h46 hd hlam hlamΛ
  refine ⟨lam * c₀ ^ 2, Λ * C₀ ^ 2, by positivity,
    mul_le_mul hlamΛ (pow_le_pow_left₀ hc₀.le hc₀C₀ 2) (by positivity) (hlam.le.trans hlamΛ),
    fun Ω u x t c A hΩo hΩc hu hu2 hdet hx ht hSb hScl hJ z hz => ?_⟩
  obtain ⟨hAlo, hAhi⟩ := hJdet Ω u x t c A hΩo hΩc hu hu2 hdet hx ht hSb hScl hJ
  have hzΩ : johnMap c A z ∈ Ω := hz.1
  obtain ⟨hdlo, hdhi⟩ := hdet _ hzΩ
  rw [det_hessianMatrix_normalizedFn hΩo hu2 x t c hJ.isSymm hJ.det_ne_zero hzΩ]
  set τ := t ^ ((d : ℝ) / 2) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ2 : t⁻¹ ^ d * τ ^ 2 = 1 := by
    rw [hτ, rpow_half_sq ht.le, inv_pow, inv_mul_cancel₀ (pow_pos ht d).ne']
  have hA0 : 0 ≤ A.det := (mul_pos hc₀ hτ0).le.trans hAlo
  have hti : 0 ≤ t⁻¹ ^ d := by positivity
  -- `(c₀ τ)² ≤ (det A)² ≤ (C₀ τ)²`
  have hsq_lo : (c₀ * τ) ^ 2 ≤ A.det ^ 2 := pow_le_pow_left₀ (by positivity) hAlo 2
  have hsq_hi : A.det ^ 2 ≤ (C₀ * τ) ^ 2 := pow_le_pow_left₀ hA0 hAhi 2
  have hk_lo : c₀ ^ 2 ≤ t⁻¹ ^ d * A.det ^ 2 := by
    calc c₀ ^ 2 = t⁻¹ ^ d * (c₀ * τ) ^ 2 := by rw [mul_pow, mul_left_comm, hτ2, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq_lo hti
  have hk_hi : t⁻¹ ^ d * A.det ^ 2 ≤ C₀ ^ 2 := by
    calc t⁻¹ ^ d * A.det ^ 2 ≤ t⁻¹ ^ d * (C₀ * τ) ^ 2 := mul_le_mul_of_nonneg_left hsq_hi hti
      _ = C₀ ^ 2 := by rw [mul_pow, mul_left_comm, hτ2, mul_one]
  constructor
  · calc lam * c₀ ^ 2 = c₀ ^ 2 * lam := mul_comm _ _
      _ ≤ t⁻¹ ^ d * A.det ^ 2 * (hessianMatrix u (johnMap c A z)).det :=
          mul_le_mul hk_lo hdlo hlam.le (by positivity)
  · calc t⁻¹ ^ d * A.det ^ 2 * (hessianMatrix u (johnMap c A z)).det ≤ C₀ ^ 2 * Λ :=
          mul_le_mul hk_hi hdhi (hlam.le.trans hdlo) (by positivity)
      _ = Λ * C₀ ^ 2 := mul_comm _ _

end MongeAmpere.SectionGeometry

end
