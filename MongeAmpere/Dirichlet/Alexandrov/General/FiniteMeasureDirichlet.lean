/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Compat.Measure
public import MongeAmpere.Dirichlet.Alexandrov.General.FiniteMeasureComparison
public import MongeAmpere.Dirichlet.Alexandrov.General.FiniteMeasureExistence
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The Dirichlet problem in the Aleksandrov sense (Figalli, Theorem 2.13)

Assembly of `existsUnique_dirichlet_isMongeAmpereMeasure` from the comparison principle
(`Dirichlet/Alexandrov/General/FiniteMeasureComparison.lean`) and the existence theorem for
`μ(Ω) ≤ |Ω|` (`Dirichlet/Alexandrov/General/FiniteMeasureExistence.lean`):

* `volume_subdifferentialImage_add_affine`: adding an affine function translates every
  subgradient, so it does not change Monge–Ampère measures; this reduces `u = ℓ` on `∂Ω` to
  `u = 0`;
* `exists_alexandrov_solution_finite`: existence for every finite `μ`, by solving for
  `cⁿ μ` with `cⁿ μ(Ω) ≤ |Ω|` and dividing the solution by `c` (subgradients scale by `c⁻¹`);
* `dirichlet_existsUnique`: the statement of `existsUnique_dirichlet_isMongeAmpereMeasure` (`d ≥ 1`;
  `Ω = ∅` separately).
-/

public section

open MeasureTheory Set Metric MongeAmpere
open scoped NNReal ENNReal InnerProductSpace Pointwise

namespace MongeAmpere.AlexandrovDirichlet

variable {d : ℕ}

/-- An affine function on `ℝ^d` is `x ↦ ⟪L, x⟫ + const`. -/
theorem exists_inner_sub_affine (ℓ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    ∃ L : EuclideanSpace ℝ (Fin d), ∀ x y, ℓ y - ℓ x = ⟪L, y - x⟫_ℝ := by
  refine ⟨(InnerProductSpace.toDual ℝ _).symm (LinearMap.toContinuousLinearMap ℓ.linear),
    fun x y ↦ ?_⟩
  rw [InnerProductSpace.toDual_symm_apply, LinearMap.coe_toContinuousLinearMap',
    ← vsub_eq_sub y x, ℓ.linear_apply_vsub]
  rfl

/-- Adding an affine function translates every subgradient image. -/
theorem subdifferentialImage_add_affine (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (ℓ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    {L : EuclideanSpace ℝ (Fin d)} (hL : ∀ x y, ℓ y - ℓ x = ⟪L, y - x⟫_ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    subdifferentialImage Ω (fun x ↦ w x + ℓ x) A =
      (fun p ↦ p + L) '' subdifferentialImage Ω w A := by
  ext p
  simp only [subdifferentialImage, subdifferential, mem_iUnion, mem_ofPred_eq, mem_image,
    exists_prop]
  constructor
  · rintro ⟨x, hxA, hp⟩
    refine ⟨p - L, ⟨x, hxA, fun y hy ↦ ?_⟩, sub_add_cancel p L⟩
    have h1 := hp y hy
    have h2 := hL x y
    rw [inner_sub_left]
    linarith only [h1, h2]
  · rintro ⟨q, ⟨x, hxA, hq⟩, rfl⟩
    refine ⟨x, hxA, fun y hy ↦ ?_⟩
    have h1 := hq y hy
    have h2 := hL x y
    rw [inner_add_left]
    linarith only [h1, h2]

/-- Adding an affine function does not change the Monge–Ampère measure. -/
theorem volume_subdifferentialImage_add_affine (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (ℓ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    volume (subdifferentialImage Ω (fun x ↦ w x + ℓ x) A) =
      volume (subdifferentialImage Ω w A) := by
  obtain ⟨L, hL⟩ := exists_inner_sub_affine ℓ
  rw [subdifferentialImage_add_affine Ω w ℓ hL, image_add_right, measure_preimage_add_right]

/-- An affine function is convex and concave on every convex set. -/
theorem convexOn_sub_affine {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ConvexOn ℝ Ω u)
    (ℓ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) : ConvexOn ℝ Ω (fun x ↦ u x - ℓ x) := by
  refine ⟨hu.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := hu.2 hx hy ha hb hab
  have h2 : ℓ (a • x + b • y) = a • ℓ x + b • ℓ y := Convex.combo_affine_apply hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  rw [h2]
  nlinarith only [h1]

theorem convexOn_add_affine {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ConvexOn ℝ Ω u)
    (ℓ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) : ConvexOn ℝ Ω (fun x ↦ u x + ℓ x) := by
  refine ⟨hu.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := hu.2 hx hy ha hb hab
  have h2 : ℓ (a • x + b • y) = a • ℓ x + b • ℓ y := Convex.combo_affine_apply hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  rw [h2]
  nlinarith only [h1]

/-- **Existence** for every measure finite on `Ω`: solve for `cⁿ μ` with `cⁿ μ(Ω) ≤ |Ω|`
(`exists_alexandrov_solution_measure`) and divide the solution by `c`. -/
theorem exists_alexandrov_solution_finite [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_convex : Convex ℝ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ Ω ≠ ∞) :
    ∃ w : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn w (closure Ω) ∧ ConvexOn ℝ Ω w ∧
      IsAlexandrovMeasure Ω w (μ.restrict Ω) ∧ ∀ x ∈ frontier Ω, w x = 0 := by
  set m := (μ Ω).toReal
  set V := (volume Ω).toReal
  have hVfin : volume Ω ≠ ∞ := hΩ_bdd.measure_lt_top.ne
  have hV : 0 < V := ENNReal.toReal_pos (hΩ_open.measure_pos volume hΩ_ne).ne' hVfin
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  set c := min 1 (V / (m + 1))
  have hc0 : 0 < c := lt_min one_pos (by positivity)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcm : c ^ d * m ≤ V := by
    have h1 : c ^ d ≤ c := pow_le_of_le_one hc0.le hc1 (NeZero.ne d)
    have h2 : c ≤ V / (m + 1) := min_le_right _ _
    have h3 : V / (m + 1) * m ≤ V := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith only [hV, hm]
    calc c ^ d * m ≤ c * m := mul_le_mul_of_nonneg_right h1 hm
      _ ≤ V / (m + 1) * m := mul_le_mul_of_nonneg_right h2 hm
      _ ≤ V := h3
  set ν : Measure (EuclideanSpace ℝ (Fin d)) := ENNReal.ofReal (c ^ d) • μ
  have hνΩ : ν Ω ≤ volume Ω := by
    rw [smul_apply, smul_eq_mul, ← ENNReal.ofReal_toReal hμ,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_toReal hVfin]
    exact ENNReal.ofReal_le_ofReal hcm
  obtain ⟨W, hWc, hW, hWA, hWf⟩ :=
    exists_alexandrov_solution_measure hΩ_open hΩ_ne hΩ_convex hΩ_bdd hνΩ
  have hci : 0 < c⁻¹ := inv_pos.mpr hc0
  refine ⟨fun z ↦ c⁻¹ * W z - 0, (continuousOn_const.mul hWc).sub continuousOn_const, ?_, ?_,
    fun x hx ↦ by simp [hWf x hx]⟩
  · have h := (hW.smul hci.le).sub (concaveOn_const (0 : ℝ) hW.1)
    convert h using 1
  · intro E hE
    rw [MongeAmpere.subgradientImage_smul_sub hci, Measure.addHaar_smul,
      finrank_euclideanSpace, Fintype.card_fin, abs_of_pos (pow_pos hci d), ← hWA E hE,
      Measure.restrict_smul, smul_apply, smul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), inv_pow, inv_mul_cancel₀ (pow_pos hc0 d).ne',
      ENNReal.ofReal_one, one_mul]

/-- Figalli, Theorem 2.13: existence and uniqueness for the Dirichlet problem in the
Aleksandrov sense with a finite measure and affine boundary values. -/
theorem dirichlet_existsUnique {d : ℕ} (hd : 1 ≤ d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_convex : Convex ℝ Ω)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (hμ : μ Ω < ⊤)
    (ℓ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    (∃ u : EuclideanSpace ℝ (Fin d) → ℝ, ConvexOn ℝ Ω u ∧ ContinuousOn u (closure Ω) ∧
      IsMongeAmpereMeasure Ω u μ ∧ ∀ x ∈ frontier Ω, u x = ℓ x) ∧
    ∀ u v : EuclideanSpace ℝ (Fin d) → ℝ,
      ConvexOn ℝ Ω u → ContinuousOn u (closure Ω) → IsMongeAmpereMeasure Ω u μ →
      (∀ x ∈ frontier Ω, u x = ℓ x) →
      ConvexOn ℝ Ω v → ContinuousOn v (closure Ω) → IsMongeAmpereMeasure Ω v μ →
      (∀ x ∈ frontier Ω, v x = ℓ x) →
      EqOn u v (closure Ω) := by
  have : NeZero d := ⟨by omega⟩
  have hΩm : MeasurableSet Ω := hΩ_open.measurableSet
  have hℓc : Continuous ℓ := ℓ.continuous_of_finiteDimensional
  have hred (u : EuclideanSpace ℝ (Fin d) → ℝ) (hu : ConvexOn ℝ Ω u)
      (huc : ContinuousOn u (closure Ω)) (hμu : IsMongeAmpereMeasure Ω u μ)
      (hfr : ∀ x ∈ frontier Ω, u x = ℓ x) :
      ContinuousOn (fun x ↦ u x - ℓ x) (closure Ω) ∧ ConvexOn ℝ Ω (fun x ↦ u x - ℓ x) ∧
        IsAlexandrovMeasure Ω (fun x ↦ u x - ℓ x) (μ.restrict Ω) ∧
        ∀ x ∈ frontier Ω, u x - ℓ x = 0 := by
    refine ⟨huc.sub hℓc.continuousOn, convexOn_sub_affine hu ℓ, ?_,
      fun x hx ↦ by rw [hfr x hx, sub_self]⟩
    rw [← Compat.isMongeAmpereMeasure_iff_isAlexandrovMeasure_restrict hΩm]
    intro A hAΩ hA
    rw [← hμu A hAΩ hA, ← volume_subdifferentialImage_add_affine Ω (fun x ↦ u x - ℓ x) ℓ A]
    simp only [sub_add_cancel]
  refine ⟨?_, ?_⟩
  · rcases Ω.eq_empty_or_nonempty with hΩe | hΩne
    · subst hΩe
      refine ⟨fun x ↦ ℓ x, ⟨convex_empty, fun x hx ↦ (notMem_empty x hx).elim⟩, by simp,
        fun A hA _ ↦ ?_, by simp⟩
      rw [subset_empty_iff.mp hA]
      simp [subdifferentialImage]
    · obtain ⟨w, hwc, hw, hwA, hwf⟩ :=
        exists_alexandrov_solution_finite hΩ_open hΩne hΩ_convex hΩ_bdd hμ.ne
      refine ⟨fun x ↦ w x + ℓ x, convexOn_add_affine hw ℓ, hwc.add hℓc.continuousOn, ?_,
        fun x hx ↦ by simp [hwf x hx]⟩
      intro A hAΩ hA
      rw [volume_subdifferentialImage_add_affine,
        (Compat.isMongeAmpereMeasure_iff_isAlexandrovMeasure_restrict hΩm).mpr hwA A hAΩ hA]
  · intro u v hu huc hμu hfu hv hvc hμv hfv x hx
    obtain ⟨a1, a2, a3, a4⟩ := hred u hu huc hμu hfu
    obtain ⟨b1, b2, b3, b4⟩ := hred v hv hvc hμv hfv
    have h := eqOn_of_isAlexandrovMeasure hΩ_open hΩ_bdd hμ.ne a1 a2 a3 a4 b1 b2 b3 b4 hx
    simp only at h
    linarith only [h]

end MongeAmpere.AlexandrovDirichlet

end
