/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.LinearizedHarnack.SectionDoubling
public import MongeAmpere.LinearizedHarnack.SectionMeasureEstimate

/-!
# The critical density estimate

[Le] (N. Q. Le, arXiv:1603.04763) Proposition 5.1 with `b = c = f = 0`, for supersolutions of
`L_u v = ∑ᵢⱼ (cof D²u)ᵀᵢⱼ ∂ᵢⱼv` on an arbitrary compactly contained section.

* `exists_critical_density`: conditional on `exists_abs_pow_le_volume_subdifferentialImage` (`h28`),
  `exists_volume_section_bounds` (`h46`), `existsUnique_dirichlet_isMongeAmpereMeasure` (`h213`),
  `contactSet_eq_singleton_or_exposedPoints_eq_empty` (`h410`),
  `exists_interior_c2Alpha_bound_of_isMongeAmpereMeasure` (`hcaf`),
  `exists_section_half_subset_homothety_image` (`h338`), all verbatim: universal `δ ∈ (0, 1)`,
  `M > 1` such that, if `S(x₀, 2t)` is bounded with `closure S(x₀, 2t) ⊆ Ω`, `v ∈ C²(S(x₀, 2t))`,
  `v ≥ 0` and `L_u v ≤ 0` in `S(x₀, 2t)`, then for every `k : ℕ`,
  `|{v > M^{k+1}} ∩ S(x₀, t)| > (1 - δ)|S(x₀, t)|` implies `v > M^k` in `S(x₀, t)`.

**Proof** ([Le] p. 19). `δ = δ₁`, `M = M₁ M₂` with `α₁, δ₁, M₁` of the measure estimate
(`exists_measure_estimate`, on `S(x₀, t)` with `U = S(x₀, 2t)`) and `M₂` of the doubling estimate
(`exists_doubling_lt`, on `S(x₀, 2t)` with `α = α₁/2`, `β = 1/2`). The measure estimate applied to
`v / (M^k M₂)` gives `v > M^k M₂` on `S(x₀, α₁t)`, and the doubling estimate applied to `v / M^k`
gives `v > M^k` on `S(x₀, t)`.

Deviation from [Le]: [Le] works on the normalized `S(0, 4t₀)`; here only `S(x₀, 2t) ⋐ Ω` is used.
-/

public section

open Matrix Set Metric Filter MeasureTheory
open scoped Topology NNReal ENNReal

namespace MongeAmpere.LinearizedHarnack

open MongeAmpere.Compat MongeAmpere.SectionGeometry

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Supersolutions are stable under multiplication by `k ≥ 0` (on an open set where `v` is `C²`). -/
theorem sum_adjugate_mul_hessianMatrix_const_mul_nonpos {U : Set E} (hU : IsOpen U)
    {v : E → ℝ} (hv : ContDiffOn ℝ 2 v U) {B : E → Matrix (Fin d) (Fin d) ℝ}
    (hL : ∀ y ∈ U, ∑ i, ∑ j, (B y)ᵀ i j * hessianMatrix v y i j ≤ 0) {k : ℝ} (hk : 0 ≤ k) :
    ∀ y ∈ U, ∑ i, ∑ j, (B y)ᵀ i j * hessianMatrix (fun z => k * v z) y i j ≤ 0 := by
  intro y hy
  rw [hessianMatrix_const_mul' (hv.contDiffAt (hU.mem_nhds hy))]
  have he : ∑ i, ∑ j, (B y)ᵀ i j * (k • hessianMatrix v y) i j =
      k * ∑ i, ∑ j, (B y)ᵀ i j * hessianMatrix v y i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul]
    ring
  rw [he]
  exact mul_nonpos_of_nonneg_of_nonpos hk (hL y hy)

set_option linter.unusedVariables false in
/-- **Critical density estimate** ([Le] Proposition 5.1, `b = c = f = 0`); see the module
docstring. -/
theorem exists_critical_density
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
    (h213 : ∀ {d : ℕ} (hd : 1 ≤ d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
      (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_convex : Convex ℝ Ω)
      (μ : Measure (EuclideanSpace ℝ (Fin d))) (hμ : μ Ω < ⊤)
      (ℓ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ),
      (∃ u : EuclideanSpace ℝ (Fin d) → ℝ, ConvexOn ℝ Ω u ∧ ContinuousOn u (closure Ω) ∧
        IsMongeAmpereMeasure Ω u μ ∧ ∀ x ∈ frontier Ω, u x = ℓ x) ∧
      ∀ u v : EuclideanSpace ℝ (Fin d) → ℝ,
        ConvexOn ℝ Ω u → ContinuousOn u (closure Ω) → IsMongeAmpereMeasure Ω u μ →
        (∀ x ∈ frontier Ω, u x = ℓ x) →
        ConvexOn ℝ Ω v → ContinuousOn v (closure Ω) → IsMongeAmpereMeasure Ω v μ →
        (∀ x ∈ frontier Ω, v x = ℓ x) →
        EqOn u v (closure Ω))
    (h410 : ∀ {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
      (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_convex : Convex ℝ Ω)
      {u : EuclideanSpace ℝ (Fin d) → ℝ} {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ)
      (hu : ConvexOn ℝ Ω u)
      (hMA : ∀ A ⊆ Ω, MeasurableSet A →
        ENNReal.ofReal lam * volume A ≤ volume (subdifferentialImage Ω u A) ∧
          volume (subdifferentialImage Ω u A) ≤ ENNReal.ofReal Λ * volume A)
      {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ Ω) (ℓ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
      (hℓ_le : ∀ y ∈ Ω, ℓ y ≤ u y) (hℓ_eq : ℓ x₀ = u x₀),
      (∃ z, {y | y ∈ Ω ∧ u y = ℓ y} = {z}) ∨
        Set.exposedPoints ℝ {y | y ∈ Ω ∧ u y = ℓ y} = ∅)
    (hcaf : ∀ {d : ℕ} {lam Λ D ϱ : ℝ} {γ K : ℝ≥0}
      (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) (hγ : γ ∈ Ioo (0 : ℝ≥0) 1) (hϱ : 0 < ϱ),
      ∃ C : ℝ≥0, ∀ (G : Set (EuclideanSpace ℝ (Fin d))) (V F : EuclideanSpace ℝ (Fin d) → ℝ),
        IsOpen G → Convex ℝ G → Metric.ball 0 1 ⊆ G → G ⊆ Metric.ball 0 D →
        StrictConvexOn ℝ G V → ContinuousOn V (closure G) → (∀ x ∈ frontier G, V x = 0) →
        (∀ x ∈ G, lam ≤ F x ∧ F x ≤ Λ) → HolderNormLE 0 γ G F K →
        IsMongeAmpereMeasure G V (volume.withDensity fun x => ENNReal.ofReal (F x)) →
        ContDiffOn ℝ 2 V G ∧
          (∀ x ∈ G, ϱ < Metric.infDist x (frontier G) → ‖iteratedFDeriv ℝ 2 V x‖ ≤ C) ∧
          HolderOnWith C γ (iteratedFDeriv ℝ 2 V)
            {x | x ∈ G ∧ ϱ < Metric.infDist x (frontier G)})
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
    ∃ δ M : ℝ, 0 < δ ∧ δ < 1 ∧ 1 < M ∧
      ∀ (Ω : Set E) (u v : E → ℝ) (x₀ : E) (t : ℝ),
        IsOpen Ω → Convex ℝ Ω → ConvexOn ℝ Ω u → ContDiffOn ℝ 2 u Ω →
        (∀ y ∈ Ω, lam ≤ (hessianMatrix u y).det ∧ (hessianMatrix u y).det ≤ Λ) →
        x₀ ∈ Ω → 0 < t → Bornology.IsBounded (mongeAmpereSection Ω u x₀ (2 * t)) →
        closure (mongeAmpereSection Ω u x₀ (2 * t)) ⊆ Ω →
        ContDiffOn ℝ 2 v (mongeAmpereSection Ω u x₀ (2 * t)) →
        (∀ y ∈ mongeAmpereSection Ω u x₀ (2 * t), 0 ≤ v y) →
        (∀ y ∈ mongeAmpereSection Ω u x₀ (2 * t),
          ∑ i, ∑ j, (hessianMatrix u y).adjugateᵀ i j * hessianMatrix v y i j ≤ 0) →
        ∀ k : ℕ, ENNReal.ofReal (1 - δ) * volume (mongeAmpereSection Ω u x₀ t) <
            volume {y | y ∈ mongeAmpereSection Ω u x₀ t ∧ M ^ (k + 1) < v y} →
          ∀ y ∈ mongeAmpereSection Ω u x₀ t, M ^ k < v y := by
  obtain ⟨α₁, δ₁, M₁, hα₁, hα₁8, hδ₁, hδ₁1, hM₁, hmeas⟩ :=
    exists_measure_estimate h28 h46 h338 hd hlam hlamΛ
  obtain ⟨M₂, hM₂, hdbl⟩ := exists_doubling_lt h28 h46 h213 h410 hcaf hd hlam hlamΛ
    (α := α₁ / 2) (β := 1 / 2) (by positivity) (by linarith) (by norm_num)
  refine ⟨δ₁, M₁ * M₂, hδ₁, hδ₁1, by nlinarith, fun Ω u v x₀ t hΩo hΩc hu hu2 hdet hx₀ ht hSb
    hScl hv2 hv0 hLv k hbig => ?_⟩
  have huc : ContinuousOn u Ω := hu2.continuousOn
  set S := mongeAmpereSection Ω u x₀ t with hS
  set U := mongeAmpereSection Ω u x₀ (2 * t) with hU
  have hUo : IsOpen U := isOpen_mongeAmpereSection hΩo huc x₀ (2 * t)
  have hSU : S ⊆ U := mongeAmpereSection_mono (by linarith)
  have hSclU : closure S ⊆ U :=
    closure_mongeAmpereSection_subset hΩo huc (by linarith)
      ((closure_mono hSU).trans hScl)
  have hMk : 0 < (M₁ * M₂) ^ k := pow_pos (by nlinarith) k
  -- step 1: the measure estimate for `w = v / (M^k M₂)`
  set a : ℝ := ((M₁ * M₂) ^ k * M₂)⁻¹ with ha
  have ha0 : 0 < a := inv_pos.2 (mul_pos hMk (by linarith))
  have hstep1 : ∀ y ∈ mongeAmpereSection Ω u x₀ (α₁ * t), (M₁ * M₂) ^ k * M₂ < v y := by
    intro y hy
    by_contra hle
    push Not at hle
    have hm := hmeas Ω U u (fun z => a * v z) x₀ t hΩo hΩc hu hu2 hdet hx₀ ht
      (hSb.subset hSU) hUo (mongeAmpereSection_subset _ _ _ _) hSclU
      (contDiffOn_const.mul hv2) (fun z hz => mul_nonneg ha0.le (hv0 z (hSclU hz)))
      (fun z hz => sum_adjugate_mul_hessianMatrix_const_mul_nonpos hUo hv2 hLv ha0.le z
        (hSU hz))
      ⟨y, hy, by
        rw [ha, inv_mul_le_iff₀ (mul_pos hMk (by linarith)), mul_one]; exact hle⟩
    have hset : {z | z ∈ S ∧ (M₁ * M₂) ^ (k + 1) < v z} ⊆ {z | z ∈ S ∧ M₁ < a * v z} := by
      rintro z ⟨hz, hvz⟩
      refine ⟨hz, ?_⟩
      rw [ha, lt_inv_mul_iff₀ (mul_pos hMk (by linarith))]
      calc (M₁ * M₂) ^ k * M₂ * M₁ = (M₁ * M₂) ^ (k + 1) := by ring
        _ < v z := hvz
    exact absurd ((measure_mono hset).trans hm) (not_le.2 hbig)
  -- step 2: the doubling estimate for `v / M^k` on `S(x₀, 2t)`
  set b : ℝ := ((M₁ * M₂) ^ k)⁻¹ with hb
  have hb0 : 0 < b := inv_pos.2 hMk
  have hd2 := (hdbl Ω u (fun z => b * v z) x₀ (2 * t) hΩo hΩc hu hu2 hdet hx₀ (by linarith) hSb
    hScl (contDiffOn_const.mul hv2) (fun z hz => mul_nonneg hb0.le (hv0 z hz))
    (sum_adjugate_mul_hessianMatrix_const_mul_nonpos hUo hv2 hLv hb0.le)).1
  intro y hy
  have hy' : y ∈ mongeAmpereSection Ω u x₀ (1 / 2 * (2 * t)) := by
    rwa [show 1 / 2 * (2 * t) = t by ring]
  have h1 := hd2 (fun z hz => by
    have hz' : z ∈ mongeAmpereSection Ω u x₀ (α₁ * t) := by
      rwa [show α₁ / 2 * (2 * t) = α₁ * t by ring] at hz
    have := hstep1 z hz'
    rw [hb, lt_inv_mul_iff₀ hMk]
    linarith) y hy'
  rw [hb, lt_inv_mul_iff₀ hMk, mul_one] at h1
  exact h1

end MongeAmpere.LinearizedHarnack

end
