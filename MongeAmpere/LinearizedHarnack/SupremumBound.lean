/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.LinearizedHarnack.PowerDecay
public import MongeAmpere.LinearizedHarnack.TouchingPoint

/-!
# The sup bound

[Le] (N. Q. Le, arXiv:1603.04763) Thm 6.1 with `b = c = f = 0`, the Claim (p. 24), on any
compactly contained section (no normalization), conditional on
`exists_abs_pow_le_volume_subdifferentialImage` (`h28`), `exists_volume_section_bounds` (`h46`),
`existsUnique_dirichlet_isMongeAmpereMeasure` (`h213`),
`contactSet_eq_singleton_or_exposedPoints_eq_empty` (`h410`),
`exists_interior_c2Alpha_bound_of_isMongeAmpereMeasure` (`hcaf`),
`exists_section_half_subset_homothety_image` (`h338`), verbatim:

* `exists_sup_bound`: there are `K̄ ≥ 2` (named `Kb`) and `C > 0` such that, if `S(xb, K̄T) ⋐ Ω` and
  `v ≥ 0` is a `C²` solution of `cof D²u : D²v = 0` on `S(xb, K̄T)` with `v ≤ 1` somewhere in
  `S(xb, T/2)`, then `v ≤ C` on `S(xb, T/2)`;
* `exists_section_harnack`: the same hypotheses without the normalization give `v y ≤ C v z` for all
  `y, z ∈ S(xb, T/2)` (apply the Claim to `v / (v z + τ)`, `τ ↓ 0`).

Proof ([Le] p. 24–26, after Imbert–Silvestre): with the height `φ = ℓ + T - u` of `S(xb, T)`
(`ℓ` the tangent plane at `xb`), maximize `v (φ/T)^β` over `closure S(xb, T)` at `x₀`, value `t`;
`r = φ(x₀)/T`, `H = v(x₀) = t r^{-β}`. Deviation: the section `S(x₀, c r^{p₁} T)` on which
`φ ≥ ν r T` (so `v ≤ ν^{-β} H`) comes from the power-law inclusion
(`exists_inclusion_rpow`) instead of [Le]'s size and gradient estimates (Thm 2.11, Lemma 2.6); the
exclusion half of [G] Thm 3.3.10 is not used. Lower bound: critical density
(`exists_critical_density`, `k = 0`) for `w = (ν^{-β} H - v)/((ν^{-β} - 1) H)`, `w(x₀) = 1`, gives
`δ |S(x₀, σ)| ≤ |{v > H/2} ∩ S(xb, T)|`. Upper bound: the power decay (`exists_power_decay`) on
`S(xb, T)`. Volumes by `h46`; `β ≥ p₁ d / (2ε)` bounds `t`.
-/

public section

open Matrix Set Metric Filter MeasureTheory
open scoped Topology NNReal ENNReal

namespace MongeAmpere.LinearizedHarnack

open MongeAmpere.Compat MongeAmpere.SectionGeometry

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option linter.unusedVariables false in
/-- **The sup bound** ([Le] Thm 6.1, the Claim, `b = c = f = 0`), conditional on `h28`, `h46`,
`h213`, `h410`, `hcaf`, `h338`, verbatim; see the module docstring. -/
theorem exists_sup_bound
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
    ∃ Kb C : ℝ, 2 ≤ Kb ∧ 0 < C ∧
      ∀ (Ω : Set E) (u v : E → ℝ) (xb : E) (T : ℝ),
        IsOpen Ω → Convex ℝ Ω → ConvexOn ℝ Ω u → ContDiffOn ℝ 2 u Ω →
        (∀ y ∈ Ω, lam ≤ (hessianMatrix u y).det ∧ (hessianMatrix u y).det ≤ Λ) →
        xb ∈ Ω → 0 < T → Bornology.IsBounded (mongeAmpereSection Ω u xb (Kb * T)) →
        closure (mongeAmpereSection Ω u xb (Kb * T)) ⊆ Ω →
        ContDiffOn ℝ 2 v (mongeAmpereSection Ω u xb (Kb * T)) →
        (∀ y ∈ mongeAmpereSection Ω u xb (Kb * T), 0 ≤ v y) →
        (∀ y ∈ mongeAmpereSection Ω u xb (Kb * T),
          ∑ i, ∑ j, (hessianMatrix u y).adjugateᵀ i j * hessianMatrix v y i j = 0) →
        (∃ z ∈ mongeAmpereSection Ω u xb (T / 2), v z ≤ 1) →
        ∀ y ∈ mongeAmpereSection Ω u xb (T / 2), v y ≤ C := by
  obtain ⟨Kd, C₁, ε, hKd, hC₁, hε0, hε1, hdec⟩ :=
    exists_power_decay h28 h46 h213 h410 hcaf h338 hd hlam hlamΛ
  obtain ⟨c₀, p₁, hc₀, hp₁, hincl⟩ := exists_inclusion_rpow h28 h46 h338 hd hlam hlamΛ
  obtain ⟨δ, M, hδ, hδ1, hM, hcrit⟩ :=
    exists_critical_density h28 h46 h213 h410 hcaf h338 hd hlam hlamΛ
  obtain ⟨c, C, hc, hC, hvol⟩ := h46 (d := d) hlam hlamΛ
  clear h28 h46 h213 h410 hcaf h338
  obtain ⟨β, hβ0, hqβ⟩ : ∃ β : ℕ, β ≠ 0 ∧ p₁ * ((d : ℝ) / 2) ≤ β * ε := by
    refine ⟨⌈p₁ * ((d : ℝ) / 2) / ε⌉₊ + 1, by omega, ?_⟩
    have h1 := Nat.le_ceil (p₁ * ((d : ℝ) / 2) / ε)
    rw [div_le_iff₀ hε0] at h1
    push_cast
    nlinarith
  obtain ⟨ν, hν2, hν1, hνβ⟩ := exists_ring_factor (δ := 1 / (2 * M + 1)) (by positivity)
    (by rw [div_le_one (by positivity)]; linarith) hβ0
  have hν0 : 0 < ν := by linarith
  have hνβ0 : 0 < ν ^ β := by positivity
  have hMa : M * (1 / ν ^ β - 1) < 1 / 2 := by
    have h1 : 2 * M / (2 * M + 1) < ν ^ β := by
      have : 1 - 1 / (2 * M + 1) = 2 * M / (2 * M + 1) := by field_simp; ring
      linarith
    have h2 : 1 / ν ^ β < (2 * M + 1) / (2 * M) := by
      rw [div_lt_div_iff₀ hνβ0 (by positivity)]
      rw [div_lt_iff₀ (by positivity)] at h1
      linarith
    rw [lt_div_iff₀ (by positivity)] at h2
    nlinarith
  obtain ⟨Tb, hTb⟩ : ∃ Tb : ℝ, Tb =
      (C₁ * 2 ^ ε * C / (δ * c * (c₀ / 2 * ((1 - ν) / 2) ^ p₁) ^ ((d : ℝ) / 2))) ^ ε⁻¹ :=
    ⟨_, rfl⟩
  have hTb0 : 0 < Tb := by
    have : 0 < (1 - ν) / 2 := by linarith
    rw [hTb]; positivity
  refine ⟨Kd, 2 ^ β * Tb, hKd, by positivity,
    fun Ω u v xb T hΩo hΩc hu hu2 hdet hxb hT hb hcl hv2 hv0 hL hz => ?_⟩
  have huc : ContinuousOn u Ω := hu2.continuousOn
  have hsubK : ∀ s, s ≤ Kd * T →
      mongeAmpereSection Ω u xb s ⊆ mongeAmpereSection Ω u xb (Kd * T) := fun s hs =>
    mongeAmpereSection_mono hs
  have hTK : 2 * T ≤ Kd * T := by nlinarith
  have hb2 : Bornology.IsBounded (mongeAmpereSection Ω u xb (2 * T)) := hb.subset (hsubK _ hTK)
  have hcl2 : closure (mongeAmpereSection Ω u xb (2 * T)) ⊆ Ω :=
    (closure_mono (hsubK _ hTK)).trans hcl
  have hTK1 : T ≤ Kd * T := by linarith
  have hbT : Bornology.IsBounded (mongeAmpereSection Ω u xb T) := hb.subset (hsubK _ hTK1)
  have hclT : closure (mongeAmpereSection Ω u xb T) ⊆ Ω :=
    (closure_mono (hsubK _ hTK1)).trans hcl
  have hclTK : closure (mongeAmpereSection Ω u xb T) ⊆ mongeAmpereSection Ω u xb (Kd * T) :=
    (closure_mongeAmpereSection_subset hΩo huc (show T < 2 * T by linarith) hclT).trans
      (hsubK _ hTK)
  -- the touching point
  obtain ⟨ts, hle, hhalf, hcase⟩ := exists_touching_point hΩo hu hu2 hxb hT hbT hclT
    (hv2.continuousOn.mono hclTK) (fun y hy => hv0 y (hsubK _ hTK1 hy)) hβ0
  suffices hts : ts ≤ Tb by
    intro y hy
    exact (hhalf y hy).trans (mul_le_mul_of_nonneg_left hts (by positivity))
  rcases le_or_gt ts 0 with hts0 | hts0
  · exact hts0.trans hTb0.le
  rcases hcase with hts0' | ⟨x₀, hx₀T, r, hr0, hr1, hφx₀, htsH⟩
  · linarith
  have hx₀Ω : x₀ ∈ Ω := hx₀T.1
  have hH0 : 0 < v x₀ := by
    have hrβ : 0 < r ^ β := pow_pos hr0 β
    by_contra hneg
    push Not at hneg
    have : v x₀ * r ^ β ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hrβ.le
    linarith
  -- the section `S(x₀, σ₁)` inside `S(x̄, (1 - νr)T)`
  have hx₀r : x₀ ∈ mongeAmpereSection Ω u xb ((1 - r + (1 - ν) * r / 2) * T) := by
    refine ⟨hx₀Ω, ?_⟩
    have : 0 < (1 - ν) * r / 2 * T := by
      have : 0 < 1 - ν := by linarith
      positivity
    nlinarith
  have hincl' := hincl Ω u xb T hΩo hΩc hu hu2 hdet hxb hT hb2 hcl2
    (1 - r + (1 - ν) * r / 2) (1 - ν * r) (by nlinarith) (by nlinarith) (by nlinarith) x₀ hx₀r
  rw [show 1 - ν * r - (1 - r + (1 - ν) * r / 2) = (1 - ν) * r / 2 by ring] at hincl'
  obtain ⟨σ₁, hσ₁⟩ : ∃ σ₁, σ₁ = c₀ * ((1 - ν) * r / 2) ^ p₁ * T := ⟨_, rfl⟩
  rw [← hσ₁] at hincl'
  have hσ₁0 : 0 < σ₁ := by
    have : 0 < (1 - ν) * r / 2 := by nlinarith
    rw [hσ₁]; positivity
  have hsT : mongeAmpereSection Ω u xb ((1 - ν * r) * T) ⊆ mongeAmpereSection Ω u xb T :=
    mongeAmpereSection_mono (by nlinarith [mul_pos (mul_pos hν0 hr0) hT])
  have hS₁T := hincl'.trans hsT
  have hS₁K := hS₁T.trans (hsubK _ hTK1)
  have h2σ : 2 * (σ₁ / 2) = σ₁ := by ring
  -- the lower bound
  have hlow := mul_toReal_le_of_touching hΩo huc hx₀Ω hT hr0 hν0 hν1 hβ0 hH0 rfl hδ1.le hMa
    hσ₁0 hincl' hsT hbT (hv2.mono hS₁K) (fun y hy => hv0 y (hS₁K hy))
    (fun y hy => hL y (hS₁K hy)) (fun y hy => (hle y hy).trans_eq htsH)
    (fun w hw2 hw0 hLw => hcrit Ω u w x₀ (σ₁ / 2) hΩo hΩc hu hu2 hdet hx₀Ω (by positivity)
      (by rw [h2σ]; exact hbT.subset hS₁T)
      (by rw [h2σ]; exact (closure_mono hS₁T).trans hclT) hw2 hw0 hLw)
  -- the upper bound by the decay
  obtain ⟨z, hzS, hvz⟩ := hz
  have hdec' := hdec Ω u v xb T hΩo hΩc hu hu2 hdet hxb hT hb hcl hv2 hv0
    (fun y hy => (hL y hy).le) ⟨z, mongeAmpereSection_mono (by linarith) hzS, hvz⟩
    (v x₀ / 2) (by positivity)
  have hup := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    hbT.measure_lt_top.ne) hdec'
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hup
  -- volumes
  have hσσ₁ : mongeAmpereSection Ω u x₀ (σ₁ / 2) ⊆ mongeAmpereSection Ω u x₀ σ₁ :=
    mongeAmpereSection_mono (by linarith)
  have hvσ := (hvol Ω u x₀ (σ₁ / 2) hΩo hΩc hu hu2 hdet hx₀Ω (by positivity)
    (hbT.subset (hσσ₁.trans hS₁T)) ((closure_mono (hσσ₁.trans hS₁T)).trans hclT)).1
  have hvT := (hvol Ω u xb T hΩo hΩc hu hu2 hdet hxb hT hbT hclT).2
  have hchain : δ * (c * (σ₁ / 2) ^ ((d : ℝ) / 2)) ≤
      C₁ * (v x₀ / 2) ^ (-ε) * (C * T ^ ((d : ℝ) / 2)) := by
    calc δ * (c * (σ₁ / 2) ^ ((d : ℝ) / 2))
        ≤ δ * (volume (mongeAmpereSection Ω u x₀ (σ₁ / 2))).toReal :=
          mul_le_mul_of_nonneg_left hvσ hδ.le
      _ ≤ _ := hlow
      _ ≤ _ := hup
      _ ≤ C₁ * (v x₀ / 2) ^ (-ε) * (C * T ^ ((d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hvT (by positivity)
  rw [hσ₁] at hchain
  rw [htsH, hTb]
  exact mul_pow_le_of_volume_chain hδ hc hc₀ hν1 hε0 hqβ hr0 hr1 hT hH0 hchain

set_option linter.unusedVariables false in
/-- **Harnack inequality on a section** ([Le] Thm 6.1 with `b = c = f = 0`, from the Claim by
applying it to `v / (v z + τ)`, `τ ↓ 0`), conditional on `h28`, `h46`, `h213`, `h410`, `hcaf`,
`h338`, verbatim: `v y ≤ C v z` for all `y, z ∈ S(x̄, T/2)`. -/
theorem exists_section_harnack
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
    ∃ Kb C : ℝ, 2 ≤ Kb ∧ 0 < C ∧
      ∀ (Ω : Set E) (u v : E → ℝ) (xb : E) (T : ℝ),
        IsOpen Ω → Convex ℝ Ω → ConvexOn ℝ Ω u → ContDiffOn ℝ 2 u Ω →
        (∀ y ∈ Ω, lam ≤ (hessianMatrix u y).det ∧ (hessianMatrix u y).det ≤ Λ) →
        xb ∈ Ω → 0 < T → Bornology.IsBounded (mongeAmpereSection Ω u xb (Kb * T)) →
        closure (mongeAmpereSection Ω u xb (Kb * T)) ⊆ Ω →
        ContDiffOn ℝ 2 v (mongeAmpereSection Ω u xb (Kb * T)) →
        (∀ y ∈ mongeAmpereSection Ω u xb (Kb * T), 0 ≤ v y) →
        (∀ y ∈ mongeAmpereSection Ω u xb (Kb * T),
          ∑ i, ∑ j, (hessianMatrix u y).adjugateᵀ i j * hessianMatrix v y i j = 0) →
        ∀ y ∈ mongeAmpereSection Ω u xb (T / 2), ∀ z ∈ mongeAmpereSection Ω u xb (T / 2),
          v y ≤ C * v z := by
  obtain ⟨Kb, C, hKb, hC, hsup⟩ :=
    exists_sup_bound h28 h46 h213 h410 hcaf h338 hd hlam hlamΛ
  refine ⟨Kb, C, hKb, hC,
    fun Ω u v xb T hΩo hΩc hu hu2 hdet hxb hT hb hcl hv2 hv0 hL y hy z hz => ?_⟩
  have huc : ContinuousOn u Ω := hu2.continuousOn
  have hzK : z ∈ mongeAmpereSection Ω u xb (Kb * T) :=
    mongeAmpereSection_mono (by nlinarith) hz
  have hvz : 0 ≤ v z := hv0 z hzK
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hτ : 0 < η / C := div_pos hη hC
  have hD : 0 < v z + η / C := by linarith
  set b : ℝ := 1 / (v z + η / C) with hb'
  have hb0 : 0 < b := by positivity
  have h := hsup Ω u (fun x => 0 + b * v x) xb T hΩo hΩc hu hu2 hdet hxb hT hb hcl
    (contDiffOn_const.add (contDiffOn_const.mul hv2))
    (fun x hx => by have := hv0 x hx; positivity)
    (fun x hx => by
      have hvx : ContDiffAt ℝ 2 v x :=
        hv2.contDiffAt ((isOpen_mongeAmpereSection hΩo huc xb _).mem_nhds hx)
      rw [sum_adjugate_mul_hessianMatrix_affine hvx, hL x hx, mul_zero])
    ⟨z, hz, by
      simp only [zero_add, hb']
      rw [div_mul_eq_mul_div, one_mul, div_le_one hD]
      linarith⟩ y hy
  simp only [zero_add, hb'] at h
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hD] at h
  calc v y ≤ C * (v z + η / C) := h
    _ = C * v z + η := by field_simp

end MongeAmpere.LinearizedHarnack

end
