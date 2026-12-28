/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.LinearizedHarnack.PowerDecayStep

/-!
# The power decay of the distribution function

[Le] (N. Q. Le, arXiv:1603.04763) Thm 5.3 with `b = 0`, `c = 0`, `f = 0`:
`exists_power_decay`, conditional on `exists_abs_pow_le_volume_subdifferentialImage` (`h28`),
`exists_volume_section_bounds` (`h46`), `existsUnique_dirichlet_isMongeAmpereMeasure` (`h213`),
`contactSet_eq_singleton_or_exposedPoints_eq_empty` (`h410`),
`exists_interior_c2Alpha_bound_of_isMongeAmpereMeasure` (`hcaf`),
`exists_section_half_subset_homothety_image` (`h338`), verbatim. There are `K̄ ≥ 2` (named `Kb`),
`C₁ ≥ 1` and `ε ∈ (0, 1)`, depending only on `d, λ, Λ`, such that: if `S(x₀, K̄t₀) ⋐ Ω`, `v ≥ 0` is
a `C²` supersolution of `cof D²u : D²v ≤ 0` on `S(x₀, K̄t₀)` and `v ≤ 1` somewhere in `S(x₀, t₀)`,
then `|{v > t} ∩ S(x₀, t₀)| ≤ C₁ t^{-ε} |S(x₀, t₀)|` for all `t > 0`.

Deviations from [Le]: `v` is only `C²` on the section (not `W^{2,n}_loc(Ω)`); the infimum is a
point value; `K̄` is not [Le]'s `K̂` (non-explicit). The proof does not follow [Le]'s: [Le]'s
Lemma 2.16 (growing ink spots, used in the proof of Thm 5.3, p. 22) has a gap (pp. 9–10,
a maximal section touching `∂S(0, h)`), so the decay is proved by shrinking reference sections
`R_k = S(x₀, 2ρ_k t₀)` (`LinearizedHarnack/PowerDecayStep.lean`), in the spirit of Di
Fazio–Gutiérrez–Lanconelli (2008) and Guidi–Montanari (arXiv:1709.03810, Thm 2.7):
`(1 + γ) |{v > M^{k+1}} ∩ R_{k+1}| ≤ |{v > M^k} ∩ R_k|` for `k ≥ k₀`, iterated
(`pow_mul_le_of_mul_le`), then interpolated between the powers of `M` with
`ε = min (1/2) (log_M (1 + γ))`.
-/

public section

open Matrix Set Metric Filter MeasureTheory
open scoped Topology NNReal ENNReal

namespace MongeAmpere.LinearizedHarnack

open MongeAmpere.Compat MongeAmpere.SectionGeometry

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Iteration of a decay step: `g a_{k+1} ≤ a_k` for `k ≥ k₀` gives `g^j a_{k₀+j} ≤ a_{k₀}`. -/
theorem pow_mul_le_of_mul_le {a : ℕ → ℝ≥0∞} {g : ℝ≥0∞} {k₀ : ℕ}
    (hstep : ∀ k, k₀ ≤ k → g * a (k + 1) ≤ a k) : ∀ j : ℕ, g ^ j * a (k₀ + j) ≤ a k₀ := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    calc g ^ (j + 1) * a (k₀ + (j + 1)) = g ^ j * (g * a (k₀ + j + 1)) := by
          rw [pow_succ, mul_assoc, ← add_assoc]
      _ ≤ g ^ j * a (k₀ + j) := by gcongr; exact hstep _ (by omega)
      _ ≤ a k₀ := ih

/-- Interpolation between powers of `M`: `t^ε ≤ M g^n` when `t < M^{n+1}`, `0 < ε ≤ 1` and
`ε ≤ log_M g`. -/
theorem rpow_le_mul_pow_of_lt {M g t ε : ℝ} {n : ℕ} (hM : 1 < M) (hg : 0 < g) (ht : 0 ≤ t)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hεg : ε ≤ Real.logb M g) (htn : t < M ^ (n + 1)) :
    t ^ ε ≤ M * g ^ n := by
  have hM0 : 0 < M := by linarith
  have hMg : M ^ ε ≤ g := by
    calc M ^ ε ≤ M ^ Real.logb M g := Real.rpow_le_rpow_of_exponent_le hM.le hεg
      _ = g := Real.rpow_logb hM0 hM.ne' hg
  have hMM : M ^ ε ≤ M := by
    calc M ^ ε ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM.le hε1
      _ = M := Real.rpow_one M
  have hMε0 : 0 ≤ M ^ ε := Real.rpow_nonneg hM0.le ε
  calc t ^ ε ≤ (M ^ (n + 1)) ^ ε := Real.rpow_le_rpow ht htn.le hε0
    _ = (M ^ ε) ^ (n + 1) := (Real.rpow_pow_comm hM0.le ε (n + 1)).symm
    _ = M ^ ε * (M ^ ε) ^ n := by rw [pow_succ, mul_comm]
    _ ≤ M * g ^ n := mul_le_mul hMM (pow_le_pow_left₀ hMε0 hMg n) (by positivity) hM0.le

set_option linter.unusedVariables false in
/-- **Power decay of the distribution function** ([Le] Thm 5.3, `b = c = f = 0`), conditional on
`h28`, `h46`, `h213`, `h410`, `hcaf`, `h338`, verbatim; see the module docstring. -/
theorem exists_power_decay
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
    ∃ Kb C₁ ε : ℝ, 2 ≤ Kb ∧ 1 ≤ C₁ ∧ 0 < ε ∧ ε < 1 ∧
      ∀ (Ω : Set E) (u v : E → ℝ) (x₀ : E) (t₀ : ℝ),
        IsOpen Ω → Convex ℝ Ω → ConvexOn ℝ Ω u → ContDiffOn ℝ 2 u Ω →
        (∀ y ∈ Ω, lam ≤ (hessianMatrix u y).det ∧ (hessianMatrix u y).det ≤ Λ) →
        x₀ ∈ Ω → 0 < t₀ → Bornology.IsBounded (mongeAmpereSection Ω u x₀ (Kb * t₀)) →
        closure (mongeAmpereSection Ω u x₀ (Kb * t₀)) ⊆ Ω →
        ContDiffOn ℝ 2 v (mongeAmpereSection Ω u x₀ (Kb * t₀)) →
        (∀ y ∈ mongeAmpereSection Ω u x₀ (Kb * t₀), 0 ≤ v y) →
        (∀ y ∈ mongeAmpereSection Ω u x₀ (Kb * t₀),
          ∑ i, ∑ j, (hessianMatrix u y).adjugateᵀ i j * hessianMatrix v y i j ≤ 0) →
        (∃ z ∈ mongeAmpereSection Ω u x₀ t₀, v z ≤ 1) →
        ∀ t : ℝ, 0 < t →
          volume {y | y ∈ mongeAmpereSection Ω u x₀ t₀ ∧ t < v y} ≤
            ENNReal.ofReal (C₁ * t ^ (-ε)) * volume (mongeAmpereSection Ω u x₀ t₀) := by
  obtain ⟨M, γ, Kb, k₀, ρ, hM, hγ, hKb, hρ2, hρ1, hstep⟩ :=
    exists_power_decay_step h28 h46 h213 h410 hcaf h338 hd hlam hlamΛ
  obtain ⟨c, C, hc, hC, hvol⟩ := h46 (d := d) hlam hlamΛ
  set p : ℝ := (d : ℝ) / 2 with hp
  set g : ℝ := 1 + γ with hgdef
  have hg1 : 1 < g := by rw [hgdef]; linarith
  have hg0 : 0 < g := by linarith
  set Cv : ℝ := max 1 (C * 2 ^ p / c) with hCv
  have hCv1 : 1 ≤ Cv := le_max_left _ _
  set ε : ℝ := min (1 / 2) (Real.logb M g) with hεdef
  have hlog : 0 < Real.logb M g := Real.logb_pos hM hg1
  have hε0 : 0 < ε := lt_min (by norm_num) hlog
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set C₁ : ℝ := Cv * g ^ k₀ * M with hC₁
  have hC₁1 : 1 ≤ C₁ := by
    have : 1 ≤ g ^ k₀ := one_le_pow₀ hg1.le
    rw [hC₁]
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ Cv * g ^ k₀ * M := by gcongr
  refine ⟨2 * Kb, C₁, ε, by linarith, hC₁1, hε0, hε1,
    fun Ω u v x₀ t₀ hΩo hΩc hu hu2 hdet hx₀ ht₀ hb hcl hv2 hv0 hL hz t ht => ?_⟩
  have he : Kb * (2 * t₀) = 2 * Kb * t₀ := by ring
  obtain ⟨z, hzS, hvz⟩ := hz
  have h2t : (0 : ℝ) < 2 * t₀ := by positivity
  have hst := hstep Ω u v x₀ (2 * t₀) hΩo hΩc hu hu2 hdet hx₀ h2t (by rwa [he]) (by rwa [he])
    (by rwa [he]) (by rwa [he]) (by rwa [he])
    ⟨z, mongeAmpereSection_mono (by linarith) hzS, hvz⟩
  set a : ℕ → ℝ≥0∞ := fun k =>
    volume {y | y ∈ mongeAmpereSection Ω u x₀ (ρ k * (2 * t₀)) ∧ M ^ k < v y} with ha
  set V₁ := volume (mongeAmpereSection Ω u x₀ t₀) with hV₁
  set V₂ := volume (mongeAmpereSection Ω u x₀ (2 * t₀)) with hV₂
  set X := volume {y | y ∈ mongeAmpereSection Ω u x₀ t₀ ∧ t < v y} with hX
  have hXV : X ≤ V₁ := measure_mono fun y hy => hy.1
  -- the volume doubling `|S(x₀, 2t₀)| ≤ Cv |S(x₀, t₀)|`
  have hsub : ∀ s, s ≤ 2 * t₀ →
      mongeAmpereSection Ω u x₀ s ⊆ mongeAmpereSection Ω u x₀ (2 * Kb * t₀) :=
    fun s hs => mongeAmpereSection_mono (by nlinarith)
  have hcpt : ∀ s, s ≤ 2 * t₀ → Bornology.IsBounded (mongeAmpereSection Ω u x₀ s) ∧
      closure (mongeAmpereSection Ω u x₀ s) ⊆ Ω := fun s hs =>
    ⟨hb.subset (hsub s hs), (closure_mono (hsub s hs)).trans hcl⟩
  have hV₂V₁ : V₂ ≤ ENNReal.ofReal Cv * V₁ := by
    obtain ⟨hb2, hcl2⟩ := hcpt (2 * t₀) le_rfl
    obtain ⟨hb1, hcl1⟩ := hcpt t₀ (by linarith)
    have hup := (hvol Ω u x₀ (2 * t₀) hΩo hΩc hu hu2 hdet hx₀ h2t hb2 hcl2).2
    have hlo := (hvol Ω u x₀ t₀ hΩo hΩc hu hu2 hdet hx₀ ht₀ hb1 hcl1).1
    refine le_ofReal_mul_of_toReal_le (by linarith) hb2.measure_lt_top.ne
      hb1.measure_lt_top.ne ?_
    calc (volume (mongeAmpereSection Ω u x₀ (2 * t₀))).toReal ≤ C * (2 * t₀) ^ p := hup
      _ = C * 2 ^ p / c * (c * t₀ ^ p) := by
          rw [Real.mul_rpow (by norm_num) ht₀.le]; field_simp
      _ ≤ C * 2 ^ p / c * (volume (mongeAmpereSection Ω u x₀ t₀)).toReal := by gcongr
      _ ≤ Cv * (volume (mongeAmpereSection Ω u x₀ t₀)).toReal := by
          gcongr; exact le_max_right _ _
  -- small `t`
  rcases lt_or_ge t 1 with ht1 | ht1
  · have hone : 1 ≤ C₁ * t ^ (-ε) := by
      have : 1 ≤ t ^ (-ε) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1.le (by linarith)
      nlinarith
    calc X ≤ V₁ := hXV
      _ = ENNReal.ofReal 1 * V₁ := by rw [ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (C₁ * t ^ (-ε)) * V₁ := by gcongr
  -- `M^n ≤ t < M^{n+1}`
  obtain ⟨n, hMn, htn⟩ := exists_nat_pow_near ht1 hM
  have hreal : g ^ k₀ / g ^ n * Cv ≤ C₁ * t ^ (-ε) := by
    have hkey := rpow_le_mul_pow_of_lt hM hg0 ht.le hε0.le hε1.le (min_le_right _ _) htn
    have htε : 0 < t ^ ε := Real.rpow_pos_of_pos ht ε
    rw [Real.rpow_neg ht.le, hC₁]
    have hgn : 0 < g ^ n := by positivity
    have h1 : 1 / g ^ n ≤ M / t ^ ε := by
      rw [div_le_div_iff₀ hgn htε]; linarith
    calc g ^ k₀ / g ^ n * Cv = Cv * g ^ k₀ * (1 / g ^ n) := by ring
      _ ≤ Cv * g ^ k₀ * (M / t ^ ε) := by gcongr
      _ = Cv * g ^ k₀ * M * (t ^ ε)⁻¹ := by ring
  rcases lt_or_ge n k₀ with hnk | hnk
  · -- `n < k₀`: the trivial bound
    have hone : Cv ≤ g ^ k₀ / g ^ n * Cv := by
      have : 1 ≤ g ^ k₀ / g ^ n := by
        rw [le_div_iff₀ (by positivity), one_mul]
        exact pow_le_pow_right₀ hg1.le hnk.le
      nlinarith
    calc X ≤ V₁ := hXV
      _ = ENNReal.ofReal 1 * V₁ := by rw [ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (C₁ * t ^ (-ε)) * V₁ := by gcongr; linarith
  -- `n ≥ k₀`: iterate the decay step
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnk
  have hit := pow_mul_le_of_mul_le (a := a) (g := ENNReal.ofReal g) (k₀ := k₀)
    (fun k hk => by
      have := hst k hk
      rwa [hgdef, ENNReal.ofReal_add zero_le_one hγ.le, ENNReal.ofReal_one]) j
  have hak₀ : a k₀ ≤ V₂ := measure_mono fun y hy =>
    mongeAmpereSection_mono (by nlinarith [hρ1 k₀ le_rfl]) hy.1
  have hXa : X ≤ a (k₀ + j) := measure_mono fun y hy =>
    ⟨mongeAmpereSection_mono (by nlinarith [hρ2 (k₀ + j)]) hy.1, lt_of_le_of_lt hMn hy.2⟩
  have hgj : 0 < g ^ j := by positivity
  have hinv : ENNReal.ofReal (1 / g ^ j) * ENNReal.ofReal g ^ j = 1 := by
    rw [← ENNReal.ofReal_pow hg0.le, ← ENNReal.ofReal_mul (by positivity), one_div,
      inv_mul_cancel₀ hgj.ne', ENNReal.ofReal_one]
  have hratio : 1 / g ^ j * Cv = g ^ k₀ / g ^ (k₀ + j) * Cv := by
    rw [pow_add]; field_simp
  calc X ≤ a (k₀ + j) := hXa
    _ = ENNReal.ofReal (1 / g ^ j) * (ENNReal.ofReal g ^ j * a (k₀ + j)) := by
        rw [← mul_assoc, hinv, one_mul]
    _ ≤ ENNReal.ofReal (1 / g ^ j) * V₂ := by gcongr; exact hit.trans hak₀
    _ ≤ ENNReal.ofReal (1 / g ^ j) * (ENNReal.ofReal Cv * V₁) := by gcongr
    _ = ENNReal.ofReal (1 / g ^ j * Cv) * V₁ := by
        rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
    _ ≤ ENNReal.ofReal (C₁ * t ^ (-ε)) * V₁ := by rw [hratio]; gcongr

end MongeAmpere.LinearizedHarnack

end
