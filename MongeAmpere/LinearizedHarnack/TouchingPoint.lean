/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.LinearizedHarnack.SupremumBoundArithmetic
public import MongeAmpere.Section.SectionCoverings

/-!
# The sup bound: touching point and lower bound

No premises. The two geometric steps of [Le] (N. Q. Le, arXiv:1603.04763) Thm 6.1 (the Claim),
with the height `φ(y) = u(x̄) + Du(x̄)(y - x̄) + T - u(y)` of `S(x̄, T)`:

* `exists_touching_point`: the maximum `t` of `v (φ/T)^β` over `closure S(x̄, T)`; `v ≤ 2^β t`
  on `S(x̄, T/2)`, and if `t > 0` it is attained at `x₀ ∈ S(x̄, T)` with `φ(x₀) = rT`,
  `0 < r ≤ 1`, `t = v(x₀) r^β`;
* `mul_toReal_le_of_touching`: if `S(x₀, σ₁) ⊆ S(x̄, (1 - νr)T)` (so `v ≤ ν^{-β} H` there,
  `H = v(x₀)`) and critical density holds on `S(x₀, σ₁/2)`, then
  `δ |S(x₀, σ₁/2)| ≤ |{v > H/2} ∩ S(x̄, T)|`, by critical density (`k = 0`) for
  `w = (ν^{-β} H - v)/((ν^{-β} - 1) H)`, `w(x₀) = 1`, when `M (ν^{-β} - 1) < 1/2`.
-/

public section

open Matrix Set Metric Filter MeasureTheory
open scoped Topology NNReal ENNReal

namespace MongeAmpere.LinearizedHarnack

open MongeAmpere.Compat MongeAmpere.SectionGeometry

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The touching point** ([Le] Thm 6.1, p. 24): see the module docstring. -/
theorem exists_touching_point {Ω : Set E} {u v : E → ℝ} {xb : E} {T : ℝ} {β : ℕ}
    (hΩo : IsOpen Ω) (hu : ConvexOn ℝ Ω u) (hu2 : ContDiffOn ℝ 2 u Ω) (hxb : xb ∈ Ω)
    (hT : 0 < T) (hbT : Bornology.IsBounded (mongeAmpereSection Ω u xb T))
    (hclT : closure (mongeAmpereSection Ω u xb T) ⊆ Ω)
    (hvc : ContinuousOn v (closure (mongeAmpereSection Ω u xb T)))
    (hv0 : ∀ y ∈ mongeAmpereSection Ω u xb T, 0 ≤ v y) (hβ0 : β ≠ 0) :
    ∃ ts : ℝ,
      (∀ y ∈ mongeAmpereSection Ω u xb T,
        v y * ((u xb + fderiv ℝ u xb (y - xb) + T - u y) / T) ^ β ≤ ts) ∧
      (∀ y ∈ mongeAmpereSection Ω u xb (T / 2), v y ≤ 2 ^ β * ts) ∧
      (ts ≤ 0 ∨ ∃ x₀ ∈ mongeAmpereSection Ω u xb T, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
        u xb + fderiv ℝ u xb (x₀ - xb) + T - u x₀ = r * T ∧ ts = v x₀ * r ^ β) := by
  have huc : ContinuousOn u Ω := hu2.continuousOn
  set φ : E → ℝ := fun y => u xb + fderiv ℝ u xb (y - xb) + T - u y with hφ
  have hmem : ∀ s y, y ∈ mongeAmpereSection Ω u xb s ↔ y ∈ Ω ∧ T - s < φ y := by
    intro s y
    exact ⟨fun h => ⟨h.1, by have := h.2; simp only [hφ]; linarith⟩,
      fun h => ⟨h.1, by have := h.2; simp only [hφ] at this; linarith⟩⟩
  have hφT : ∀ y ∈ Ω, φ y ≤ T := by
    intro y hy
    have hdiff : DifferentiableAt ℝ u xb :=
      (hu2.contDiffAt (hΩo.mem_nhds hxb)).differentiableAt (by norm_num)
    have := add_fderiv_le_of_convexOn hu hxb hy hdiff
    simp only [hφ]; linarith
  set g : E → ℝ := fun y => v y * (max (φ y) 0 / T) ^ β with hg
  have hKc : IsCompact (closure (mongeAmpereSection Ω u xb T)) := hbT.isCompact_closure
  have hKne : (closure (mongeAmpereSection Ω u xb T)).Nonempty :=
    ⟨xb, subset_closure (mem_mongeAmpereSection_self hxb hT)⟩
  have hgc : ContinuousOn g (closure (mongeAmpereSection Ω u xb T)) := by
    have hφK : ContinuousOn φ (closure (mongeAmpereSection Ω u xb T)) := by
      have hl : Continuous fun y : E => fderiv ℝ u xb (y - xb) :=
        (fderiv ℝ u xb).continuous.comp (continuous_id.sub continuous_const)
      exact ((continuousOn_const.add hl.continuousOn).add continuousOn_const).sub
        (huc.mono hclT)
    exact hvc.mul (((hφK.sup continuousOn_const).div_const T).pow β)
  obtain ⟨x₀, hx₀K, hmax⟩ := hKc.exists_isMaxOn hKne hgc
  have hle : ∀ y ∈ mongeAmpereSection Ω u xb T, v y * (φ y / T) ^ β ≤ g x₀ := by
    intro y hy
    have h1 : g y ≤ g x₀ := hmax (subset_closure hy)
    have hφy : 0 < φ y := by have := ((hmem T y).1 hy).2; linarith
    simp only [hg, max_eq_left hφy.le] at h1
    exact h1
  refine ⟨g x₀, hle, fun y hy => ?_, ?_⟩
  · have hyT : y ∈ mongeAmpereSection Ω u xb T := mongeAmpereSection_mono (by linarith) hy
    have hφy : T / 2 < φ y := by have := ((hmem _ y).1 hy).2; linarith
    have h1 : (1 / 2 : ℝ) ^ β ≤ (φ y / T) ^ β :=
      pow_le_pow_left₀ (by norm_num) (by rw [le_div_iff₀ hT]; linarith) β
    have h2 : v y * (1 / 2) ^ β ≤ g x₀ :=
      le_trans (mul_le_mul_of_nonneg_left h1 (hv0 y hyT)) (hle y hyT)
    have h3 : v y * (1 / 2) ^ β * 2 ^ β = v y := by
      rw [mul_assoc, ← mul_pow]; norm_num
    have h2' := mul_le_mul_of_nonneg_right h2 (pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) β)
    rw [h3] at h2'
    linarith
  rcases le_or_gt (g x₀) 0 with hts0 | hts0
  · exact Or.inl hts0
  have hφx₀ : 0 < φ x₀ := by
    by_contra hneg
    push Not at hneg
    have : g x₀ = 0 := by
      simp only [hg, max_eq_right hneg, zero_div, zero_pow hβ0, mul_zero]
    linarith
  have hx₀Ω : x₀ ∈ Ω := hclT hx₀K
  refine Or.inr ⟨x₀, (hmem T x₀).2 ⟨hx₀Ω, by linarith⟩, φ x₀ / T, div_pos hφx₀ hT,
    by rw [div_le_one hT]; exact hφT x₀ hx₀Ω, (div_mul_cancel₀ _ hT.ne').symm, ?_⟩
  simp only [hg, max_eq_left hφx₀.le]

/-- **The lower bound** ([Le] Thm 6.1, p. 25–26): see the module docstring. -/
theorem mul_toReal_le_of_touching {Ω : Set E} {u v : E → ℝ} {xb x₀ : E}
    {T r ν H σ₁ δ M : ℝ} {β : ℕ} (hΩo : IsOpen Ω) (huc : ContinuousOn u Ω) (hx₀ : x₀ ∈ Ω)
    (hT : 0 < T) (hr : 0 < r) (hν0 : 0 < ν) (hν1 : ν < 1) (hβ0 : β ≠ 0) (hH : 0 < H)
    (hvx₀ : v x₀ = H) (hδ1 : δ ≤ 1) (hMa : M * (1 / ν ^ β - 1) < 1 / 2) (hσ₁ : 0 < σ₁)
    (hS₁ : mongeAmpereSection Ω u x₀ σ₁ ⊆ mongeAmpereSection Ω u xb ((1 - ν * r) * T))
    (hsT : mongeAmpereSection Ω u xb ((1 - ν * r) * T) ⊆ mongeAmpereSection Ω u xb T)
    (hbT : Bornology.IsBounded (mongeAmpereSection Ω u xb T))
    (hv2 : ContDiffOn ℝ 2 v (mongeAmpereSection Ω u x₀ σ₁))
    (hv0 : ∀ y ∈ mongeAmpereSection Ω u x₀ σ₁, 0 ≤ v y)
    (hL : ∀ y ∈ mongeAmpereSection Ω u x₀ σ₁,
      ∑ i, ∑ j, (hessianMatrix u y).adjugateᵀ i j * hessianMatrix v y i j = 0)
    (hle : ∀ y ∈ mongeAmpereSection Ω u xb T,
      v y * ((u xb + fderiv ℝ u xb (y - xb) + T - u y) / T) ^ β ≤ H * r ^ β)
    (hcrit : ∀ w : E → ℝ, ContDiffOn ℝ 2 w (mongeAmpereSection Ω u x₀ (2 * (σ₁ / 2))) →
      (∀ y ∈ mongeAmpereSection Ω u x₀ (2 * (σ₁ / 2)), 0 ≤ w y) →
      (∀ y ∈ mongeAmpereSection Ω u x₀ (2 * (σ₁ / 2)),
        ∑ i, ∑ j, (hessianMatrix u y).adjugateᵀ i j * hessianMatrix w y i j ≤ 0) →
      ∀ k : ℕ, ENNReal.ofReal (1 - δ) * volume (mongeAmpereSection Ω u x₀ (σ₁ / 2)) <
          volume {y | y ∈ mongeAmpereSection Ω u x₀ (σ₁ / 2) ∧ M ^ (k + 1) < w y} →
        ∀ y ∈ mongeAmpereSection Ω u x₀ (σ₁ / 2), M ^ k < w y) :
    δ * (volume (mongeAmpereSection Ω u x₀ (σ₁ / 2))).toReal ≤
      (volume {y | y ∈ mongeAmpereSection Ω u xb T ∧ H / 2 < v y}).toReal := by
  have hνβ0 : 0 < ν ^ β := pow_pos hν0 β
  set a : ℝ := 1 / ν ^ β with ha
  have ha1 : 1 < a := by
    rw [ha, lt_div_iff₀ hνβ0, one_mul]; exact pow_lt_one₀ hν0.le hν1 hβ0
  have h2σ : 2 * (σ₁ / 2) = σ₁ := by ring
  rw [h2σ] at hcrit
  -- the cap `v ≤ a H` on `S(x₀, σ₁)`
  have hvup : ∀ y ∈ mongeAmpereSection Ω u x₀ σ₁, v y ≤ a * H := by
    intro y hy
    have hy1 := hS₁ hy
    have hφy : ν * r * T < u xb + fderiv ℝ u xb (y - xb) + T - u y := by
      have := hy1.2; nlinarith
    have h1 : (ν * r) ^ β ≤ ((u xb + fderiv ℝ u xb (y - xb) + T - u y) / T) ^ β :=
      pow_le_pow_left₀ (by positivity) (by rw [le_div_iff₀ hT]; linarith) β
    have h2 : v y * (ν * r) ^ β ≤ H * r ^ β :=
      le_trans (mul_le_mul_of_nonneg_left h1 (hv0 y hy)) (hle y (hsT hy1))
    rw [mul_pow] at h2
    have hrβ : 0 < r ^ β := pow_pos hr β
    have h3 : v y * ν ^ β ≤ H := by
      have h4 : v y * ν ^ β * r ^ β ≤ H * r ^ β := by rw [mul_assoc]; exact h2
      exact le_of_mul_le_mul_right h4 hrβ
    calc v y = v y * ν ^ β / ν ^ β := by field_simp
      _ ≤ H / ν ^ β := div_le_div_of_nonneg_right h3 hνβ0.le
      _ = a * H := by rw [ha]; ring
  -- the auxiliary supersolution `w`
  set D : ℝ := (a - 1) * H with hD
  have hD0 : 0 < D := mul_pos (by linarith) hH
  set w : E → ℝ := fun y => a * H / D + (-1 / D) * v y with hw
  have hw_eq : ∀ y, w y = (a * H - v y) / D := fun y => by simp only [hw]; field_simp; ring
  have hwx₀ : w x₀ = 1 := by
    rw [hw_eq, hvx₀, div_eq_one_iff_eq hD0.ne', hD]; ring
  have hσ0 : 0 < σ₁ / 2 := by positivity
  have hw2 : ContDiffOn ℝ 2 w (mongeAmpereSection Ω u x₀ σ₁) :=
    contDiffOn_const.add (contDiffOn_const.mul hv2)
  have hw0 : ∀ y ∈ mongeAmpereSection Ω u x₀ σ₁, 0 ≤ w y := fun y hy => by
    rw [hw_eq]; exact div_nonneg (by linarith [hvup y hy]) hD0.le
  have hLw : ∀ y ∈ mongeAmpereSection Ω u x₀ σ₁,
      ∑ i, ∑ j, (hessianMatrix u y).adjugateᵀ i j * hessianMatrix w y i j ≤ 0 := by
    intro y hy
    have hvy : ContDiffAt ℝ 2 v y :=
      hv2.contDiffAt ((isOpen_mongeAmpereSection hΩo huc x₀ _).mem_nhds hy)
    rw [hw, sum_adjugate_mul_hessianMatrix_affine hvy, hL y hy, mul_zero]
  have hnot : ¬ ENNReal.ofReal (1 - δ) * volume (mongeAmpereSection Ω u x₀ (σ₁ / 2)) <
      volume {y | y ∈ mongeAmpereSection Ω u x₀ (σ₁ / 2) ∧ M ^ (0 + 1) < w y} := by
    intro hlt
    have := hcrit w hw2 hw0 hLw 0 hlt x₀ (mem_mongeAmpereSection_self hx₀ hσ0)
    rw [hwx₀, pow_zero] at this
    exact lt_irrefl _ this
  have hσσ₁ : mongeAmpereSection Ω u x₀ (σ₁ / 2) ⊆ mongeAmpereSection Ω u x₀ σ₁ :=
    mongeAmpereSection_mono (by linarith)
  have hbσ : Bornology.IsBounded (mongeAmpereSection Ω u x₀ (σ₁ / 2)) :=
    hbT.subset (hσσ₁.trans (hS₁.trans hsT))
  have hQm : MeasurableSet {y | y ∈ mongeAmpereSection Ω u x₀ (σ₁ / 2) ∧ M ^ (0 + 1) < w y} :=
    ((hw2.continuousOn.mono hσσ₁).isOpen_inter_preimage
      (isOpen_mongeAmpereSection hΩo huc x₀ _) isOpen_Ioi).measurableSet
  have hlow := mul_toReal_le_toReal_sdiff hQm (fun y hy => hy.1) hbσ.measure_lt_top.ne
    hδ1 hnot
  have hsdX : mongeAmpereSection Ω u x₀ (σ₁ / 2) \
      {y | y ∈ mongeAmpereSection Ω u x₀ (σ₁ / 2) ∧ M ^ (0 + 1) < w y} ⊆
      {y | y ∈ mongeAmpereSection Ω u xb T ∧ H / 2 < v y} := by
    rintro y ⟨hy, hyQ⟩
    have hwy : w y ≤ M := by
      by_contra hcon; push Not at hcon; exact hyQ ⟨hy, by simpa using hcon⟩
    rw [hw_eq, div_le_iff₀ hD0, hD] at hwy
    refine ⟨hsT (hS₁ (hσσ₁ hy)), ?_⟩
    have : M * ((a - 1) * H) < H / 2 := by
      rw [← mul_assoc]; rw [ha] at hMa ⊢; nlinarith
    nlinarith
  have hXfin : volume {y | y ∈ mongeAmpereSection Ω u xb T ∧ H / 2 < v y} ≠ ∞ :=
    ne_top_of_le_ne_top hbT.measure_lt_top.ne (measure_mono fun y hy => hy.1)
  exact hlow.trans (ENNReal.toReal_mono hXfin (measure_mono hsdX))

end MongeAmpere.LinearizedHarnack

end
