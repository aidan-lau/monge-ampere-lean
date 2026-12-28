/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.ModelSolution.PassageToLimit
import MongeAmpere.Convex.ConvexGeometry
import MongeAmpere.Viscosity.Stability
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Lemma M: the model solution `w_Ω`

Lemma M (`w2p:lem:model`), assembled from Step 2 (the function `w` of (F8c) and the approximants
`w_j` of (F7) on `Ω^j`, `τ_j = 1/(4j)`) and Step 6 (passage to the limit).

The proved inputs (F7), (F8a), (F8b), (F8c), (F9) enter as explicit hypotheses, their public
statements verbatim. The constant `C_P(n, ρ)` is chosen before the domain; for `ρ ≥ 1` it is
`C_P(n, 1/2)`.

## Main results

* `exists_model_solution` (`w2p:lem:model`).
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped InnerProductSpace ContDiff

variable {n : ℕ}

/-- **Lemma M** (`w2p:lem:model`). Let `n ≥ 2`. There is `C_P : ℝ → ℝ` with `C_P(ρ) ≥ 1`
(depending only on `n` and `ρ`) such that for every normalized domain `Ω` (open, convex,
`B_1 ⊆ Ω ⊆ B_n`) there is a function `w = w_Ω ∈ C(closure Ω) ∩ C³(Ω)`, convex, with
`det D²w = 1` in `Ω` (classically) and `w = 0` on `∂Ω`, and for every `ρ > 0` and `x ∈ Ω_ρ`:
`‖D²w(x)‖ ≤ C_P(ρ)` and `|D³w(x)[e₁, e₂, e₃]| ≤ C_P(ρ)` for unit vectors `e₁`, `e₂`, `e₃`.
`hF7`, `hF8a`, `hF8b`, `hF8c`, `hF9` are the public statements of (F7), (F8a), (F8b), (F8c), (F9).
-/
theorem exists_model_solution
    (hF7 : ∀ {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))},
      MongeAmpere.IsSmoothUniformlyConvexDomain U → ∀ {Λ : ℝ}, 0 < Λ →
      ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ ∞ g →
      ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w (closure U) ∧
        ConvexOn ℝ (closure U) w ∧ (∀ x ∈ U, (fderiv ℝ (gradient w) x).det = Λ) ∧
        (∀ x ∈ frontier U, w x = g x) ∧
        ∀ w' : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w' (closure U) →
          ConvexOn ℝ (closure U) w' → (∀ x ∈ U, (fderiv ℝ (gradient w') x).det = Λ) →
          (∀ x ∈ frontier U, w' x = g x) → EqOn w' w (closure U))
    (hF8a : ∀ {n : ℕ} [NeZero n] {M : ℝ}, 1 ≤ M →
      ∃ C : ℝ, ∀ (U : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n) → ℝ),
        MongeAmpere.IsSmoothUniformlyConvexDomain U → ContDiffOn ℝ 4 v (closure U) →
        ConvexOn ℝ (closure U) v → (∀ x ∈ U, (fderiv ℝ (gradient v) x).det = 1) →
        (∀ x ∈ frontier U, v x = 0) → (∀ x ∈ U, |v x| + ‖gradient v x‖ ≤ M) →
        ∀ x ∈ U, |v x| * ‖fderiv ℝ (gradient v) x‖ ≤ C)
    (hF8b : ∀ {n : ℕ} [NeZero n] {lam Lam : ℝ}, 0 < lam → lam ≤ Lam →
      ∃ αbar C : ℝ, 0 < αbar ∧ αbar < 1 ∧
        ∀ (F : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → ℝ)
          (v : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ),
          ConcaveOn ℝ {A | IsSelfAdjoint A} F →
          (∀ A P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n), IsSelfAdjoint A →
            P.IsPositive → lam * ‖P‖ ≤ F (A + P) - F A ∧ F (A + P) - F A ≤ Lam * ‖P‖) →
          ContDiffOn ℝ 4 v (Metric.ball 0 1) →
          (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
            F (fderiv ℝ (gradient v) x) = 0) →
          (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, |v x| ≤ M) →
          ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
            ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
              ‖fderiv ℝ (gradient v) x - fderiv ℝ (gradient v) y‖ ≤
                C * (M + |F 0|) * dist x y ^ αbar)
    (hF8c : ∀ {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}, IsOpen U →
      U.Nonempty → Convex ℝ U → Bornology.IsBounded U →
      ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn w (closure U) ∧ ConvexOn ℝ U w ∧
        MongeAmpere.IsAlexandrovMeasure U w (volume.restrict U) ∧
          (∀ x ∈ frontier U, w x = 0) ∧
        ∀ w' : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn w' (closure U) → ConvexOn ℝ U w' →
          MongeAmpere.IsAlexandrovMeasure U w' (volume.restrict U) →
            (∀ x ∈ frontier U, w' x = 0) → EqOn w' w (closure U))
    (hF9 : ∀ {n : ℕ} [NeZero n] {β θ : ℝ}, 0 < β → β < 1 → 0 < θ →
      ∃ C : ℝ, ∀ (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
        (g : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ),
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4), (a x).IsSymm) →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
          ∀ ξ : EuclideanSpace ℝ (Fin n),
            θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j ∧
              ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ θ⁻¹ * ‖ξ‖ ^ 2) →
        (∀ i j, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
          ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
            ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
              |a x i j| + |a y i j - a z i j| / dist y z ^ β ≤ θ⁻¹) →
        (∀ r : ℝ, r < 3 / 4 → ∃ C' : ℝ, MongeAmpere.HasC2AlphaBound (Metric.ball 0 r) g β C') →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
          ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) = 0) →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4), |g x| ≤ M) →
        MongeAmpere.HasC2AlphaBound (Metric.ball 0 (1 / 2)) g β (C * M))
    (hn : 2 ≤ n) :
    ∃ CP : ℝ → ℝ, (∀ ρ : ℝ, 0 < ρ → 1 ≤ CP ρ) ∧
      ∀ Ω : Set (EuclideanSpace ℝ (Fin n)), IsOpen Ω → Convex ℝ Ω → ball 0 1 ⊆ Ω →
        Ω ⊆ ball 0 n →
        ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn w (closure Ω) ∧ ContDiffOn ℝ 3 w Ω ∧
          ConvexOn ℝ (closure Ω) w ∧ (∀ x ∈ Ω, (fderiv ℝ (gradient w) x).det = 1) ∧
          (∀ x ∈ frontier Ω, w x = 0) ∧
          ∀ ρ : ℝ, 0 < ρ → ∀ x ∈ {x ∈ Ω | ρ < infDist x (frontier Ω)},
            ‖fderiv ℝ (gradient w) x‖ ≤ CP ρ ∧
            ∀ e₁ e₂ e₃ : EuclideanSpace ℝ (Fin n), ‖e₁‖ = 1 → ‖e₂‖ = 1 → ‖e₃‖ = 1 →
              |fderiv ℝ (fderiv ℝ (fderiv ℝ w)) x e₁ e₂ e₃| ≤ CP ρ := by
  have hNZ : NeZero n := ⟨by omega⟩
  -- the constants, from Step 6
  have key : ∀ ρ : ℝ, ∃ c : ℝ, 0 < ρ → ρ < 1 → 1 ≤ c ∧
      ∀ Ω : Set (EuclideanSpace ℝ (Fin n)), IsOpen Ω → Convex ℝ Ω → ball 0 1 ⊆ Ω →
      Ω ⊆ ball 0 n → ∀ w : EuclideanSpace ℝ (Fin n) → ℝ, IsWeakModelSolution Ω w →
      ∀ (τ : ℕ → ℝ) (Ωs : ℕ → Set (EuclideanSpace ℝ (Fin n)))
        (ws : ℕ → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ j, 0 < τ j) → Tendsto τ atTop (𝓝 0) → (∀ j, IsApproximatingDomain Ω (τ j) (Ωs j)) →
      (∀ j, IsApproximatingSolution (Ωs j) (ws j)) →
      ∀ x ∈ {x ∈ Ω | ρ < infDist x (frontier Ω)},
        (fderiv ℝ (gradient w) x).det = 1 ∧ ‖fderiv ℝ (gradient w) x‖ ≤ c ∧
        ∀ e₁ e₂ e₃ : EuclideanSpace ℝ (Fin n), ‖e₁‖ = 1 → ‖e₂‖ = 1 → ‖e₃‖ = 1 →
          |fderiv ℝ (fderiv ℝ (fderiv ℝ w)) x e₁ e₂ e₃| ≤ c := by
    intro ρ
    by_cases hρ : 0 < ρ ∧ ρ < 1
    · obtain ⟨θ, α, C, hθ0, hθ1, -, -, h6⟩ :=
        exists_limit_contDiffOn_and_bounds hF8a hF8b hF9 hn hρ.1 hρ.2
      refine ⟨max θ⁻¹ C, fun _ _ => ⟨(one_le_inv₀ hθ0 |>.2 hθ1).trans (le_max_left _ _),
        fun Ω hΩo hΩc hB1 hBn w hw τ Ωs ws hτ0 hτ hΩs hws x hx => ?_⟩⟩
      obtain ⟨-, -, -, -, -, hpt⟩ := h6 Ω hΩo hΩc hB1 hBn w hw τ Ωs ws hτ0 hτ hΩs hws
      obtain ⟨hdet, -, hH, -, h3, -⟩ := hpt x hx
      exact ⟨hdet, hH.trans (le_max_left _ _), fun e₁ e₂ e₃ h₁ h₂ h₃ =>
        (h3 e₁ e₂ e₃ h₁ h₂ h₃).trans (le_max_right _ _)⟩
    · exact ⟨0, fun h0 h1 => absurd ⟨h0, h1⟩ hρ⟩
  choose c hc using key
  refine ⟨fun ρ => if ρ < 1 then c ρ else c (1 / 2), fun ρ hρ => ?_,
    fun Ω hΩo hΩc hB1 hBn => ?_⟩
  · dsimp only
    split_ifs with h
    · exact (hc ρ hρ h).1
    · exact (hc (1 / 2) (by norm_num) (by norm_num)).1
  -- Step 2: `w` and the approximants
  obtain ⟨w, hw⟩ := lemM_step2_apply_alexandrov hF8c hn hΩo hΩc hB1 hBn
  have happ := fun j : ℕ => lemM_step2_apply_cns hF7 hn hΩo hΩc hB1 hBn (j := j + 1) (by omega)
  choose Ωs hΩs ws hws using happ
  set τ : ℕ → ℝ := fun j => 1 / (4 * ((j + 1 : ℕ) : ℝ)) with hτdef
  have hτ0 : ∀ j, 0 < τ j := fun j => by simp only [hτdef]; positivity
  have hτ : Tendsto τ atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 / 4 : ℝ))).mul
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [mul_zero] at h
    refine h.congr fun j => ?_
    simp only [hτdef]
    push_cast
    field_simp
  have hC3 := lemMSeq_contDiffOn_domain hF8a hF8b hF9 hn hΩo hΩc hB1 hBn hw
    (⟨hτ0, hτ, hΩs, hws⟩ : IsApproximatingSeq Ω τ Ωs ws)
  have hne : Ω ≠ univ := MongeAmpere.ne_univ_of_isBounded (isBounded_ball.subset hBn)
  refine ⟨w, hw.1, hC3, MongeAmpere.convexOn_closure_of_continuousOn hw.2.1 hw.1, ?_,
    hw.2.2.2, ?_⟩
  · intro x hx
    have hd := MongeAmpere.infDist_frontier_pos hΩo hne hx
    set ρ : ℝ := min (infDist x (frontier Ω) / 2) (1 / 2)
    have hρ0 : 0 < ρ := lt_min (by positivity) (by norm_num)
    have hρ1 : ρ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    exact ((hc ρ hρ0 hρ1).2 Ω hΩo hΩc hB1 hBn w hw τ Ωs ws hτ0 hτ hΩs hws x
      ⟨hx, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩).1
  · intro ρ hρ x hx
    dsimp only
    split_ifs with h
    · exact ((hc ρ hρ h).2 Ω hΩo hΩc hB1 hBn w hw τ Ωs ws hτ0 hτ hΩs hws x hx).2
    · exact ((hc (1 / 2) (by norm_num) (by norm_num)).2 Ω hΩo hΩc hB1 hBn w hw τ Ωs ws hτ0 hτ
        hΩs hws x (lemMInner_mono (by linarith) hx)).2

end MongeAmpere

end
