/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pointwise.QuadraticApproximation
public import MongeAmpere.Boundary.Pointwise.PointwiseC2AlphaOfApproximation
public import MongeAmpere.Boundary.Global.PointwiseEstimateAdapter

/-!
# Savin's Lemma 7.5 in the shapes used downstream

* `quadraticApproximation_of_le_one`: `QuadraticApproximation m k α lam Lam μ` for `k > 0`, `0 ≤ α`,
  `0 < lam`, `μ ≤ 1` (vacuous when `Lam < lam`);
* `quadraticApproximationFamily_holds`: `QuadraticApproximationFamily m α` for `0 < α` (the consumer
  is `GlobalRegularity.pointwiseC2AlphaSep_of_quadraticApproximation`);
* `exists_pointwise_c2Alpha`: `BoundaryExpansion.exists_pointwise_c2Alpha_of_quadraticApproximation`
  without its Lemma 7.5 premise, for `μ ≤ 1`.
-/

public section

open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryExpansion.Compactness

open MongeAmpere MongeAmpere.BoundaryLocalization

variable {m : ℕ}

local notation "F" => EuclideanSpace ℝ (Fin (m + 1))

/-- **[S] Lemma 7.5** for all `0 < lam`, `Lam`, `μ ≤ 1`. -/
theorem quadraticApproximation_of_le_one {k α lam Lam μ : ℝ} (hk : 0 < k) (hα : 0 ≤ α)
    (hlam : 0 < lam)
    (hμ1 : μ ≤ 1) : QuadraticApproximation m k α lam Lam μ := by
  rcases le_or_gt lam Lam with hLam | hLam
  · exact quadraticApproximation_holds hk hα hlam hLam hμ1
  · intro _
    refine ⟨1, le_rfl, fun δ ε _ _ => ⟨1, one_pos, 1, one_pos, le_rfl, ?_⟩⟩
    intro f₀ e D w g Bq Bp h1 h2
    exact absurd (h1.trans h2) (not_le.2 hLam)

/-- **[S] Lemma 7.5 in the shape of `GlobalRegularity.QuadraticApproximationFamily`**. -/
theorem quadraticApproximationFamily_holds {α : ℝ} :
    ∀ m : ℕ, 1 ≤ m → 0 < α → α < 1 → GlobalRegularity.QuadraticApproximationFamily m α := by
  intro m _ hα _ lam Λ μ hlam _ _ hμ1 k hk
  exact quadraticApproximation_of_le_one hk hα.le hlam hμ1

/-- **[S] Theorem 7.1** (`BoundaryExpansion.exists_pointwise_c2Alpha_of_quadraticApproximation`)
without the Lemma 7.5 premise, for `μ ≤ 1`. -/
theorem exists_pointwise_c2Alpha {μ lam Lam α : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hlam : 0 < lam)
    (hα : 0 < α)
    (hα1 : α < 1) {e : F} (he : ‖e‖ = 1) :
    ∀ ρ > 0, ∀ M Mq Mp : ℝ, 0 ≤ M → 0 ≤ Mq → 0 ≤ Mp → ∃ C > 0, ∃ r₁ > 0,
      ∀ (Ω : Set F) (u f : F → ℝ) (Bq Bp : F →L[ℝ] F →L[ℝ] ℝ),
        SavinSetting ρ μ lam Lam e Ω u →
        MongeAmpere.DetHessianGEFun Ω u f → MongeAmpere.DetHessianLEFun Ω u f →
        (∀ x ∈ Ω, lam ≤ f x ∧ f x ≤ Lam) →
        (∀ x ∈ Ω, ‖x‖ < ρ → |f x - f 0| ≤ M * ‖x‖ ^ α) →
        ‖Bq‖ ≤ Mq → ‖Bp‖ ≤ Mp →
        (∀ x ∈ frontier Ω, ‖x‖ < ρ →
          |⟪x, e⟫ - Bq (tanPart e x) (tanPart e x)| ≤ M * ‖x‖ ^ (2 + α)) →
        (∀ x ∈ frontier Ω, ‖x‖ < ρ →
          |u x - Bp (tanPart e x) (tanPart e x)| ≤ M * ‖x‖ ^ (2 + α)) →
        (∀ x, μ * ‖tanPart e x‖ ^ 2 ≤ Bp (tanPart e x) (tanPart e x)) →
        (∀ x, Bp (tanPart e x) (tanPart e x) ≤ μ⁻¹ * ‖tanPart e x‖ ^ 2) →
        ∃ A : F →L[ℝ] F, (∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) ∧ (∀ v, 0 ≤ ⟪A v, v⟫) ∧
          A.det = f 0 ∧ ‖A‖ ≤ C ∧
          ∀ x ∈ Ω, ‖x‖ < r₁ → |u x - ⟪A x, x⟫ / 2| ≤ C * ‖x‖ ^ (2 + α) :=
  exists_pointwise_c2Alpha_of_quadraticApproximation hμ hlam hα hα1
      (fun k hk => quadraticApproximation_of_le_one hk hα.le hlam hμ1) he

end MongeAmpere.BoundaryExpansion.Compactness

end
