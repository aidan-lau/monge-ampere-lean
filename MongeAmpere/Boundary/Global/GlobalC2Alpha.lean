/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Global.GlobalC2AlphaOfPerturbation
public import MongeAmpere.Boundary.Global.PerturbativeInteriorEstimate

/-!
# Global `C^{2,α}(Ω̄)` estimate with the perturbative premise discharged

`exists_global_c2Alpha_of_separation`: `exists_global_c2Alpha_of_perturbative` with the premise
`InteriorPerturbativeC2Alpha d α` supplied by `interiorPerturbativeC2Alpha`; the only remaining
premise is Savin's Theorem 7.1 in the form `PointwiseC2AlphaSep` (lower separation on all of `∂Ω`).
-/

public section

open Set Metric
open scoped NNReal RealInnerProductSpace

namespace MongeAmpere.GlobalRegularity

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- **Global `C^{2,α}(Ω̄)` estimate** ([S] Thm 7.3), given only [S] Thm 7.1 (`PointwiseC2AlphaSep`).
-/
theorem exists_global_c2Alpha_of_separation (hd : 2 ≤ d) {α : ℝ≥0}
    (hα : α ∈ Ioo (0 : ℝ≥0) 1) (h71 : PointwiseC2AlphaSep d α)
    {Ω : Set (E d)} (hΩ : IsUniformlyConvexDomain 2 α Ω) {φ : (E d) → ℝ} {Mφ : ℝ}
    (hφ0 : ∀ z ∈ frontier Ω, |φ z| ≤ Mφ)
    (hφ : ∀ z ∈ frontier Ω, ∃ (g : E d) (B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ), ‖g‖ ≤ Mφ ∧
      ‖B‖ ≤ Mφ ∧ ∀ x ∈ frontier Ω,
        |φ x - φ z - ⟪g, x - z⟫ - B (x - z) (x - z) / 2| ≤ Mφ * ‖x - z‖ ^ (2 + (α : ℝ)))
    {lam L P ϱ : ℝ} (hlam : 0 < lam) (hϱ : 0 < ϱ) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ f u : (E d) → ℝ, ConvexOn ℝ (closure Ω) u →
      ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω →
      (∀ x ∈ Ω, (hessianMatrix u x).det = f x) → (∀ x ∈ Ω, lam ≤ f x) →
      HolderNormLE 0 α Ω f K → (∀ x ∈ frontier Ω, u x = φ x) →
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |u y - u x| ≤ L * ‖y - x‖) →
      (∀ z ∈ frontier Ω, ∃ p : E d, ‖p‖ ≤ P ∧ ∀ y ∈ closure Ω, u z + ⟪p, y - z⟫ ≤ u y) →
      (∀ z ∈ frontier Ω, ∀ p : E d, (∀ y ∈ closure Ω, u z + ⟪p, y - z⟫ ≤ u y) →
        ∀ y ∈ frontier Ω, ϱ * ‖y - z‖ ^ 2 ≤ u y - u z - ⟪p, y - z⟫) →
      HolderNormLE 2 α Ω u C :=
  exists_global_c2Alpha_of_perturbative hd hα h71 (interiorPerturbativeC2Alpha hd hα) hΩ hφ0 hφ
    (L := L) (P := P) hlam hϱ K

end MongeAmpere.GlobalRegularity

end
