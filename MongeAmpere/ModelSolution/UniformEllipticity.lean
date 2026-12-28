/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.ModelSolution.LevelDomain
import MongeAmpere.Viscosity.Stability
import MongeAmpere.Basic.DetPositive
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Lemma M, Step 3: Pogorelov's estimate and the uniform ellipticity (wjD2)

The application of (F8a) (`w2p:lemM:step3#apply-pogorelov`) and Step 3 proper
(`w2p:lemM:step3`, display (wjD2)) of the proof of Lemma M.

The proved input (F8a) (`MongeAmpere.exists_abs_mul_norm_hessian_le`) enters as the explicit
hypothesis `hF8a`, its public statement verbatim (quantified over the dimension). Its premise
`v ∈ C⁴(closure U)` is discharged by `w_j ∈ C^∞(closure Ω^j)` and `closure U_j ⊆ Ω^j`.

The constants (`C_A`, `θ_σ`) are chosen before the domain: they depend only on `n` and `σ`.

## Main results

* `lemM_step3_apply_pogorelov` (`w2p:lemM:step3#apply-pogorelov`).
* `exists_approximant_hessian_elliptic` (`w2p:lemM:step3`).
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace ContDiff

variable {n : ℕ}

/-- **(F8a) on `U_j`** (`w2p:lemM:step3#apply-pogorelov`). For `n ≥ 2` and `0 < σ < 1` there is
`C_A = C_A(n, M_σ)` such that in the situation of `levelDomain_isSmoothUniformlyConvex`,
`|v_j| ‖D²v_j‖ ≤ C_A` on `U_j`. `hF8a` is the public statement of
`MongeAmpere.exists_abs_mul_norm_hessian_le`. -/
theorem lemM_step3_apply_pogorelov
    (hF8a : ∀ {n : ℕ} [NeZero n] {M : ℝ}, 1 ≤ M →
      ∃ C : ℝ, ∀ (U : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n) → ℝ),
        MongeAmpere.IsSmoothUniformlyConvexDomain U → ContDiffOn ℝ 4 v (closure U) →
        ConvexOn ℝ (closure U) v → (∀ x ∈ U, (fderiv ℝ (gradient v) x).det = 1) →
        (∀ x ∈ frontier U, v x = 0) → (∀ x ∈ U, |v x| + ‖gradient v x‖ ≤ M) →
        ∀ x ∈ U, |v x| * ‖fderiv ℝ (gradient v) x‖ ≤ C)
    (hn : 2 ≤ n) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∃ CA : ℝ, ∀ Ω : Set (EuclideanSpace ℝ (Fin n)), IsOpen Ω → Convex ℝ Ω → ball 0 1 ⊆ Ω →
      Ω ⊆ ball 0 n → ∀ w : EuclideanSpace ℝ (Fin n) → ℝ, IsWeakModelSolution Ω w →
      ∀ τ : ℝ, τ < σ / (4 * n) → ∀ Ωj : Set (EuclideanSpace ℝ (Fin n)),
          IsApproximatingDomain Ω τ Ωj →
      ∀ wj : EuclideanSpace ℝ (Fin n) → ℝ, IsApproximatingSolution Ωj wj →
      (∀ x ∈ frontier Ωj, |w x| ≤ σ / (8 * n)) →
      ∀ x ∈ {x ∈ Ωj | wj x < -(σ / (4 * n))},
        |wj x + σ / (4 * n)| * ‖fderiv ℝ (gradient fun x => wj x + σ / (4 * n)) x‖ ≤ CA := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨C, hC⟩ := hF8a (n := n) (one_le_lemMGradBound (n := n) (by omega) hσ0)
  refine ⟨C, fun Ω hΩo hΩc hB1 hBn w hw τ hτσ Ωj hΩj wj hwj hη => ?_⟩
  obtain ⟨-, -, -, hclU, hsm, hCv, hcv, hdet, hbd, -, hM⟩ :=
    levelDomain_isSmoothUniformlyConvex hn hΩo hΩc hB1 hBn hw hσ0 hσ1 hτσ hΩj hwj hη
  exact hC _ _ hsm ((hCv.mono hclU).of_le (by simp)) hcv hdet hbd hM

/-- **Lemma M, Step 3** (`w2p:lemM:step3`, display (wjD2)). For `n ≥ 2` and `0 < σ < 1` there
is `θ_σ ∈ (0, 1]` (`θ_σ = Λ_σ^{1-n}`, `Λ_σ = max {1, 8n C_A(n, M_σ)/σ}`), depending only on `n`
and `σ`, such that in the situation of `levelDomain_isSmoothUniformlyConvex` (`j ≥ j₀(σ)`), on
`Ω_σ`:
`θ_σ I ≤ D²w_j ≤ θ_σ⁻¹ I` (as quadratic forms, and `‖D²w_j‖ ≤ θ_σ⁻¹`) and `|∇w_j| ≤ M_σ`. -/
theorem exists_approximant_hessian_elliptic
    (hF8a : ∀ {n : ℕ} [NeZero n] {M : ℝ}, 1 ≤ M →
      ∃ C : ℝ, ∀ (U : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n) → ℝ),
        MongeAmpere.IsSmoothUniformlyConvexDomain U → ContDiffOn ℝ 4 v (closure U) →
        ConvexOn ℝ (closure U) v → (∀ x ∈ U, (fderiv ℝ (gradient v) x).det = 1) →
        (∀ x ∈ frontier U, v x = 0) → (∀ x ∈ U, |v x| + ‖gradient v x‖ ≤ M) →
        ∀ x ∈ U, |v x| * ‖fderiv ℝ (gradient v) x‖ ≤ C)
    (hn : 2 ≤ n) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      ∀ Ω : Set (EuclideanSpace ℝ (Fin n)), IsOpen Ω → Convex ℝ Ω → ball 0 1 ⊆ Ω →
      Ω ⊆ ball 0 n → ∀ w : EuclideanSpace ℝ (Fin n) → ℝ, IsWeakModelSolution Ω w →
      ∀ τ : ℝ, τ < σ / (4 * n) → ∀ Ωj : Set (EuclideanSpace ℝ (Fin n)),
          IsApproximatingDomain Ω τ Ωj →
      ∀ wj : EuclideanSpace ℝ (Fin n) → ℝ, IsApproximatingSolution Ωj wj →
      (∀ x ∈ frontier Ωj, |w x| ≤ σ / (8 * n)) →
      ∀ x ∈ {x ∈ Ω | σ < infDist x (frontier Ω)},
        (∀ v, θ * ‖v‖ ^ 2 ≤ ⟪hessian wj x v, v⟫_ℝ ∧ ⟪hessian wj x v, v⟫_ℝ ≤ θ⁻¹ * ‖v‖ ^ 2) ∧
        ‖hessian wj x‖ ≤ θ⁻¹ ∧ ‖gradient wj x‖ ≤ lemMGradBound n σ := by
  have : NeZero n := ⟨by omega⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨CA, hCA⟩ := lemM_step3_apply_pogorelov hF8a hn hσ0 hσ1
  set Λ : ℝ := max 1 (8 * n * CA / σ) with hΛ
  have hΛ1 : 1 ≤ Λ := le_max_left _ _
  have hΛpos : 0 < Λ := by linarith
  set θ : ℝ := (Λ ^ (n - 1))⁻¹ with hθ
  have hpow : Λ ≤ Λ ^ (n - 1) := le_self_pow₀ hΛ1 (by omega)
  have hθpos : 0 < θ := inv_pos.2 (pow_pos hΛpos _)
  have hθinv : θ⁻¹ = Λ ^ (n - 1) := inv_inv _
  have hθ1 : θ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hΛ1)
  refine ⟨θ, hθpos, hθ1, fun Ω hΩo hΩc hB1 hBn w hw τ hτσ Ωj hΩj wj hwj hη x hx => ?_⟩
  obtain ⟨-, -, hσU, -, -, -, -, -, -, -, hM⟩ :=
    levelDomain_isSmoothUniformlyConvex hn hΩo hΩc hB1 hBn hw hσ0 hσ1 hτσ hΩj hwj hη
  have hxU := hσU hx
  have hpog := hCA Ω hΩo hΩc hB1 hBn w hw τ hτσ Ωj hΩj wj hwj hη x hxU
  have hMx := hM x hxU
  rw [gradient_add_const'] at hpog hMx
  -- `w_j ≤ -3σ/(8n)` on `Ω_σ`
  have hwjx : wj x ≤ -(3 * σ / (8 * n)) := by
    have h1 := (lemM_eq_wj hn hΩo hΩc hB1 hBn hw hΩj hwj hη x hxU.1).2.1
    have h2 := (lemM_eq_wdist hn hΩo hΩc hB1 hBn hw x hx.1).2
    have h3 : -(infDist x (frontier Ω)) / (2 * n) < -σ / (2 * n) := by
      rw [div_lt_div_iff_of_pos_right (by positivity)]; linarith [hx.2]
    have h4 : -σ / (2 * n) + σ / (8 * n) = -(3 * σ / (8 * n)) := by field_simp; ring
    linarith
  have hv : σ / (8 * n) ≤ |wj x + σ / (4 * n)| := by
    rw [abs_of_neg (by
      have : σ / (4 * n) < 3 * σ / (8 * n) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith)]
    have : -(3 * σ / (8 * n)) + σ / (4 * n) = -(σ / (8 * n)) := by field_simp; ring
    linarith
  have hvpos : 0 < σ / (8 * n) := by positivity
  -- `‖D²w_j(x)‖ ≤ Λ`
  have hHn : ‖hessian wj x‖ ≤ Λ := by
    have hCA0 : 0 ≤ CA := le_trans (by positivity) hpog
    have h1 : σ / (8 * n) * ‖hessian wj x‖ ≤ CA :=
      le_trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _)) hpog
    have h2 : ‖hessian wj x‖ ≤ 8 * n * CA / σ := by
      rw [le_div_iff₀ hσ0]
      have : σ / (8 * n) * ‖hessian wj x‖ * (8 * n) = σ * ‖hessian wj x‖ := by field_simp
      nlinarith
    exact h2.trans (le_max_right _ _)
  -- the Hessian is positive with determinant one
  have hxj : x ∈ Ωj := hxU.1
  obtain ⟨⟨hΩjo, -⟩, -⟩ := id hΩj
  obtain ⟨hCj, hcvj, hdetj, -⟩ := id hwj
  have hnhds : closure Ωj ∈ 𝓝 x := mem_of_superset (hΩjo.mem_nhds hxj) subset_closure
  have hC2 : ContDiffAt ℝ 2 wj x := (hCj.contDiffAt hnhds).of_le (by simp)
  have hpos : (hessian wj x).IsPositive :=
    isPositive_of_inner (isSelfAdjoint_hessian hC2)
      (hessian_inner_nonneg_of_convexOn hC2 ⟨closure Ωj, hnhds, hcvj⟩)
  have hdet1 : (hessian wj x).det = 1 := hdetj x hxj
  refine ⟨fun v => ⟨inv_pow_mul_le_inner_of_det_eq_one hpos hΛ1 hHn hdet1 v, ?_⟩,
    by rw [hθinv]; exact hHn.trans hpow, ?_⟩
  · calc ⟪hessian wj x v, v⟫_ℝ ≤ ‖hessian wj x v‖ * ‖v‖ := real_inner_le_norm _ _
      _ ≤ ‖hessian wj x‖ * ‖v‖ * ‖v‖ := by gcongr; exact (hessian wj x).le_opNorm v
      _ ≤ θ⁻¹ * ‖v‖ ^ 2 := by
        rw [hθinv]
        have : ‖hessian wj x‖ ≤ Λ ^ (n - 1) := hHn.trans hpow
        nlinarith [norm_nonneg v]
  · have := abs_nonneg (wj x + σ / (4 * n))
    linarith

end MongeAmpere

end
