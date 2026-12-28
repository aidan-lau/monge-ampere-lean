/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pogorelov.HalfDomainLinearChange
public import MongeAmpere.Boundary.Pogorelov.NormalizingLinearMap

/-!
# [S] Thm 6.4 (Pogorelov estimate in a half-domain), general quadratic data

Source ([S] = O. Savin, JAMS 26 (2013), arXiv 1101.5436, Thm 6.4).

`exists_halfDomain_c2_lipschitz_bound`: for `0 < k ≤ 1` and `0 < λ ≤ Λ` there is `c₀ ∈ (0, 1/2]`
depending only on `n, k, λ, Λ` such that: if `|e| = 1`, `Q` is a symmetric operator with
`λ|x|² ≤ p(x) := ⟪Q x, x⟫/2 ≤ Λ|x|²` for `x ⊥ e`, `Ω` is open and convex with
`B_k ∩ {x_n > 0} ⊆ Ω ⊆ B_{1/k} ∩ {x_n > 0}`, and `v` is a convex viscosity solution of `det D²v = 1`
in `Ω` with (Def. 2.5) `v = p` on `{p < 1} ∩ ∂Ω ∩ {x_n = 0}`, `v = 1` on the rest of `∂Ω`
(`savinDataQ p e`), then on `Ω ∩ B_{c₀}`: `v` is twice differentiable, `|v|, |∇v|, ‖D²v‖ ≤ c₀⁻¹`,
`D²v ≥ c₀ Id` and `‖D²v(x) - D²v(y)‖ ≤ c₀⁻¹ |x - y|`.

[S]'s `ϱ|x'|² ≤ p ≤ ϱ⁻¹|x'|²` is `λ = ϱ`, `Λ = ϱ⁻¹`; [S] Lemma 7.5's `|x'|²/2 ≤ p ≤ 2|x'|²` is
`λ = 1/2`, `Λ = 2`. Route: `exists_normalizing_map` (spectral theorem) and
`exists_halfDomain_c2_lipschitz_bound_of_normalizer` (reduction to `p = |x'|²/2`,
`exists_halfDomain_c2_lipschitz_bound_faceQuad`).
-/

public section

open Set Metric Filter Topology
open scoped InnerProductSpace

namespace MongeAmpere.HalfDomainViscosity

open MongeAmpere MongeAmpere.BoundaryViscosity MongeAmpere.HalfDomainPogorelov

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **[S] Thm 6.4** (Pogorelov estimate in a half-domain, viscosity solutions, general quadratic
face data `p = ⟪Q x, x⟫/2`); see the module docstring. -/
theorem exists_halfDomain_c2_lipschitz_bound [NeZero n] {k lam Lam : ℝ} (hk : 0 < k) (hk1 : k ≤ 1)
    (hlam : 0 < lam)
    (hLam : lam ≤ Lam) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 2 ∧ ∀ (e : E) (Q : E →L[ℝ] E) (Ω : Set E) (v : E → ℝ),
      ‖e‖ = 1 → (∀ x y, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ) →
      (∀ x, ⟪x, e⟫_ℝ = 0 → lam * ‖x‖ ^ 2 ≤ ⟪Q x, x⟫_ℝ / 2) →
      (∀ x, ⟪x, e⟫_ℝ = 0 → ⟪Q x, x⟫_ℝ / 2 ≤ Lam * ‖x‖ ^ 2) →
      IsOpen Ω → Convex ℝ Ω → (∀ x : E, ‖x‖ < k → 0 < ⟪x, e⟫_ℝ → x ∈ Ω) →
      (∀ x ∈ Ω, ‖x‖ < 1 / k) → (∀ x ∈ Ω, 0 < ⟪x, e⟫_ℝ) → ConvexOn ℝ Ω v →
      DetHessianGE Ω v 1 → DetHessianLE Ω v 1 →
      HasBdryData Ω v (fun x => (savinDataQ (fun y => ⟪Q y, y⟫_ℝ / 2) e x : EReal)) →
      ∀ x ∈ Ω, ‖x‖ < c₀ →
        HasGradientAt v (gradient v x) x ∧ HasFDerivAt (gradient v) (hessian v x) x ∧
        |v x| ≤ c₀⁻¹ ∧ ‖gradient v x‖ ≤ c₀⁻¹ ∧ ‖hessian v x‖ ≤ c₀⁻¹ ∧
        (∀ z : E, c₀ * ‖z‖ ^ 2 ≤ ⟪hessian v x z, z⟫_ℝ) ∧
        ∀ y ∈ Ω, ‖y‖ < c₀ → ‖hessian v x - hessian v y‖ ≤ c₀⁻¹ * ‖x - y‖ := by
  obtain ⟨K, hK, hN⟩ := exists_normalizing_map (n := n) hlam hLam
  obtain ⟨c₁, hc1, hc12, hmain⟩ := exists_halfDomain_c2_lipschitz_bound_of_normalizer
      (n := n) hk hk1 hK
  refine ⟨c₁, hc1, hc12, fun e Q Ω v he hQ hlow hup => ?_⟩
  obtain ⟨T, c, hc, hdet, hTe, hface, hTn, hSn⟩ := hN e Q he hQ hlow hup
  exact hmain e (fun y => ⟪Q y, y⟫_ℝ / 2) T c Ω v he hc hdet hTe hface hTn hSn

end MongeAmpere.HalfDomainViscosity

end
