/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.TrudingerWang.MultiplierAlternative
public import MongeAmpere.Boundary.TrudingerWang.SeparationFromBoundaryMinimum
public import MongeAmpere.Boundary.TrudingerWang.ThirdOrderTaylor
public import MongeAmpere.Boundary.Barriers.UniformBarrierConstants
public import MongeAmpere.Compat.Viscosity

/-!
# Quadratic boundary separation under the Trudinger–Wang hypotheses

The separation is stated in the form used with Savin, JAMS 2013, Thm 7.3.

`exists_separation_of_trudingerWang_data`: for `2 ≤ d`, `Ω` uniformly convex with `C³`
boundary, `φ ∈ C³(Ω̄)`, `λ > 0` and `K`, there is `ϱ > 0` such that every convex classical
solution `u` of `det D²u = f`, `λ ≤ f`, `‖f‖_{C^{0,α}} ≤ K`, `u = φ` on `∂Ω` (the hypotheses of
the public `exists_holderNormLE_two_of_contDiffOn_boundaryData`, verbatim) separates quadratically
from each of its supporting planes at boundary points: `u(y) - u(z) - ⟪p, y - z⟫ ≥ ϱ |y - z|²` on
`∂Ω`.

Constants, all chosen before `(f, u)`: boundary geometry `(μ, M, ν)` of `Ω`; a `C³` defining
function `ρ` and `g = min_{∂Ω} |Dρ| > 0`; Taylor constants of `φ` and `ρ` on `Ω̄`
(`exists_taylor_three`); the Lipschitz bound `L`; then `T, S, K₂, K₃, C₆` of `sep_or_expansion`, `ε`
from `exists_separation_core`, `δ` from the Taylor expansions, `ϱ`.
-/

public section

open Set Metric
open scoped NNReal RealInnerProductSpace

namespace MongeAmpere.BoundarySeparation

open MongeAmpere.BoundaryGeometry

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- A positive continuous function has a positive lower bound on a compact set. -/
theorem exists_pos_le_of_isCompact {S : Set (E d)} (hS : IsCompact S) {F : (E d) → ℝ}
    (hF : Continuous F) (hpos : ∀ x ∈ S, 0 < F x) : ∃ g > 0, ∀ x ∈ S, g ≤ F x := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => hx.elim⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hS.exists_isMinOn hne hF.continuousOn
  exact ⟨F x₀, hpos x₀ hx₀, fun x hx => hmin hx⟩

/-- The defining function vanishes on `∂Ω`. -/
theorem eq_zero_of_mem_frontier {Ω : Set (E d)} (hΩo : IsOpen Ω) {ρ : (E d) → ℝ}
    (hρ : Continuous ρ) (hΩ : Ω = {x | ρ x < 0}) {z : E d} (hz : z ∈ frontier Ω) : ρ z = 0 := by
  have h1 : z ∈ closure Ω := frontier_subset_closure hz
  have h2 : z ∉ Ω := fun hzΩ => by rw [hΩo.frontier_eq] at hz; exact hz.2 hzΩ
  rw [hΩ] at h1 h2
  have h3 := closure_lt_subset_le hρ continuous_const h1
  simp only [mem_ofPred_eq, not_lt] at h2 h3
  linarith

/-- The affine correction `w = u - u(z) - ⟪p, · - z⟫` of a convex `u` with `det D²u ≥ λ`. -/
theorem affine_correction {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    {u : (E d) → ℝ} (hucv : ConvexOn ℝ (closure Ω) u) (huc : ContinuousOn u (closure Ω))
    (hu2 : ContDiffOn ℝ 2 u Ω) {lam : ℝ} (hlam : 0 < lam)
    (hdet : ∀ x ∈ Ω, lam ≤ (hessianMatrix u x).det) (p : E d) (c : ℝ) :
    ConvexOn ℝ (closure Ω) (fun x => u x - (⟪p, x⟫ + c)) ∧
      ContinuousOn (fun x => u x - (⟪p, x⟫ + c)) Ω ∧
      MongeAmpere.DetHessianGE Ω (fun x => u x - (⟪p, x⟫ + c)) lam := by
  refine ⟨⟨hucv.1, fun x hx y hy a b ha hb hab => ?_⟩, ?_, ?_⟩
  · have h1 := hucv.2 hx hy ha hb hab
    simp only [smul_eq_mul, inner_add_right, real_inner_smul_right] at h1 ⊢
    have h2 : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    nlinarith
  · exact (huc.mono subset_closure).sub
      ((continuous_const.inner continuous_id).add continuous_const).continuousOn
  · exact (Compat.detHessianGE_of_le_det_hessianMatrix hΩo hΩc
      (hucv.subset subset_closure hΩc) hu2 hlam hdet).sub_affine p c

/-- **Quadratic separation at the boundary under the Trudinger–Wang hypotheses** (hypotheses of the
public `exists_holderNormLE_two_of_contDiffOn_boundaryData`). -/
theorem exists_separation_of_trudingerWang_data (hd : 2 ≤ d) {α : ℝ≥0}
    (hα : α ∈ Ioo (0 : ℝ≥0) 1) {Ω : Set (E d)} (hΩ : IsUniformlyConvexDomain 3 0 Ω)
    {φ : (E d) → ℝ} (hφ : ContDiffOn ℝ 3 φ (closure Ω)) {lam : ℝ} (hlam : 0 < lam)
    (K : ℝ≥0) :
    ∃ ϱ : ℝ, 0 < ϱ ∧ ∀ f u : (E d) → ℝ,
      (∀ x ∈ Ω, lam ≤ f x) → HolderNormLE 0 α Ω f K →
      ConvexOn ℝ (closure Ω) u → ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω →
      (∀ x ∈ Ω, (hessianMatrix u x).det = f x) → (∀ x ∈ frontier Ω, u x = φ x) →
      ∀ z ∈ frontier Ω, ∀ p : E d, (∀ y ∈ closure Ω, u z + ⟪p, y - z⟫ ≤ u y) →
      ∀ y ∈ frontier Ω, ϱ * ‖y - z‖ ^ 2 ≤ u y - u z - ⟪p, y - z⟫ := by
  -- geometry
  have hΩ21 : IsUniformlyConvexDomain 2 1 Ω := hΩ.mono (Or.inl ⟨by norm_num, le_rfl⟩)
  obtain ⟨μ, M, ν, Q, h⟩ := hΩ21.exists_uniformBoundaryGeometry one_pos
  have hμ := h.μ_pos
  have hM := h.M_nonneg
  -- the compact set `Ω̄`
  have hKc : Convex ℝ (closure Ω) := hΩ.convex.closure
  have hKk : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  have hU : UniqueDiffOn ℝ (closure Ω) := by
    obtain ⟨x, hx⟩ := hΩ.nonempty
    refine uniqueDiffOn_convex hKc ⟨x, interior_mono subset_closure ?_⟩
    rwa [hΩ.isOpen.interior_eq]
  -- defining function
  obtain ⟨ρ, hρ3, -, hΩeq, hgrad, -⟩ := hΩ.exists_definingFunction
  replace hρ3 : ContDiff ℝ 3 ρ := hρ3
  have hρ0 : ∀ y ∈ frontier Ω, ρ y = 0 := fun y hy =>
    eq_zero_of_mem_frontier hΩ.isOpen hρ3.continuous hΩeq hy
  obtain ⟨g, hg, hgle⟩ := exists_pos_le_of_isCompact (hKk.of_isClosed_subset isClosed_frontier
    frontier_subset_closure) (hρ3.continuous_fderiv (by norm_num)).norm
    (fun x hx => norm_pos_iff.2 (hgrad x (hρ0 x hx)))
  have hgρ : ∀ z ∈ frontier Ω, g ≤ ‖fderivWithin ℝ ρ (closure Ω) z‖ := by
    intro z hz
    rw [((hρ3.differentiable (by norm_num)) z).hasFDerivAt.hasFDerivWithinAt.fderivWithin
      (hU z (frontier_subset_closure hz))]
    exact hgle z hz
  -- Taylor constants
  obtain ⟨Cφ, hCφ, hφB, hφ1, hφε⟩ := exists_taylor_three hKc hKk hU hφ
  obtain ⟨Cρ, hCρ, hρB, hρ1, hρε⟩ := exists_taylor_three hKc hKk hU hρ3.contDiffOn
  -- Lipschitz bound
  obtain ⟨L, P, hL, hLP⟩ := exists_barriers_of_trudingerWang_data (by omega) hα hΩ hφ K
  -- constants of the multiplier step
  set T := Cφ + L + (Cφ + 1) / μ with hT
  set S := T / g with hS
  have hT0 : 0 ≤ T := by positivity
  have hS0 : 0 ≤ S := by positivity
  set K₂ := max (Cφ + S * Cρ) 1 with hK₂
  set K₃ := Cφ + S * Cρ with hK₃
  set C₆ := Cφ + T * max (μ⁻¹ / 2 + M) 1 + 1 with hC₆
  have hK₂0 : 0 < K₂ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hK₃0 : 0 ≤ K₃ := by positivity
  have hC₆0 : 0 < C₆ := by positivity
  -- the core
  obtain ⟨ε, hε, hcore⟩ := exists_separation_core hd hμ hM hK₂0 hK₃0 hlam hC₆0
  have hε' : 0 < ε / (1 + S) := by positivity
  obtain ⟨δφ, hδφ, hφ3⟩ := hφε _ hε'
  obtain ⟨δρ, hδρ, hρ3⟩ := hρε _ hε'
  obtain ⟨ϱ, hϱ, hϱc⟩ := hcore (min δφ δρ) (lt_min hδφ hδρ)
  refine ⟨min 1 ϱ, lt_min one_pos hϱ, ?_⟩
  intro f u hlamf hfK hucv huc hu2 hdet hbd z hz p hp y hy
  have hzK := frontier_subset_closure hz
  obtain ⟨hLip, -⟩ := hLP f u hfK hucv huc hu2 hdet hbd
  have hsep := sep_or_expansion h hz hCφ hg (hφB z hzK).1 (hφB z hzK).2.1 (hφB z hzK).2.2
    (hρB z hzK).2.1 (hρB z hzK).2.2 (hgρ z hz) (hφ1 z hzK) (hρ1 z hzK)
    (fun y hy hyδ => hφ3 z hzK y hy (hyδ.trans (min_le_left _ _)))
    (fun y hy hyδ => hρ3 z hzK y hy (hyδ.trans (min_le_right _ _)))
    hρ0 hLip hbd hp (T := T) (S := S) (K₂ := K₂) (K₃ := K₃) (C₆ := C₆) le_rfl le_rfl
    (le_max_left _ _) le_rfl (by linarith)
  rcases hsep with hbig | ⟨H, G, hH, hG, hexp, hup⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      ((one_mul _).le.trans (hbig y hy))
  · obtain ⟨hwcv, hwc, hGE⟩ := affine_correction hΩ.isOpen hΩ.convex hucv huc hu2 hlam
      (fun x hx => (hlamf x hx).trans (hdet x hx).ge) p (u z - ⟪p, z⟫)
    have hwe : ∀ x, u x - (⟪p, x⟫ + (u z - ⟪p, z⟫)) = u x - u z - ⟪p, x - z⟫ := fun x => by
      rw [inner_sub_right]; ring
    simp only [hwe] at hwcv hwc hGE
    have hw0 : ∀ x ∈ closure Ω, 0 ≤ u x - u z - ⟪p, x - z⟫ := fun x hx => by
      linarith [hp x hx]
    have hexp' : ∀ y ∈ frontier Ω, ‖y - z‖ ≤ min δφ δρ →
        |(u y - u z - ⟪p, y - z⟫) - H (y - z) (y - z) / 2 -
          G (y - z) (y - z) (y - z) / 6| ≤ ε * ‖y - z‖ ^ 3 := by
      intro y hy hyδ
      have := hexp y hy hyδ
      rwa [div_mul_cancel₀ _ (by positivity : (1 + S) ≠ 0)] at this
    have := hϱc Ω ν Q h hΩ.isBounded z hz (fun x => u x - u z - ⟪p, x - z⟫) hwcv hwc hGE
      hw0 hup H G hH hG hexp' y hy
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans this

end MongeAmpere.BoundarySeparation

end
