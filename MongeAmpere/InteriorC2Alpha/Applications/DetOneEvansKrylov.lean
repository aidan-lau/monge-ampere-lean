/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.InteriorC2Alpha.Applications.QuadraticTaylorBounds
public import MongeAmpere.InteriorC2Alpha.Applications.NormalizedDomainRegularity
public import MongeAmpere.Section.JohnMapCovariance

/-!
# Local Evans–Krylov estimate from Caffarelli's interior `C^{2,γ}` estimate

Let `u ∈ C²(B_ϱ(x))` with `det D²u = 1` and `lam I ≤ D²u ≤ Λ I`. Put `κ = max Λ lam`,
`R₀ = 2κ/lam + 1`, `s = ϱ/(2R₀)`, `t = κ s²`, `A = s I`, `Φ z = x + s z` (the John map
`johnMap x A`), and take the section `S = S_t(u, x)` of `u` in `B_ϱ(x)` and the normalized function
`V = t⁻¹ (u - ℓ_{x,t}) ∘ Φ` (`SectionGeometry.normalizedFn`) on `G = Φ⁻¹(S)`. The quadratic bounds
(`quadratic_bounds`) give `B₁ ⊆ G ⊆ B_{R₀}` and `S̄ ⊆ B_{ϱ/2}(x)`, so `V = 0` on `∂G`; and
`D²V(z) = κ⁻¹ D²u(Φ z)`, so `det D²V = κ^{-d}` (`SectionGeometry.hessianMatrix_normalizedFn`).
Caffarelli's estimate (`InteriorC2Alpha.interior_C2alpha`, constant density `κ^{-d}`, `γ = 1/2`,
distance `1/4`) bounds `D²V` and its `1/2`-Hölder seminorm on `B_{1/2}`; scaling back gives
`exists_local_estimate`: `‖D²u(x)‖ ≤ M` and `[D²u]_{1/2, B_{s/2}(x)} ≤ K`, with `s, M, K` depending
only on `d, lam, Λ, ϱ`.
-/

public section

open MeasureTheory Set Metric Matrix
open scoped NNReal ENNReal

namespace MongeAmpere.DetOneEvansKrylov

open MongeAmpere.SectionGeometry MongeAmpere.Compat

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- Equal Hessian matrices (up to a scalar) give equal second derivatives. -/
theorem fderiv_fderiv_eq_smul_of_hessianMatrix_eq {f g : E → ℝ} {z w : E} {c : ℝ}
    (h : hessianMatrix f z = c • hessianMatrix g w) :
    fderiv ℝ (fderiv ℝ f) z = c • fderiv ℝ (fderiv ℝ g) w := by
  have hij : ∀ i j, fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) = c * fderiv ℝ (fderiv ℝ g) w (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) := fun i j => by
    simpa [hessianMatrix] using congrFun (congrFun h i) j
  ext v v'
  rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v,
    ← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v']
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    EuclideanSpace.basisFun_apply, hij, Finset.mul_sum]

/-- `Φ z = x + s z` for `A = s I`. -/
theorem johnMap_smul_one (x : E) (s : ℝ) (z : E) :
    johnMap x (s • (1 : Mat)) z = x + s • z := by
  simp

/-- **Local Evans–Krylov estimate**. -/
theorem exists_local_estimate (hd : 0 < d) {lam Λ ϱ : ℝ} (hlam : 0 < lam) (hϱ : 0 < ϱ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M K : ℝ, 0 ≤ M ∧ 0 ≤ K ∧ ∀ (u : E → ℝ) (x : E),
      ContDiffOn ℝ 2 u (ball x ϱ) →
      (∀ y ∈ ball x ϱ, (hessianMatrix u y).det = 1) →
      (∀ y ∈ ball x ϱ, ∀ ξ : Fin d → ℝ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (hessianMatrix u y *ᵥ ξ) ∧
          ξ ⬝ᵥ (hessianMatrix u y *ᵥ ξ) ≤ Λ * (ξ ⬝ᵥ ξ)) →
      ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ M ∧
      ∀ y ∈ ball x δ, ∀ y' ∈ ball x δ,
        ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) y'‖ ≤
          K * dist y y' ^ ((1 / 2 : ℝ≥0) : ℝ) := by
  set κ := max Λ lam with hκdef
  have hκ : 0 < κ := hlam.trans_le (le_max_right _ _)
  have hΛκ : Λ ≤ κ := le_max_left _ _
  set R₀ := 2 * κ / lam + 1 with hR₀def
  have hR₀1 : 1 ≤ R₀ := by
    have : 0 ≤ 2 * κ / lam := by positivity
    linarith
  have hR₀ : 0 < R₀ := zero_lt_one.trans_le hR₀1
  have hlamR₀ : lam * R₀ = 2 * κ + lam := by rw [hR₀def]; field_simp
  set s := ϱ / (2 * R₀) with hsdef
  have hs : 0 < s := by positivity
  have hR₀s : R₀ * s = ϱ / 2 := by rw [hsdef]; field_simp
  have hsϱ : s < ϱ := by nlinarith
  set t := κ * s ^ 2 with htdef
  have ht : 0 < t := by positivity
  set f₀ := κ⁻¹ ^ d with hf₀def
  have hf₀ : 0 < f₀ := by positivity
  set A : Mat := s • (1 : Mat) with hAdef
  have hA : A.det ≠ 0 := by
    rw [hAdef, det_smul, det_one, mul_one]; exact pow_ne_zero _ hs.ne'
  have hAs : A.IsSymm := isSymm_one.smul s
  have hγ : (1 / 2 : ℝ≥0) ∈ Ioo (0 : ℝ≥0) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨C₀, hC₀⟩ := InteriorC2Alpha.interior_C2alpha (d := d) (lam := f₀) (Λ := f₀)
    (D := R₀) (ϱ := 1 / 4) (K := f₀.toNNReal) hf₀ le_rfl hγ (by norm_num)
  refine ⟨s / 2, by positivity, κ * C₀, κ * C₀ * s⁻¹ ^ ((1 / 2 : ℝ≥0) : ℝ), by positivity,
    by positivity, fun u x hu hdet hb => ?_⟩
  have hΦ : ∀ z, johnMap x A z = x + s • z := johnMap_smul_one x s
  -- convexity and the quadratic bounds of `u` on `B_ϱ(x)`
  have hpd : ∀ y ∈ ball x ϱ, (hessianMatrix u y).PosDef := fun y hy =>
    posDef_hessianMatrix_of_lower isOpen_ball hu hlam hy fun ξ => (hb y hy ξ).1
  have huc : ConvexOn ℝ (ball x ϱ) u :=
    (strictConvexOn_of_posDef_hessianMatrix isOpen_ball (convex_ball x ϱ) hu hpd).convexOn
  have hq : ∀ y ∈ ball x ϱ, lam * ‖y - x‖ ^ 2 / 2 ≤ u y - u x - fderiv ℝ u x (y - x) ∧
      u y - u x - fderiv ℝ u x (y - x) ≤ κ * ‖y - x‖ ^ 2 / 2 := fun y hy => by
    obtain ⟨h1, h2⟩ := quadratic_bounds hu hb hy
    refine ⟨h1, h2.trans ?_⟩
    have := mul_le_mul_of_nonneg_right hΛκ (sq_nonneg ‖y - x‖)
    linarith
  -- the section `S` and the normalized domain `G`
  set S := mongeAmpereSection (ball x ϱ) u x t with hSdef
  set G := johnMap x A ⁻¹' S with hGdef
  set V := normalizedFn u x t x A with hVdef
  have hSsub : S ⊆ ball x (R₀ * s) := by
    intro y hy
    have h1 := (hq y hy.1).1
    have h2 := hy.2
    rw [mem_ball, dist_eq_norm]
    by_contra hcon
    replace hcon := not_lt.1 hcon
    have h3 : (R₀ * s) ^ 2 ≤ ‖y - x‖ ^ 2 := pow_le_pow_left₀ (by positivity) hcon 2
    have h4 : lam * (R₀ * s) ^ 2 ≤ lam * ‖y - x‖ ^ 2 := mul_le_mul_of_nonneg_left h3 hlam.le
    have h5 : lam * (R₀ * s) ^ 2 = (2 * κ + lam) * (R₀ * s ^ 2) := by
      rw [← hlamR₀]; ring
    have h6 : (2 * κ + lam) * s ^ 2 ≤ (2 * κ + lam) * (R₀ * s ^ 2) := by
      have : s ^ 2 ≤ R₀ * s ^ 2 := le_mul_of_one_le_left (sq_nonneg s) hR₀1
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h7 : 0 < lam * s ^ 2 := by positivity
    rw [htdef] at h2
    nlinarith
  have hcl : closure S ⊆ ball x ϱ := by
    refine (closure_minimal (hSsub.trans ball_subset_closedBall) isClosed_closedBall).trans
      (closedBall_subset_ball ?_)
    rw [hR₀s]; linarith
  have hGo : IsOpen G := isOpen_preimage_section isOpen_ball hu.continuousOn x t x A
  have hGc : Convex ℝ G := convex_preimage_section huc x t x A
  have hB1 : ball (0 : E) 1 ⊆ G := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    have hyx : johnMap x A z - x = s • z := by rw [hΦ]; abel
    have hnorm : ‖johnMap x A z - x‖ = s * ‖z‖ := by
      rw [hyx, norm_smul, Real.norm_of_nonneg hs.le]
    have hyB : johnMap x A z ∈ ball x ϱ := by
      rw [mem_ball, dist_eq_norm, hnorm]
      nlinarith [norm_nonneg z]
    refine (mem_preimage_section_iff ht x A z).2 ⟨hyB, ?_⟩
    have h2 := (hq _ hyB).2
    rw [hnorm] at h2
    have h3 : κ * (s * ‖z‖) ^ 2 / 2 < t := by
      rw [htdef, mul_pow]
      have : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
      have : 0 < κ * s ^ 2 := by positivity
      nlinarith
    rw [normalizedFn]
    exact mul_neg_of_pos_of_neg (inv_pos.2 ht) (by linarith)
  have hBD : G ⊆ ball (0 : E) R₀ := by
    intro z hz
    have h := hSsub hz
    rw [mem_ball, dist_eq_norm, hΦ, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hs.le] at h
    rw [mem_ball_zero_iff]
    by_contra hcon
    replace hcon := not_lt.1 hcon
    nlinarith
  -- `V` on `G`: regularity, Hessian, strict convexity, Monge–Ampère measure
  have hV2 : ContDiffOn ℝ 2 V G := (contDiffOn_normalizedFn hu x t x A).mono fun z hz => hz.1
  have hess : ∀ z ∈ G, hessianMatrix V z = κ⁻¹ • hessianMatrix u (johnMap x A z) := by
    intro z hz
    rw [hVdef, hessianMatrix_normalizedFn isOpen_ball hu x t x hAs hA hz.1, hAdef]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    congr 1
    rw [htdef]
    field_simp
  have hD2 : ∀ z ∈ G, fderiv ℝ (fderiv ℝ V) z = κ⁻¹ • fderiv ℝ (fderiv ℝ u) (x + s • z) :=
    fun z hz => by rw [← hΦ]; exact fderiv_fderiv_eq_smul_of_hessianMatrix_eq (hess z hz)
  have hVsc : StrictConvexOn ℝ G V :=
    strictConvexOn_of_posDef_hessianMatrix hGo hGc hV2 fun z hz => by
      rw [hess z hz]; exact (hpd _ hz.1).smul (inv_pos.2 hκ)
  have hMA : IsMongeAmpereMeasure G V (volume.withDensity fun _ => ENNReal.ofReal f₀) :=
    (isMongeAmpereMeasure_withDensity_iff hGo hGc hVsc.convexOn hV2 (f := fun _ => f₀)
      continuousOn_const fun _ _ => hf₀.le).2 fun z hz => by
        show _ = f₀
        rw [hess z hz, det_smul, Fintype.card_fin, hdet _ hz.1, mul_one]
  have hVc : ContinuousOn V (closure G) :=
    (continuousOn_normalizedFn hu.continuousOn x t x A).mono
      (closure_preimage_section_subset hcl x hA)
  have hV0 : ∀ z ∈ frontier G, V z = 0 := fun z hz =>
    normalizedFn_eq_zero_of_mem_frontier isOpen_ball hu.continuousOn hcl hA hz
  have hFh : HolderNormLE 0 (1 / 2) G (fun _ : E => f₀) f₀.toNNReal := by
    refine holderNormLE_zero_iff.2 ⟨continuousOn_const, fun _ _ => ?_, fun _ _ _ _ => by simp⟩
    rw [Real.norm_of_nonneg hf₀.le, Real.coe_toNNReal _ hf₀.le]
  obtain ⟨-, hbd, hhol⟩ := hC₀ G V (fun _ => f₀) hGo hGc hB1 hBD hVsc hVc hV0
    (fun _ _ => ⟨le_rfl, le_rfl⟩) hFh hMA
  -- the points of `B_{1/2}` lie in `G` at distance `> 1/4` from `∂G`
  have hfr : (frontier G).Nonempty := by
    refine nonempty_frontier_iff.2 ⟨⟨0, hB1 (mem_ball_self one_pos)⟩, fun h => ?_⟩
    have hmem : EuclideanSpace.single (⟨0, hd⟩ : Fin d) R₀ ∈ G := h ▸ mem_univ _
    have := hBD hmem
    have h1 : ‖EuclideanSpace.single (⟨0, hd⟩ : Fin d) R₀‖ = R₀ := by simp [abs_of_pos hR₀]
    rw [mem_ball_zero_iff, h1] at this
    exact lt_irrefl _ this
  have hdist : ∀ z : E, ‖z‖ < 1 / 2 → z ∈ G ∧ 1 / 4 < infDist z (frontier G) := by
    intro z hz
    refine ⟨hB1 (mem_ball_zero_iff.2 (by linarith)), ?_⟩
    have : (1 / 2 : ℝ) ≤ infDist z (frontier G) := by
      refine (le_infDist hfr).2 fun w hw => ?_
      have hwG : w ∉ G := by
        rw [hGo.frontier_eq] at hw; exact hw.2
      have hw1 : 1 ≤ ‖w‖ := by
        by_contra hcon
        exact hwG (hB1 (mem_ball_zero_iff.2 (not_le.1 hcon)))
      rw [dist_comm, dist_eq_norm]
      have := norm_sub_norm_le w z
      linarith
    linarith
  -- rescaling back to `u`
  have hpt : ∀ y ∈ ball x (s / 2), ‖s⁻¹ • (y - x)‖ < 1 / 2 ∧ x + s • (s⁻¹ • (y - x)) = y := by
    intro y hy
    rw [mem_ball, dist_eq_norm] at hy
    refine ⟨?_, by rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_sub_cancel]⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), inv_mul_lt_iff₀ hs]
    linarith
  have hu2 : ∀ y ∈ ball x (s / 2),
      fderiv ℝ (fderiv ℝ u) y = κ • fderiv ℝ (fderiv ℝ V) (s⁻¹ • (y - x)) := by
    intro y hy
    obtain ⟨hz, hy'⟩ := hpt y hy
    rw [hD2 _ (hdist _ hz).1, hy', smul_smul, mul_inv_cancel₀ hκ.ne', one_smul]
  refine ⟨?_, fun y hy y' hy' => ?_⟩
  · have hx : x ∈ ball x (s / 2) := mem_ball_self (by positivity)
    rw [hu2 x hx, sub_self, smul_zero]
    have h0 : ‖(0 : E)‖ < 1 / 2 := by simp
    have := hbd 0 (hdist 0 h0).1 (hdist 0 h0).2
    rw [norm_iteratedFDeriv_two] at this
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_of_nonneg hκ.le]
    exact mul_le_mul_of_nonneg_left this hκ.le
  · obtain ⟨hz, -⟩ := hpt y hy
    obtain ⟨hz', -⟩ := hpt y' hy'
    have h := hhol.dist_le (hdist _ hz) (hdist _ hz')
    rw [dist_eq_norm, norm_iteratedFDeriv_two_sub] at h
    have hsub : fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) y' =
        κ • (fderiv ℝ (fderiv ℝ V) (s⁻¹ • (y - x)) - fderiv ℝ (fderiv ℝ V) (s⁻¹ • (y' - x))) := by
      rw [hu2 y hy, hu2 y' hy']
      exact (smul_sub κ _ _).symm
    rw [hsub]
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_of_nonneg hκ.le]
    have hzz : dist (s⁻¹ • (y - x)) (s⁻¹ • (y' - x)) = s⁻¹ * dist y y' := by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
    rw [hzz, Real.mul_rpow (inv_nonneg.2 hs.le) dist_nonneg] at h
    exact (mul_le_mul_of_nonneg_left h hκ.le).trans_eq (by ring)

end MongeAmpere.DetOneEvansKrylov

end
