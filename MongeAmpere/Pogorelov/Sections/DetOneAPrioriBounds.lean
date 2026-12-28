/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Defs.HessianMatrix
public import MongeAmpere.Basic.ConvexOnOfHessian
public import MongeAmpere.Compat.Convexity
public import MongeAmpere.Compat.Viscosity
public import MongeAmpere.Viscosity.StrictComparison
public import MongeAmpere.Elliptic.LinearDirichlet.InteriorSchauderScaled

/-!
# A-priori bounds for `det D²u = 1` with zero boundary values

Preliminaries for the Pogorelov adapter `exists_neg_mul_hessian_le_of_det_eq_one`. For `S` bounded
open convex, `u` convex, `C²` in `S`, continuous on `S̄`, `u = 0` on `∂S`, `det D²u = 1` in `S`:

* `posDef_hessianMatrix`: `D²u` is positive definite in `S`;
* `nonpos_of_mem_closure`: `u ≤ 0` on `S̄` (an interior maximum contradicts strict convexity);
* `sq_div_two_le_neg`: `ρ²/2 ≤ -u(y)` if `B_ρ(y) ⊆ S` (the library's barrier,
  `MongeAmpere.le_neg_rpow_div_two_of_detHessianGE_ball`, applied to `z ↦ u (y + ρ z)`);
* `abs_le_two_mul_sq`: if moreover `‖Du‖ ≤ M` in `S`, then `|u| ≤ 2M²` in `S` (combine the
  barrier with `|u(y)| ≤ M dist(y, ∂S)`).

The last bound replaces the mass-balance argument `|S| ≤ |B_M|` of the reuse map: the library's
Pogorelov estimate needs a bound on `sup |u|` depending only on `d` and `M`.
-/

public section

open Set Metric Filter
open scoped NNReal ContDiff Topology InnerProductSpace

namespace MongeAmpere.InteriorPogorelov

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- Convex with `det D²u = 1` gives a positive definite Hessian. -/
theorem posDef_hessianMatrix {S : Set (E d)} {u : (E d) → ℝ} (hS : IsOpen S)
    (hu : ConvexOn ℝ S u) (hu2 : ContDiffOn ℝ 2 u S)
    (hdet : ∀ x ∈ S, (hessianMatrix u x).det = 1) :
    ∀ x ∈ S, (hessianMatrix u x).PosDef := fun x hx =>
  Compat.posDef_hessianMatrix_of_convexOn_of_det_pos hS hu hu2 hx
    (by rw [hdet x hx]; exact one_pos)

/-- `u ≤ 0` on `S̄`: the maximum of `u` over the compact set `S̄` is not attained in `S` (strict
convexity), hence on `∂S`, where `u = 0`. -/
theorem nonpos_of_mem_closure [NeZero d] {S : Set (E d)} {u : (E d) → ℝ} (hS : IsOpen S)
    (hSb : Bornology.IsBounded S) (hSc : Convex ℝ S) (hu : ConvexOn ℝ S u)
    (hu2 : ContDiffOn ℝ 2 u S) (hcont : ContinuousOn u (closure S))
    (hbd : ∀ x ∈ frontier S, u x = 0) (hdet : ∀ x ∈ S, (hessianMatrix u x).det = 1) :
    ∀ x ∈ closure S, u x ≤ 0 := by
  intro x hx
  have hK : IsCompact (closure S) := hSb.isCompact_closure
  obtain ⟨y₀, hy₀, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hcont
  have hstrict := strictConvexOn_of_posDef_hessianMatrix hS hSc hu2
    (posDef_hessianMatrix hS hu hu2 hdet)
  have hy₀S : y₀ ∉ S := by
    intro hy₀S
    obtain ⟨ε, hε, hεS⟩ := Metric.isOpen_iff.1 hS y₀ hy₀S
    set e : E d := (ε / 2) • EuclideanSpace.single (0 : Fin d) (1 : ℝ) with he
    have hne : e ≠ 0 := by
      rw [he]
      refine smul_ne_zero (by positivity) ?_
      intro h
      have := congrArg (fun v : E d => v (0 : Fin d)) h
      simp at this
    have hen : ‖e‖ < ε := by
      have h1 : ‖EuclideanSpace.single (0 : Fin d) (1 : ℝ)‖ = 1 := by simp
      rw [he, norm_smul, h1, mul_one, Real.norm_of_nonneg (by positivity)]
      linarith
    have h1 : y₀ + e ∈ S := hεS (by rw [mem_ball, dist_eq_norm]; simpa using hen)
    have h2 : y₀ - e ∈ S := hεS (by rw [mem_ball, dist_eq_norm]; simpa using hen)
    have hneq : y₀ + e ≠ y₀ - e := by
      intro h
      apply hne
      have : (2 : ℝ) • e = 0 := by
        rw [two_smul]
        calc e + e = (y₀ + e) - (y₀ - e) := by abel
          _ = 0 := by rw [h, sub_self]
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    have key := hstrict.2 h1 h2 hneq (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hmid : (1 / 2 : ℝ) • (y₀ + e) + (1 / 2 : ℝ) • (y₀ - e) = y₀ := by module
    rw [hmid] at key
    have hm1 := hmax (subset_closure h1)
    have hm2 := hmax (subset_closure h2)
    simp only [mem_ofPred_eq] at hm1 hm2
    simp only [smul_eq_mul] at key
    linarith
  have hfr : y₀ ∈ frontier S := by
    rw [hS.frontier_eq]
    exact ⟨hy₀, hy₀S⟩
  have := hmax hx
  simp only [mem_ofPred_eq] at this
  rw [hbd y₀ hfr] at this
  exact this

/-- The barrier: if `B_ρ(y) ⊆ S`, then `ρ²/2 ≤ -u(y)`. -/
theorem sq_div_two_le_neg [NeZero d] {S : Set (E d)} {u : (E d) → ℝ} (hS : IsOpen S)
    (hSb : Bornology.IsBounded S) (hSc : Convex ℝ S) (hu : ConvexOn ℝ S u)
    (hu2 : ContDiffOn ℝ 2 u S) (hcont : ContinuousOn u (closure S))
    (hbd : ∀ x ∈ frontier S, u x = 0) (hdet : ∀ x ∈ S, (hessianMatrix u x).det = 1)
    {y : E d} {ρ : ℝ} (hρ : 0 < ρ) (hball : ball y ρ ⊆ S) : ρ ^ 2 / 2 ≤ -u y := by
  have hnonpos := nonpos_of_mem_closure hS hSb hSc hu hu2 hcont hbd hdet
  set w : (E d) → ℝ := fun z => u (y + ρ • z) with hw
  have hmap : ∀ z ∈ ball (0 : E d) 1, y + ρ • z ∈ S := fun z hz => hball (by
    simpa [mul_comm] using MongeAmpere.mem_ball_affine (x₀ := y) hρ hz)
  have hmapc : ∀ z ∈ closedBall (0 : E d) 1, y + ρ • z ∈ closure S := by
    intro z hz
    refine closure_mono hball ?_
    rw [closure_ball y hρ.ne', mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hρ.le]
    rw [mem_closedBall, dist_zero_right] at hz
    nlinarith
  have hΨ : Continuous fun z : E d => y + ρ • z := by fun_prop
  have hwc : ContinuousOn w (closedBall 0 1) := hcont.comp hΨ.continuousOn hmapc
  have hw2 : ContDiffOn ℝ 2 w (ball 0 1) :=
    hu2.comp (contDiff_const.add (contDiff_id.const_smul ρ)).contDiffOn hmap
  have hwconv : ConvexOn ℝ (ball (0 : E d) 1) w := by
    refine ⟨convex_ball 0 1, fun a ha b hb s t hs ht hst => ?_⟩
    have := hu.2 (hmap a ha) (hmap b hb) hs ht hst
    have e : y + ρ • (s • a + t • b) = s • (y + ρ • a) + t • (y + ρ • b) := by
      obtain rfl : s = 1 - t := by linarith
      module
    simp only [hw, smul_eq_mul]
    rw [e]
    simpa [smul_eq_mul] using this
  have hhess : ∀ z ∈ ball (0 : E d) 1, (hessianMatrix w z).det = (ρ ^ 2) ^ d := by
    intro z hz
    have hH : hessianMatrix w z = (ρ ^ 2) • hessianMatrix u (y + ρ • z) := by
      ext i j
      simp only [hessianMatrix, hw]
      rw [MongeAmpere.fderiv_fderiv_comp_affine hS hu2 y ρ (hmap z hz)]
      simp only [smul_apply, smul_eq_mul, Matrix.smul_apply, hessianMatrix]
    rw [hH, Matrix.det_smul, hdet _ (hmap z hz), Fintype.card_fin, mul_one]
  have hlam : 0 < (ρ ^ 2) ^ d := by positivity
  have hGE := Compat.detHessianGE_of_le_det_hessianMatrix isOpen_ball (convex_ball 0 1)
    hwconv hw2 hlam fun z hz => (hhess z hz).ge
  have key := MongeAmpere.le_neg_rpow_div_two_of_detHessianGE_ball hlam hwc
    (fun z hz => hnonpos _ (hmapc z (sphere_subset_closedBall hz))) hGE
  have hd : d ≠ 0 := NeZero.ne d
  rw [one_div, Real.pow_rpow_inv_natCast (by positivity) hd] at key
  simp only [hw, smul_zero, add_zero] at key
  linarith

/-- `|u| ≤ 2 M²` in `S` when `‖Du‖ ≤ M` in `S`. -/
theorem abs_le_two_mul_sq [NeZero d] {S : Set (E d)} {u : (E d) → ℝ} {M : ℝ} (hS : IsOpen S)
    (hSb : Bornology.IsBounded S) (hSc : Convex ℝ S) (hu : ConvexOn ℝ S u)
    (hu2 : ContDiffOn ℝ 2 u S) (hcont : ContinuousOn u (closure S))
    (hbd : ∀ x ∈ frontier S, u x = 0) (hdet : ∀ x ∈ S, (hessianMatrix u x).det = 1)
    (hM : ∀ x ∈ S, ‖fderiv ℝ u x‖ ≤ M) : ∀ y ∈ S, |u y| ≤ 2 * M ^ 2 := by
  intro y hy
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM y hy)
  have hSne : S ≠ univ := fun h => NormedSpace.unbounded_univ ℝ (E d) (h ▸ hSb)
  obtain ⟨z, hz, hρz⟩ := exists_mem_frontier_infDist_compl_eq_dist hy hSne
  set ρ := infDist y Sᶜ with hρ
  have hρ0 : 0 < ρ := by
    rw [hρ, ← infDist_pos_iff_notMem_closure (nonempty_compl.2 hSne)]
    rw [hS.isClosed_compl.closure_eq]
    exact fun h => h hy
  have hball : ball y ρ ⊆ S := ball_infDist_compl_subset
  -- `|u y| ≤ M ρ` by the mean value inequality along the segment `[y, z)`
  have hseg : ∀ t ∈ Ioo (0 : ℝ) 1, y + t • (z - y) ∈ S := fun t ht => hball (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le,
      ← dist_eq_norm, dist_comm, ← hρz]
    nlinarith [ht.2])
  have hdiff : ∀ x ∈ S, DifferentiableAt ℝ u x := fun x hx =>
    (hu2.contDiffAt (hS.mem_nhds hx)).differentiableAt (by norm_num)
  have hlip : ∀ t ∈ Ioo (0 : ℝ) 1, |u (y + t • (z - y)) - u y| ≤ M * ρ := by
    intro t ht
    have := hSc.norm_image_sub_le_of_norm_fderiv_le hdiff hM hy (hseg t ht)
    rw [Real.norm_eq_abs, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le,
      ← dist_eq_norm, dist_comm, ← hρz] at this
    refine this.trans ?_
    have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hρ0.le ht.2.le) hM0
    linarith
  have hzcl : z ∈ closure S := frontier_subset_closure hz
  have hT : Tendsto (fun t : ℝ => y + t • (z - y)) (𝓝[<] 1) (𝓝[closure S] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun t : ℝ => y + t • (z - y) := by fun_prop
      have h := this.tendsto 1
      simp only [one_smul, add_sub_cancel] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
      exact subset_closure (hseg t ht)
  have hlim : Tendsto (fun t : ℝ => |u (y + t • (z - y)) - u y|) (𝓝[<] 1)
      (𝓝 |u z - u y|) :=
    (((hcont z hzcl).tendsto.comp hT).sub_const (u y)).abs
  have hle : |u z - u y| ≤ M * ρ := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact hlip t ht
  rw [hbd z hz, zero_sub, abs_neg] at hle
  have hbar := sq_div_two_le_neg hS hSb hSc hu hu2 hcont hbd hdet hρ0 hball
  -- `ρ²/2 ≤ |u y| ≤ M ρ` gives `ρ ≤ 2M`
  have hρM : ρ ≤ 2 * M := by
    have h1 : ρ ^ 2 / 2 ≤ M * ρ := hbar.trans ((neg_le_abs _).trans hle)
    nlinarith
  calc |u y| ≤ M * ρ := hle
    _ ≤ M * (2 * M) := mul_le_mul_of_nonneg_left hρM hM0
    _ = 2 * M ^ 2 := by ring

end MongeAmpere.InteriorPogorelov

end
