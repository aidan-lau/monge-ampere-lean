/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.ModelSolution.ApproximatingDomain
public import MongeAmpere.Statements.StrictConvexity.DetHessianGE
public import MongeAmpere.Statements.StrictConvexity.DetHessianLE
public import MongeAmpere.Statements.InteriorC1Alpha.IsAlexandrovMeasure
public import MongeAmpere.Basic.Hessian
public import Mathlib.Topology.Algebra.Module.Determinant
import MongeAmpere.Viscosity.Basic
import MongeAmpere.Viscosity.Stability
import MongeAmpere.Convex.ConvexGeometry
import MongeAmpere.Basic.DetPositive
import MongeAmpere.Viscosity.ClassicalSolution
import MongeAmpere.ModelSolution.ViscosityOfUnitMeasure
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Lemma M, Step 2: the limit function `w` and the approximants `w_j`

Step 2 of the proof of Lemma M (`w2p:lemM:step2`), with its applications of (F8c) and (F7) and the
displays (wdist) and (wj).

The proved inputs (F8c) (`MongeAmpere.existsUnique_alexandrov_dirichlet`) and (F7)
(`MongeAmpere.existsUnique_smooth_dirichlet`) enter as explicit hypotheses `hF8c`, `hF7` whose types
are their public statements verbatim (quantified over the dimension; binder names dropped).

The step lemmas are stated for arbitrary functions `w`, `w_j` with the defining properties of
the source (`IsWeakModelSolution`, `IsApproximatingSolution`); the application lemmas show such
functions exist.

## Main results

* `lemM_step2_apply_alexandrov` (`w2p:lemM:step2#apply-alexandrov`).
* `lemM_step2_apply_cns` (`w2p:lemM:step2#apply-cns`).
* `weakModelSolution_detHessian_and_bounds`, `lemM_step2_hessian_pos` (`w2p:lemM:step2`).
* `lemM_eq_wdist` (`w2p:eq:wdist`).
* `lemM_eq_wj`, `lemM_eq_wj_eta` (`w2p:eq:wj`).
-/

public section

namespace MongeAmpere

open Set Metric MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff Pointwise

variable {n : ℕ}

/-- The defining properties of the function `w` of Lemma M, Step 2 (`w2p:lemM:step2`): the
convex `w ∈ C(closure Ω)` of (F8c) with `MA_w(E) = |E|` for Borel `E ⊆ Ω` and `w = 0` on `∂Ω`. -/
@[expose] def IsWeakModelSolution (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContinuousOn w (closure Ω) ∧ ConvexOn ℝ Ω w ∧
    MongeAmpere.IsAlexandrovMeasure Ω w (volume.restrict Ω) ∧ ∀ x ∈ frontier Ω, w x = 0

/-- The defining properties of the approximants `w_j` of Lemma M, Step 2 (`w2p:lemM:step2`):
the convex `w_j ∈ C^∞(closure Ωj)` of (F7) with `det D²w_j = 1` in `Ωj` and `w_j = 0` on
`∂Ωj`. -/
@[expose] def IsApproximatingSolution (Ωj : Set (EuclideanSpace ℝ (Fin n)))
    (wj : EuclideanSpace ℝ (Fin n) → ℝ) :
    Prop :=
  ContDiffOn ℝ ∞ wj (closure Ωj) ∧ ConvexOn ℝ (closure Ωj) wj ∧
    (∀ x ∈ Ωj, (fderiv ℝ (gradient wj) x).det = 1) ∧ ∀ x ∈ frontier Ωj, wj x = 0

/-- **(F8c) on `Ω`** (`w2p:lemM:step2#apply-alexandrov`): for a normalized domain `Ω` there is a
convex `w ∈ C(closure Ω)` with `MA_w = |·|` on `Ω` and `w = 0` on `∂Ω`. `hF8c` is the public
statement of `MongeAmpere.existsUnique_alexandrov_dirichlet`; only existence is used. -/
theorem lemM_step2_apply_alexandrov
    (hF8c : ∀ {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}, IsOpen U →
      U.Nonempty → Convex ℝ U → Bornology.IsBounded U →
      ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn w (closure U) ∧ ConvexOn ℝ U w ∧
        MongeAmpere.IsAlexandrovMeasure U w (volume.restrict U) ∧
          (∀ x ∈ frontier U, w x = 0) ∧
        ∀ w' : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn w' (closure U) → ConvexOn ℝ U w' →
          MongeAmpere.IsAlexandrovMeasure U w' (volume.restrict U) →
            (∀ x ∈ frontier U, w' x = 0) → EqOn w' w (closure U))
    (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hB1 : ball 0 1 ⊆ Ω) (hBn : Ω ⊆ ball 0 n) :
    ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, IsWeakModelSolution Ω w := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨w, h1, h2, h3, h4, -⟩ :=
    hF8c hΩo ⟨0, hB1 (mem_ball_self one_pos)⟩ hΩc (isBounded_ball.subset hBn)
  exact ⟨w, h1, h2, h3, h4⟩

/-- **(F7) on `Ω^j`** (`w2p:lemM:step2#apply-cns`): for `j ≥ 1` and `τ_j = 1/(4j)` there is a
domain `Ω^j` as in Step 1 and a convex `w_j ∈ C^∞(closure Ω^j)` with `det D²w_j = 1` in `Ω^j`
and `w_j = 0` on `∂Ω^j`. `hF7` is the public statement of
`MongeAmpere.existsUnique_smooth_dirichlet` (used with `Λ = 1`, `g = 0`; only existence is used). -/
theorem lemM_step2_apply_cns
    (hF7 : ∀ {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))},
      MongeAmpere.IsSmoothUniformlyConvexDomain U → ∀ {Λ : ℝ}, 0 < Λ →
      ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ ∞ g →
      ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w (closure U) ∧
        ConvexOn ℝ (closure U) w ∧ (∀ x ∈ U, (fderiv ℝ (gradient w) x).det = Λ) ∧
        (∀ x ∈ frontier U, w x = g x) ∧
        ∀ w' : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w' (closure U) →
          ConvexOn ℝ (closure U) w' → (∀ x ∈ U, (fderiv ℝ (gradient w') x).det = Λ) →
          (∀ x ∈ frontier U, w' x = g x) → EqOn w' w (closure U))
    (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hB1 : ball 0 1 ⊆ Ω) (hBn : Ω ⊆ ball 0 n) {j : ℕ} (hj : 1 ≤ j) :
    ∃ Ωj : Set (EuclideanSpace ℝ (Fin n)), IsApproximatingDomain Ω (1 / (4 * j)) Ωj ∧
      ∃ wj : EuclideanSpace ℝ (Fin n) → ℝ, IsApproximatingSolution Ωj wj := by
  have : NeZero n := ⟨by omega⟩
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  obtain ⟨G, Ωj, -, -, -, hΩj⟩ := exists_isApproximatingDomain hn hΩo hΩc hB1 hBn (τ := 1 / (4 * j))
    (by positivity) (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  obtain ⟨hsm, -⟩ := id hΩj
  obtain ⟨wj, h1, h2, h3, h4, -⟩ := hF7 hsm one_pos (g := fun _ => 0) contDiff_const
  exact ⟨Ωj, hΩj, wj, h1, h2, h3, h4⟩

/-! ### Step 2 for `w` -/

/-- The paraboloid `|x|² / 2 + a` in the form of `MongeAmpere.hessian_quadratic`. -/
private theorem paraboloid_eq (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    1 / 2 * ‖x - 0‖ ^ 2 + ⟪(0 : EuclideanSpace ℝ (Fin n)), x⟫_ℝ + a = ‖x‖ ^ 2 / 2 + a := by
  simp; ring

private theorem paraboloid_facts (a : ℝ) :
    let q := fun x : EuclideanSpace ℝ (Fin n) =>
      1 / 2 * ‖x - 0‖ ^ 2 + ⟪(0 : EuclideanSpace ℝ (Fin n)), x⟫_ℝ + a
    ContDiff ℝ 2 q ∧ (∀ x, (hessian q x).det = 1) ∧ ConvexOn ℝ univ q := by
  intro q
  have hc : ContDiff ℝ 2 q := contDiff_quadratic _ _ _ _
  refine ⟨hc, fun x => by rw [det_hessian_quadratic]; simp, ?_⟩
  refine MongeAmpere.convexOn_of_hessian_nonneg isOpen_univ convex_univ hc.contDiffOn
    fun x _ v => ?_
  rw [hessian_quadratic]
  simp

/-- **Lemma M, Step 2** (`w2p:lemM:step2`), the function `w`: if `w` is the function of (F8c)
on the normalized domain `Ω` (`IsWeakModelSolution`), then `1 ≤ det D²w ≤ 1` in `Ω` in the viscosity
sense (Lemma 3(a)), `(|x|² - n²)/2 ≤ w ≤ (|x|² - 1)/2` in `Ω` (Lemma 4A), `-n²/2 ≤ w ≤ 0` in `Ω`
and `w(0) ≤ -1/2`. -/
theorem weakModelSolution_detHessian_and_bounds (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω)
    (hΩc : Convex ℝ Ω) (hB1 : ball 0 1 ⊆ Ω) (hBn : Ω ⊆ ball 0 n)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : IsWeakModelSolution Ω w) :
    DetHessianGE Ω w 1 ∧ DetHessianLE Ω w 1 ∧
      (∀ x ∈ Ω, (‖x‖ ^ 2 - (n : ℝ) ^ 2) / 2 ≤ w x ∧ w x ≤ (‖x‖ ^ 2 - 1) / 2) ∧
      (∀ x ∈ Ω, -((n : ℝ) ^ 2) / 2 ≤ w x ∧ w x ≤ 0) ∧ w 0 ≤ -1 / 2 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hwc, hwcv, hwμ, hwbd⟩ := hw
  obtain ⟨hGE, hLE⟩ := detHessianGE_detHessianLE_of_isAlexandrovMeasure_volume hΩo hwcv hwμ
  have hb : Bornology.IsBounded Ω := isBounded_ball.subset hBn
  have hcl : closure Ω ⊆ closedBall 0 n :=
    (closure_mono hBn).trans (closure_ball_subset_closedBall)
  have hfr_out : ∀ x ∈ frontier Ω, 1 ≤ ‖x‖ := by
    intro x hx
    rw [hΩo.frontier_eq] at hx
    by_contra h
    exact hx.2 (hB1 (mem_ball_zero_iff.2 (not_le.1 h)))
  -- lower paraboloid
  obtain ⟨hqc₁, hqd₁, hqcv₁⟩ := paraboloid_facts (n := n) (-((n : ℝ) ^ 2) / 2)
  have hlow := le_of_detHessianLE_of_det_ge (Lam :=
      1) one_pos hΩo hb hwc hLE hqc₁.continuous.continuousOn
    hqc₁.contDiffOn (hqcv₁.subset (subset_univ _) hΩc) (fun x _ => (hqd₁ x).ge) (fun x hx => by
      rw [paraboloid_eq, hwbd x hx]
      have h1 : ‖x‖ ≤ n := mem_closedBall_zero_iff.1 (hcl (frontier_subset_closure hx))
      have h2 : ‖x‖ ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      linarith)
  -- upper paraboloid
  obtain ⟨hqc₂, hqd₂, -⟩ := paraboloid_facts (n := n) (-(1 : ℝ) / 2)
  have hup := le_of_detHessianGE_of_le_det (lam :=
      1) one_pos hΩo hb hwc hGE hqc₂.continuous.continuousOn
    hqc₂.contDiffOn (fun x _ => (hqd₂ x).le) (fun x hx => by
      rw [paraboloid_eq, hwbd x hx]
      have h1 := hfr_out x hx
      have h2 : 1 ≤ ‖x‖ ^ 2 := by nlinarith
      linarith)
  have hpar : ∀ x ∈ Ω, (‖x‖ ^ 2 - (n : ℝ) ^ 2) / 2 ≤ w x ∧ w x ≤ (‖x‖ ^ 2 - 1) / 2 := by
    intro x hx
    have h1 := hlow x hx
    have h2 := hup x hx
    rw [paraboloid_eq] at h1 h2
    constructor <;> linarith
  -- `w ≤ 0` by the maximum principle for convex functions
  have hcvcl : ConvexOn ℝ (closure Ω) w := MongeAmpere.convexOn_closure_of_continuousOn hwcv hwc
  have hnonpos : ∀ x ∈ closure Ω, w x ≤ 0 :=
    MongeAmpere.convexOn_nonpos_of_frontier_nonpos hb.isCompact_closure hcvcl fun x hx =>
      (hwbd x (frontier_closure_subset hx)).le
  refine ⟨hGE, hLE, hpar, fun x hx => ⟨?_, hnonpos x (subset_closure hx)⟩, ?_⟩
  · have := (hpar x hx).1
    have h0 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
    linarith
  · have := (hpar 0 (hB1 (mem_ball_self one_pos))).2
    simpa using this

/-- **Lemma M, Step 2** (`w2p:lemM:step2`), the approximants: a convex `w_j` that is `C²` on an
open set `U` (here `U = Ω^j`) with `det D²w_j = 1` has positive definite Hessian in `U`. -/
theorem lemM_step2_hessian_pos {Ωj : Set (EuclideanSpace ℝ (Fin n))} (hΩj : IsOpen Ωj)
    {wj : EuclideanSpace ℝ (Fin n) → ℝ} (hwj : IsApproximatingSolution Ωj wj) :
    ∀ x ∈ Ωj, ∃ c > 0, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪hessian wj x v, v⟫_ℝ := by
  intro x hx
  have hnhds : closure Ωj ∈ 𝓝 x := mem_of_superset (hΩj.mem_nhds hx) subset_closure
  have hC : ContDiffAt ℝ 2 wj x := (hwj.1.contDiffAt hnhds).of_le (by simp)
  exact exists_pos_mul_le_inner_of_det_ne_zero (hessian_inner_symm hC)
    (hessian_inner_nonneg_of_convexOn hC ⟨closure Ωj, hnhds, hwj.2.1⟩)
    (by rw [hessian_def, hwj.2.2.1 x hx]; exact one_ne_zero)

/-- **Display (wdist)** (`w2p:eq:wdist`): `-n²/2 ≤ w(x) ≤ -dist(x, ∂Ω)/(2n)` in `Ω`. -/
theorem lemM_eq_wdist (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    (hΩc : Convex ℝ Ω) (hB1 : ball 0 1 ⊆ Ω) (hBn : Ω ⊆ ball 0 n)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : IsWeakModelSolution Ω w) :
    ∀ x ∈ Ω, -((n : ℝ) ^ 2) / 2 ≤ w x ∧ w x ≤ -(infDist x (frontier Ω)) / (2 * n) := by
  obtain ⟨-, -, -, hbd, hw0⟩ := weakModelSolution_detHessian_and_bounds hn hΩo hΩc hB1 hBn hw
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcvcl : ConvexOn ℝ (closure Ω) w := MongeAmpere.convexOn_closure_of_continuousOn hw.2.1 hw.1
  have hcl : closure Ω ⊆ closedBall 0 n :=
    (closure_mono hBn).trans (closure_ball_subset_closedBall)
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω := hB1 (mem_ball_self one_pos)
  have hnhds0 : Ω ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)) := nhds_zero_of_ball hB1
  intro x hx
  refine ⟨(hbd x hx).1, ?_⟩
  -- the point `z = x / g(x)` of `∂Ω` on the ray through `x`
  have key : ∃ z ∈ frontier Ω, ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ x = s • z := by
    rcases eq_or_ne x 0 with rfl | hx0
    · have : NeZero n := ⟨by omega⟩
      have hne : Ω ≠ univ := MongeAmpere.ne_univ_of_isBounded (isBounded_ball.subset hBn)
      obtain ⟨z, hz⟩ := MongeAmpere.frontier_nonempty_of_ne_univ hne h0
      exact ⟨z, hz, 0, le_rfl, one_pos, by simp⟩
    · set g := gauge Ω
      have hgx : g x < 1 := (gauge_lt_one_iff hΩo hΩc hB1).2 hx
      have hgpos : 0 < g x := by
        have := norm_le_mul_gauge hB1 hBn (by omega) x
        have : 0 < ‖x‖ := norm_pos_iff.2 hx0
        by_contra h
        have h' := not_lt.1 h
        nlinarith
      refine ⟨(g x)⁻¹ • x, ?_, g x, hgpos.le, hgx, ?_⟩
      · refine (gauge_eq_one_iff_mem_frontier hΩc hnhds0).1 ?_
        rw [gauge_smul_of_nonneg (inv_nonneg.2 hgpos.le), smul_eq_mul, inv_mul_cancel₀ hgpos.ne']
      · rw [smul_smul, mul_inv_cancel₀ hgpos.ne', one_smul]
  obtain ⟨z, hz, s, hs0, hs1, rfl⟩ := key
  have hzcl : z ∈ closure Ω := frontier_subset_closure hz
  have hzn : ‖z‖ ≤ n := mem_closedBall_zero_iff.1 (hcl hzcl)
  have hconv := hcvcl.2 (subset_closure h0) hzcl (by linarith : (0 : ℝ) ≤ 1 - s) hs0
    (by ring)
  simp only [smul_zero, zero_add, hw.2.2.2 z hz, smul_eq_mul, mul_zero, add_zero] at hconv
  have hdist : infDist (s • z) (frontier Ω) ≤ (1 - s) * n := by
    calc infDist (s • z) (frontier Ω) ≤ dist (s • z) z := infDist_le_dist_of_mem hz
      _ = (1 - s) * ‖z‖ := by
          rw [dist_eq_norm, show s • z - z = (s - 1) • z by rw [sub_smul, one_smul], norm_smul,
            Real.norm_eq_abs, abs_of_nonpos (by linarith)]
          ring
      _ ≤ (1 - s) * n := mul_le_mul_of_nonneg_left hzn (by linarith)
  have h1 : -(1 - s) / 2 ≤ -(infDist (s • z) (frontier Ω)) / (2 * n) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have h2 : (1 - s) * w 0 ≤ -(1 - s) / 2 := by nlinarith
  linarith

/-- **Display (wj)** (`w2p:eq:wj`): let `Ωj` be a domain as in Step 1 (`IsApproximatingDomain`),
`w_j` the solution of (F7) on `Ωj` (`IsApproximatingSolution`) and `η ≥ |w|` on `∂Ωj` (in the source
`η_j = ω_w(2nτ_j)`, see `lemM_eq_wj_eta`). Then `w ≤ w_j ≤ w + η` and `-n²/2 ≤ w_j ≤ 0` in
`Ωj` (Lemma 4A on `U = Ωj`). -/
theorem lemM_eq_wj (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    (hΩc : Convex ℝ Ω) (hB1 : ball 0 1 ⊆ Ω) (hBn : Ω ⊆ ball 0 n)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : IsWeakModelSolution Ω w) {τ : ℝ}
    {Ωj : Set (EuclideanSpace ℝ (Fin n))} (hΩj : IsApproximatingDomain Ω τ Ωj)
    {wj : EuclideanSpace ℝ (Fin n) → ℝ} (hwj : IsApproximatingSolution Ωj wj) {η : ℝ}
    (hη : ∀ x ∈ frontier Ωj, |w x| ≤ η) :
    ∀ x ∈ Ωj, w x ≤ wj x ∧ wj x ≤ w x + η ∧ -((n : ℝ) ^ 2) / 2 ≤ wj x ∧ wj x ≤ 0 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hGE, hLE, -, hbd, -⟩ := weakModelSolution_detHessian_and_bounds hn hΩo hΩc hB1 hBn hw
  obtain ⟨⟨hUo, hUne, hUb, hUc, -⟩, -, hclΩ, -, -⟩ := hΩj
  obtain ⟨hC, hcv, hdet, hbd0⟩ := hwj
  have hUΩ : Ωj ⊆ Ω := subset_closure.trans hclΩ
  have hwc : ContinuousOn w (closure Ωj) := hw.1.mono (hclΩ.trans subset_closure)
  have hwjc : ContinuousOn wj (closure Ωj) := hC.continuousOn
  have hC2 : ContDiffOn ℝ 2 wj Ωj := (hC.mono subset_closure).of_le (by simp)
  have hcvU : ConvexOn ℝ Ωj wj := hcv.subset subset_closure hUc
  have hH : ∀ (b : ℝ), ∀ x ∈ Ωj, hessian (fun y => wj y + b) x = hessian wj x := by
    intro b x hx
    have h := hessian_const_mul_add (hC2.contDiffAt (hUo.mem_nhds hx)) 1 b
    simp only [one_mul, one_smul] at h
    exact h
  -- `w_j - η ≤ w` (Lemma 4A(a))
  have hlow := le_of_detHessianLE_of_det_ge (Lam := 1) one_pos hUo hUb hwc (hLE.mono hUo hUΩ)
    (q := fun y => wj y + -η) (hwjc.add continuousOn_const) (hC2.add contDiffOn_const)
    (hcvU.add_const _) (fun x hx => by rw [hH _ x hx, hessian_def, hdet x hx])
    (fun x hx => by
      simp only [hbd0 x hx]
      have := hη x hx
      have := neg_abs_le (w x)
      linarith)
  -- `w ≤ w_j` (Lemma 4A(b))
  have hup := le_of_detHessianGE_of_le_det (lam := 1) one_pos hUo hUb hwc
      (hGE.mono hUo hUΩ) hwjc hC2
    (fun x hx => by rw [hessian_def, hdet x hx]) (fun x hx => by
      rw [hbd0 x hx]
      have hxcl : x ∈ closure Ω := subset_closure (hclΩ (frontier_subset_closure hx))
      exact MongeAmpere.convexOn_nonpos_of_frontier_nonpos
        (isBounded_ball.subset hBn).isCompact_closure
        (MongeAmpere.convexOn_closure_of_continuousOn hw.2.1 hw.1)
        (fun y hy => (hw.2.2.2 y (frontier_closure_subset hy)).le) x hxcl)
  have hnonpos : ∀ x ∈ closure Ωj, wj x ≤ 0 :=
    MongeAmpere.convexOn_nonpos_of_frontier_nonpos hUb.isCompact_closure hcv fun x hx =>
      (hbd0 x (frontier_closure_subset hx)).le
  intro x hx
  have h1 := hlow x hx
  have h2 := hup x hx
  have h3 := (hbd x (hUΩ hx)).1
  exact ⟨h2, by linarith, by linarith, hnonpos x (subset_closure hx)⟩

/-- **Display (wj)** (`w2p:eq:wj`), `η_j → 0`: `w` is uniformly continuous on the compact set
`closure Ω`, so for every `ε > 0` there is `δ > 0` such that `|w| ≤ ε` on `∂Ω^τ` for every
domain `Ω^τ` as in Step 1 with `0 < τ ≤ δ` (every point of `∂Ω^τ` is within `2nτ` of `∂Ω`, where
`w = 0`). The threshold depends on `Ω` through the modulus of continuity of `w`. -/
theorem lemM_eq_wj_eta {Ω : Set (EuclideanSpace ℝ (Fin n))} (hBn : Ω ⊆ ball 0 n)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : IsWeakModelSolution Ω w) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ τ : ℝ, 0 < τ → τ ≤ δ → ∀ Ωτ : Set (EuclideanSpace ℝ (Fin n)),
      IsApproximatingDomain Ω τ Ωτ → ∀ x ∈ frontier Ωτ, |w x| ≤ ε := by
  have hK : IsCompact (closure Ω) := (isBounded_ball.subset hBn).isCompact_closure
  have huc := hK.uniformContinuousOn_of_continuous hw.1
  obtain ⟨δ', hδ', hδ'w⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  have hnpos : (0 : ℝ) < 2 * n + 1 := by positivity
  refine ⟨δ' / (2 * (2 * n + 1)), by positivity, fun τ hτ0 hτδ Ωτ hΩτ x hx => ?_⟩
  obtain ⟨-, -, hclΩ, hfr, -⟩ := hΩτ
  obtain ⟨z, hz, hxz⟩ := hfr x hx
  have hxcl : x ∈ closure Ω := subset_closure (hclΩ (frontier_subset_closure hx))
  have hzcl : z ∈ closure Ω := frontier_subset_closure hz
  have hd : dist x z < δ' := by
    have h1 : 2 * n * τ ≤ 2 * n * (δ' / (2 * (2 * n + 1))) :=
      mul_le_mul_of_nonneg_left hτδ (by positivity)
    have h2 : 2 * n * (δ' / (2 * (2 * n + 1))) < δ' := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have := hδ'w x hxcl z hzcl hd
  rw [Real.dist_eq, hw.2.2.2 z hz, sub_zero] at this
  exact this.le

end MongeAmpere

end
