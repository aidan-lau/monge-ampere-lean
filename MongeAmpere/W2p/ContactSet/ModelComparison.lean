/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.W2p.ContactSet.Defs
import MongeAmpere.Viscosity.ClassicalSolution
import MongeAmpere.ModelSolution.ApproximatingDomain
import MongeAmpere.Convex.ConvexGeometry
import MongeAmpere.Basic.Hessian
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Lemma 4: comparison with the model solution

Lemma 4 (`w2p:lem:4`).

* `rpow_mul_model_le_and_le` (`w2p:lem:4.a`): `Λ^{1/n} w ≤ u ≤ λ^{1/n} w` (Lemma 4A).
* `model_quadratic_bounds` (`w2p:lem:4.b`): `(|x|² - n²)/2 ≤ w ≤ (|x|² - 1)/2` and
  `w ≤ -dist(x, ∂Ω)/(2n)`.
* `eqOn_model_of_det_eq_one` (`w2p:lem:4.c`): a convex `q ∈ C(closure Ω) ∩ C²(Ω)` with
  `det D²q = 1` in `Ω` and `q = 0` on `∂Ω` is `w`; `eqOn_model_of_detHessian_one` is the same for
  viscosity solutions.
* `abs_sub_model_le` (`w2p:lem:4.d`): under `(H_ε)`, `(1+ε)^{1/n} w ≤ u ≤ (1-ε)^{1/n} w`,
  `|u - w| ≤ ε |w| ≤ ε n²/2`, `-n² ≤ u ≤ -dist(x, ∂Ω)/(4n)`.

Here `w` is any function with the properties of `w_Ω` from Lemma M (`IsModelSolution Ω w`).
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace

variable {n : ℕ}

/-- The model solution satisfies `1 ≤ det D²w ≤ 1` in the viscosity sense (Lemma A(c),
`w2p:lem:A.c`). -/
theorem IsModelSolution.detHessian {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    (hΩc : Convex ℝ Ω) {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : IsModelSolution Ω w) :
    DetHessianGE Ω w 1 ∧ DetHessianLE Ω w 1 := by
  obtain ⟨-, hw3, hwcv, hdet, -⟩ := hw
  have hw2 : ContDiffOn ℝ 2 w Ω := hw3.of_le (by norm_num)
  exact ⟨detHessianGE_of_classical hΩo hw2 (hwcv.subset subset_closure hΩc)
      (fun x hx => (hdet x hx).ge),
    detHessianLE_of_classical hΩo hw2 (fun x hx => (hdet x hx).le)⟩

/-- `c • w` for a constant `c ≥ 0` has `det D²(c w) = c ^ n` in `Ω`. -/
private theorem det_hessian_const_mul {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : IsModelSolution Ω w) (c : ℝ) {x}
    (hx : x ∈ Ω) : (hessian (fun y => c * w y + 0) x).det = c ^ n := by
  have hx2 : ContDiffAt ℝ 2 w x :=
    (hw.2.1.of_le (by norm_num)).contDiffAt (hΩo.mem_nhds hx)
  rw [hessian_const_mul_add hx2, det_smul_euclidean, det_hessian_def, hw.2.2.2.1 x hx, mul_one]

/-- **Lemma 4(a)** (`w2p:lem:4.a`). Let `n ≥ 2`, `Ω` a normalized domain and `w = w_Ω`
(`IsModelSolution Ω w`). If `u ∈ C(closure Ω)` is convex, `u = 0` on `∂Ω` and
`0 < λ ≤ det D²u ≤ Λ` in `Ω` in the viscosity sense, then `Λ^{1/n} w ≤ u ≤ λ^{1/n} w` in `Ω`.
Graph dependencies: `w2p:lem:4A` (`le_of_detHessianLE_of_det_ge`, `le_of_detHessianGE_of_le_det`),
`w2p:lem:model`. -/
theorem rpow_mul_model_le_and_le (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    (hΩc : Convex ℝ Ω) (_hB1 : ball 0 1 ⊆ Ω) (hBn : Ω ⊆ ball 0 n)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : IsModelSolution Ω w)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u (closure Ω)) (_huc : ConvexOn ℝ Ω u)
    (hu0 : ∀ x ∈ frontier Ω, u x = 0) {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hGE : DetHessianGE Ω u lam) (hLE : DetHessianLE Ω u Lam) :
    ∀ x ∈ Ω, Lam ^ (1 / (n : ℝ)) * w x ≤ u x ∧ u x ≤ lam ^ (1 / (n : ℝ)) * w x := by
  have : NeZero n := ⟨by omega⟩
  have hb : Bornology.IsBounded Ω := isBounded_ball.subset hBn
  have hLam : 0 < Lam := hlam.trans_le hlamLam
  obtain ⟨hwc, hw3, hwcv, -, hw0⟩ := id hw
  have hw2 : ContDiffOn ℝ 2 w Ω := hw3.of_le (by norm_num)
  have hpow : ∀ c : ℝ, 0 ≤ c → (c ^ (1 / (n : ℝ))) ^ n = c := fun c hc => by
    rw [one_div, Real.rpow_inv_natCast_pow hc (NeZero.ne n)]
  intro x hx
  constructor
  · set c := Lam ^ (1 / (n : ℝ))
    have hc : 0 ≤ c := Real.rpow_nonneg hLam.le _
    have h := le_of_detHessianLE_of_det_ge (q := fun y => c * w y + 0) hLam hΩo hb hu hLE
      ((continuousOn_const.mul hwc).add continuousOn_const)
      ((contDiffOn_const (c := c)).mul hw2 |>.add
        contDiffOn_const) (((hwcv.subset subset_closure hΩc).smul hc).add_const 0 |>.congr
          fun y _ => by simp [smul_eq_mul])
      (fun y hy => by rw [det_hessian_const_mul hΩo hw c hy, hpow _
        hLam.le])
      (fun y hy => by simp [hw0 y hy, hu0 y hy]) x hx
    simpa using h
  · set c := lam ^ (1 / (n : ℝ))
    have h := le_of_detHessianGE_of_le_det (q := fun y => c * w y + 0) hlam hΩo hb hu hGE
      ((continuousOn_const.mul hwc).add continuousOn_const)
      ((contDiffOn_const (c := c)).mul hw2 |>.add
        contDiffOn_const)
      (fun y hy => by rw [det_hessian_const_mul hΩo hw c hy, hpow _
        hlam.le])
      (fun y hy => by simp [hw0 y hy, hu0 y hy]) x hx
    simpa using h

/-- Uniqueness in the viscosity class (the form behind Lemma 4(c), `w2p:lem:4.c`). Let `n ≥ 2`,
`Ω` a normalized domain and `w = w_Ω` (`IsModelSolution Ω w`). If `u ∈ C(closure Ω)` is convex on
`Ω`, `u = 0` on `∂Ω` and `det D²u = 1` in `Ω` in the viscosity sense, then `u = w` on `closure Ω`.
It is Lemma 4(a) with `λ = Λ = 1`. -/
theorem eqOn_model_of_detHessian_one (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hB1 : ball 0 1 ⊆ Ω) (hBn : Ω ⊆ ball 0 n)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : IsModelSolution Ω w)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u (closure Ω)) (huc : ConvexOn ℝ Ω u)
    (hu0 : ∀ x ∈ frontier Ω, u x = 0) (hGE : DetHessianGE Ω u 1) (hLE : DetHessianLE Ω u 1) :
    EqOn u w (closure Ω) := by
  intro x hx
  by_cases hxΩ : x ∈ Ω
  · have h := rpow_mul_model_le_and_le hn hΩo hΩc hB1 hBn hw hu huc hu0 one_pos le_rfl hGE hLE
      x hxΩ
    rw [Real.one_rpow, one_mul] at h
    exact le_antisymm h.2 h.1
  · have hxf : x ∈ frontier Ω := by
      rw [hΩo.frontier_eq]
      exact ⟨hx, hxΩ⟩
    rw [hu0 x hxf, hw.2.2.2.2 x hxf]

/-- **Lemma 4(c)** (`w2p:lem:4.c`). Let `n ≥ 2`, `Ω` a normalized domain and `w = w_Ω`
(`IsModelSolution Ω w`). If `q ∈ C(closure Ω) ∩ C²(Ω)` is convex with `det D²q = 1` in `Ω` and
`q = 0` on `∂Ω`, then `q = w` on `closure Ω`. Graph dependencies: `w2p:lem:A.c`
(`detHessianGE_of_classical`, `detHessianLE_of_classical`), `w2p:lem:4A`. -/
theorem eqOn_model_of_det_eq_one (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hB1 : ball 0 1 ⊆ Ω) (hBn : Ω ⊆ ball 0 n)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : IsModelSolution Ω w)
    {q : EuclideanSpace ℝ (Fin n) → ℝ} (hq : ContinuousOn q (closure Ω))
    (hq2 : ContDiffOn ℝ 2 q Ω) (hqc : ConvexOn ℝ Ω q)
    (hdet : ∀ x ∈ Ω, (fderiv ℝ (gradient q) x).det = 1) (hq0 : ∀ x ∈ frontier Ω, q x = 0) :
    EqOn q w (closure Ω) :=
  eqOn_model_of_detHessian_one hn hΩo hΩc hB1 hBn hw hq hqc hq0
    (detHessianGE_of_classical hΩo hq2 hqc fun x hx => (hdet x hx).ge)
    (detHessianLE_of_classical hΩo hq2 fun x hx => (hdet x hx).le)

/-- The paraboloid `|x|² / 2 + a` in the form of `MongeAmpere.hessian_quadratic`. -/
private theorem paraboloid_eq' (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    1 / 2 * ‖x - 0‖ ^ 2 + ⟪(0 : EuclideanSpace ℝ (Fin n)), x⟫_ℝ + a = ‖x‖ ^ 2 / 2 + a := by
  simp; ring

private theorem paraboloid_facts' (a : ℝ) :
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

/-- **Lemma 4(b)** (`w2p:lem:4.b`). Let `n ≥ 2`, `Ω` a normalized domain and `w = w_Ω`
(`IsModelSolution Ω w`). Then for `x ∈ Ω`, `(|x|² - n²)/2 ≤ w(x) ≤ (|x|² - 1)/2` and
`w(x) ≤ -dist(x, ∂Ω)/(2n)`. Graph dependencies: `w2p:lem:A.c` (`IsModelSolution.detHessian`),
`w2p:lem:4A`, `w2p:lem:model`, `w2p:def:normalized`. -/
theorem model_quadratic_bounds (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    (hΩc : Convex ℝ Ω) (hB1 : ball 0 1 ⊆ Ω) (hBn : Ω ⊆ ball 0 n)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : IsModelSolution Ω w) :
    ∀ x ∈ Ω, (‖x‖ ^ 2 - (n : ℝ) ^ 2) / 2 ≤ w x ∧ w x ≤ (‖x‖ ^ 2 - 1) / 2 ∧
      w x ≤ -(infDist x (frontier Ω)) / (2 * n) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hGE, hLE⟩ := hw.detHessian hΩo hΩc
  obtain ⟨hwc, -, hcvcl, -, hwbd⟩ := hw
  have hb : Bornology.IsBounded Ω := isBounded_ball.subset hBn
  have hcl : closure Ω ⊆ closedBall 0 n :=
    (closure_mono hBn).trans (closure_ball_subset_closedBall)
  have hfr_out : ∀ x ∈ frontier Ω, 1 ≤ ‖x‖ := by
    intro x hx
    rw [hΩo.frontier_eq] at hx
    by_contra h
    exact hx.2 (hB1 (mem_ball_zero_iff.2 (not_le.1 h)))
  -- lower paraboloid
  obtain ⟨hqc₁, hqd₁, hqcv₁⟩ := paraboloid_facts' (n := n) (-((n : ℝ) ^ 2) / 2)
  have hlow := le_of_detHessianLE_of_det_ge (Lam :=
      1) one_pos hΩo hb hwc hLE hqc₁.continuous.continuousOn
    hqc₁.contDiffOn (hqcv₁.subset (subset_univ _) hΩc) (fun x _ => (hqd₁ x).ge) (fun x hx => by
      rw [paraboloid_eq', hwbd x hx]
      have h1 : ‖x‖ ≤ n := mem_closedBall_zero_iff.1 (hcl (frontier_subset_closure hx))
      have h2 : ‖x‖ ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      linarith)
  -- upper paraboloid
  obtain ⟨hqc₂, hqd₂, -⟩ := paraboloid_facts' (n := n) (-(1 : ℝ) / 2)
  have hup := le_of_detHessianGE_of_le_det (lam :=
      1) one_pos hΩo hb hwc hGE hqc₂.continuous.continuousOn
    hqc₂.contDiffOn (fun x _ => (hqd₂ x).le) (fun x hx => by
      rw [paraboloid_eq', hwbd x hx]
      have h1 := hfr_out x hx
      have h2 : 1 ≤ ‖x‖ ^ 2 := by nlinarith
      linarith)
  have hpar : ∀ x ∈ Ω, (‖x‖ ^ 2 - (n : ℝ) ^ 2) / 2 ≤ w x ∧ w x ≤ (‖x‖ ^ 2 - 1) / 2 := by
    intro x hx
    have h1 := hlow x hx
    have h2 := hup x hx
    rw [paraboloid_eq'] at h1 h2
    constructor <;> linarith
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω := hB1 (mem_ball_self one_pos)
  have hw0 : w 0 ≤ -1 / 2 := by simpa using (hpar 0 h0).2
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnhds0 : Ω ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)) := nhds_zero_of_ball hB1
  intro x hx
  refine ⟨(hpar x hx).1, (hpar x hx).2, ?_⟩
  -- the point `z = x / g(x)` of `∂Ω` on the ray through `x`
  have key : ∃ z ∈ frontier Ω, ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ x = s • z := by
    rcases eq_or_ne x 0 with rfl | hx0
    · have hne : Ω ≠ univ := MongeAmpere.ne_univ_of_isBounded hb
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
  simp only [smul_zero, zero_add, hwbd z hz, smul_eq_mul, mul_zero, add_zero] at hconv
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

/-- `0 ≤ (1 + ε)^{1/n} - 1 ≤ ε` and `0 ≤ 1 - (1 - ε)^{1/n} ≤ ε` for `0 ≤ ε ≤ 1`, `n ≥ 1`. -/
theorem rpow_one_div_bounds {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hn : 1 ≤ n) :
    1 ≤ (1 + ε) ^ (1 / (n : ℝ)) ∧ (1 + ε) ^ (1 / (n : ℝ)) ≤ 1 + ε ∧
      1 - ε ≤ (1 - ε) ^ (1 / (n : ℝ)) ∧ (1 - ε) ^ (1 / (n : ℝ)) ≤ 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he0 : 0 ≤ 1 / (n : ℝ) := by positivity
  have he1 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn'
  refine ⟨Real.one_le_rpow (by linarith) he0, ?_, ?_, Real.rpow_le_one (by linarith)
    (by linarith) he0⟩
  · calc (1 + ε) ^ (1 / (n : ℝ)) ≤ (1 + ε) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) he1
      _ = 1 + ε := Real.rpow_one _
  · rcases eq_or_lt_of_le hε1 with rfl | hlt
    · simp only [sub_self]
      exact Real.rpow_nonneg le_rfl _
    · calc 1 - ε = (1 - ε) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 - ε) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) he1

/-- **Lemma 4(d)** (`w2p:lem:4.d`). If `(Ω, u)` satisfies `(H_ε)` and `w = w_Ω`
(`IsModelSolution Ω w`), then in `Ω`: `(1 + ε)^{1/n} w ≤ u ≤ (1 - ε)^{1/n} w`,
`|u - w| ≤ ε |w| ≤ ε n²/2`, and `-n² ≤ u(x) ≤ -dist(x, ∂Ω)/(4n)`. Graph dependencies:
`w2p:lem:4.a`, `w2p:lem:4.b`, `w2p:def:H`. -/
theorem abs_sub_model_le {ε : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsNearUnitSolution ε Ω u) {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : IsModelSolution Ω w) :
    ∀ x ∈ Ω, (1 + ε) ^ (1 / (n : ℝ)) * w x ≤ u x ∧ u x ≤ (1 - ε) ^ (1 / (n : ℝ)) * w x ∧
      |u x - w x| ≤ ε * |w x| ∧ ε * |w x| ≤ ε * (n : ℝ) ^ 2 / 2 ∧
      -((n : ℝ) ^ 2) ≤ u x ∧ u x ≤ -(infDist x (frontier Ω)) / (4 * n) := by
  obtain ⟨hn, hε0, hε1, hΩo, hΩc, hB1, hBn, hu, huc, hu0, hGE, hLE⟩ := hH
  have ha := rpow_mul_model_le_and_le hn hΩo hΩc hB1 hBn hw hu huc hu0
      (by linarith : 0 < 1 - ε) (by linarith)
    hGE hLE
  have hb := model_quadratic_bounds hn hΩo hΩc hB1 hBn hw
  obtain ⟨hp1, hp2, hm1, hm2⟩ := rpow_one_div_bounds hε0.le (by linarith) (by omega : 1 ≤ n)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  intro x hx
  obtain ⟨hlo, hup⟩ := ha x hx
  obtain ⟨hb1, -, hb3⟩ := hb x hx
  have hd : 0 ≤ infDist x (frontier Ω) := infDist_nonneg
  have hwle : w x ≤ 0 := hb3.trans (by rw [neg_div]; exact neg_nonpos.2 (by positivity))
  have hwge : -((n : ℝ) ^ 2) / 2 ≤ w x := by
    have : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
    linarith
  have habs : |w x| = -w x := abs_of_nonpos hwle
  refine ⟨hlo, hup, ?_, ?_, ?_, ?_⟩
  · rw [habs, abs_le]
    constructor <;> nlinarith
  · rw [habs]
    nlinarith
  · nlinarith
  · have h1 : u x ≤ w x / 2 := by nlinarith
    have h2 : w x / 2 ≤ -(infDist x (frontier Ω)) / (4 * n) := by
      rw [show -(infDist x (frontier Ω)) / (4 * n) = (-(infDist x (frontier Ω)) / (2 * n)) / 2 by
        field_simp; ring]
      linarith
    linarith

end MongeAmpere

end
