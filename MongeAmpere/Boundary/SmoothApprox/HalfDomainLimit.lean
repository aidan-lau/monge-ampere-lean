/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.SmoothApprox.ViscosityOfClassical
public import MongeAmpere.Boundary.SmoothApprox.FrontierConvergence
public import MongeAmpere.Boundary.SmoothApprox.DirichletLimit
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The limit of the half-domain approximants ([S] Thm 6.4 proof)

Source ([S] = O. Savin, JAMS 26 (2013), arXiv 1101.5436, Thm 6.4 and Rem. 6.3). Let `|e| = 1`,
`0 < k ≤ 1` and let `Ω` be open and convex with `B_k ∩ {x_n > 0} ⊆ Ω ⊆ B_{1/k} ∩ {x_n > 0}`
(`x_n = ⟪x, e⟫`). With `δ_m = k³ / (2(m + 2))` (`halfDelta`) and `ε_m = 1 / (k(m + 2))`, the
approximants of `exists_halfDomainApprox` give smooth `u_m` with
`HalfDomainSetting δ_m (k/2) e D_m V_m u_m` and data `capData e` on `∂D_m`; the whole sequence
converges ([S] Def. 2.3) to the unique convex viscosity solution `w` of `det D²w = 1` in `Ω` with
`w = capData e` on `∂Ω` (Def. 2.5) (`exists_halfDomainLimit`).

Ingredients: `D̄_m → Ω̄` and `∂D_m → ∂Ω` with rate `3/(k(m + 2))`
(`exists_mem_approx_near`, `exists_frontier_near`), the data limit `dataTendsto_of_frontier`,
the uniform interior ball `B_{k/4}((k/2) e) ⊆ D_m`, and `exists_limit_solution`.

**Hypothesis beyond `exists_halfDomainApprox`:** `Ω ⊆ {x_n > 0}` (part of [S] Thm 6.4's
`Ω ⊆ B⁺_{1/k}`); without it `D_m ⊆ B^{δ_m}` cannot converge to `Ω`.
-/

public section

open Set Metric Filter Topology EMetric
open scoped InnerProductSpace ContDiff ENNReal

namespace MongeAmpere.SmoothApproximation

open MongeAmpere MongeAmpere.BoundaryViscosity MongeAmpere.HalfDomainPogorelov

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The face parameter `δ_m = k³ / (2(m + 2))` of the `m`-th approximant. -/
@[expose] noncomputable def halfDelta (k : ℝ) (m : ℕ) : ℝ := k ^ 3 / (2 * ((m : ℝ) + 2))

theorem halfDelta_def (k : ℝ) (m : ℕ) : halfDelta k m = k ^ 3 / (2 * ((m : ℝ) + 2)) := rfl

private theorem tendsto_inv_add_two :
    Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (fun m => by positivity)
    fun m => one_div_le_one_div_of_le (by positivity) (by linarith)

/-- Points of `Ω` are within `2t/k` (`t = 1/(m + 2)`) of points of `Ω ∩ B^{δ_m}`: move towards
`(k/2) e` by the fraction `t`. -/
theorem exists_mem_approx_near {k : ℝ} {e : E} {Ω : Set E} (he : ‖e‖ = 1) (hk : 0 < k)
    (hk1 : k ≤ 1) (hΩc : Convex ℝ Ω) (hin : ∀ x : E, ‖x‖ < k → 0 < ⟪x, e⟫_ℝ → x ∈ Ω)
    (hout : ∀ x ∈ Ω, ‖x‖ < 1 / k) (hpos : ∀ x ∈ Ω, 0 < ⟪x, e⟫_ℝ) (m : ℕ) :
    ∀ x ∈ Ω, ∃ y ∈ Ω, rhoDelta (halfDelta k m) e y < 0 ∧
      ‖x - y‖ < 2 * (1 / ((m : ℝ) + 2)) / k := by
  intro x hx
  set t : ℝ := 1 / ((m : ℝ) + 2) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 2 := by rw [ht]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  set p : E := (k / 2) • e with hp
  have hpe : ⟪p, e⟫_ℝ = k / 2 := by
    rw [hp, real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring
  have hpn : ‖p‖ = k / 2 := by
    rw [hp, norm_smul, he, Real.norm_of_nonneg (by positivity)]; ring
  have hpΩ : p ∈ Ω := hin p (by rw [hpn]; linarith) (by rw [hpe]; positivity)
  set y : E := (1 - t) • x + t • p with hy
  have hyΩ : y ∈ Ω := hΩc hx hpΩ (by linarith) ht0.le (by ring)
  refine ⟨y, hyΩ, ?_, ?_⟩
  · have hye : t * (k / 2) ≤ ⟪y, e⟫_ℝ := by
      rw [hy, inner_add_left, real_inner_smul_left, real_inner_smul_left, hpe]
      have := hpos x hx
      nlinarith
    have hyn : ‖y‖ ^ 2 ≤ 1 / k ^ 2 := by
      have h1 := hout y hyΩ
      rw [one_div, ← inv_pow, ← one_div]
      exact pow_le_pow_left₀ (norm_nonneg _) h1.le 2
    have hδ : halfDelta k m = k ^ 3 * t / 2 := by rw [halfDelta_def, ht]; field_simp
    rw [rhoDelta_def, hδ]
    have h2 : k ^ 3 * t / 2 / 2 * ‖y‖ ^ 2 ≤ k ^ 3 * t / 2 / 2 * (1 / k ^ 2) :=
      mul_le_mul_of_nonneg_left hyn (by positivity)
    have h3 : k ^ 3 * t / 2 / 2 * (1 / k ^ 2) = k * t / 4 := by
      have hk0 : k ≠ 0 := hk.ne'
      field_simp
      ring
    nlinarith
  · have hxy : x - y = t • (x - p) := by
      rw [hy, smul_sub, sub_smul, one_smul]; abel
    rw [hxy, norm_smul, Real.norm_of_nonneg ht0.le]
    have h1 : ‖x - p‖ < 2 / k := by
      have hx1 := hout x hx
      have hk2 : k / 2 ≤ 1 / k := by
        rw [div_le_div_iff₀ (by norm_num) hk]; nlinarith
      calc ‖x - p‖ ≤ ‖x‖ + ‖p‖ := norm_sub_le _ _
        _ < 1 / k + 1 / k := by rw [hpn]; linarith
        _ = 2 / k := by ring
    calc t * ‖x - p‖ < t * (2 / k) := mul_lt_mul_of_pos_left h1 ht0
      _ = 2 * t / k := by ring

/-- **The limit of the half-domain approximants** ([S] Thm 6.4 proof). Let `|e| = 1`,
`0 < k ≤ 1`, and `Ω` open and convex with `B_k ∩ {⟪x, e⟫ > 0} ⊆ Ω ⊆ B_{1/k} ∩ {⟪x, e⟫ > 0}`.
There are (F7) domains `D_m` and solutions `u_m` with
`HalfDomainSetting (halfDelta k m) (k/2) e (D m) (V m) (u m)`, `u_m = capData e` on `∂D_m`,
`Ω ∩ B^{δ_m} ⊆ D_m`, `D_m` within `1/(k(m + 2))` of `Ω`, and a convex `w` with
`1 ≤ det D²w ≤ 1` in `Ω` (viscosity), `w = capData e` on `∂Ω` (Def. 2.5), such that
`u_m → w` ([S] Def. 2.3, whole sequence). -/
theorem exists_halfDomainLimit {k : ℝ} {e : E} {Ω : Set E} (he : ‖e‖ = 1) (hk : 0 < k)
    (hk1 : k ≤ 1) (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hin : ∀ x : E, ‖x‖ < k → 0 < ⟪x, e⟫_ℝ → x ∈ Ω) (hout : ∀ x ∈ Ω, ‖x‖ < 1 / k)
    (hpos : ∀ x ∈ Ω, 0 < ⟪x, e⟫_ℝ) :
    ∃ (D V : ℕ → Set E) (u : ℕ → E → ℝ) (w : E → ℝ),
      (∀ m, MongeAmpere.IsSmoothUniformlyConvexDomain (D m) ∧
        HalfDomainSetting (halfDelta k m) (k / 2) e (D m) (V m) (u m) ∧
        ContDiffOn ℝ ∞ (u m) (closure (D m)) ∧ (∀ x ∈ frontier (D m), u m x = capData e x) ∧
        (∀ x ∈ Ω, rhoDelta (halfDelta k m) e x < 0 → x ∈ D m) ∧
        ∀ x ∈ D m, ∃ y ∈ Ω, ‖x - y‖ < 1 / (k * ((m : ℝ) + 2))) ∧
      ConvexOn ℝ Ω w ∧ DetHessianGE Ω w 1 ∧ DetHessianLE Ω w 1 ∧
      HasBdryData Ω w (fun x => (capData e x : EReal)) ∧ GraphTendsto D u Ω w := by
  have hNZ : NeZero n := ⟨by
    rintro rfl
    have h0 : e = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero] at he
    exact zero_ne_one he⟩
  have hδ : ∀ m : ℕ, 0 < halfDelta k m := fun m => by rw [halfDelta_def]; positivity
  have hε : ∀ m : ℕ, 0 < 1 / (k * ((m : ℝ) + 2)) := fun m => by positivity
  have hεk : ∀ m : ℕ, 1 / (k * ((m : ℝ) + 2)) ≤ 1 / k := fun m =>
    one_div_le_one_div_of_le hk (by nlinarith)
  choose D V u hD hset hΩD hnear hsm hbd using fun m : ℕ =>
    exists_halfDomainApprox he hk hk1 hΩo hΩc hin hout (hδ m) (hε m) (hεk m)
  refine ⟨D, V, u, ?_⟩
  -- rates
  set t : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 2) with ht
  have hεt : ∀ m : ℕ, 1 / (k * ((m : ℝ) + 2)) = t m / k := fun m => by
    simp only [ht]; field_simp
  have hnear' : ∀ m, ∀ x ∈ Ω, ∃ y ∈ D m, ‖x - y‖ < 2 * t m / k := fun m x hx => by
    obtain ⟨y, hyΩ, hρ, hxy⟩ := exists_mem_approx_near he hk hk1 hΩc hin hout hpos m x hx
    exact ⟨y, hΩD m y hyΩ hρ, hxy⟩
  have hnearD : ∀ m, ∀ x ∈ D m, ∃ y ∈ Ω, ‖x - y‖ < t m / k := fun m x hx => by
    rw [← hεt]; exact hnear m x hx
  have htk : Tendsto (fun m => 3 / k * t m) atTop (𝓝 0) := by
    have h := tendsto_inv_add_two.const_mul (3 / k)
    rw [mul_zero] at h
    exact h
  -- the domains lie in `B_{2/k}`
  have hDR : ∀ m, D m ⊆ ball 0 (1 / (k / 2)) := fun m x hx => by
    rw [mem_ball, dist_zero_right]; exact (hset m).norm_lt x hx
  have hclR : ∀ m, closure (D m) ⊆ closedBall 0 (1 / (k / 2)) := fun m =>
    closure_minimal ((hDR m).trans ball_subset_closedBall) isClosed_closedBall
  have hΩR : closure Ω ⊆ closedBall 0 (1 / (k / 2)) := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    rw [mem_closedBall, dist_zero_right]
    have h2 : 1 / k ≤ 1 / (k / 2) := one_div_le_one_div_of_le (by positivity) (by linarith)
    exact (hout x hx).le.trans h2
  -- the uniform interior ball `B_{k/4}((k/2) e)`
  set p : E := (k / 2) • e with hp
  have hpe : ⟪p, e⟫_ℝ = k / 2 := by
    rw [hp, real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring
  have hpn : ‖p‖ = k / 2 := by
    rw [hp, norm_smul, he, Real.norm_of_nonneg (by positivity)]; ring
  have hball : ∀ m, ball p (k / 4) ⊆ D m := by
    intro m y hy
    rw [mem_ball, dist_eq_norm] at hy
    have hyn : ‖y‖ < k := by
      calc ‖y‖ = ‖(y - p) + p‖ := by rw [sub_add_cancel]
        _ ≤ ‖y - p‖ + ‖p‖ := norm_add_le _ _
        _ < k := by rw [hpn]; linarith
    have hye : k / 4 < ⟪y, e⟫_ℝ := by
      have h1 : ⟪y, e⟫_ℝ = ⟪y - p, e⟫_ℝ + ⟪p, e⟫_ℝ := by rw [← inner_add_left, sub_add_cancel]
      have h3 := abs_real_inner_le_norm (y - p) e
      rw [he, mul_one] at h3
      rw [h1, hpe]; linarith [neg_abs_le ⟪y - p, e⟫_ℝ]
    refine hΩD m y (hin y hyn (by linarith)) ?_
    rw [rhoDelta_def]
    have hδ1 : halfDelta k m ≤ k / 4 := by
      rw [halfDelta_def, div_le_div_iff₀ (by positivity) (by norm_num)]
      have hk2 : k ^ 2 ≤ 1 := by nlinarith
      have : k ^ 3 ≤ k := by nlinarith
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    have hy1 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
    have : halfDelta k m / 2 * ‖y‖ ^ 2 ≤ k / 8 := by
      have := mul_le_mul_of_nonneg_left hy1 (by linarith [hδ m] : 0 ≤ halfDelta k m / 2)
      linarith
    linarith
  -- viscosity form of the approximating problems
  have hvisc := fun m => viscosity_of_dirichlet (hset m).isOpen (hset m).convex
    (hset m).closure_subset ((hset m).contDiffOn.of_le (by norm_num)) (hset m).convexOn
    (hset m).det_eq (hbd m)
  have hcap : ∀ x : E, |capData e x| ≤ 2 := fun x => by
    have h1 := min_le_capData e x
    have h2 := capData_le_two e x
    have h3 : 0 ≤ min 1 (faceQuad e x) := le_min zero_le_one (faceQuad_nonneg he x)
    rw [abs_le]; constructor <;> linarith
  -- closures converge
  have hcl : Tendsto (fun m => hausdorffEDist (closure (D m)) (closure Ω)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.tendsto_ofReal htk) (fun _ => bot_le) fun m => ?_
    rw [hausdorffEDist_closure]
    refine hausdorffEDist_le_ofReal (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨y, hy, hxy⟩ := hnearD m x hx
      refine ⟨y, hy, hxy.le.trans ?_⟩
      have := hk; have : 0 < t m := by positivity
      rw [div_eq_mul_inv, div_eq_mul_inv]; nlinarith [inv_pos.2 hk]
    · obtain ⟨y, hy, hxy⟩ := hnear' m x hx
      refine ⟨y, hy, hxy.le.trans ?_⟩
      have : 0 < t m := by positivity
      rw [div_eq_mul_inv, div_eq_mul_inv]; nlinarith [inv_pos.2 hk]
  -- frontiers converge, hence the data
  have hfr1 : ∀ m, ∀ z ∈ frontier (D m), ∃ w ∈ frontier Ω, ‖z - w‖ ≤ 3 / k * t m := by
    intro m z hz
    obtain ⟨w, hw, hzw⟩ := exists_frontier_near hΩo (hset m).isOpen (hset m).convex
      (by positivity : (0 : ℝ) ≤ t m / k) (by positivity : (0 : ℝ) < 2 * t m / k)
      (hnearD m) (hnear' m) z hz
    exact ⟨w, hw, hzw.trans_eq (by ring)⟩
  have hfr2 : ∀ m, ∀ w ∈ frontier Ω, ∃ z ∈ frontier (D m), ‖w - z‖ ≤ 3 / k * t m := by
    intro m w hw
    obtain ⟨z, hz, hwz⟩ := exists_frontier_near (hset m).isOpen hΩo hΩc
      (by positivity : (0 : ℝ) ≤ 2 * t m / k) (by positivity : (0 : ℝ) < t m / k)
      (hnear' m) (hnearD m) w hw
    exact ⟨z, hz, hwz.trans_eq (by ring)⟩
  have hdata : DataTendsto D (fun m x => (capData e x : EReal)) Ω
      fun x => (capData e x : EReal) :=
    dataTendsto_of_frontier (g := fun _ => capData e) (c := fun _ => 0)
      (contDiff_capData e).continuous.continuousOn
      (fun m => frontier_subset_closure.trans (hclR m)) (frontier_subset_closure.trans hΩR)
      hfr1 hfr2 (fun m z _ => by simp) htk tendsto_const_nhds
  have hΩne : Ω.Nonempty := ⟨p, hin p (by rw [hpn]; linarith) (by rw [hpe]; positivity)⟩
  have hΩb : Bornology.IsBounded Ω := (isBounded_ball (x := (0 : E)) (r := 1 / k)).subset
    fun x hx => by rw [mem_ball, dist_zero_right]; exact hout x hx
  obtain ⟨w, hw, hGE, hLE, hwbd, hconv⟩ := exists_limit_solution (D := D) (u := u)
    (g := fun _ => capData e) (G := capData e) (M := 2) (z := fun _ => p)
    (fun m => (hset m).isOpen) (fun m => (hset m).convex) hDR (by positivity : (0 : ℝ) < k / 4)
    hball hΩo hΩc hΩne hΩb one_pos (fun m => (hset m).convexOn_Ω) (fun m => (hvisc m).1)
    (fun m => (hvisc m).2.1) (fun m => (hvisc m).2.2.2) (fun m x _ => hcap x) hcl hdata
  exact ⟨w, fun m => ⟨hD m, hset m, hsm m, hbd m, hΩD m, hnear m⟩, hw, hGE, hLE, hwbd, hconv⟩

end MongeAmpere.SmoothApproximation

end
