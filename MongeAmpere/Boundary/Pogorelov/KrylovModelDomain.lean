/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pogorelov.TangentialKrylovData
public import MongeAmpere.Boundary.Pogorelov.RotatedMobiusChart
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Set-up for the uniform boundary Krylov estimate

* `fderiv_fderiv_mul_apply`: `D²(ηψ)[v,v] = η D²ψ[v,v] + ψ D²η[v,v] + 2 Dη[v] Dψ[v]`;
* the fixed model domain `U₀ = B_{1/2}(e₀/2)`, `y ∈ U₀ ↔ |y|² - ⟪y, e₀⟫ < 0`
  (`mem_modelDom_iff`, closure and frontier versions);
* the chart radius `ρ₁ = min(1/4, r₃/2)` (`chartRad`) and the fixed cutoff `η = 1` on `B̄_{ρ₁/4}`,
  `supp η ⊆ B_{ρ₁/2}` (`krylovBump`), with `|Dη|, |D²η| ≤ M_η` (`exists_krylovBump_bound`);
* in a `HalfDomainSetting`: the chart sends `{q ≤ 0} ∩ B̄_{ρ₁}` into `closure Ω ∩ B̄_{r₃}`,
  `{q < 0}`
  into `Ω` and `{q = 0}` onto the face (`chartMap_mem_closure`, …), `q(y) = |y|² - ⟪y, e₀⟫`.
-/

public section

open Set Metric Filter Topology
open scoped InnerProductSpace

namespace MongeAmpere.HalfDomainPogorelov

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-! ### Second derivative of a product -/

theorem fderiv_fderiv_mul_apply {η ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hη : ContDiffAt ℝ 2 η y) (hψ : ContDiffAt ℝ 2 ψ y)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun z => η z * ψ z)) y v v =
      η y * fderiv ℝ (fderiv ℝ ψ) y v v + ψ y * fderiv ℝ (fderiv ℝ η) y v v +
        2 * (fderiv ℝ η y v * fderiv ℝ ψ y v) := by
  have hηe : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 η z := hη.eventually (by simp)
  have hψe : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 ψ z := hψ.eventually (by simp)
  have hev : fderiv ℝ (fun z => η z * ψ z) =ᶠ[𝓝 y]
      fun z => η z • fderiv ℝ ψ z + ψ z • fderiv ℝ η z := by
    filter_upwards [hηe, hψe] with z h1 h2
    exact fderiv_fun_mul (h1.differentiableAt (by norm_num)) (h2.differentiableAt (by norm_num))
  have hDψ : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) y) y :=
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hDη : HasFDerivAt (fderiv ℝ η) (fderiv ℝ (fderiv ℝ η) y) y :=
    ((hη.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hsum := ((hη.differentiableAt (by norm_num)).hasFDerivAt.smul hDψ).add
    ((hψ.differentiableAt (by norm_num)).hasFDerivAt.smul hDη)
  rw [hev.fderiv_eq]
  erw [hsum.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

/-! ### The fixed model domain -/

variable [NeZero n]

/-- The fixed ball `U₀ = B_{1/2}(e₀/2)`. -/
@[expose] noncomputable def modelDom : Set (EuclideanSpace ℝ (Fin n)) :=
  ball ((1 / 2 : ℝ) • chartE0) (1 / 2)

/-- `q(y) = |y|² - ⟪y, e₀⟫`. -/
@[expose] noncomputable def modelQ (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖y‖ ^ 2 - ⟪y, chartE0⟫_ℝ

theorem norm_sub_center_sq (y : E) :
    ‖y - (1 / 2 : ℝ) • chartE0‖ ^ 2 = modelQ y + (1 / 2) ^ 2 := by
  rw [modelQ, norm_sub_sq_real, norm_smul, real_inner_smul_right, norm_chartE0,
    Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  ring

theorem mem_modelDom_iff {y : E} : y ∈ modelDom ↔ modelQ y < 0 := by
  rw [modelDom, mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num),
    norm_sub_center_sq]
  constructor <;> intro h <;> linarith

theorem mem_closure_modelDom_iff {y : E} : y ∈ closure modelDom ↔ modelQ y ≤ 0 := by
  rw [modelDom, closure_ball _ (by norm_num), mem_closedBall, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (by norm_num), norm_sub_center_sq]
  constructor <;> intro h <;> linarith

theorem mem_frontier_modelDom_iff {y : E} : y ∈ frontier modelDom ↔ modelQ y = 0 := by
  rw [modelDom, frontier_ball _ (by norm_num), mem_sphere, dist_eq_norm]
  constructor
  · intro h
    have h2 := norm_sub_center_sq y
    rw [h] at h2; linarith
  · intro h
    have h2 := norm_sub_center_sq y
    rw [h, zero_add] at h2
    exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 h2

/-! ### Radii and the cutoff -/

/-- The chart radius `ρ₁ = min(1/4, r₃/2)`. -/
@[expose] noncomputable def chartRad (n : ℕ) (k : ℝ) : ℝ := min (1 / 4) (pogRadius n k / 2)

omit [NeZero n] in
theorem chartRad_pos (n : ℕ) {k : ℝ} (hk : 0 < k) : 0 < chartRad n k := by
  have := pogRadius_pos n hk; unfold chartRad; positivity

omit [NeZero n] in
theorem chartRad_le_quarter (n : ℕ) (k : ℝ) : chartRad n k ≤ 1 / 4 := min_le_left _ _

omit [NeZero n] in
theorem chartRad_le (n : ℕ) (k : ℝ) : chartRad n k ≤ pogRadius n k / 2 := min_le_right _ _

/-- The cutoff `η`: `1` on `B̄_{ρ₁/4}`, supported in `B_{ρ₁/2}`. -/
@[expose] noncomputable def krylovBump (n : ℕ) {k : ℝ} (hk : 0 < k) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
  ⟨chartRad n k / 4, chartRad n k / 2, by have := chartRad_pos n hk; positivity,
    by have := chartRad_pos n hk; linarith⟩

omit [NeZero n] in
theorem krylovBump_eq_one {k : ℝ} (hk : 0 < k) {y : E} (hy : ‖y‖ ≤ chartRad n k / 4) :
    krylovBump n hk y = 1 :=
  (krylovBump n hk).one_of_mem_closedBall (by rwa [mem_closedBall, dist_zero_right])

omit [NeZero n] in
theorem krylovBump_eq_zero {k : ℝ} (hk : 0 < k) {y : E} (hy : chartRad n k / 2 ≤ ‖y‖) :
    krylovBump n hk y = 0 :=
  (krylovBump n hk).zero_of_le_dist (by rwa [dist_zero_right])

omit [NeZero n] in
/-- `η` vanishes near every `y` with `|y| > ρ₁/2`. -/
theorem krylovBump_eventually_zero {k : ℝ} (hk : 0 < k) {y : E} (hy : chartRad n k / 2 < ‖y‖) :
    ∀ᶠ z in 𝓝 y, krylovBump n hk z = 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
  exact krylovBump_eq_zero hk (le_of_lt hz)

omit [NeZero n] in
/-- `|Dη| ≤ M` and `|D²η| ≤ M` everywhere. -/
theorem exists_krylovBump_bound {k : ℝ} (hk : 0 < k) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : E, ‖fderiv ℝ (krylovBump n hk) y‖ ≤ M ∧
      ‖fderiv ℝ (fderiv ℝ (krylovBump n hk)) y‖ ≤ M := by
  set η := krylovBump n hk
  have hc : ContDiff ℝ 2 η := η.contDiff
  have hs1 : HasCompactSupport (fderiv ℝ η) := η.hasCompactSupport.fderiv (𝕜 := ℝ)
  have hs2 : HasCompactSupport (fderiv ℝ (fderiv ℝ η)) := hs1.fderiv (𝕜 := ℝ)
  obtain ⟨M1, hM1⟩ := (hc.continuous_fderiv (by norm_num)).bounded_above_of_compact_support hs1
  obtain ⟨M2, hM2⟩ := ((hc.fderiv_right (m := 1) (by norm_num)).continuous_fderiv
    (by norm_num)).bounded_above_of_compact_support hs2
  refine ⟨max (max M1 M2) 0, le_max_right _ _, fun y => ⟨?_, ?_⟩⟩
  · exact (hM1 y).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (hM2 y).trans ((le_max_right _ _).trans (le_max_left _ _))

omit [NeZero n] in
theorem krylovBump_nonneg {k : ℝ} (hk : 0 < k) (y : E) : 0 ≤ krylovBump n hk y :=
  (krylovBump n hk).nonneg

omit [NeZero n] in
theorem krylovBump_le_one {k : ℝ} (hk : 0 < k) (y : E) : krylovBump n hk y ≤ 1 :=
  (krylovBump n hk).le_one

/-! ### The chart in a half-domain setting -/

namespace HalfDomainSetting

variable {δ k : ℝ} {e : EuclideanSpace ℝ (Fin n)} {Ω V : Set (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → ℝ}

theorem norm_chartMap_le_pogRadius (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2)
    {y : E} (hy : ‖y‖ ≤ chartRad n k) : ‖chartMap δ e y‖ ≤ pogRadius n k := by
  have hq := chartRad_le_quarter n k
  have h1 := norm_chartMap_le h.norm_e h.delta_nonneg hδ2 (hy.trans hq)
  have h2 := chartRad_le n k
  have h3 := pogRadius_pos n h.k_pos
  nlinarith

theorem norm_chartMap_lt_k (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2)
    {y : E} (hy : ‖y‖ ≤ chartRad n k) : ‖chartMap δ e y‖ < k := by
  have := h.norm_chartMap_le_pogRadius hδ2 hy
  have := pogRadius_le (n := n) h.k_pos h.k_le_one
  linarith [h.k_pos]

/-- `ρ_δ(Ĝ y) = q(y)/|w|²`. -/
theorem rhoDelta_chartMap_eq (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2)
    {y : E} (hy : ‖y‖ ≤ 1 / 4) :
    rhoDelta δ e (chartMap δ e y) = modelQ y / ‖chartW δ e y‖ ^ 2 := by
  have hw : 0 < ‖chartW δ e y‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 (chartW_ne_zero h.norm_e h.delta_nonneg hδ2 hy)) 2
  rw [eq_div_iff hw.ne', rhoDelta_chartMap h.norm_e h.delta_nonneg hδ2 hy, modelQ]

theorem chartMap_mem (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2)
    {y : E} (hy : ‖y‖ ≤ chartRad n k) (hq : modelQ y < 0) : chartMap δ e y ∈ Ω := by
  refine h.mem_of_lt _ (h.norm_chartMap_lt_k hδ2 hy) ?_
  rw [h.rhoDelta_chartMap_eq hδ2 (hy.trans (chartRad_le_quarter n k))]
  exact div_neg_of_neg_of_pos hq (pow_pos (norm_pos_iff.2 (chartW_ne_zero h.norm_e
    h.delta_nonneg hδ2 (hy.trans (chartRad_le_quarter n k)))) 2)

theorem rhoDelta_chartMap_eq_zero (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2)
    {y : E} (hy : ‖y‖ ≤ 1 / 4) (hq : modelQ y = 0) : rhoDelta δ e (chartMap δ e y) = 0 := by
  rw [h.rhoDelta_chartMap_eq hδ2 hy, hq, zero_div]

theorem chartMap_mem_closure (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2)
    {y : E} (hy : ‖y‖ ≤ chartRad n k) (hq : modelQ y ≤ 0) : chartMap δ e y ∈ closure Ω := by
  rcases hq.lt_or_eq with hq | hq
  · exact subset_closure (h.chartMap_mem hδ2 hy hq)
  · exact frontier_subset_closure (h.mem_frontier_of_rhoDelta_eq_zero
      (h.norm_chartMap_lt_k hδ2 hy)
      (h.rhoDelta_chartMap_eq_zero hδ2 (hy.trans (chartRad_le_quarter n k)) hq))

/-- `q ≤ 0` at the chart preimage of a point of `closure Ω`. -/
theorem modelQ_chartInv_nonpos (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2)
    {x : E} (hx : x ∈ closure Ω) (hx4 : ‖x‖ ≤ 3 / 16) : modelQ (chartInv δ e x) ≤ 0 := by
  have hy : ‖chartInv δ e x‖ ≤ 1 / 4 :=
    (norm_chartInv_le h.norm_e h.delta_nonneg hδ2 (by linarith)).trans (by linarith)
  have h1 := h.rhoDelta_chartMap_eq hδ2 hy
  rw [chartMap_chartInv h.delta_nonneg hδ2] at h1
  have hw : 0 < ‖chartW δ e (chartInv δ e x)‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 (chartW_ne_zero h.norm_e h.delta_nonneg hδ2 hy)) 2
  have h2 := h.rhoDelta_nonpos_of_mem_closure hx
  rw [h1, div_nonpos_iff] at h2
  rcases h2 with ⟨-, h3⟩ | ⟨h3, -⟩
  · linarith
  · exact h3

end HalfDomainSetting

end MongeAmpere.HalfDomainPogorelov

end
