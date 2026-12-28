/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.SmoothApprox.SmoothConvexApproximation
public import MongeAmpere.Boundary.Pogorelov.HalfDomainSetting
public import MongeAmpere.Statements.InteriorW2p.IsSmoothUniformlyConvexDomain
import MongeAmpere.ModelSolution.ApproximatingDomain
import MongeAmpere.Dirichlet.Smooth.Domain.ConvexDefiningFunction
import MongeAmpere.Viscosity.Stability

/-!
# Smooth uniformly convex approximants with a big-ball face

The approximating domains of [S] Thm 6.4 (O. Savin, JAMS 26 (2013), arXiv 1101.5436), in the
big-ball form of [S] Rem. 6.3.

Let `Ω` be a bounded open convex set with `B_r(p) ⊆ Ω ⊆ B_R`, let `δ > 0` and let
`B^δ = {ρ_δ < 0}`, `ρ_δ(x) = δ/2 |x|² - ⟪x, e⟫` (`HalfDomainPogorelov.rhoDelta`; for `|e| = 1` the
ball `B_{1/δ}(δ⁻¹e)`). For every `ε > 0` there is a domain `D` in the class of (F7)
(`MongeAmpere.IsSmoothUniformlyConvexDomain`) with `Ω ∩ B^δ ⊆ D ⊆ B^δ` and `D` within `ε` of `Ω`
(`exists_faceApprox`). In particular, if `B_k ∩ B^δ ⊆ Ω` then the face `∂B^δ ∩ B_k` lies in `∂D` (it
is in the closure of `B_k ∩ B^δ ⊆ D` and outside `D ⊆ B^δ`); this is the face used in
`Boundary/SmoothApprox/HalfDomainApproximantSolutions.lean`.

## Construction

`D = {r < 0}` with the defining function (`faceDefining`)

  `r(x) = ρ_δ(x) + M · smoothRamp((G(x) - 1 - η) / λ)`,

where `G` is a smooth convex function within `η` of the gauge `γ` of `Ω` centred at `p`
(`exists_smooth_convex_near`, `centredGauge`), `smoothRamp` is the convex `C^∞` ramp of the
`MongeAmpere` library (`= 0` on `(-∞, 0]`), `η = λ = t/4`, `t = ε / (2R)`, and
`M = |e|²/(2δ) + 1 > -inf ρ_δ`. On `Ω` (`γ < 1`) the ramp vanishes, so `r = ρ_δ`; where
`γ ≥ 1 + t` the ramp is `≥ 1` and `r > 0`. The function `r` is convex and `D²r ≥ δ I`, which gives
the defining-function encoding of (F7) with `O = ℝⁿ` (`isSmoothUniformlyConvexDomain_faceDefining`).
-/

public section

open Set Metric Filter Topology
open scoped InnerProductSpace ContDiff NNReal

namespace MongeAmpere.SmoothApproximation

open MongeAmpere MongeAmpere.HalfDomainPogorelov

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-! ### The face function `ρ_δ` -/

theorem rhoDelta_eq_quadratic (δ : ℝ) (e : E) :
    rhoDelta δ e = fun x => δ / 2 * ‖x - 0‖ ^ 2 + ⟪-e, x⟫_ℝ + 0 := by
  funext x
  simp only [rhoDelta_def, sub_zero, inner_neg_left, add_zero, real_inner_comm]
  ring

theorem contDiff_rhoDelta (δ : ℝ) (e : E) : ContDiff ℝ ∞ (rhoDelta δ e) := by
  rw [rhoDelta_eq_quadratic]; exact contDiff_quadratic _ _ _ _

theorem inner_hessian_rhoDelta (δ : ℝ) (e x v : E) :
    ⟪hessian (rhoDelta δ e) x v, v⟫_ℝ = δ * ‖v‖ ^ 2 := by
  rw [rhoDelta_eq_quadratic, hessian_quadratic]
  simp [real_inner_smul_left]

theorem convexOn_rhoDelta {δ : ℝ} (hδ : 0 ≤ δ) (e : E) : ConvexOn ℝ univ (rhoDelta δ e) :=
  convexOn_of_hessian_nonneg isOpen_univ convex_univ
    ((contDiff_rhoDelta δ e).contDiffOn.of_le (by simp)) fun x _ v => by
      rw [inner_hessian_rhoDelta]; positivity

/-- `ρ_δ ≥ -|e|²/(2δ)`. -/
theorem neg_le_rhoDelta {δ : ℝ} (hδ : 0 < δ) (e x : E) :
    -(‖e‖ ^ 2 / (2 * δ)) ≤ rhoDelta δ e x := by
  rw [rhoDelta_def]
  have h1 : ⟪x, e⟫_ℝ ≤ ‖x‖ * ‖e‖ := real_inner_le_norm x e
  have h2 : 0 ≤ (δ * ‖x‖ - ‖e‖) ^ 2 / (2 * δ) := by positivity
  have h3 : (δ * ‖x‖ - ‖e‖) ^ 2 / (2 * δ) = δ / 2 * ‖x‖ ^ 2 - ‖x‖ * ‖e‖ + ‖e‖ ^ 2 / (2 * δ) := by
    field_simp; ring
  linarith

/-! ### The defining function -/

/-- The defining function `r(x) = ρ_δ(x) + M · smoothRamp((G(x) - c) / λ)`. -/
@[expose] noncomputable def faceDefining (δ M c lam : ℝ) (e : E) (G : E → ℝ) (x : E) : ℝ :=
  rhoDelta δ e x + M * smoothRamp ((G x - c) / lam)

theorem faceDefining_def (δ M c lam : ℝ) (e : E) (G : E → ℝ) (x : E) :
    faceDefining δ M c lam e G x = rhoDelta δ e x + M * smoothRamp ((G x - c) / lam) := rfl

/-- **The sublevel set of `faceDefining` is in the class of (F7).** For `δ > 0`, `M ≥ 0`,
`λ > 0` and `G` smooth and convex, the nonempty bounded set `{r < 0}` is a smooth uniformly convex
domain (defining function `r` on `O = ℝⁿ`; `D²r ≥ δ I`). -/
theorem isSmoothUniformlyConvexDomain_faceDefining {δ M c lam : ℝ} {e : E} {G : E → ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M) (hlam : 0 < lam) (hG : ContDiff ℝ ∞ G)
    (hGc : ConvexOn ℝ univ G) (hne : ∃ x, faceDefining δ M c lam e G x < 0)
    (hbdd : Bornology.IsBounded {x | faceDefining δ M c lam e G x < 0}) :
    MongeAmpere.IsSmoothUniformlyConvexDomain {x | faceDefining δ M c lam e G x < 0} := by
  set ψ : E → ℝ := fun x => M * smoothRamp ((G x - c) / lam) with hψ_def
  have hψc : ConvexOn ℝ univ ψ := convexOn_ramp_comp hGc hM hlam
  have hψs : ContDiff ℝ ∞ ψ :=
    contDiff_const.mul (contDiff_smoothRamp.comp ((hG.sub contDiff_const).div_const lam))
  have hr_eq : faceDefining δ M c lam e G = fun x => rhoDelta δ e x + ψ x := rfl
  have hrs : ContDiff ℝ ∞ (faceDefining δ M c lam e G) := by
    rw [hr_eq]; exact (contDiff_rhoDelta δ e).add hψs
  have hrc : ConvexOn ℝ univ (faceDefining δ M c lam e G) := by
    rw [hr_eq]; exact (convexOn_rhoDelta hδ.le e).add hψc
  set r := faceDefining δ M c lam e G with hr_def
  have hDo : IsOpen {x | r x < 0} := isOpen_lt hrs.continuous continuous_const
  refine ⟨hDo, hne, hbdd, by simpa using hrc.convex_lt 0, univ, r, isOpen_univ, subset_univ _,
    hrs.contDiffOn, by ext; simp, ?_⟩
  intro x hx
  have hr0 : r x = 0 := by
    have hcl := closure_lt_subset_le hrs.continuous continuous_const (frontier_subset_closure hx)
    rw [hDo.frontier_eq] at hx
    exact le_antisymm hcl (not_lt.1 hx.2)
  refine ⟨fun h0 => ?_, fun v hv _ => ?_⟩
  · obtain ⟨y, hy⟩ := hne
    have hsup := convexOn_gradient_support hrc (mem_univ x) (mem_univ y)
      (hrs.differentiable (by simp) x)
    rw [h0, inner_zero_left, add_zero, hr0] at hsup
    linarith
  · change 0 < ⟪hessian (fun z => rhoDelta δ e z + ψ z) x v, v⟫_ℝ
    rw [hessian_add_of_contDiffAt ((contDiff_rhoDelta δ e).contDiffAt.of_le
      (by simp)) (hψs.contDiffAt.of_le (by simp)), add_apply, inner_add_left,
      inner_hessian_rhoDelta]
    have h1 : 0 ≤ ⟪hessian ψ x v, v⟫_ℝ :=
      hessian_inner_nonneg_of_convexOn (hψs.contDiffAt.of_le (by simp)) ⟨univ, univ_mem, hψc⟩ v
    have h2 : 0 < ‖v‖ := norm_pos_iff.2 hv
    positivity

/-! ### The approximants -/

/-- **Approximation by smooth uniformly convex domains with a big-ball face** ([S] Thm 6.4 proof,
Rem. 6.3). Let `Ω` be open and convex with `B_r(p) ⊆ Ω ⊆ B_R`, `δ > 0`, `ε > 0`, and suppose
`Ω ∩ B^δ ≠ ∅` (`B^δ = {ρ_δ < 0}`). There is a domain `D` in the class of (F7) with
`Ω ∩ B^δ ⊆ D ⊆ B^δ` and every point of `D` within `ε` of a point of `Ω`. -/
theorem exists_faceApprox {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) {p : E} {r R : ℝ}
    (hr : 0 < r) (hball : ball p r ⊆ Ω) (hR : Ω ⊆ ball 0 R) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) (e : E) (hne : ∃ x ∈ Ω, rhoDelta δ e x < 0) :
    ∃ D : Set E, MongeAmpere.IsSmoothUniformlyConvexDomain D ∧
      (∀ x ∈ Ω, rhoDelta δ e x < 0 → x ∈ D) ∧ (∀ x ∈ D, rhoDelta δ e x < 0) ∧
      ∀ x ∈ D, ∃ y ∈ Ω, ‖x - y‖ < ε := by
  have hpΩ : p ∈ Ω := hball (mem_ball_self hr)
  have hpR : ‖p‖ < R := by simpa using hR hpΩ
  have hR0 : 0 < R := (norm_nonneg p).trans_lt hpR
  set t : ℝ := ε / (2 * R) with ht_def
  have ht : 0 < t := by positivity
  have htR : t * (2 * R) = ε := by rw [ht_def]; field_simp
  set η : ℝ := t / 4 with hη_def
  have hη : 0 < η := by positivity
  set M : ℝ := ‖e‖ ^ 2 / (2 * δ) + 1 with hM_def
  have hM : 0 ≤ M := by positivity
  set rr : ℝ≥0 := ⟨r, hr.le⟩
  have hrr : (0 : ℝ≥0) < rr := hr
  have hlip := lipschitzWith_centredGauge hΩc hrr (p := p) hball
  obtain ⟨G, hGs, hGc, hGη⟩ := exists_smooth_convex_near hlip
    (convexOn_centredGauge hΩc hr hball) hη
  set γ := centredGauge Ω p with hγ_def
  set D : Set E := {x | faceDefining δ M (1 + η) η e G x < 0} with hD_def
  -- points of `Ω ∩ B^δ` lie in `D`
  have hin : ∀ x ∈ Ω, rhoDelta δ e x < 0 → x ∈ D := by
    intro x hx hρ
    have hγx : γ x < 1 := (centredGauge_lt_one_iff hΩo hΩc hr hball).2 hx
    have hGx : G x ≤ γ x + η := by linarith [(abs_le.1 (hGη x)).2]
    have harg : (G x - (1 + η)) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
    change rhoDelta δ e x + M * smoothRamp ((G x - (1 + η)) / η) < 0
    rw [smoothRamp_of_nonpos harg, mul_zero, add_zero]
    exact hρ
  -- points of `D` have gauge `< 1 + t`
  have hout : ∀ x ∈ D, γ x < 1 + t := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have hGx : γ x - η ≤ G x := by linarith [(abs_le.1 (hGη x)).1]
    have harg : 2 ≤ (G x - (1 + η)) / η := by
      rw [le_div_iff₀ hη]; rw [hη_def] at hGx ⊢; linarith
    have hramp : 1 ≤ smoothRamp ((G x - (1 + η)) / η) := by
      have := sub_one_le_smoothRamp ((G x - (1 + η)) / η); linarith
    have hρ := neg_le_rhoDelta hδ e x
    have : 0 < faceDefining δ M (1 + η) η e G x := by
      rw [faceDefining_def]
      nlinarith
    exact absurd hx (not_lt.2 this.le)
  -- points with gauge `< 1 + t` are within `ε` of `Ω`
  have hnear : ∀ x, γ x < 1 + t → ∃ y ∈ Ω, ‖x - y‖ < ε := by
    intro x hx
    set a : ℝ := (1 + t)⁻¹ with ha_def
    have ha0 : 0 < a := by positivity
    set y := p + a • (x - p) with hy_def
    have hγy : γ y = a * γ x := centredGauge_homothety Ω p x ha0.le
    have hyΩ : y ∈ Ω := by
      refine (centredGauge_lt_one_iff hΩo hΩc hr hball).1 ?_
      change γ y < 1
      rw [hγy, ha_def, inv_mul_lt_iff₀ (by positivity), mul_one]
      exact hx
    refine ⟨y, hyΩ, ?_⟩
    have hxy : x - y = t • (y - p) := by
      rw [hy_def, add_sub_cancel_left, smul_smul]
      have : t * a = 1 - a := by rw [ha_def]; field_simp; ring
      rw [this, sub_smul, one_smul]
      abel
    have hyR : ‖y‖ < R := by simpa using hR hyΩ
    rw [hxy, norm_smul, Real.norm_of_nonneg ht.le]
    calc t * ‖y - p‖ ≤ t * (‖y‖ + ‖p‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) ht.le
      _ < t * (2 * R) := by apply mul_lt_mul_of_pos_left _ ht; linarith
      _ = ε := htR
  have hρD : ∀ x ∈ D, rhoDelta δ e x < 0 := by
    intro x hx
    have h1 : 0 ≤ M * smoothRamp ((G x - (1 + η)) / η) := mul_nonneg hM (smoothRamp_nonneg _)
    have h2 : faceDefining δ M (1 + η) η e G x < 0 := hx
    rw [faceDefining_def] at h2
    linarith
  have hDne : ∃ x, faceDefining δ M (1 + η) η e G x < 0 := by
    obtain ⟨x, hx, hρ⟩ := hne
    exact ⟨x, hin x hx hρ⟩
  have hDb : Bornology.IsBounded D := by
    refine (isBounded_ball (x := (0 : E)) (r := R + ε)).subset fun x hx => ?_
    obtain ⟨y, hyΩ, hxy⟩ := hnear x (hout x hx)
    have hyR : ‖y‖ < R := by simpa using hR hyΩ
    rw [mem_ball, dist_zero_right]
    calc ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
      _ < R + ε := by linarith
  refine ⟨D, isSmoothUniformlyConvexDomain_faceDefining hδ hM hη hGs hGc hDne hDb, hin, hρD,
    fun x hx => hnear x (hout x hx)⟩

end MongeAmpere.SmoothApproximation

end
