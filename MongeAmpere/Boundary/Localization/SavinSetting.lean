/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Viscosity.DiscontinuousComparison
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Setting of Savin's Proposition 4.1

Source: O. Savin, *Pointwise `C^{2,α}` estimates at the boundary for the Monge–Ampère equation*,
JAMS 26 (2013), arXiv 1101.5436, §3 (hypotheses (3.1)–(3.4)) and §4 (Proposition 4.1, from
Trudinger–Wang).

## Coordinates

Here `e` is a unit vector (Savin's `e_n`), `x_n = ⟪x, e⟫` and `x' = x - x_n e`. Savin's sliding maps
`A x = x - x_n ν` (`⟪ν, e⟫ = 0`) are `slide e ν`; the axial scalings `x ↦ x + (t - 1) x_n e`
(multiply `x_n` by `t`) are `axial e t`.

## The hypotheses (`SavinSetting`)

[S] (3.1)–(3.4) with `u` continuous and convex on `Ω̄`, `λ ≤ det D²u ≤ Λ` in the viscosity sense:

* (3.1) `B_ρ(ρ e) ⊆ Ω ⊆ {x_n > 0} ∩ B_{1/ρ}` (for open `Ω`, `{x_n ≥ 0}` and `{x_n > 0}` agree);
* (3.3) `u ≥ 0` on `Ω̄`, `u(0) = 0`, and no plane `x_{n+1} = ε x_n`, `ε > 0`, supports `u`;
* (3.4) `u ≤ μ⁻¹|x|²` on `∂Ω ∩ {x_n ≤ ρ}` and **`u ≥ μ|x|²` on all of `∂Ω`**.

**Deviation (lower separation on all of `∂Ω`).** [S] (3.4) asks the lower bound
`μ|x|² ≤ u` only on `∂Ω ∩ {x_n ≤ ρ}`. With it on all of `∂Ω` the barrier of [S] p. 10 is a lower
barrier on the whole of `Ω`, so (4.1) holds in all of `S_h`; [S]'s proof implicitly needs
`S_h ⊆ {x_n ≤ ρ}` for the points where (4.1) is applied (the centre of mass), which in the local
form requires a separate volume argument. The global form is what both applications supply
(Savin Rem. 3.3, where the separation holds on all of `∂Ω` after shrinking `μ`).

## Main definitions

* `sec Ω u h`: Savin's section `S_h = {x ∈ Ω̄ : u x < h}`; `secOpen Ω u h = S_h ∩ Ω`.
* `slide`, `slideEquiv`, `axial`, `axialEquiv` and their determinants (`det_slide`,
  `det_axial`, from the matrix determinant lemma).
* `SavinSetting`.

## Main results

* `SavinSetting.false_of_le`: (3.3) forbids `u ≥ δ x_n` on `S_h ∩ Ω` (convexity along rays
  from `0`); this is how [S] concludes from each barrier.
* `SavinSetting.sec_subset_closure`, `isOpen_secOpen`, `convex_secOpen`, `secOpen_nonempty`.
* `SavinSetting.two_rho_inner_le`: `2ρ x_n ≤ |x|²` on `∂Ω` (outside the interior ball).
* `SavinSetting.exists_frontier_on_line`: a line `z + t d` (`z_n = 0`) entering `Ω̄` meets `∂Ω`.
-/

public section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryLocalization

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-! ### Sections -/

/-- Savin's section at `0` of height `h`: `S_h = {x ∈ Ω̄ : u x < h}`. -/
@[expose] def sec (Ω : Set E) (u : E → ℝ) (h : ℝ) : Set E := {x | x ∈ closure Ω ∧ u x < h}

/-- The open part `S_h ∩ Ω` of Savin's section. -/
@[expose] def secOpen (Ω : Set E) (u : E → ℝ) (h : ℝ) : Set E := {x | x ∈ Ω ∧ u x < h}

theorem secOpen_subset_closure {Ω : Set E} {u : E → ℝ} {h : ℝ} :
    secOpen Ω u h ⊆ closure Ω :=
  fun _ hx => subset_closure hx.1

theorem secOpen_subset_sec {Ω : Set E} {u : E → ℝ} {h : ℝ} : secOpen Ω u h ⊆ sec Ω u h :=
  fun _ hx => ⟨subset_closure hx.1, hx.2⟩

/-! ### Sliding and axial maps -/

/-- Savin's sliding map `x ↦ x - x_n ν` (`x_n = ⟪e, x⟫`). -/
@[expose] noncomputable def slide (e ν : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (innerSL ℝ e).smulRight ν

/-- The axial scaling `x ↦ x + (t - 1) x_n e`, which multiplies `x_n` by `t` (for `‖e‖ = 1`). -/
@[expose] noncomputable def axial (e : E) (t : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + (innerSL ℝ e).smulRight ((t - 1) • e)

theorem slide_apply (e ν x : E) : slide e ν x = x - ⟪e, x⟫ • ν := by
  simp [slide, innerSL_apply_apply]

theorem axial_apply (e : E) (t : ℝ) (x : E) : axial e t x = x + ((t - 1) * ⟪e, x⟫) • e := by
  simp [axial, innerSL_apply_apply, smul_smul, mul_comm]

theorem inner_slide {e ν : E} (hν : ⟪e, ν⟫ = 0) (x : E) : ⟪slide e ν x, e⟫ = ⟪x, e⟫ := by
  rw [slide_apply, inner_sub_left, inner_smul_left, real_inner_comm e ν, hν]
  simp

theorem slide_slide_neg {e ν : E} (hν : ⟪e, ν⟫ = 0) (x : E) : slide e (-ν) (slide e ν x) = x := by
  rw [slide_apply, slide_apply, inner_sub_right, inner_smul_right, hν]
  simp

theorem slide_neg_slide {e ν : E} (hν : ⟪e, ν⟫ = 0) (x : E) : slide e ν (slide e (-ν) x) = x := by
  have h' : ⟪e, -ν⟫ = 0 := by rw [inner_neg_right, hν, neg_zero]
  simpa using slide_slide_neg h' x

/-- The sliding map as a linear equivalence (inverse: slide by `-ν`). -/
@[expose] noncomputable def slideEquiv (e ν : E) (hν : ⟪e, ν⟫ = 0) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofContinuousLinearMap (slide e ν) (slide e (-ν))
    (ContinuousLinearMap.ext (slide_neg_slide hν)) (ContinuousLinearMap.ext (slide_slide_neg hν))

theorem slideEquiv_apply {e ν : E} (hν : ⟪e, ν⟫ = 0) (x : E) :
    slideEquiv e ν hν x = slide e ν x := rfl

theorem slideEquiv_symm_apply {e ν : E} (hν : ⟪e, ν⟫ = 0) (x : E) :
    (slideEquiv e ν hν).symm x = slide e (-ν) x := rfl

theorem axial_axial {e : E} (he : ‖e‖ = 1) {s t : ℝ} (hst : s * t = 1) (x : E) :
    axial e s (axial e t x) = x := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  rw [axial_apply, axial_apply, inner_add_right, inner_smul_right, hee, add_assoc, ← add_smul]
  have : (t - 1) * ⟪e, x⟫ + (s - 1) * (⟪e, x⟫ + (t - 1) * ⟪e, x⟫ * 1) = (s * t - 1) * ⟪e, x⟫ := by
    ring
  rw [this, hst]
  simp

/-- The axial scaling as a linear equivalence (inverse: `axial e t⁻¹`). -/
@[expose] noncomputable def axialEquiv (e : E) (he : ‖e‖ = 1) (t : ℝ) (ht : t ≠ 0) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofContinuousLinearMap (axial e t) (axial e t⁻¹)
    (ContinuousLinearMap.ext (axial_axial he (mul_inv_cancel₀ ht)))
    (ContinuousLinearMap.ext (axial_axial he (inv_mul_cancel₀ ht)))

theorem axialEquiv_apply {e : E} (he : ‖e‖ = 1) {t : ℝ} (ht : t ≠ 0) (x : E) :
    axialEquiv e he t ht x = axial e t x := rfl

theorem axialEquiv_symm_apply {e : E} (he : ‖e‖ = 1) {t : ℝ} (ht : t ≠ 0) (x : E) :
    (axialEquiv e he t ht).symm x = axial e t⁻¹ x := rfl

theorem norm_sq_axial {e : E} (he : ‖e‖ = 1) (t : ℝ) (x : E) :
    ‖axial e t x‖ ^ 2 = ‖x‖ ^ 2 + (t ^ 2 - 1) * ⟪e, x⟫ ^ 2 := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  rw [axial_apply, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hee,
    real_inner_comm x e, RCLike.conj_to_real]
  ring

/-- **Matrix determinant lemma** for `id + ⟪a, ·⟫ v` on `ℝⁿ`. -/
theorem det_id_add_smulRight (a v : E) :
    (ContinuousLinearMap.id ℝ E + (innerSL ℝ a).smulRight v).det = 1 + ⟪a, v⟫ := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  have hM : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      ((ContinuousLinearMap.id ℝ E + (innerSL ℝ a).smulRight v : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      1 + Matrix.replicateCol Unit (fun i => v i) * Matrix.replicateRow Unit (fun j => a j) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp [Matrix.one_apply, EuclideanSpace.inner_single_right,
      Matrix.replicateCol, Matrix.replicateRow, Matrix.mul_apply, mul_comm]
  rw [hM, Matrix.det_one_add_replicateCol_mul_replicateRow]
  congr 1
  simp [dotProduct, EuclideanSpace.inner_eq_star_dotProduct, mul_comm]

theorem det_slide {e ν : E} (hν : ⟪e, ν⟫ = 0) : (slide e ν).det = 1 := by
  have : slide e ν = ContinuousLinearMap.id ℝ E + (innerSL ℝ e).smulRight (-ν) := by
    ext1 x; simp [slide, sub_eq_add_neg]
  rw [this, det_id_add_smulRight, inner_neg_right, hν]
  simp

theorem det_axial {e : E} (he : ‖e‖ = 1) (t : ℝ) : (axial e t).det = t := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  rw [axial, det_id_add_smulRight, inner_smul_right, hee]
  ring

/-! ### The setting -/

/-- **Standing hypotheses of [S] Theorem 3.1 / Proposition 4.1** ((3.1)–(3.4), with the lower
separation on all of `∂Ω`; see the module docstring). -/
structure SavinSetting (ρ μ lam Lam : ℝ) (e : E) (Ω : Set E) (u : E → ℝ) : Prop where
  norm_e : ‖e‖ = 1
  rho_pos : 0 < ρ
  mu_pos : 0 < μ
  mu_le_one : μ ≤ 1
  lam_pos : 0 < lam
  isOpen : IsOpen Ω
  convex : Convex ℝ Ω
  /-- (3.1): the interior ball `B_ρ(ρ e) ⊆ Ω`. -/
  ball_subset : ball (ρ • e) ρ ⊆ Ω
  /-- (3.1): `Ω ⊆ {x_n > 0}`. -/
  inner_pos : ∀ x ∈ Ω, 0 < ⟪x, e⟫
  /-- (3.1): `Ω ⊆ B_{1/ρ}`. -/
  norm_lt : ∀ x ∈ Ω, ‖x‖ < 1 / ρ
  continuousOn : ContinuousOn u (closure Ω)
  convexOn : ConvexOn ℝ (closure Ω) u
  /-- (3.2), lower bound, viscosity sense. -/
  detGE : MongeAmpere.DetHessianGE Ω u lam
  /-- (3.2), upper bound, viscosity sense. -/
  detLE : MongeAmpere.DetHessianLE Ω u Lam
  /-- (3.3): `u ≥ 0`. -/
  nonneg : ∀ x ∈ closure Ω, 0 ≤ u x
  /-- (3.3): `u(0) = 0`. -/
  zero : u 0 = 0
  /-- (3.3): no plane `x_{n+1} = ε x_n` (`ε > 0`) supports `u`. -/
  tangent : ∀ ε > 0, ∃ x ∈ closure Ω, u x < ε * ⟪x, e⟫
  /-- (3.4), lower bound (on all of `∂Ω`). -/
  sep_lower : ∀ x ∈ frontier Ω, μ * ‖x‖ ^ 2 ≤ u x
  /-- (3.4), upper bound on `∂Ω ∩ {x_n ≤ ρ}`. -/
  sep_upper : ∀ x ∈ frontier Ω, ⟪x, e⟫ ≤ ρ → u x ≤ μ⁻¹ * ‖x‖ ^ 2

variable {ρ μ lam Lam : ℝ} {e : EuclideanSpace ℝ (Fin n)}
  {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → ℝ}

theorem SavinSetting.inner_self_e (hS : SavinSetting ρ μ lam Lam e Ω u) : ⟪e, e⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hS.norm_e]; norm_num

theorem SavinSetting.inner_le_norm (hS : SavinSetting ρ μ lam Lam e Ω u) (x : E) : ⟪x, e⟫ ≤ ‖x‖ := by
  simpa [hS.norm_e] using real_inner_le_norm x e

theorem SavinSetting.inner_sq_le (hS : SavinSetting ρ μ lam Lam e Ω u) (x : E) : ⟪x, e⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
  have := abs_real_inner_le_norm x e
  rw [hS.norm_e, mul_one] at this
  exact sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2

theorem SavinSetting.isBounded (hS : SavinSetting ρ μ lam Lam e Ω u) : Bornology.IsBounded Ω :=
  (isBounded_ball (x := (0 : E)) (r := 1 / ρ)).subset fun x hx => by
    rw [mem_ball_zero_iff]; exact hS.norm_lt x hx

theorem SavinSetting.inner_nonneg_of_mem_closure (hS : SavinSetting ρ μ lam Lam e Ω u) {x : E}
    (hx : x ∈ closure Ω) : 0 ≤ ⟪x, e⟫ := by
  have hcl : IsClosed {x : E | 0 ≤ ⟪x, e⟫} :=
    isClosed_le continuous_const (continuous_id.inner continuous_const)
  exact closure_minimal (fun y hy => (hS.inner_pos y hy).le) hcl hx

theorem SavinSetting.norm_le_of_mem_closure (hS : SavinSetting ρ μ lam Lam e Ω u) {x : E}
    (hx : x ∈ closure Ω) : ‖x‖ ≤ 1 / ρ := by
  have hsub : Ω ⊆ closedBall 0 (1 / ρ) := fun y hy => by
    rw [mem_closedBall_zero_iff]; exact (hS.norm_lt y hy).le
  have := closure_minimal hsub isClosed_closedBall hx
  rwa [mem_closedBall_zero_iff] at this

theorem SavinSetting.zero_mem_closure (hS : SavinSetting ρ μ lam Lam e Ω u) : (0 : E) ∈ closure Ω := by
  have h1 : (0 : E) ∈ closure (ball (ρ • e) ρ) := by
    rw [closure_ball _ hS.rho_pos.ne', mem_closedBall, dist_eq_norm, zero_sub, norm_neg,
      norm_smul, hS.norm_e, Real.norm_of_nonneg hS.rho_pos.le, mul_one]
  exact closure_mono hS.ball_subset h1

theorem SavinSetting.zero_not_mem (hS : SavinSetting ρ μ lam Lam e Ω u) : (0 : E) ∉ Ω := fun h => by
  have := hS.inner_pos 0 h
  simp at this

theorem SavinSetting.zero_mem_frontier (hS : SavinSetting ρ μ lam Lam e Ω u) : (0 : E) ∈ frontier Ω := by
  rw [hS.isOpen.frontier_eq]; exact ⟨hS.zero_mem_closure, hS.zero_not_mem⟩

theorem SavinSetting.mem_closure_of_mem_frontier (hS : SavinSetting ρ μ lam Lam e Ω u) {x : E}
    (hx : x ∈ frontier Ω) : x ∈ closure Ω := frontier_subset_closure hx

theorem SavinSetting.not_mem_of_mem_frontier (hS : SavinSetting ρ μ lam Lam e Ω u) {x : E}
    (hx : x ∈ frontier Ω) : x ∉ Ω := by
  rw [hS.isOpen.frontier_eq] at hx; exact hx.2

/-- Boundary points lie outside the interior ball: `2ρ x_n ≤ |x|²` on `∂Ω`. -/
theorem SavinSetting.two_rho_inner_le (hS : SavinSetting ρ μ lam Lam e Ω u) {x : E} (hx : x ∈ frontier Ω) :
    2 * ρ * ⟪x, e⟫ ≤ ‖x‖ ^ 2 := by
  have hxb : x ∉ ball (ρ • e) ρ := fun h => hS.not_mem_of_mem_frontier hx (hS.ball_subset h)
  rw [mem_ball, not_lt, dist_eq_norm] at hxb
  have h2 : ρ ^ 2 ≤ ‖x - ρ • e‖ ^ 2 := pow_le_pow_left₀ hS.rho_pos.le hxb 2
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, hS.norm_e,
    Real.norm_of_nonneg hS.rho_pos.le] at h2
  nlinarith

theorem SavinSetting.continuousWithinAt (hS : SavinSetting ρ μ lam Lam e Ω u) {s : Set E}
    (hs : s ⊆ closure Ω) {x : E} (hx : x ∈ closure Ω) : ContinuousWithinAt u s x :=
  (hS.continuousOn x hx).mono hs

/-- Convexity along the segment from `0`: `u(t x) ≤ t u(x)` for `t ∈ [0, 1]`. -/
theorem SavinSetting.apply_smul_le (hS : SavinSetting ρ μ lam Lam e Ω u) {x : E} (hx : x ∈ closure Ω)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t • x ∈ closure Ω ∧ u (t • x) ≤ t * u x := by
  refine ⟨hS.convex.closure.smul_mem_of_zero_mem hS.zero_mem_closure hx ⟨ht0, ht1⟩, ?_⟩
  have := hS.convexOn.2 hS.zero_mem_closure hx (by linarith : 0 ≤ 1 - t) ht0 (by ring)
  simpa [hS.zero] using this

/-- Points of `S_h` are limits of points of `S_h ∩ Ω`. -/
theorem SavinSetting.sec_subset_closure (hS : SavinSetting ρ μ lam Lam e Ω u) {h : ℝ} :
    sec Ω u h ⊆ closure (secOpen Ω u h) := by
  rintro x ⟨hx, hux⟩
  have hev : ∀ᶠ y in 𝓝[closure Ω] x, u y < h := (hS.continuousOn x hx).eventually (gt_mem_nhds hux)
  have hev' : ∀ᶠ y in 𝓝[Ω] x, y ∈ secOpen Ω u h := by
    filter_upwards [nhdsWithin_mono x subset_closure hev, self_mem_nhdsWithin] with y h1 h2
    exact ⟨h2, h1⟩
  rw [mem_closure_iff_nhdsWithin_neBot] at hx
  exact mem_closure_iff_frequently.2 (hev'.frequently.filter_mono nhdsWithin_le_nhds)

theorem SavinSetting.closure_secOpen_subset (hS : SavinSetting ρ μ lam Lam e Ω u) {h : ℝ} :
    closure (secOpen Ω u h) ⊆ closure Ω := closure_mono fun _ hx => hx.1

/-- `u ≤ h` on the closure of `S_h ∩ Ω`. -/
theorem SavinSetting.le_of_mem_closure_secOpen (hS : SavinSetting ρ μ lam Lam e Ω u) {h : ℝ} {x : E}
    (hx : x ∈ closure (secOpen Ω u h)) : u x ≤ h :=
  ContinuousWithinAt.closure_le hx
    (hS.continuousWithinAt secOpen_subset_closure (hS.closure_secOpen_subset hx))
    continuousWithinAt_const fun _ hy => hy.2.le

theorem SavinSetting.isOpen_secOpen (hS : SavinSetting ρ μ lam Lam e Ω u) (h : ℝ) : IsOpen (secOpen Ω u h) :=
  (hS.continuousOn.mono subset_closure).isOpen_inter_preimage hS.isOpen isOpen_Iio

theorem SavinSetting.convex_secOpen (hS : SavinSetting ρ μ lam Lam e Ω u) (h : ℝ) :
    Convex ℝ (secOpen Ω u h) :=
  (hS.convexOn.subset subset_closure hS.convex).convex_lt h

theorem SavinSetting.isBounded_secOpen (hS : SavinSetting ρ μ lam Lam e Ω u) (h : ℝ) :
    Bornology.IsBounded (secOpen Ω u h) := hS.isBounded.subset fun _ hx => hx.1

theorem SavinSetting.secOpen_nonempty (hS : SavinSetting ρ μ lam Lam e Ω u) {h : ℝ} (hh : 0 < h) :
    (secOpen Ω u h).Nonempty := by
  set x₀ : E := ρ • e
  have hx₀ : x₀ ∈ Ω := hS.ball_subset (mem_ball_self hS.rho_pos)
  have hu₀ : 0 ≤ u x₀ := hS.nonneg x₀ (subset_closure hx₀)
  set t : ℝ := min 1 (h / (2 * (u x₀ + 1)))
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have hmem : t • x₀ ∈ Ω := by
    have := hS.convex.combo_closure_interior_mem_interior hS.zero_mem_closure
      (by rwa [hS.isOpen.interior_eq]) (by linarith : (0 : ℝ) ≤ 1 - t) ht0 (by ring)
    rw [hS.isOpen.interior_eq, smul_zero, zero_add] at this
    exact this
  refine ⟨t • x₀, hmem, ?_⟩
  have h1 := (hS.apply_smul_le (subset_closure hx₀) ht0.le ht1).2
  have h2 : t ≤ h / (2 * (u x₀ + 1)) := min_le_right _ _
  have h3 : t * u x₀ ≤ h / (2 * (u x₀ + 1)) * u x₀ := mul_le_mul_of_nonneg_right h2 hu₀
  have h4 : h / (2 * (u x₀ + 1)) * u x₀ < h := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **The contradiction of [S] p. 11–12.** If `u ≥ δ x_n` on `S_h ∩ Ω` (`h, δ > 0`), then by
convexity along rays from `0` the plane `x_{n+1} = δ x_n` supports `u`, contradicting (3.3). -/
theorem SavinSetting.false_of_le (hS : SavinSetting ρ μ lam Lam e Ω u) {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (hle : ∀ x ∈ secOpen Ω u h, δ * ⟪x, e⟫ ≤ u x) : False := by
  obtain ⟨x, hx, hux⟩ := hS.tangent δ hδ
  have hu0 : 0 ≤ u x := hS.nonneg x hx
  set t : ℝ := min 1 (h / (2 * (u x + 1)))
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  obtain ⟨hyc, hyu⟩ := hS.apply_smul_le hx ht0.le ht1
  have h2 : t ≤ h / (2 * (u x + 1)) := min_le_right _ _
  have h3 : t * u x ≤ h / (2 * (u x + 1)) * u x := mul_le_mul_of_nonneg_right h2 hu0
  have h4 : h / (2 * (u x + 1)) * u x < h := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hysec : t • x ∈ sec Ω u h := ⟨hyc, by linarith⟩
  have hycl := hS.sec_subset_closure hysec
  have key : δ * ⟪t • x, e⟫ ≤ u (t • x) :=
    ContinuousWithinAt.closure_le (f := fun y => δ * ⟪y, e⟫) hycl
      (by fun_prop) (hS.continuousWithinAt secOpen_subset_closure hyc) hle
  rw [inner_smul_left, RCLike.conj_to_real] at key
  have : t * (δ * ⟪x, e⟫) ≤ t * u x := by nlinarith
  have := le_of_mul_le_mul_left this ht0
  linarith

/-- A line `t ↦ z + t d` with `z_n = 0` that enters `Ω̄` at `t = T ≥ 0` meets `∂Ω` at some
`t ∈ [0, T]`. -/
theorem SavinSetting.exists_frontier_on_line (hS : SavinSetting ρ μ lam Lam e Ω u) {z d : E}
    (hz : ⟪z, e⟫ = 0) {T : ℝ} (hT : 0 ≤ T) (hzT : z + T • d ∈ closure Ω) :
    ∃ t ∈ Icc 0 T, z + t • d ∈ frontier Ω := by
  set g : ℝ → E := fun t => z + t • d with hg
  have hgc : Continuous g := by fun_prop
  set S : Set ℝ := Icc 0 T ∩ g ⁻¹' closure Ω with hS_def
  have hSc : IsClosed S := isClosed_Icc.inter (isClosed_closure.preimage hgc)
  have hSne : S.Nonempty := ⟨T, ⟨hT, le_rfl⟩, hzT⟩
  have hSb : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  set t₀ := sInf S
  have ht₀ : t₀ ∈ S := hSc.csInf_mem hSne hSb
  refine ⟨t₀, ht₀.1, ?_⟩
  rw [hS.isOpen.frontier_eq]
  refine ⟨ht₀.2, fun hΩ => ?_⟩
  have hopen : IsOpen (g ⁻¹' Ω) := hS.isOpen.preimage hgc
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen t₀ hΩ
  by_cases hpos : t₀ = 0
  · have := hS.inner_pos _ hΩ
    simp [hpos, hz] at this
  have ht₀pos : 0 < t₀ := lt_of_le_of_ne ht₀.1.1 (Ne.symm hpos)
  set t₁ := max 0 (t₀ - ε / 2)
  have ht₁ : t₁ ∈ ball t₀ ε := by
    rw [Real.ball_eq_Ioo]
    constructor
    · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    · exact max_lt (by linarith) (by linarith)
  have ht₁S : t₁ ∈ S :=
    ⟨⟨le_max_left _ _, (max_le ht₀.1.1 (by linarith)).trans ht₀.1.2⟩,
      subset_closure (hball ht₁)⟩
  have hle : t₀ ≤ t₁ := csInf_le hSb ht₁S
  have : t₁ < t₀ := max_lt ht₀pos (by linarith)
  linarith

end MongeAmpere.BoundaryLocalization

end
