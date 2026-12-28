/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Basic.Hessian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Function
import MongeAmpere.Convex.ConvexGeometry
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Setting of Savin's half-domain Pogorelov estimate ([S] Prop. 6.1, Rem. 6.3)

Source: O. Savin, *Pointwise `C^{2,α}` estimates at the boundary for the Monge–Ampère
equation*, JAMS 26 (2013), arXiv 1101.5436, §6: Proposition 6.1 and Remark 6.3.

## Coordinates

`e` is the unit inner normal of the flat face at `0` ([S]'s `e_n`); `x_n = ⟪x, e⟫` and
`x' = x - x_n e`. For `δ ≥ 0` the face is the sphere `∂B_{1/δ}(δ⁻¹e)` of Rem. 6.3, written with
the defining function `ρ_δ(x) = δ/2 |x|² - ⟪x, e⟫` (`B^δ = {ρ_δ ≤ 0}`); `δ = 0` is the flat case
`{x_n ≥ 0}` of Prop. 6.1. The boundary data on the face are `g(x) = |x'|²/2 = (|x|² - x_n²)/2`.
At a face point `x₀` the inner unit normal is `ν(x₀) = e - δ x₀ = -∇ρ_δ(x₀)`, and Savin's
tangential fields are `T_τ = (1 - δ x_n) τ + δ ⟪x, τ⟫ e` (`τ ⊥ e`), [S] Rem. 6.3.

## The hypotheses (`HalfDomainSetting`)

`B_k ∩ B^δ ⊆ Ω ⊆ B_{1/k} ∩ B^δ` (`Ω` open, convex), `u` convex and `C⁴` on an open neighbourhood
`V` of `Ω̄` (the form of the `MongeAmpere` library's a priori estimates), `det D²u = 1` in `Ω`,
and on `∂Ω`:

* `u = g` on `∂Ω ∩ ∂B^δ ∩ B₁` ([S] Rem. 6.3);
* `min(1, g) ≤ u ≤ 2`.

**Deviation (consistent form of Rem. 6.3).** [S] Rem. 6.3 asks `u = g` on `∂Ω ∩ ∂B^δ ∩ B₁`
*and* `u ∈ [1, 2]` on the rest of `∂Ω`. For `u` continuous on `Ω̄` (as `u ∈ C⁴(Ω̄)` is) this is
contradictory, since `g ≤ 1/2` on `B₁` and `∂Ω ∩ ∂B^δ ∩ B₁ ⊇ ∂B^δ ∩ B_k` is a nonempty proper
relatively open subset of the connected `∂Ω` meeting the rest of `∂Ω` in its closure. We keep
the face condition and replace `u ∈ [1, 2]` by the two bounds `min(1, g) ≤ u ≤ 2`, which are
implied by Savin's conditions and are all that the barriers of Steps 1–2 use. (Similarly [S]
Prop. 6.1's `u = 1` off the face forces the face to be `{|x'| ≤ √2}`.)
-/

public section

open Set Metric Filter Topology
open scoped InnerProductSpace

namespace MongeAmpere.HalfDomainPogorelov

open MongeAmpere

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The defining function `ρ_δ(x) = δ/2 |x|² - ⟪x, e⟫` of `B^δ = B_{1/δ}(δ⁻¹ e)`
([S] Rem. 6.3); for `δ = 0` it defines the half-space `{x_n ≥ 0}` ([S] Prop. 6.1). -/
@[expose] noncomputable def rhoDelta (δ : ℝ) (e x : E) : ℝ := δ / 2 * ‖x‖ ^ 2 - ⟪x, e⟫_ℝ

/-- The face data `g(x) = |x'|²/2 = (|x|² - ⟪x, e⟫²)/2` of [S] Prop. 6.1. -/
@[expose] noncomputable def faceQuad (e x : E) : ℝ := (‖x‖ ^ 2 - ⟪x, e⟫_ℝ ^ 2) / 2

/-- The inner unit normal `e - δ x₀` of `∂B^δ` at a face point `x₀`. -/
@[expose] noncomputable def faceNormal (δ : ℝ) (e x₀ : E) : E := e - δ • x₀

/-- The tangent plane of `g` at `x₀`: `g(x₀) + Dg(x₀)(y - x₀)`. -/
@[expose] noncomputable def faceTangent (e x₀ y : E) : ℝ :=
  faceQuad e x₀ + (⟪x₀, y - x₀⟫_ℝ - ⟪x₀, e⟫_ℝ * ⟪y - x₀, e⟫_ℝ)

/-- Savin's tangential field `T_τ(x) = (1 - δ x_n) τ + δ ⟪x, τ⟫ e` ([S] Rem. 6.3). -/
@[expose] noncomputable def tangentField (δ : ℝ) (e τ x : E) : E :=
  (1 - δ * ⟪x, e⟫_ℝ) • τ + (δ * ⟪x, τ⟫_ℝ) • e

theorem rhoDelta_def (δ : ℝ) (e x : E) : rhoDelta δ e x = δ / 2 * ‖x‖ ^ 2 - ⟪x, e⟫_ℝ := rfl

theorem faceQuad_def (e x : E) : faceQuad e x = (‖x‖ ^ 2 - ⟪x, e⟫_ℝ ^ 2) / 2 := rfl

theorem faceNormal_def (δ : ℝ) (e x₀ : E) : faceNormal δ e x₀ = e - δ • x₀ := rfl

theorem faceTangent_def (e x₀ y : E) : faceTangent e x₀ y =
    faceQuad e x₀ + (⟪x₀, y - x₀⟫_ℝ - ⟪x₀, e⟫_ℝ * ⟪y - x₀, e⟫_ℝ) := rfl

theorem tangentField_def (δ : ℝ) (e τ x : E) :
    tangentField δ e τ x = (1 - δ * ⟪x, e⟫_ℝ) • τ + (δ * ⟪x, τ⟫_ℝ) • e := rfl

theorem continuous_rhoDelta (δ : ℝ) (e : E) : Continuous (rhoDelta δ e) := by
  unfold rhoDelta; fun_prop

/-- **Standing hypotheses of [S] Prop. 6.1 / Rem. 6.3** (in the consistent form described in
the module docstring). -/
structure HalfDomainSetting (δ k : ℝ) (e : E) (Ω V : Set E) (u : E → ℝ) : Prop where
  norm_e : ‖e‖ = 1
  delta_nonneg : 0 ≤ δ
  k_pos : 0 < k
  k_le_one : k ≤ 1
  isOpen : IsOpen Ω
  convex : Convex ℝ Ω
  /-- `B_k ∩ B^δ ⊆ Ω`. -/
  mem_of_lt : ∀ x : E, ‖x‖ < k → rhoDelta δ e x < 0 → x ∈ Ω
  /-- `Ω ⊆ B_{1/k}`. -/
  norm_lt : ∀ x ∈ Ω, ‖x‖ < 1 / k
  /-- `Ω ⊆ B^δ`. -/
  rhoDelta_neg : ∀ x ∈ Ω, rhoDelta δ e x < 0
  isOpen_V : IsOpen V
  closure_subset : closure Ω ⊆ V
  contDiffOn : ContDiffOn ℝ 4 u V
  convexOn : ConvexOn ℝ (closure Ω) u
  det_eq : ∀ x ∈ Ω, (hessian u x).det = 1
  /-- `u = |x'|²/2` on `∂Ω ∩ ∂B^δ ∩ B₁`. -/
  face : ∀ x ∈ frontier Ω, rhoDelta δ e x = 0 → ‖x‖ < 1 → u x = faceQuad e x
  /-- `min(1, |x'|²/2) ≤ u` on `∂Ω`. -/
  lower : ∀ x ∈ frontier Ω, min 1 (faceQuad e x) ≤ u x
  /-- `u ≤ 2` on `∂Ω`. -/
  upper : ∀ x ∈ frontier Ω, u x ≤ 2

/-! ### Algebraic identities -/

/-- `|e - δ x₀| = 1` at a point of the face `ρ_δ(x₀) = 0`. -/
theorem norm_faceNormal {δ : ℝ} {e x₀ : E} (he : ‖e‖ = 1) (h0 : rhoDelta δ e x₀ = 0) :
    ‖faceNormal δ e x₀‖ = 1 := by
  rw [rhoDelta_def] at h0
  have h : ‖faceNormal δ e x₀‖ ^ 2 = 1 := by
    rw [faceNormal_def, norm_sub_sq_real, norm_smul, real_inner_smul_right, he,
      Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm]
    have : ⟪x₀, e⟫_ℝ = δ / 2 * ‖x₀‖ ^ 2 := by linarith
    rw [this]; ring
  have := norm_nonneg (faceNormal δ e x₀)
  nlinarith

/-- **The normal coordinate at `x₀`**: `⟪y - x₀, e - δ x₀⟫ = δ/2 |y - x₀|² - ρ_δ(y) + ρ_δ(x₀)`.
In particular it is `δ/2 |y - x₀|² ≥ 0` on the face and `≥ δ/2 |y - x₀|²` in `B^δ`. -/
theorem inner_faceNormal_eq (δ : ℝ) (e x₀ y : E) :
    ⟪y - x₀, faceNormal δ e x₀⟫_ℝ =
      δ / 2 * ‖y - x₀‖ ^ 2 - rhoDelta δ e y + rhoDelta δ e x₀ := by
  rw [faceNormal_def, rhoDelta_def, rhoDelta_def, norm_sub_sq_real, inner_sub_right,
    inner_sub_left, inner_sub_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  ring

/-- `g(y) = g(x₀) + Dg(x₀)(y - x₀) + g(y - x₀)`. -/
theorem faceQuad_eq_faceTangent_add (e x₀ y : E) :
    faceQuad e y = faceTangent e x₀ y + faceQuad e (y - x₀) := by
  have h1 : y = x₀ + (y - x₀) := by abel
  set z := y - x₀
  rw [faceTangent_def, faceQuad_def, faceQuad_def, faceQuad_def, h1, norm_add_sq_real,
    inner_add_left]
  rw [show x₀ + z - x₀ = z by abel]
  ring

/-- `|y'|² ≥ |y|²/2 - ...`: `g(y) ≥ |y|²/4 - t²` if `|⟪y, e⟫| ≤ t + |y|/2`. -/
theorem faceQuad_ge {e y : E} {t : ℝ} (h : |⟪y, e⟫_ℝ| ≤ t + ‖y‖ / 2) :
    ‖y‖ ^ 2 / 4 - t ^ 2 ≤ faceQuad e y := by
  rw [faceQuad_def]
  have h1 : ⟪y, e⟫_ℝ ^ 2 ≤ (t + ‖y‖ / 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith [sq_nonneg (t - ‖y‖ / 2)]

/-- `0 ≤ g`. -/
theorem faceQuad_nonneg {e : E} (he : ‖e‖ = 1) (y : E) : 0 ≤ faceQuad e y := by
  rw [faceQuad_def]
  have h := abs_real_inner_le_norm y e
  rw [he, mul_one] at h
  have : ⟪y, e⟫_ℝ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  linarith

/-- `g(y) ≤ |y|²/2`. -/
theorem faceQuad_le (e y : E) : faceQuad e y ≤ ‖y‖ ^ 2 / 2 := by
  rw [faceQuad_def]; nlinarith [sq_nonneg ⟪y, e⟫_ℝ]

namespace HalfDomainSetting

variable {δ k : ℝ} {e : EuclideanSpace ℝ (Fin n)} {Ω V : Set (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → ℝ}

theorem nontrivial (h : HalfDomainSetting δ k e Ω V u) : Nontrivial E :=
  ⟨⟨e, 0, fun h0 => by have := h.norm_e; rw [h0, norm_zero] at this; exact zero_ne_one this⟩⟩

theorem isBounded (h : HalfDomainSetting δ k e Ω V u) : Bornology.IsBounded Ω :=
  (isBounded_ball (x := (0 : E)) (r := 1 / k)).subset fun x hx => by
    rw [mem_ball, dist_zero_right]; exact h.norm_lt x hx

theorem norm_le_of_mem_closure (h : HalfDomainSetting δ k e Ω V u) {x : E}
    (hx : x ∈ closure Ω) : ‖x‖ ≤ 1 / k := by
  have hc : closure Ω ⊆ closedBall 0 (1 / k) :=
    closure_minimal (fun y hy => by
      rw [mem_closedBall, dist_zero_right]; exact (h.norm_lt y hy).le) isClosed_closedBall
  have := hc hx
  rwa [mem_closedBall, dist_zero_right] at this

theorem rhoDelta_nonpos_of_mem_closure (h : HalfDomainSetting δ k e Ω V u) {x : E}
    (hx : x ∈ closure Ω) : rhoDelta δ e x ≤ 0 := by
  have hc : closure Ω ⊆ {y | rhoDelta δ e y ≤ 0} :=
    closure_minimal (fun y hy => (h.rhoDelta_neg y hy).le)
      (isClosed_le (continuous_rhoDelta δ e) continuous_const)
  exact hc hx

/-- Boundary points in `B_k` lie on the face. -/
theorem rhoDelta_eq_zero_of_frontier (h : HalfDomainSetting δ k e Ω V u) {x : E}
    (hx : x ∈ frontier Ω) (hxk : ‖x‖ < k) : rhoDelta δ e x = 0 := by
  refine le_antisymm (h.rhoDelta_nonpos_of_mem_closure (frontier_subset_closure hx)) ?_
  by_contra hneg
  push Not at hneg
  have hmem := h.mem_of_lt x hxk hneg
  rw [h.isOpen.frontier_eq] at hx
  exact hx.2 hmem

/-- Face points in `B_k` are boundary points: `x + s ν` lies in `Ω` for small `s > 0`. -/
theorem mem_frontier_of_rhoDelta_eq_zero (h : HalfDomainSetting δ k e Ω V u) {x : E}
    (hxk : ‖x‖ < k) (hx0 : rhoDelta δ e x = 0) : x ∈ frontier Ω := by
  rw [h.isOpen.frontier_eq]
  refine ⟨?_, fun hx => by have := h.rhoDelta_neg x hx; linarith⟩
  set ν := faceNormal δ e x with hν
  have hν1 : ‖ν‖ = 1 := norm_faceNormal h.norm_e hx0
  have hδ := h.delta_nonneg
  have hmem : ∀ s : ℝ, 0 < s → s < k - ‖x‖ → s * δ < 1 → x + s • ν ∈ Ω := by
    intro s hs hsk hsδ
    refine h.mem_of_lt _ ?_ ?_
    · calc ‖x + s • ν‖ ≤ ‖x‖ + ‖s • ν‖ := norm_add_le _ _
        _ = ‖x‖ + s := by rw [norm_smul, hν1, Real.norm_eq_abs, abs_of_pos hs, mul_one]
        _ < k := by linarith
    · have hid := inner_faceNormal_eq δ e x (x + s • ν)
      rw [show x + s • ν - x = s • ν by abel, real_inner_smul_left, ← hν,
        real_inner_self_eq_norm_sq, hν1, norm_smul, hν1, hx0, Real.norm_eq_abs, abs_of_pos hs]
        at hid
      nlinarith
  have hT : Tendsto (fun s : ℝ => x + s • ν) (𝓝[>] 0) (𝓝 x) := by
    have hc : Continuous fun s : ℝ => x + s • ν := by fun_prop
    have := hc.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hk : 0 < k - ‖x‖ := by linarith
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), x + s • ν ∈ Ω := by
    have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < k - ‖x‖ :=
      (eventually_lt_nhds hk).filter_mono nhdsWithin_le_nhds
    have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s * δ < 1 := by
      have : Tendsto (fun s : ℝ => s * δ) (𝓝 0) (𝓝 0) := by
        have hc : Continuous fun s : ℝ => s * δ := by fun_prop
        simpa using hc.tendsto (0 : ℝ)
      exact (this.eventually (eventually_lt_nhds one_pos)).filter_mono nhdsWithin_le_nhds
    filter_upwards [h1, h2, self_mem_nhdsWithin] with s hs1 hs2 hs3
    exact hmem s hs3 hs1 hs2
  exact mem_closure_of_tendsto hT hev

/-- `u = g` on `∂Ω ∩ B_k`. -/
theorem face_of_lt (h : HalfDomainSetting δ k e Ω V u) {x : E} (hx : x ∈ frontier Ω)
    (hxk : ‖x‖ < k) : u x = faceQuad e x :=
  h.face x hx (h.rhoDelta_eq_zero_of_frontier hx hxk) (hxk.trans_le h.k_le_one)

theorem continuousOn (h : HalfDomainSetting δ k e Ω V u) : ContinuousOn u (closure Ω) :=
  h.contDiffOn.continuousOn.mono h.closure_subset

theorem contDiffAt (h : HalfDomainSetting δ k e Ω V u) {x : E} (hx : x ∈ closure Ω) :
    ContDiffAt ℝ 4 u x :=
  h.contDiffOn.contDiffAt (h.isOpen_V.mem_nhds (h.closure_subset hx))

theorem convexOn_Ω (h : HalfDomainSetting δ k e Ω V u) : ConvexOn ℝ Ω u :=
  h.convexOn.subset subset_closure h.convex

/-- **Maximum principle**: `u ≤ 2` on `Ω̄`. -/
theorem le_two (h : HalfDomainSetting δ k e Ω V u) {x : E} (hx : x ∈ closure Ω) : u x ≤ 2 := by
  have := h.nontrivial
  have key := MongeAmpere.convexOn_nonpos_of_frontier_nonpos (w := u - fun _ => (2 : ℝ))
    h.isBounded.isCompact_closure (h.convexOn.sub (concaveOn_const _ h.convex.closure))
    (fun y hy => by
      have := h.upper y (frontier_closure_subset hy)
      change u y - 2 ≤ 0; linarith) x hx
  have : u x - 2 ≤ 0 := key
  linarith

end HalfDomainSetting

end MongeAmpere.HalfDomainPogorelov

end
