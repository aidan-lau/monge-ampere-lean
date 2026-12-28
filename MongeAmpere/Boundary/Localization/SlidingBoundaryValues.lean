/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.Sliding
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Boundary values of `D⁰_μ` under a sliding (Savin p. 19, the boundary data `ϕ_h`)

In the proof of Lemma 5.4 (Savin, JAMS 2013, p. 19) the boundary values `ϕ_w` of the rescaling
`w(x) = h⁻¹ u(h^{1/2} T_h⁻¹ x)` are bounded below by `δ(|x|² + x_n)` on `∂Ω_w`. On `∂Ω_w ∩ ∂Ω` this
needs a bound of the boundary value `ϕ*` of `u` (Definition 2.5: the convex envelope of the data)
from below by `|T_h x|²`, uniformly in `h`. We prove it in three steps.

1. `IsClassD.u_smul_le`: `u(θx) ≤ θ u(x)`, since `ϕ*(0) ≤ φ(0) = 0`.
2. `IsClassD.sliding_bound`: if `T_h S_h ⊆ B_{C₀ h^{1/2}}` then `‖T_h‖ ≤ 8C₀/(μ h^{1/2})`, by
   testing on `θ B_μ(x₀) ⊆ S_h` with `θ = h/2`.
3. `IsClassD.envelope`: the closed convex set
   `{(x, t) : t ≥ 0, |T x| ≤ (t/μ³)^{1/2} + ‖T‖ μ⁻¹ t}` contains the data graph, because `T`
   fixes `G ⊆ {z = 0, x_n = 0}`, `φ ≥ μ³|x|²` on `G` and `φ = 1 ≥ μ|x|` off `G`. So it contains
   the envelope, and `ϕ*(x) ≥ |T_h x|²/A²` with `A = (1 + 16C₀)/μ²` when `ϕ*(x) ≤ h`
   (`IsClassD.envelope_sq`).

This replaces the Carathéodory decomposition of the sketch: one convex superlevel set does the
work of the decomposition together with Jensen's inequality.
-/

public section

open Set Filter Topology Metric MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace

namespace MongeAmpere.LocalizationClass

open MongeAmpere.BoundaryViscosity

variable {m : ℕ} {μ σ lam Lam : ℝ} {a : Fin m → EReal} {Ω : Set (Ep m)} {u : Ep m → ℝ}
  {φ : Ep m → EReal} {G : Set (Ep m)}

/-! ### Linear-algebra facts about slidings -/

namespace IsSliding

variable {ℓ : Ep m →L[ℝ] Ep m}

theorem neg (hℓ : IsSliding a ℓ) : IsSliding a (-ℓ) := by
  refine ⟨fun x => ?_, fun x hx => by simp [hℓ.2 x hx]⟩
  obtain ⟨h1, h2⟩ := hℓ.1 x
  refine ⟨by simp only [xn] at h1 ⊢; simp [h1], fun j hj => ?_⟩
  simp [h2 j hj]

theorem add_apply_of_isY (hℓ : IsSliding a ℓ) {g : Ep m} (hg : IsY a g) : g + ℓ g = g := by
  rw [hℓ.2 g hg, add_zero]

theorem map_smul' (c : ℝ) (v : Ep m) : c • v + ℓ (c • v) = c • (v + ℓ v) := by
  rw [map_smul, smul_add]

theorem map_sub' (v w : Ep m) : (v - w) + ℓ (v - w) = (v + ℓ v) - (w + ℓ w) := by
  rw [map_sub]; abel

theorem map_combo (α β : ℝ) (v w : Ep m) :
    (α • v + β • w) + ℓ (α • v + β • w) = α • (v + ℓ v) + β • (w + ℓ w) := by
  rw [map_add, map_smul, map_smul, smul_add, smul_add]; abel

/-- The inverse sliding `T⁻¹ = id - ℓ` also has determinant one. -/
theorem det_symm (hℓ : IsSliding a ℓ) :
    ((hℓ.equiv.symm : Ep m ≃L[ℝ] Ep m) : Ep m →L[ℝ] Ep m).det = 1 := by
  rw [ContinuousLinearEquiv.det_coe_symm, hℓ.det_equiv, inv_one]

end IsSliding

/-! ### The class `D⁰` -/

namespace IsClassD

/-- Points of `G` are `y`-vectors. -/
theorem isY_of_mem_G (hD : IsClassD μ 0 lam Lam a Ω u φ G) {g : Ep m} (hg : g ∈ G) : IsY a g :=
  ⟨hD.xn_eq_zero_of_mem_G hg, (hD.G_outer g hg).1⟩

theorem zero_mem_G (hD : IsClassD μ 0 lam Lam a Ω u φ G) : (0 : Ep m) ∈ G := by
  obtain ⟨g, hg, hg0⟩ := hD.G_inner 0 (fun _ _ => rfl) (by
    have : finSq a (0 : Ep m) = 0 := by simp [finSq]
    rw [this, mul_zero]; exact zero_le_one)
  have hY := hD.isY_of_mem_G hg
  have : g = 0 := by
    ext i
    induction i using Fin.lastCases with
    | last => exact hY.1
    | cast j => simpa using hg0 j
  rwa [this] at hg

theorem data_zero_le (hD : IsClassD μ 0 lam Lam a Ω u φ G) : φ 0 ≤ 0 := by
  have := hD.data_upper 0 hD.zero_mem_G
  have h0 : finSq a (0 : Ep m) = 0 := by simp [finSq]
  rw [h0, mul_zero, min_eq_right zero_le_one] at this
  exact_mod_cast this

theorem bdryValue_zero_le (hD : IsClassD μ 0 lam Lam a Ω u φ G) : bdryValue Ω u 0 ≤ 0 := by
  have hmem : ((0 : Ep m), (0 : ℝ)) ∈ dataGraph Ω φ := ⟨hD.zero_mem, by
    simpa using hD.data_zero_le⟩
  have h1 : ((0 : Ep m), (0 : ℝ)) ∈ envelopeGraph Ω φ :=
    ⟨subset_closedConvexHull hmem, hD.zero_mem, mem_univ _⟩
  rw [← hD.bdry] at h1
  exact_mod_cast (mem_bdryGraph_iff.1 h1).2

theorem bdryValue_nonneg (hD : IsClassD μ σ lam Lam a Ω u φ G) (z : Ep m) :
    0 ≤ bdryValue Ω u z := by
  have := coe_le_bdryValue_of_le (D := Ω) (u := u) (ℓ := fun _ => 0) continuous_const
    (fun x hx => hD.nonneg x hx) z
  exact_mod_cast this

/-- **Step 1.** `u(θx) ≤ θ u(x)` for `x ∈ Ω`, `θ ∈ (0, 1]`, because `ϕ*(0) ≤ 0`. -/
theorem u_smul_le (hD : IsClassD μ 0 lam Lam a Ω u φ G) {x : Ep m} (hx : x ∈ Ω) {θ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) : θ • x ∈ Ω ∧ u (θ • x) ≤ θ * u x := by
  have hint : θ • x ∈ Ω := by
    have := hD.convex.combo_closure_interior_mem_interior (frontier_subset_closure hD.zero_mem)
      (by rwa [hD.isOpen.interior_eq]) (sub_nonneg.2 hθ1) hθ (by ring)
    rwa [hD.isOpen.interior_eq, smul_zero, zero_add] at this
  refine ⟨hint, ?_⟩
  have hcl : ((0 : Ep m), (0 : ℝ)) ∈ closure (upperGraph Ω u) :=
    mem_closure_upperGraph_iff.2 (by exact_mod_cast hD.bdryValue_zero_le)
  have hne : (𝓝[upperGraph Ω u] ((0 : Ep m), (0 : ℝ))).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hc : ContinuousAt u (θ • x) :=
    (hD.convexOn.continuousOn hD.isOpen).continuousAt (hD.isOpen.mem_nhds hint)
  have hcont1 : Continuous (fun p : Ep m × ℝ => (1 - θ) • p.1 + θ • x) := by fun_prop
  have hcont2 : Continuous (fun p : Ep m × ℝ => (1 - θ) * p.2 + θ * u x) := by fun_prop
  have hmap : Tendsto (fun p : Ep m × ℝ => (1 - θ) • p.1 + θ • x)
      (𝓝[upperGraph Ω u] ((0 : Ep m), (0 : ℝ))) (𝓝 (θ • x)) := by
    have := hcont1.tendsto ((0 : Ep m), (0 : ℝ))
    simp only [smul_zero, zero_add] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun p : Ep m × ℝ => u ((1 - θ) • p.1 + θ • x))
      (𝓝[upperGraph Ω u] ((0 : Ep m), (0 : ℝ))) (𝓝 (u (θ • x))) :=
    hc.tendsto.comp hmap
  have h2 : Tendsto (fun p : Ep m × ℝ => (1 - θ) * p.2 + θ * u x)
      (𝓝[upperGraph Ω u] ((0 : Ep m), (0 : ℝ))) (𝓝 (θ * u x)) := by
    have := hcont2.tendsto ((0 : Ep m), (0 : ℝ))
    simp only [mul_zero, zero_add] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto h1 h2 (eventually_nhdsWithin_of_forall fun p hp => ?_)
  exact (hD.convexOn.2 hp.1 hx (sub_nonneg.2 hθ1) hθ.le (by ring)).trans
    (by
      have := mul_le_mul_of_nonneg_left hp.2 (sub_nonneg.2 hθ1)
      simp only [smul_eq_mul]
      linarith)

/-- **Step 2.** If `T S_h ⊆ B_{C₀ h^{1/2}}` for the sliding `T = id + ℓ`, then
`‖T‖ ≤ 8 C₀ / (μ h^{1/2})`. -/
theorem sliding_bound (hD : IsClassD μ 0 lam Lam a Ω u φ G) {ℓ : Ep m →L[ℝ] Ep m} {h C₀ : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hC₀ : 0 ≤ C₀)
    (hT : ∀ x ∈ sect Ω u h, ‖x + ℓ x‖ ≤ C₀ * Real.sqrt h) (v : Ep m) :
    ‖v + ℓ v‖ ≤ 8 * C₀ / (μ * Real.sqrt h) * ‖v‖ := by
  have hμ := hD.μ_pos
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  obtain ⟨x₀, hx₀⟩ := hD.ball_sub
  -- `‖T e‖ ≤ 2 C₀ / h^{1/2}` on the interior ball
  have hball : ∀ e ∈ ball x₀ μ, ‖e + ℓ e‖ ≤ 2 * C₀ / Real.sqrt h := by
    intro e he
    have heΩ := hx₀ he
    obtain ⟨hmem, hle⟩ := hD.u_smul_le heΩ (θ := h / 2) (by positivity) (by linarith)
    have hlt : u ((h / 2) • e) < h := by
      have := hD.le_one e heΩ
      nlinarith
    have := hT _ ⟨hmem, hlt⟩
    rw [IsSliding.map_smul', norm_smul, Real.norm_of_nonneg (by positivity)] at this
    rw [le_div_iff₀ hsh]
    have hsq : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh.le
    nlinarith [norm_nonneg (e + ℓ e)]
  by_cases hv : v = 0
  · subst hv; simp
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  set v' : Ep m := (μ / (2 * ‖v‖)) • v with hv'
  have hnv' : ‖v'‖ = μ / 2 := by
    rw [hv', norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  have h1 : x₀ + v' ∈ ball x₀ μ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hnv']; linarith
  have h2 : x₀ ∈ ball x₀ μ := mem_ball_self hμ
  have hTv' : ‖v' + ℓ v'‖ ≤ 4 * C₀ / Real.sqrt h := by
    have : v' + ℓ v' = ((x₀ + v') + ℓ (x₀ + v')) - (x₀ + ℓ x₀) := by
      rw [map_add]; abel
    rw [this]
    calc _ ≤ ‖(x₀ + v') + ℓ (x₀ + v')‖ + ‖x₀ + ℓ x₀‖ := norm_sub_le _ _
      _ ≤ 2 * C₀ / Real.sqrt h + 2 * C₀ / Real.sqrt h := add_le_add (hball _ h1) (hball _ h2)
      _ = 4 * C₀ / Real.sqrt h := by ring
  have hvv : v = (2 * ‖v‖ / μ) • v' := by
    rw [hv', smul_smul]
    field_simp
    simp
  have hTv : v + ℓ v = (2 * ‖v‖ / μ) • (v' + ℓ v') := by
    rw [← IsSliding.map_smul', ← hvv]
  rw [hTv, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc 2 * ‖v‖ / μ * ‖v' + ℓ v'‖ ≤ 2 * ‖v‖ / μ * (4 * C₀ / Real.sqrt h) := by gcongr
    _ = 8 * C₀ / (μ * Real.sqrt h) * ‖v‖ := by field_simp; ring

/-- `μ²|g|² ≤ Σ aᵢ² gᵢ²` for `y`-vectors `g` (all weights are `≥ μ`). -/
theorem sq_norm_le_finSq (hD : IsClassD μ σ lam Lam a Ω u φ G) {g : Ep m} (hg : IsY a g) :
    μ ^ 2 * ‖g‖ ^ 2 ≤ finSq a g := by
  have hμ := hD.μ_pos
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, finSq]
  have hlast : ‖g (Fin.last m)‖ ^ 2 = 0 := by
    have : g (Fin.last m) = 0 := hg.1
    rw [this]; simp
  rw [hlast, add_zero, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : a j = ⊤
  · simp [hj, hg.2 j hj]
  · simp only [hj, ite_false, Real.norm_eq_abs, sq_abs]
    have hμa := hD.a_ge j
    have hr : μ ≤ (a j).toReal := by
      simpa using EReal.toReal_le_toReal hμa (EReal.coe_ne_bot μ) hj
    have : μ ^ 2 ≤ (a j).toReal ^ 2 := pow_le_pow_left₀ hμ.le hr 2
    nlinarith [sq_nonneg (g (Fin.castSucc j))]

/-- The convex minorant `μ³/2 (|x|² + x_n)` of the data of `D⁰_μ(a)` lies below the boundary
values. -/
theorem data_minorant' (hD : IsClassD μ 0 lam Lam a Ω u φ G) {z : Ep m}
    (hz : z ∈ frontier Ω) : ((μ ^ 3 / 2 * (‖z‖ ^ 2 + xn z) : ℝ) : EReal) ≤ bdryValue Ω u z := by
  have hμ := hD.μ_pos
  have hμ1 := hD.μ_le_one
  have hval : ∀ y, quadB (2 * (μ ^ 3 / 2)) 0 0 ((μ ^ 3 / 2) • en m) 0 y =
      μ ^ 3 / 2 * (‖y‖ ^ 2 + xn y) := by
    intro y
    rw [quadB_apply, real_inner_smul_left, inner_en]
    simp; ring
  rw [← hval]
  refine coe_le_bdryValue_of_le_data (convexOn_quadB (by positivity) le_rfl _ _ _)
    (continuous_quadB _ _ _ _ _) hD.bdry (fun y hy => ?_) hz
  rw [hval]
  by_cases hyG : y ∈ G
  · have hY := hD.isY_of_mem_G hyG
    have h2 := mul_le_mul_of_nonneg_left (hD.sq_norm_le_finSq hY) hμ.le
    have : μ ^ 3 / 2 * (‖y‖ ^ 2 + xn y) ≤ μ * finSq a y := by
      rw [hY.1]; nlinarith [sq_nonneg ‖y‖, pow_pos hμ 3]
    exact (EReal.coe_le_coe_iff.2 this).trans (hD.data_lower y hyG)
  · rw [hD.data_off y hy hyG]
    have hcl := frontier_subset_closure hy
    have hy1 := hD.norm_le_of_mem_closure hcl
    have hxn0 := hD.xn_nonneg_closure hcl
    have hxn1 : xn y ≤ μ⁻¹ := (le_abs_self _).trans ((abs_xn_le_norm y).trans hy1)
    have hny : ‖y‖ ^ 2 ≤ μ⁻¹ ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy1 2
    have : μ ^ 3 / 2 * (‖y‖ ^ 2 + xn y) ≤ 1 := by
      calc μ ^ 3 / 2 * (‖y‖ ^ 2 + xn y) ≤ μ ^ 3 / 2 * (μ⁻¹ ^ 2 + μ⁻¹) := by gcongr
        _ = μ / 2 + μ ^ 2 / 2 := by field_simp
        _ ≤ 1 := by nlinarith
    exact_mod_cast this

/-- **Step 3** (the envelope lemma). If `T = id + ℓ` is a sliding with `‖T v‖ ≤ L‖v‖`, then
every `t > ϕ*(z)`, `z ∈ ∂Ω`, satisfies `|T z| ≤ (t/μ³)^{1/2} + L μ⁻¹ t`. -/
theorem envelope (hD : IsClassD μ 0 lam Lam a Ω u φ G) {ℓ : Ep m →L[ℝ] Ep m}
    (hℓ : IsSliding a ℓ) {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ v, ‖v + ℓ v‖ ≤ L * ‖v‖)
    {z : Ep m} (hz : z ∈ frontier Ω) {t : ℝ} (ht : bdryValue Ω u z < t) :
    ‖z + ℓ z‖ ≤ Real.sqrt (t / μ ^ 3) + L * μ⁻¹ * t := by
  have hμ := hD.μ_pos
  let S : Set (Ep m × ℝ) :=
    {p | 0 ≤ p.2 ∧ ‖p.1 + ℓ p.1‖ ≤ Real.sqrt (p.2 / μ ^ 3) + L * μ⁻¹ * p.2}
  have hSc : Convex ℝ S := by
    rintro ⟨x₁, t₁⟩ ⟨h₁, k₁⟩ ⟨x₂, t₂⟩ ⟨h₂, k₂⟩ α β hα hβ hαβ
    simp only [S, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at h₁ k₁ h₂ k₂ ⊢
    refine ⟨by positivity, ?_⟩
    rw [IsSliding.map_combo]
    have hsq := Real.strictConcaveOn_sqrt.concaveOn.2 (x := t₁ / μ ^ 3) (y := t₂ / μ ^ 3)
      (mem_Ici.2 (by positivity)) (mem_Ici.2 (by positivity)) hα hβ hαβ
    simp only [smul_eq_mul] at hsq
    have he : α * (t₁ / μ ^ 3) + β * (t₂ / μ ^ 3) = (α * t₁ + β * t₂) / μ ^ 3 := by ring
    rw [he] at hsq
    have hn : ‖α • (x₁ + ℓ x₁) + β • (x₂ + ℓ x₂)‖ ≤ α * ‖x₁ + ℓ x₁‖ + β * ‖x₂ + ℓ x₂‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
    have h1 := mul_le_mul_of_nonneg_left k₁ hα
    have h2 := mul_le_mul_of_nonneg_left k₂ hβ
    nlinarith
  have hScl : IsClosed S := by
    refine (isClosed_le (continuous_const : Continuous fun _ : Ep m × ℝ => (0 : ℝ))
      continuous_snd).inter (isClosed_le (f := fun p : Ep m × ℝ => ‖p.1 + ℓ p.1‖)
      (g := fun p : Ep m × ℝ => Real.sqrt (p.2 / μ ^ 3) + L * μ⁻¹ * p.2) ?_ ?_)
    · exact (continuous_fst.add (ℓ.continuous.comp continuous_fst)).norm
    · exact ((continuous_snd.div_const _).sqrt).add (continuous_const.mul continuous_snd)
  have hsub : dataGraph Ω φ ⊆ S := by
    rintro ⟨g, r⟩ ⟨hg, hr⟩
    simp only at hg hr
    by_cases hgG : g ∈ G
    · have hY := hD.isY_of_mem_G hgG
      have h1' : μ * finSq a g ≤ r := EReal.coe_le_coe_iff.1 ((hD.data_lower g hgG).trans hr)
      have h2 := mul_le_mul_of_nonneg_left (hD.sq_norm_le_finSq hY) hμ.le
      have hr0 : μ ^ 3 * ‖g‖ ^ 2 ≤ r := by nlinarith
      have hr0' : 0 ≤ r := le_trans (by positivity) hr0
      refine ⟨hr0', ?_⟩
      simp only
      rw [hℓ.add_apply_of_isY hY]
      have hg' : ‖g‖ ≤ Real.sqrt (r / μ ^ 3) :=
        Real.le_sqrt_of_sq_le (by rw [le_div_iff₀ (by positivity)]; linarith)
      have : 0 ≤ L * μ⁻¹ * r := by positivity
      linarith
    · have h1 : (1 : EReal) ≤ r := hD.data_off g hg hgG ▸ hr
      have h1' : 1 ≤ r := by exact_mod_cast h1
      refine ⟨by linarith, ?_⟩
      simp only
      have hg1 := hD.norm_le_of_mem_closure (frontier_subset_closure hg)
      have hLμ : 0 ≤ L * μ⁻¹ := by positivity
      calc ‖g + ℓ g‖ ≤ L * ‖g‖ := hL g
        _ ≤ L * μ⁻¹ := by gcongr
        _ ≤ L * μ⁻¹ * r := by nlinarith
        _ ≤ _ := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hmem : (z, t) ∈ bdryGraph Ω u := mem_bdryGraph_iff.2 ⟨hz, ht.le⟩
  rw [hD.bdry] at hmem
  exact (closedConvexHull_min hsub hSc hScl hmem.1).2

/-- **The envelope lemma** in the form used for Lemma 5.4: if `T_h S_h ⊆ B_{C₀ h^{1/2}}` and
`ϕ*(z) ≤ h` at `z ∈ ∂Ω`, then `ϕ*(z) ≥ |T_h z|² / A²` with `A = (1 + 16 C₀)/μ²`, independent
of `h`. -/
theorem envelope_sq (hD : IsClassD μ 0 lam Lam a Ω u φ G) {ℓ : Ep m →L[ℝ] Ep m}
    (hℓ : IsSliding a ℓ) {h C₀ : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hC₀ : 0 ≤ C₀)
    (hT : ∀ x ∈ sect Ω u h, ‖x + ℓ x‖ ≤ C₀ * Real.sqrt h) {z : Ep m} (hz : z ∈ frontier Ω)
    (hzh : bdryValue Ω u z ≤ h) :
    ((‖z + ℓ z‖ ^ 2 / ((1 + 16 * C₀) / μ ^ 2) ^ 2 : ℝ) : EReal) ≤ bdryValue Ω u z := by
  have hμ := hD.μ_pos
  have hμ1 := hD.μ_le_one
  set A : ℝ := (1 + 16 * C₀) / μ ^ 2 with hAdef
  have hA : 0 < A := by positivity
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  have hbound : ∀ t : ℝ, bdryValue Ω u z < t → t ≤ 2 * h → ‖z + ℓ z‖ ≤ A * Real.sqrt t := by
    intro t ht ht2
    have ht0 : 0 ≤ t := by
      have := (hD.bdryValue_nonneg z).trans ht.le
      exact_mod_cast this
    have he := hD.envelope hℓ (L := 8 * C₀ / (μ * Real.sqrt h)) (by positivity)
      (hD.sliding_bound hh hh1 hC₀ hT) hz ht
    have hst := Real.sqrt_nonneg t
    have hstt : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0
    have hshh : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh.le
    have h1 : Real.sqrt (t / μ ^ 3) ≤ Real.sqrt t / μ ^ 2 := by
      rw [Real.sqrt_le_left (by positivity), div_pow, Real.sq_sqrt ht0]
      have hμ43 : (μ ^ 2) ^ 2 ≤ μ ^ 3 := by
        rw [← pow_mul]; exact pow_le_pow_of_le_one hμ.le hμ1 (by norm_num)
      exact div_le_div_of_nonneg_left ht0 (by positivity) hμ43
    have h2 : Real.sqrt t ≤ 2 * Real.sqrt h := by
      by_contra hc
      push Not at hc
      nlinarith
    have h3 : 8 * C₀ / (μ * Real.sqrt h) * μ⁻¹ * t ≤ 16 * C₀ / μ ^ 2 * Real.sqrt t := by
      have : 8 * C₀ / (μ * Real.sqrt h) * μ⁻¹ * t =
          8 * C₀ / μ ^ 2 * Real.sqrt t * (Real.sqrt t / Real.sqrt h) := by
        field_simp
        rw [Real.sq_sqrt ht0]
      rw [this]
      have h4 : Real.sqrt t / Real.sqrt h ≤ 2 := by rw [div_le_iff₀ hsh]; linarith
      have h5 : 0 ≤ 8 * C₀ / μ ^ 2 * Real.sqrt t := by positivity
      have h6 := mul_le_mul_of_nonneg_left h4 h5
      have h7 : 16 * C₀ / μ ^ 2 * Real.sqrt t = 8 * C₀ / μ ^ 2 * Real.sqrt t * 2 := by ring
      linarith
    calc ‖z + ℓ z‖ ≤ Real.sqrt (t / μ ^ 3) + 8 * C₀ / (μ * Real.sqrt h) * μ⁻¹ * t := he
      _ ≤ Real.sqrt t / μ ^ 2 + 16 * C₀ / μ ^ 2 * Real.sqrt t := add_le_add h1 h3
      _ = A * Real.sqrt t := by rw [hAdef]; ring
  by_contra hlt
  push Not at hlt
  have hlt' : bdryValue Ω u z < ((min (‖z + ℓ z‖ ^ 2 / A ^ 2) (2 * h) : ℝ) : EReal) := by
    rw [EReal.coe_strictMono.monotone.map_min]
    refine lt_min hlt (hzh.trans_lt ?_)
    exact_mod_cast (by linarith : h < 2 * h)
  obtain ⟨t, ht1, ht2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt'
  have ht2' : t < min (‖z + ℓ z‖ ^ 2 / A ^ 2) (2 * h) := by exact_mod_cast ht2
  have hb := hbound t ht1 (le_of_lt (ht2'.trans_le (min_le_right _ _)))
  have ht0 : 0 ≤ t := by
    have := (hD.bdryValue_nonneg z).trans ht1.le
    exact_mod_cast this
  have hsq : ‖z + ℓ z‖ ^ 2 ≤ A ^ 2 * t := by
    have := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rwa [mul_pow, Real.sq_sqrt ht0] at this
  have := ht2'.trans_le (min_le_left _ _)
  rw [lt_div_iff₀ (by positivity)] at this
  linarith

end IsClassD

end MongeAmpere.LocalizationClass

end
