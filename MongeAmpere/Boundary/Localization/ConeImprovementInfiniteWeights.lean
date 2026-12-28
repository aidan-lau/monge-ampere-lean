/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.QuadraticBarriers
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Savin, Lemma 5.4 for `k = 0` and Lemma 5.5

Source: O. Savin, JAMS 2013 (arXiv 1101.5436), §5, p. 18–20.

For `k = 0` the slidings `T_h` along the (empty) `y` direction are the identity, so the
hypothesis of Lemma 5.4 is `S_h ⊆ B_{C₀ h^{1/2}}`.

## Proof (Savin p. 18–20), in original coordinates

* `exists_improved_cone`: from `u ≥ p(|x'| - q x_n)` on `S_{h₀}` get `u ≥ p'(|x'| - (q - η) x_n)` on
  a smaller section, with `η > 0` depending only on the data and `q₀ ≥ q`. Savin's rescaled barrier
  `v = δ|x|² + Λδ^{1-n}(z₁ - q x_n)² + N(z₁ - q x_n) + δ x_n` is used in the original coordinates,
  `V(x) = h v(h^{-1/2} x)`, on the domain `S_h`.
* Deviation (boundary values on `∂S_h`, Savin p. 19 "see Section 2"): Savin uses that the
  boundary values `φ_h` of `u` on `∂S_h` equal `h` off `G_h`. On `∂S_h ∩ ∂Ω` we only use what
  Definition 2.5 gives: `u|_{∂Ω} = φ* ≥ c(|x|² + x_n)` (a convex minorant of the data, `c = μ²/2`,
  `coe_le_bdryValue_of_le_data`) and `u ≥ p(|x'| - q x_n)` (by continuity). This suffices for
  `k = 0` (`barrier_arith`). The barrier is checked against `max(c(|x|² + x_n), p(|x'| - q x_n))`
  instead of Savin's `φ_h = h`.
* `cone_of_iterate`: finitely many steps give `u ≥ ε(|x'| + x_n)` on some `S_{h*}`.
* `false_of_cone_of_sect_subset_ball`: then `S_h ⊆ B_{C₀√h} ∩ {x_n ≤ h/ε}` has volume
  `≤ (2C₀)^{n-1} h^{(n+1)/2}/ε`, contradicting `|S_h| ≥ μ h^{n/2}` (5.3) for small `h`.
* `false_of_forall_width_le`: `u ≥ δ|x'| - N x_n` (`lower_cone`) and `b(h) ≤ M` give
  `S_h ⊆ B_{C√h}`; Lemma 5.4 (`k = 0`) gives the contradiction.
-/

public section

open Set Filter Topology Metric MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace

namespace MongeAmpere.LocalizationClass

open MongeAmpere.BoundaryViscosity

variable {m : ℕ}

/-! ### The arithmetic of the barrier -/

/-- The two barrier inequalities of Savin p. 19–20, for `V = δ|z|² + K t² + N s t + δ s z_n`,
`|z| ≤ C₀ s`, `|t| ≤ T s`, `N = K T`, `4 N s ≤ p`, `δ ≤ c/2`, `2δ(C₀² + C₀) ≤ 1`: if `t ≤ L`
then `V ≤ max(c(|z|² + z_n), p L)`, and `V ≤ s²` when moreover `p L ≤ s²`. -/
theorem barrier_arith {δ K N s p c C₀ T nz zn t L : ℝ} (hδ : 0 < δ) (hK : 0 < K) (hs : 0 < s)
    (hs1 : s ≤ 1) (hp : 0 < p) (hN : N = K * T) (hNs : 4 * N * s ≤ p)
    (hδc : 2 * δ ≤ c) (hδC : 2 * δ * (C₀ ^ 2 + C₀) ≤ 1) (hnz0 : 0 ≤ nz) (hnz : nz ≤ C₀ * s)
    (hzn0 : 0 ≤ zn) (hzn : zn ≤ nz) (ht : |t| ≤ T * s) (htL : t ≤ L) :
    δ * nz ^ 2 + K * t ^ 2 + N * s * t + δ * s * zn ≤ max (c * (nz ^ 2 + zn)) (p * L) ∧
      (p * L ≤ s ^ 2 → δ * nz ^ 2 + K * t ^ 2 + N * s * t + δ * s * zn ≤ s ^ 2) := by
  have hT : 0 ≤ T := by
    by_contra hT
    push Not at hT
    nlinarith [abs_nonneg t, mul_neg_of_neg_of_pos hT hs]
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have htT : -(T * s) ≤ t ∧ t ≤ T * s := abs_le.1 ht
  -- the quadratic part in `t`
  have hquad : K * t ^ 2 + N * s * t ≤ 2 * N * s * max t 0 := by
    rcases le_total t 0 with h0 | h0
    · rw [max_eq_right h0]
      have : K * t + N * s ≥ 0 := by rw [hN]; nlinarith
      nlinarith
    · rw [max_eq_left h0]
      have : K * t ≤ N * s := by rw [hN]; nlinarith
      nlinarith
  have hsz : δ * s * zn ≤ δ * zn := by
    have := mul_le_mul_of_nonneg_left hs1 (mul_nonneg hδ.le hzn0); nlinarith
  have hsmall : δ * nz ^ 2 + δ * s * zn ≤ s ^ 2 / 2 := by
    have h1 : nz ^ 2 ≤ C₀ ^ 2 * s ^ 2 := by nlinarith
    have h2 : zn ≤ C₀ * s := hzn.trans hnz
    have h3 : δ * s * zn ≤ δ * C₀ * s ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hδ.le hs.le)]
    have h4 : δ * nz ^ 2 ≤ δ * (C₀ ^ 2 * s ^ 2) := mul_le_mul_of_nonneg_left h1 hδ.le
    have h5 : 2 * δ * (C₀ ^ 2 + C₀) * s ^ 2 ≤ s ^ 2 :=
      by nlinarith [mul_le_mul_of_nonneg_right hδC (sq_nonneg s)]
    nlinarith
  have hcpos : 2 * δ * (nz ^ 2 + zn) ≤ c * (nz ^ 2 + zn) :=
    mul_le_mul_of_nonneg_right hδc (by positivity)
  constructor
  · rcases le_total t 0 with h0 | h0
    · have : K * t ^ 2 + N * s * t ≤ 0 := by
        have := hquad; rw [max_eq_right h0] at this; linarith
      have hc : δ * nz ^ 2 + δ * s * zn ≤ c * (nz ^ 2 + zn) := by
        nlinarith [mul_nonneg hδ.le (add_nonneg (sq_nonneg nz) hzn0)]
      exact (by linarith : _ ≤ c * (nz ^ 2 + zn)).trans (le_max_left _ _)
    · rw [max_eq_left h0] at hquad
      by_cases hcase : δ * (nz ^ 2 + zn) ≤ 2 * N * s * t
      · have : 4 * N * s * t ≤ p * t := mul_le_mul_of_nonneg_right hNs h0
        have hpL : p * t ≤ p * L := mul_le_mul_of_nonneg_left htL hp.le
        refine le_trans ?_ (le_max_right _ _)
        linarith
      · push Not at hcase
        refine le_trans ?_ (le_max_left _ _)
        linarith
  · intro hpL
    rcases le_total t 0 with h0 | h0
    · rw [max_eq_right h0] at hquad
      nlinarith
    · rw [max_eq_left h0] at hquad
      have htp : p * t ≤ s ^ 2 := (mul_le_mul_of_nonneg_left htL hp.le).trans hpL
      have : 4 * N * s * t ≤ s ^ 2 := (mul_le_mul_of_nonneg_right hNs h0).trans htp
      nlinarith

/-! ### Boundary values on the sections -/

variable {μ lam Lam : ℝ} {Ω : Set (Ep m)} {u : Ep m → ℝ} {φ : Ep m → EReal} {G : Set (Ep m)}

/-- The convex minorant `c(|x|² + x_n)`, `c = μ²/2`, of the data of `D⁰_μ(∞, …, ∞)` lies below
the boundary values (Definition 2.5). -/
theorem data_minorant (hD : IsClassD μ 0 lam Lam (fun _ => ⊤) Ω u φ G) {z : Ep m}
    (hz : z ∈ frontier Ω) : ((μ ^ 2 / 2 * (‖z‖ ^ 2 + xn z) : ℝ) : EReal) ≤ bdryValue Ω u z := by
  have hμ := hD.μ_pos
  have hμ1 := hD.μ_le_one
  have hval : ∀ y, quadB (2 * (μ ^ 2 / 2)) 0 0 ((μ ^ 2 / 2) • en m) 0 y =
      μ ^ 2 / 2 * (‖y‖ ^ 2 + xn y) := by
    intro y
    rw [quadB_apply, real_inner_smul_left, inner_en]
    simp; ring
  rw [← hval]
  refine coe_le_bdryValue_of_le_data (convexOn_quadB (by positivity) le_rfl _ _ _)
    (continuous_quadB _ _ _ _ _) hD.bdry (fun y hy => ?_) hz
  rw [hval]
  obtain ⟨h0, h1⟩ := hD.data_top
  by_cases hy0 : y = 0
  · subst hy0; rw [h0]; simp [xn_zero]
  · rw [h1 y hy hy0]
    have hcl := frontier_subset_closure hy
    have hy1 := hD.norm_le_of_mem_closure hcl
    have hxn1 : xn y ≤ μ⁻¹ := (le_abs_self _).trans ((abs_xn_le_norm y).trans hy1)
    have hny : ‖y‖ ^ 2 ≤ μ⁻¹ ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy1 2
    have : μ ^ 2 / 2 * (‖y‖ ^ 2 + xn y) ≤ 1 := by
      calc μ ^ 2 / 2 * (‖y‖ ^ 2 + xn y) ≤ μ ^ 2 / 2 * (μ⁻¹ ^ 2 + μ⁻¹) := by gcongr
        _ = 1 / 2 + μ / 2 := by field_simp
        _ ≤ 1 := by linarith
    exact_mod_cast this

/-- At a point `z ∈ Ω ∩ ∂S_h`, `u z = h` and the boundary value of `u` on `S_h` is `u z`. -/
theorem bdryValue_sect_of_mem (hΩo : IsOpen Ω) (hu : ConvexOn ℝ Ω u) {h : ℝ} {z : Ep m}
    (hz : z ∈ frontier (sect Ω u h)) (hzΩ : z ∈ Ω) :
    bdryValue (sect Ω u h) u z = (u z : EReal) ∧ u z = h := by
  have hc : ContinuousAt u z := (hu.continuousOn hΩo).continuousAt (hΩo.mem_nhds hzΩ)
  have hcl : z ∈ closure (sect Ω u h) := frontier_subset_closure hz
  have : (𝓝[sect Ω u h] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hlim : Tendsto u (𝓝[sect Ω u h] z) (𝓝 (u z)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨((continuous_coe_real_ereal.tendsto (u z)).comp hlim).liminf_eq, le_antisymm ?_ ?_⟩
  · exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun y hy => hy.2.le)
  · have hzD : z ∉ sect Ω u h := by
      rw [(isOpen_sect hΩo hu h).frontier_eq] at hz; exact hz.2
    by_contra hlt
    exact hzD ⟨hzΩ, not_le.1 hlt⟩

/-! ### Savin (5.13) -/

theorem continuous_cone (p q : ℝ) :
    Continuous fun y : Ep m => p * (‖tanPart y‖ - q * xn y) :=
  continuous_const.mul ((continuous_tanPart.norm).sub (continuous_const.mul continuous_xn))

/-- **Savin (5.13)**, case `k = 0`, in section form: if `u ≥ p(|x'| - q x_n)` on `S_{h₀}` then
`u ≥ p'(|x'| - (q - η)x_n)` on a smaller section; `η > 0` depends only on `μ, C₀, Λ, n, q₀`. -/
theorem exists_improved_cone (hm : 0 < m) (hLam : 0 < Lam)
    (hD : IsClassD μ 0 lam Lam (fun _ => ⊤) Ω u φ G) {C₀ q₀ : ℝ} (hC₀ : 0 < C₀) (hq₀ : 0 ≤ q₀)
    (hsect : ∀ h, 0 < h → h < 1 → ∀ x ∈ sect Ω u h, ‖x‖ ≤ C₀ * Real.sqrt h) :
    ∃ η > 0, ∀ p q h₀ : ℝ, 0 < p → 0 ≤ q → q ≤ q₀ → 0 < h₀ → h₀ < 1 →
      (∀ x ∈ sect Ω u h₀, p * (‖tanPart x‖ - q * xn x) ≤ u x) →
      ∃ p' h₁ : ℝ, 0 < p' ∧ 0 < h₁ ∧ h₁ ≤ h₀ ∧
        ∀ x ∈ sect Ω u h₁, p' * (‖tanPart x‖ - (q - η) * xn x) ≤ u x := by
  have hμ := hD.μ_pos
  set c : ℝ := μ ^ 2 / 2 with hc
  have hc0 : 0 < c := by positivity
  set δ : ℝ := min (c / 2) (1 / (2 * (C₀ ^ 2 + C₀))) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδc : 2 * δ ≤ c := by have := min_le_left (c / 2) (1 / (2 * (C₀ ^ 2 + C₀))); linarith
  have hδC : 2 * δ * (C₀ ^ 2 + C₀) ≤ 1 := by
    have h1 := min_le_right (c / 2) (1 / (2 * (C₀ ^ 2 + C₀)))
    have h2 : 0 < C₀ ^ 2 + C₀ := by positivity
    calc 2 * δ * (C₀ ^ 2 + C₀) ≤ 2 * (1 / (2 * (C₀ ^ 2 + C₀))) * (C₀ ^ 2 + C₀) := by gcongr
      _ = 1 := by field_simp
  set K : ℝ := Lam / (2 * δ) ^ m with hK
  have hK0 : 0 < K := by positivity
  have hKδ : (2 * δ) ^ m * K = Lam := by rw [hK]; field_simp
  set T : ℝ := (1 + q₀) * C₀ with hT
  set N : ℝ := K * T with hN
  have hN0 : 0 < N := by positivity
  refine ⟨δ / N, by positivity, ?_⟩
  intro p q h₀ hp hq hqq hh₀ hh₀1 hcone
  set s : ℝ := min (Real.sqrt h₀) (p / (4 * N)) with hs
  have hs0 : 0 < s := lt_min (Real.sqrt_pos.2 hh₀) (by positivity)
  have hsh₀ : s ≤ Real.sqrt h₀ := min_le_left _ _
  have hs1 : s ≤ 1 := hsh₀.trans (Real.sqrt_le_one.2 hh₀1.le) |>.trans_eq' rfl
  have hNs : 4 * N * s ≤ p := by
    have := min_le_right (Real.sqrt h₀) (p / (4 * N))
    calc 4 * N * s ≤ 4 * N * (p / (4 * N)) := by gcongr
      _ = p := by field_simp
  set h : ℝ := s ^ 2 with hh
  have hh0 : 0 < h := by positivity
  have hhh₀ : h ≤ h₀ := by
    have := pow_le_pow_left₀ hs0.le hsh₀ 2
    rwa [Real.sq_sqrt hh₀.le] at this
  have hsq : Real.sqrt h = s := Real.sqrt_sq hs0.le
  have hh1 : h < 1 := hhh₀.trans_lt hh₀1
  set D := sect Ω u h with hDdef
  have hDsub : D ⊆ sect Ω u h₀ := sect_mono Ω u hhh₀
  have hDo : IsOpen D := isOpen_sect hD.isOpen hD.convexOn h
  have hDc : Convex ℝ D := convex_sect hD.convexOn h
  refine ⟨N * s, h, by positivity, hh0, hhh₀, ?_⟩
  intro x hx
  obtain ⟨e, he1, he, hex⟩ := exists_unit_tangent hm x
  set w : Ep m := e - q • en m with hw
  have hinw : ∀ y, ⟪w, y⟫ = ⟪e, y⟫ - q * xn y := by
    intro y; rw [hw, inner_sub_left, real_inner_smul_left, inner_en]
  have hval : ∀ y, quadB (2 * δ) (2 * K) w ((N * s) • w + (δ * s) • en m) 0 y =
      δ * ‖y‖ ^ 2 + K * ⟪w, y⟫ ^ 2 + N * s * ⟪w, y⟫ + δ * s * xn y := by
    intro y
    rw [quadB_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_en]
    ring
  have hdet : Lam ≤ (2 * δ) ^ m * (2 * δ + 2 * K * ‖w‖ ^ 2) := by
    rw [hw, norm_sq_tan_sub e he he1 q]
    have h2δ : 0 < (2 * δ) ^ m := by positivity
    nlinarith [sq_nonneg q, mul_pos h2δ hK0]
  have hbd : ∀ z ∈ frontier D,
      (quadB (2 * δ) (2 * K) w ((N * s) • w + (δ * s) • en m) 0 z : EReal) ≤ bdryValue D u z := by
    intro z hz
    have hzcl : z ∈ closure D := frontier_subset_closure hz
    have hnz : ‖z‖ ≤ C₀ * s := by
      have hsub : closure D ⊆ {y : Ep m | ‖y‖ ≤ C₀ * Real.sqrt h} :=
        closure_minimal (fun y hy => hsect h hh0 hh1 y hy)
          (isClosed_le continuous_norm continuous_const)
      have := hsub hzcl
      rwa [hsq] at this
    have hclΩ : z ∈ closure Ω := closure_mono (sect_subset Ω u h) hzcl
    have hzn0 : 0 ≤ xn z := hD.xn_nonneg_closure hclΩ
    have hzn : xn z ≤ ‖z‖ := (le_abs_self _).trans (abs_xn_le_norm z)
    have het : |⟪e, z⟫| ≤ ‖z‖ := (abs_inner_tan_le he he1 z).trans (norm_tanPart_le z)
    have ht : |⟪w, z⟫| ≤ T * s := by
      rw [hinw]
      calc |⟪e, z⟫ - q * xn z| ≤ |⟪e, z⟫| + |q * xn z| := abs_sub _ _
        _ ≤ ‖z‖ + q₀ * ‖z‖ := by
          gcongr
          rw [abs_mul, abs_of_nonneg hq]
          exact mul_le_mul hqq (abs_xn_le_norm z) (abs_nonneg _) hq₀
        _ = (1 + q₀) * ‖z‖ := by ring
        _ ≤ (1 + q₀) * (C₀ * s) := by gcongr
        _ = T * s := by rw [hT]; ring
    have htL : ⟪w, z⟫ ≤ ‖tanPart z‖ - q * xn z := by
      rw [hinw]
      linarith [(le_abs_self _).trans (abs_inner_tan_le he he1 z)]
    obtain ⟨hmax, hsqb⟩ := barrier_arith (c := c) hδ0 hK0 hs0 hs1 hp hN hNs hδc hδC
      (norm_nonneg z) hnz hzn0 hzn ht htL
    have hL : ((p * (‖tanPart z‖ - q * xn z) : ℝ) : EReal) ≤ bdryValue D u z :=
      coe_le_bdryValue_of_le (continuous_cone p q) (fun y hy => hcone y (hDsub hy)) z
    rw [hval]
    by_cases hzΩ : z ∈ Ω
    · obtain ⟨hb, huz⟩ := bdryValue_sect_of_mem hD.isOpen hD.convexOn hz hzΩ
      rw [hb] at hL ⊢
      have hpL : p * (‖tanPart z‖ - q * xn z) ≤ s ^ 2 := by
        rw [← hh, ← huz]; exact_mod_cast hL
      have := hsqb hpL
      rw [huz]
      exact_mod_cast this
    · have hzfr : z ∈ frontier Ω := by
        rw [hD.isOpen.frontier_eq]; exact ⟨hclΩ, hzΩ⟩
      have hg := (data_minorant hD hzfr).trans (bdryValue_mono (sect_subset Ω u h) u z)
      rcases le_total (c * (‖z‖ ^ 2 + xn z)) (p * (‖tanPart z‖ - q * xn z)) with hle | hle
      · rw [max_eq_right hle] at hmax
        exact (EReal.coe_le_coe_iff.2 hmax).trans hL
      · rw [max_eq_left hle] at hmax
        exact (EReal.coe_le_coe_iff.2 hmax).trans hg
  have hv := le_of_barrier hDo hDc (hD.isBounded.subset (sect_subset Ω u h))
    (hD.convexOn.subset (sect_subset Ω u h) hDc)
    (hD.detLE.mono hDo (sect_subset Ω u h)) hLam (by positivity) (by positivity) hdet hbd x hx
  rw [hval, hinw, hex] at hv
  have hxn : 0 ≤ xn x := hD.xn_nonneg x hx.1
  have hkey : N * s * (‖tanPart x‖ - (q - δ / N) * xn x) =
      N * s * (‖tanPart x‖ - q * xn x) + δ * s * xn x := by
    field_simp; ring
  rw [hkey]
  nlinarith [sq_nonneg ‖x‖, sq_nonneg (‖tanPart x‖ - q * xn x), hδ0, hK0]

/-! ### Iteration -/

/-- **Savin p. 18**: applying (5.13) finitely many times gives `u ≥ ε(|x'| + x_n)` on a
section. -/
theorem cone_of_iterate (hm : 0 < m) (hLam : 0 < Lam)
    (hD : IsClassD μ 0 lam Lam (fun _ => ⊤) Ω u φ G) {C₀ p q : ℝ} (hC₀ : 0 < C₀) (hp : 0 < p)
    (hsect : ∀ h, 0 < h → h < 1 → ∀ x ∈ sect Ω u h, ‖x‖ ≤ C₀ * Real.sqrt h)
    (hcone : ∀ x ∈ Ω, p * (‖tanPart x‖ - q * xn x) ≤ u x) :
    ∃ ε h : ℝ, 0 < ε ∧ 0 < h ∧ h < 1 ∧
      ∀ x ∈ sect Ω u h, ε * (‖tanPart x‖ + xn x) ≤ u x := by
  set q₀ := max q 0 with hq₀
  obtain ⟨η, hη, hstep⟩ := exists_improved_cone hm hLam hD hC₀ (le_max_right q 0) hsect
  have hfin : ∀ p' q' h' : ℝ, 0 < p' → q' < 0 → 0 < h' → h' < 1 →
      (∀ x ∈ sect Ω u h', p' * (‖tanPart x‖ - q' * xn x) ≤ u x) →
      ∃ ε h : ℝ, 0 < ε ∧ 0 < h ∧ h < 1 ∧
        ∀ x ∈ sect Ω u h, ε * (‖tanPart x‖ + xn x) ≤ u x := by
    intro p' q' h' hp' hq' hh' hh1 hc
    refine ⟨p' * min 1 (-q'), h', mul_pos hp' (lt_min one_pos (by linarith)), hh', hh1,
      fun x hx => ?_⟩
    have hxn := hD.xn_nonneg x hx.1
    have h1 : min 1 (-q') * ‖tanPart x‖ ≤ ‖tanPart x‖ := by
      have := mul_le_mul_of_nonneg_right (min_le_left 1 (-q')) (norm_nonneg (tanPart x))
      linarith
    have h2 : min 1 (-q') * xn x ≤ -q' * xn x :=
      mul_le_mul_of_nonneg_right (min_le_right 1 (-q')) hxn
    have := hc x hx
    have h3 : p' * (min 1 (-q') * ‖tanPart x‖ + min 1 (-q') * xn x) ≤
        p' * (‖tanPart x‖ - q' * xn x) := by
      apply mul_le_mul_of_nonneg_left _ hp'.le; linarith
    linarith
  have hclaim : ∀ j : ℕ, (∃ ε h : ℝ, 0 < ε ∧ 0 < h ∧ h < 1 ∧
      ∀ x ∈ sect Ω u h, ε * (‖tanPart x‖ + xn x) ≤ u x) ∨
      ∃ p' h' : ℝ, 0 < p' ∧ 0 < h' ∧ h' < 1 ∧
        ∀ x ∈ sect Ω u h', p' * (‖tanPart x‖ - (q₀ - j * η) * xn x) ≤ u x := by
    intro j
    induction j with
    | zero =>
      right
      refine ⟨p, 1 / 2, hp, by norm_num, by norm_num, fun x hx => ?_⟩
      have hxn := hD.xn_nonneg x hx.1
      have : q * xn x ≤ q₀ * xn x := mul_le_mul_of_nonneg_right (le_max_left q 0) hxn
      have h2 : p * (‖tanPart x‖ - q₀ * xn x) ≤ p * (‖tanPart x‖ - q * xn x) :=
        mul_le_mul_of_nonneg_left (by linarith) hp.le
      simpa using h2.trans (hcone x hx.1)
    | succ j ih =>
      rcases ih with hF | ⟨p', h', hp', hh', hh1, hc⟩
      · exact Or.inl hF
      · by_cases hneg : q₀ - j * η < 0
        · exact Or.inl (hfin p' _ h' hp' hneg hh' hh1 hc)
        · push Not at hneg
          have hle : q₀ - j * η ≤ q₀ := by
            have : (0 : ℝ) ≤ j * η := by positivity
            linarith
          obtain ⟨p'', h'', hp'', hh'', hle', hc'⟩ := hstep p' (q₀ - j * η) h' hp' hneg hle hh'
            hh1 hc
          refine Or.inr ⟨p'', h'', hp'', hh'', hle'.trans_lt hh1, fun x hx => ?_⟩
          have := hc' x hx
          push_cast
          convert this using 3
          ring
  obtain ⟨j, hj⟩ := exists_nat_gt (q₀ / η)
  rcases hclaim j with hF | ⟨p', h', hp', hh', hh1, hc⟩
  · exact hF
  · refine hfin p' _ h' hp' ?_ hh' hh1 hc
    have : q₀ < j * η := by rwa [div_lt_iff₀ hη] at hj
    linarith

/-! ### Volume of a cylinder -/

/-- `|{|x| ≤ r, 0 ≤ x_n ≤ H}| ≤ (2r)^{n-1} H`. -/
theorem volume_cyl_le {r H : ℝ} (hr : 0 ≤ r) :
    volume {x : Ep m | ‖x‖ ≤ r ∧ xn x ≤ H ∧ 0 ≤ xn x} ≤ ENNReal.ofReal ((2 * r) ^ m * H) := by
  let I : Fin (m + 1) → Set ℝ := Fin.lastCases (Icc 0 H) (fun _ => Icc (-r) r)
  have hsub : {x : Ep m | ‖x‖ ≤ r ∧ xn x ≤ H ∧ 0 ≤ xn x} ⊆
      (WithLp.ofLp : Ep m → Fin (m + 1) → ℝ) ⁻¹' (Set.pi univ I) := by
    intro x hx i _
    induction i using Fin.lastCases with
    | last => simpa [I] using ⟨hx.2.2, hx.2.1⟩
    | cast i =>
      have h1 : |x (Fin.castSucc i)| ≤ r := by
        have := (PiLp.norm_apply_le x (Fin.castSucc i)).trans hx.1
        rwa [Real.norm_eq_abs] at this
      simpa [I] using abs_le.1 h1
  have hmeas : MeasurableSet (Set.pi univ I) :=
    MeasurableSet.univ_pi fun i => by
      induction i using Fin.lastCases with
      | last => simp [I]
      | cast i => simp [I]
  calc volume {x : Ep m | ‖x‖ ≤ r ∧ xn x ≤ H ∧ 0 ≤ xn x}
      ≤ volume ((WithLp.ofLp : Ep m → Fin (m + 1) → ℝ) ⁻¹' (Set.pi univ I)) := measure_mono hsub
    _ = volume (Set.pi univ I) :=
        (PiLp.volume_preserving_ofLp (Fin (m + 1))).measure_preimage hmeas.nullMeasurableSet
    _ = ∏ i, volume (I i) := volume_pi_pi I
    _ = ENNReal.ofReal ((2 * r) ^ m * H) := by
        rw [Fin.prod_univ_castSucc]
        simp only [I, Fin.lastCases_last, Fin.lastCases_castSucc, Real.volume_Icc,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [show r - -r = 2 * r by ring, sub_zero, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]

/-! ### Lemma 5.4 (`k = 0`) and Lemma 5.5 -/

/-- **Savin, Lemma 5.4**, case `k = 0` (p. 18–20): no `u ∈ D⁰_μ(∞, …, ∞)` satisfies
`u ≥ p(|x'| - q x_n)` and `S_h ⊆ B_{C₀ h^{1/2}}` for all `h ∈ (0, 1)` (the slidings along the
empty `y` direction are the identity). -/
theorem false_of_cone_of_sect_subset_ball (hm : 0 < m) (hLam : 0 < Lam)
    (hD : IsClassD μ 0 lam Lam (fun _ => ⊤) Ω u φ G) {p q C₀ : ℝ} (hp : 0 < p) (hC₀ : 0 < C₀)
    (hcone : ∀ x ∈ Ω, p * (‖tanPart x‖ - q * xn x) ≤ u x)
    (hsect : ∀ h, 0 < h → h < 1 → ∀ x ∈ sect Ω u h, ‖x‖ ≤ C₀ * Real.sqrt h) : False := by
  obtain ⟨ε, h₀, hε, hh₀, hh₀1, hc⟩ := cone_of_iterate hm hLam hD hC₀ hp hsect hcone
  have hμ := hD.μ_pos
  set A : ℝ := (2 * C₀) ^ m with hA
  have hA0 : 0 < A := by positivity
  set s : ℝ := min (Real.sqrt h₀) (μ * ε / (2 * A)) with hs
  have hs0 : 0 < s := lt_min (Real.sqrt_pos.2 hh₀) (by positivity)
  have hsh₀ : s ≤ Real.sqrt h₀ := min_le_left _ _
  have hsA : A * s ≤ μ * ε / 2 := by
    have := min_le_right (Real.sqrt h₀) (μ * ε / (2 * A))
    calc A * s ≤ A * (μ * ε / (2 * A)) := by gcongr
      _ = μ * ε / 2 := by field_simp
  set h : ℝ := s ^ 2 with hh
  have hh0 : 0 < h := by positivity
  have hhh₀ : h ≤ h₀ := by
    have := pow_le_pow_left₀ hs0.le hsh₀ 2
    rwa [Real.sq_sqrt hh₀.le] at this
  have hh1 : h < 1 := hhh₀.trans_lt hh₀1
  have hsq : Real.sqrt h = s := Real.sqrt_sq hs0.le
  have hsub : sect Ω u h ⊆ {x : Ep m | ‖x‖ ≤ C₀ * s ∧ xn x ≤ h / ε ∧ 0 ≤ xn x} := by
    intro x hx
    have hxn := hD.xn_nonneg x hx.1
    refine ⟨by rw [← hsq]; exact hsect h hh0 hh1 x hx, ?_, hxn⟩
    have h1 := hc x (sect_mono Ω u hhh₀ hx)
    have h2 : ε * xn x < h := by
      have : ε * xn x ≤ ε * (‖tanPart x‖ + xn x) :=
        mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (tanPart x)]) hε.le
      linarith [hx.2]
    rw [le_div_iff₀ hε]; linarith
  have hup := (measure_mono hsub).trans
    (volume_cyl_le (m := m) (H := h / ε) (by positivity : 0 ≤ C₀ * s))
  have hlow := hD.vol_lower h hh0 hh1.le
  have hineq := hlow.trans hup
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hineq
  have hpow : h ^ (((m + 1 : ℕ) : ℝ) / 2) = s ^ (m + 1) := by
    rw [hh, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs0.le, ← Real.rpow_natCast s (m + 1)]
    congr 1
    push_cast; ring
  have hcyl : (2 * (C₀ * s)) ^ m = A * s ^ m := by rw [hA, ← mul_pow]; ring
  rw [hpow, hcyl] at hineq
  -- `μ s^{m+1} ≤ A s^m s² / ε`, i.e. `μ ε ≤ A s`
  have key : μ * ε * s ^ (m + 1) ≤ A * s * s ^ (m + 1) := by
    have h3 : μ * s ^ (m + 1) * ε ≤ A * s ^ m * (s ^ 2 / ε) * ε :=
      mul_le_mul_of_nonneg_right hineq hε.le
    have h4 : A * s ^ m * (s ^ 2 / ε) * ε = A * s * s ^ (m + 1) := by
      field_simp; ring
    linarith
  have := le_of_mul_le_mul_right key (pow_pos hs0 (m + 1))
  nlinarith [mul_pos hμ hε]

/-- `|x| ≤ |x'| + x_n` for `x_n ≥ 0`. -/
theorem norm_le_tan_add_xn (x : Ep m) (hxn : 0 ≤ xn x) : ‖x‖ ≤ ‖tanPart x‖ + xn x := by
  have h := norm_sq_eq x
  by_contra hc
  push Not at hc
  have := mul_self_lt_mul_self (add_nonneg (norm_nonneg (tanPart x)) hxn) hc
  nlinarith [norm_nonneg (tanPart x)]

/-- **Savin, Lemma 5.5** (p. 20), non-uniform form: no `u ∈ D⁰_μ(∞, …, ∞)` has `b(h) ≤ M` for
all `h ∈ (0, 1]`. -/
theorem false_of_forall_width_le (hm : 0 < m) (hLam : 0 < Lam)
    (hD : IsClassD μ 0 lam Lam (fun _ => ⊤) Ω u φ G) {M : ℝ}
    (hb : ∀ h, 0 < h → h ≤ 1 → ∀ x ∈ sect Ω u h, xn x ≤ M * Real.sqrt h) : False := by
  have hμ := hD.μ_pos
  set δ : ℝ := μ ^ 2 / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  set N : ℝ := Lam / δ ^ m * μ⁻¹ with hN
  have hN0 : 0 < N := by positivity
  have hcone := lower_cone hm hLam hD
  set M' : ℝ := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  set C₀ : ℝ := (1 + N * M') / δ + M' with hC₀
  have hC₀0 : 0 < C₀ := by positivity
  refine false_of_cone_of_sect_subset_ball hm hLam hD (p := δ) (q := N / δ) hδ0 hC₀0
      (fun x hx => ?_) ?_
  · have := hcone x hx
    have h2 : δ * (‖tanPart x‖ - N / δ * xn x) = δ * ‖tanPart x‖ - N * xn x := by
      field_simp
    rw [h2]; exact this
  · intro h hh hh1 x hx
    have hxn0 := hD.xn_nonneg x hx.1
    have hsq0 : 0 ≤ Real.sqrt h := Real.sqrt_nonneg h
    have hxn : xn x ≤ M' * Real.sqrt h :=
      (hb h hh hh1.le x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hsq0)
    have hhs : h ≤ Real.sqrt h := by
      have h1 : Real.sqrt h ≤ 1 := Real.sqrt_le_one.2 hh1.le
      have h2 := Real.mul_self_sqrt hh.le
      nlinarith
    have hc : δ * ‖tanPart x‖ - N * xn x ≤ u x := hcone x hx.1
    have hu := hx.2
    have htan : δ * ‖tanPart x‖ ≤ (1 + N * M') * Real.sqrt h := by
      have : N * xn x ≤ N * (M' * Real.sqrt h) := mul_le_mul_of_nonneg_left hxn hN0.le
      linarith
    have htan' : ‖tanPart x‖ ≤ (1 + N * M') / δ * Real.sqrt h := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ0, mul_comm]; exact htan
    calc ‖x‖ ≤ ‖tanPart x‖ + xn x := norm_le_tan_add_xn x hxn0
      _ ≤ (1 + N * M') / δ * Real.sqrt h + M' * Real.sqrt h := add_le_add htan' hxn
      _ = C₀ * Real.sqrt h := by rw [hC₀]; ring

end MongeAmpere.LocalizationClass

end
