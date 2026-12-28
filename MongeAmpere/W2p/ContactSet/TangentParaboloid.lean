/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.W2p.ContactSet.ModelUniformConvexity
public import MongeAmpere.Convex.ClosureConvexEnvelope
public import MongeAmpere.Viscosity.Alexandrov.RelativeSubdifferential
import MongeAmpere.W2p.ContactSet.ModelComparison
import MongeAmpere.W2p.InnerParallelSet
import MongeAmpere.Convex.SupportingPlane
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Remark 6 and Corollary 1: tangent paraboloids at contact points

The Remark after Lemma 6 (`w2p:rem:6`), Corollary 1 (`w2p:cor:1`) and the Remark after it
(`w2p:cor:1#differentiable`).

Context: `(Ω, u)` satisfies `(H_ε)`, `w = w_Ω` (`IsModelSolution Ω w`) with the Lemma M bound
(`HasModelHessianBound CP Ω w`, `C_P ≥ 1`), `Γ = Γ(u - w/2)` and
`C = {x ∈ Ω | Γ(x) = u(x) - w(x)/2}`.

* `exists_affine_add_model_le_of_mem_contact` (`w2p:rem:6`),
  `exists_support_add_norm_sq_le_of_mem_contact` (`w2p:cor:1`),
  `gradient_support_add_norm_sq_le_of_mem_contact` (`w2p:cor:1#differentiable`).
* `cor1Const CP n ρ`: the constant `N(n, ρ) = 4n / (ρ c_{ρ/2})`.
-/

@[expose] public section

namespace MongeAmpere

/-- The constant `N = N(n, ρ) = 4n / (ρ c_{ρ/2})` of Corollary 1 (`w2p:cor:1`). -/
noncomputable def cor1Const (CP : ℝ → ℝ) (n : ℕ) (ρ : ℝ) : ℝ :=
  4 * n / (ρ * unifConvConst CP n (ρ / 2))

end MongeAmpere

end

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace

variable {n : ℕ}

/-- **Remark (Lemma 6)** (`w2p:rem:6`). Let `(Ω, u)` satisfy `(H_ε)`, `w = w_Ω`,
`Γ = Γ(u - w/2)` and `x₀ ∈ C = {x ∈ Ω | Γ(x) = u(x) - w(x)/2}`. There is an affine
`L_{x₀}(y) = ⟪p, y⟫ + c` with `L_{x₀} ≤ u - w/2` on `closure Ω` and equality at `x₀`; therefore
`L_{x₀} + w/2 ≤ u` on `closure Ω`, with equality at `x₀`. Graph dependencies:
`w2p:sec:2#convex-envelope`, `ext:w2p:F:convex` (`exists_isSupportingAt`), `w2p:lem:model`,
`w2p:def:H`. -/
theorem exists_affine_add_model_le_of_mem_contact {ε : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsNearUnitSolution ε Ω u) {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : IsModelSolution Ω w)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ {x ∈ Ω | convexEnvelopeOnClosure Ω (fun y => u y - w y / 2) x = u x - w x / 2}) :
    ∃ p : EuclideanSpace ℝ (Fin n), ∃ c : ℝ,
      (∀ y ∈ closure Ω, ⟪p, y⟫_ℝ + c ≤ u y - w y / 2) ∧ ⟪p, x₀⟫_ℝ + c = u x₀ - w x₀ / 2 ∧
      (∀ y ∈ closure Ω, ⟪p, y⟫_ℝ + c + w y / 2 ≤ u y) ∧ ⟪p, x₀⟫_ℝ + c + w x₀ / 2 = u x₀ := by
  obtain ⟨hn, hε0, hε1, hΩo, hΩc, hB1, hBn, hu, huc, hu0, hGE, hLE⟩ := hH
  have hb : Bornology.IsBounded Ω := isBounded_ball.subset hBn
  set Γ := convexEnvelopeOnClosure Ω (fun y => u y - w y / 2) with hΓ
  have hv₀ : ContinuousOn (fun y => u y - w y / 2) (closure Ω) := hu.sub (hw.1.div_const 2)
  have hΓc : ConvexOn ℝ Ω Γ :=
    (convexOn_convexEnvelopeOnClosure hΩc hb hv₀).subset subset_closure hΩc
  obtain ⟨p, hp⟩ := exists_isSupportingAt hΩo hΓc hx₀.1
  refine ⟨p, Γ x₀ - ⟪p, x₀⟫_ℝ, ?_, ?_, ?_, ?_⟩
  · have hin : ∀ y ∈ Ω, ⟪p, y⟫_ℝ + (Γ x₀ - ⟪p, x₀⟫_ℝ) ≤ u y - w y / 2 := by
      intro y hy
      have h1 := hp y hy
      have h2 := convexEnvelopeOnClosure_le hb hv₀ (subset_closure hy)
      rw [inner_sub_right] at h1
      linarith
    intro y hy
    exact le_on_closure hin (by fun_prop) hv₀ hy
  · rw [hx₀.2]; ring
  · intro y hy
    have hin : ∀ y ∈ Ω, ⟪p, y⟫_ℝ + (Γ x₀ - ⟪p, x₀⟫_ℝ) ≤ u y - w y / 2 := by
      intro y hy
      have h1 := hp y hy
      have h2 := convexEnvelopeOnClosure_le hb hv₀ (subset_closure hy)
      rw [inner_sub_right] at h1
      linarith
    have := le_on_closure hin (by fun_prop) hv₀ hy
    linarith
  · rw [hx₀.2]; ring

/-- **Corollary 1** (`w2p:cor:1`). Let `(Ω, u)` satisfy `(H_ε)`, `w = w_Ω` with the Lemma M
bound (`C_P ≥ 1`), `ρ ∈ (0, 1/2]` and `C` the contact set of Lemma 6. For every
`x₀ ∈ C ∩ Ω_ρ` there is `p ∈ ∂u(x₀)` with
`u(x) ≥ u(x₀) + p · (x - x₀) + |x - x₀|² / N` for `x ∈ closure Ω`, where
`N = N(n, ρ) = 4n/(ρ c_{ρ/2})` (`cor1Const`) depends only on `n`, `ρ` (and `C_P`). Graph
dependencies: `w2p:rem:6`, `w2p:eq:unifconv` (through
`IsModelSolution.add_le_of_mem_innerParallel`), `w2p:lem:model`, `w2p:def:H`. -/
theorem exists_support_add_norm_sq_le_of_mem_contact {ε : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsNearUnitSolution ε Ω u) {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : IsModelSolution Ω w)
    {CP : ℝ → ℝ} (hwb : HasModelHessianBound CP Ω w) (hCP : ∀ ρ : ℝ, 0 < ρ → 1 ≤ CP ρ)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) :
    ∀ x₀ ∈ {x ∈ Ω | convexEnvelopeOnClosure Ω (fun y => u y - w y / 2) x = u x - w x / 2} ∩
        {x ∈ Ω | ρ < infDist x (frontier Ω)},
      ∃ p ∈ relSubdiff Ω u x₀, ∀ x ∈ closure Ω,
        u x₀ + ⟪p, x - x₀⟫_ℝ + ‖x - x₀‖ ^ 2 / cor1Const CP n ρ ≤ u x := by
  intro x₀ hx₀
  obtain ⟨pL, c, -, -, hL, hLeq⟩ := exists_affine_add_model_le_of_mem_contact hH hw hx₀.1
  obtain ⟨hn, hε0, hε1, hΩo, hΩc, hB1, hBn, hu, huc, hu0, hGE, hLE⟩ := hH
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcl : closure Ω ⊆ closedBall 0 n :=
    (closure_mono hBn).trans (closure_ball_subset_closedBall)
  set c' := unifConvConst CP n (ρ / 2) with hc'
  have hc'0 : 0 < c' := unifConvConst_pos (hCP (ρ / 2) (by positivity))
  set N := cor1Const CP n ρ with hN
  have hNpos : 0 < N := by rw [hN]; unfold cor1Const; positivity
  have hinvN : 1 / N = ρ * c' / (4 * n) := by rw [hN]; unfold cor1Const; rw [← hc']; field_simp
  set gw := gradient w x₀ with hgw
  set G : EuclideanSpace ℝ (Fin n) → ℝ := fun x => w x / 2 - w x₀ / 2 - ⟪(1 / 2 : ℝ) • gw, x - x₀⟫_ℝ
    with hG
  -- the closed ball `B_{ρ/2}(x₀)` lies in `Ω_{ρ/2}`
  have hx₀' : x₀ ∈ {x ∈ Ω | ρ / 2 + ρ / 2 < infDist x (frontier Ω)} :=
    ⟨hx₀.2.1, by rw [add_halves]; exact hx₀.2.2⟩
  have hball := closedBall_subset_innerParallel hΩo (by positivity : 0 < ρ / 2) hx₀'
  have hx₀P := hball (mem_closedBall_self (by positivity))
  have hnear : ∀ y ∈ closedBall x₀ (ρ / 2), c' * ‖y - x₀‖ ^ 2 ≤ G y := by
    intro y hy
    have := hw.add_le_of_mem_innerParallel hΩo hΩc hwb (by positivity)
      (hCP (ρ / 2) (by positivity)) hx₀P (hball hy)
    rw [← hc', ← hgw] at this
    simp only [hG, real_inner_smul_left]
    linarith
  have hx₀cl : x₀ ∈ closure Ω := subset_closure hx₀.1.1
  have hGbound : ∀ x ∈ closure Ω, ‖x - x₀‖ ^ 2 / N ≤ G x := by
    intro x hx
    set s := ‖x - x₀‖ with hs
    have hs0 : 0 ≤ s := norm_nonneg _
    have hs2n : s ≤ 2 * n := by
      have h1 : ‖x‖ ≤ n := mem_closedBall_zero_iff.1 (hcl hx)
      have h2 : ‖x₀‖ ≤ n := mem_closedBall_zero_iff.1 (hcl hx₀cl)
      calc s ≤ ‖x‖ + ‖x₀‖ := norm_sub_le _ _
        _ ≤ 2 * n := by linarith
    rw [div_eq_mul_one_div, mul_comm, hinvN]
    rcases le_or_gt s (ρ / 2) with hle | hgt
    · have h1 := hnear x (by rw [mem_closedBall, dist_eq_norm]; exact hle)
      have h2 : ρ * c' / (4 * n) ≤ c' := by
        rw [div_le_iff₀ (by positivity)]
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        have hρn : ρ ≤ 4 * n := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hρn hc'0.le]
      calc ρ * c' / (4 * n) * s ^ 2 ≤ c' * s ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        _ ≤ G x := h1
    · set θ := ρ / (2 * s) with hθ
      have hspos : 0 < s := by linarith
      have hθ0 : 0 < θ := by positivity
      have hθ1 : θ < 1 := by rw [hθ, div_lt_one (by positivity)]; linarith
      have hθs : θ * s = ρ / 2 := by rw [hθ]; field_simp
      set x' := (1 - θ) • x₀ + θ • x with hx'
      have hx'sub : x' - x₀ = θ • (x - x₀) := by
        rw [hx', smul_sub, sub_smul, one_smul]; abel
      have hx'ball : x' ∈ closedBall x₀ (ρ / 2) := by
        rw [mem_closedBall, dist_eq_norm, hx'sub, norm_smul, Real.norm_eq_abs, abs_of_pos hθ0,
          ← hs, hθs]
      have hconv := hw.2.2.1.2 hx₀cl hx (by linarith : (0 : ℝ) ≤ 1 - θ) hθ0.le (by ring)
      simp only [smul_eq_mul] at hconv
      have hGx' : G x' ≤ θ * G x := by
        simp only [hG, hx'sub, inner_smul_right]
        rw [← hx'] at hconv
        nlinarith
      have h1 := hnear x' hx'ball
      rw [hx'sub, norm_smul, Real.norm_eq_abs, abs_of_pos hθ0, ← hs, hθs] at h1
      -- `G x ≥ c' (ρ/2)² / θ = c' ρ s / 2 ≥ ρ c' s² / (4n)`
      have h3 : c' * (ρ / 2) ^ 2 ≤ θ * G x := h1.trans hGx'
      have h4 : c' * ρ * s / 2 ≤ G x := by
        have : θ * (c' * ρ * s / 2) = c' * (ρ / 2) ^ 2 := by rw [hθ]; field_simp
        nlinarith
      have h5 : ρ * c' / (4 * n) * s ^ 2 ≤ c' * ρ * s / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have : 0 ≤ ρ * c' * s := by positivity
        nlinarith
      linarith
  refine ⟨pL + (1 / 2 : ℝ) • gw, ?_, ?_⟩
  · -- `p ∈ ∂u(x₀)`: the inequality on `Ω` with `G ≥ 0`
    intro y hy
    have h1 := hL y (subset_closure hy)
    have h2 := hGbound y (subset_closure hy)
    have h3 : 0 ≤ ‖y - x₀‖ ^ 2 / N := by positivity
    simp only [hG] at h2
    simp only [inner_add_left, inner_sub_right] at h2 ⊢
    linarith
  · intro x hx
    have h1 := hL x hx
    have h2 := hGbound x hx
    simp only [hG] at h2
    simp only [inner_add_left, inner_sub_right] at h2 ⊢
    linarith

/-- A subgradient at an interior point of differentiability is the gradient. -/
theorem eq_gradient_of_mem_relSubdiff {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ p : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω)
    (hp : p ∈ relSubdiff Ω u x₀) (hd : DifferentiableAt ℝ u x₀) : p = gradient u x₀ := by
  have key : ∀ h : EuclideanSpace ℝ (Fin n), ⟪gradient u x₀ - p, h⟫_ℝ = 0 := by
    intro h
    have hd1 : HasDerivAt (fun t : ℝ => u (x₀ + t • h)) ⟪gradient u x₀, h⟫_ℝ 0 := by
      have h1 : HasDerivAt (fun t : ℝ => x₀ + t • h) h 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add x₀
      have h2 : HasFDerivAt u (fderiv ℝ u x₀) (x₀ + (0 : ℝ) • h) := by
        rw [zero_smul, add_zero]; exact hd.hasFDerivAt
      have := HasFDerivAt.comp_hasDerivAt (0 : ℝ) h2 h1
      rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply] at this
      exact this
    have hd2 : HasDerivAt (fun t : ℝ => u (x₀ + t • h) - t * ⟪p, h⟫_ℝ)
        (⟪gradient u x₀, h⟫_ℝ - 1 * ⟪p, h⟫_ℝ) 0 :=
      hd1.sub ((hasDerivAt_id (0 : ℝ)).mul_const _)
    have hmin : IsLocalMin (fun t : ℝ => u (x₀ + t • h) - t * ⟪p, h⟫_ℝ) 0 := by
      have hcont : Continuous fun t : ℝ => x₀ + t • h := by fun_prop
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), x₀ + t • h ∈ Ω :=
        hcont.continuousAt.preimage_mem_nhds (by simpa using hΩo.mem_nhds hx₀)
      filter_upwards [hev] with t ht
      have := hp _ ht
      simp only [add_sub_cancel_left, inner_smul_right, zero_smul, add_zero, zero_mul,
        sub_zero] at this ⊢
      linarith
    have := hmin.hasDerivAt_eq_zero hd2
    rw [inner_sub_left]
    linarith
  have := key (gradient u x₀ - p)
  rw [real_inner_self_eq_norm_sq] at this
  have h0 : gradient u x₀ - p = 0 := by
    rw [← norm_eq_zero]; nlinarith [norm_nonneg (gradient u x₀ - p)]
  exact (sub_eq_zero.1 h0).symm

/-- **Remark after Corollary 1** (`w2p:cor:1#differentiable`). In the setting of
`exists_support_add_norm_sq_le_of_mem_contact`, if `u`
is differentiable at `x₀ ∈ C ∩ Ω_ρ` (which holds under `(H_ε)` by Lemma N(a), `w2p:lem:N.a`,
proved in `MongeAmpere.Section.NearUnitDensity.Basic`), then the slope of Corollary 1 is `∇u(x₀)`:
`u(x) ≥ u(x₀) + ∇u(x₀) · (x - x₀) + |x - x₀|²/N` on `closure Ω`. Graph dependencies:
`w2p:cor:1`, `w2p:lem:N.a` (as the hypothesis `hd`), `ext:w2p:F:convex`. -/
theorem gradient_support_add_norm_sq_le_of_mem_contact {ε : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hH : IsNearUnitSolution ε Ω u)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : IsModelSolution Ω w) {CP : ℝ → ℝ} (hwb : HasModelHessianBound CP Ω w)
    (hCP : ∀ ρ : ℝ, 0 < ρ → 1 ≤ CP ρ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ {x ∈ Ω | convexEnvelopeOnClosure Ω (fun y => u y - w y / 2) x = u x - w x / 2} ∩
        {x ∈ Ω | ρ < infDist x (frontier Ω)})
    (hd : DifferentiableAt ℝ u x₀) :
    ∀ x ∈ closure Ω, u x₀ + ⟪gradient u x₀, x - x₀⟫_ℝ + ‖x - x₀‖ ^ 2 / cor1Const CP n ρ ≤ u x := by
  obtain ⟨p, hp, hineq⟩ := exists_support_add_norm_sq_le_of_mem_contact hH hw hwb hCP hρ0 hρ1 x₀ hx₀
  rw [← eq_gradient_of_mem_relSubdiff hH.2.2.2.1 hx₀.1.1 hp hd]
  exact hineq

end MongeAmpere

end
