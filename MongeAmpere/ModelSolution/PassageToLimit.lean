/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.ModelSolution.DerivativeConvergence
import MongeAmpere.Convex.ConvexGeometry
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Lemma M, Step 6: passage to the limit `j → ∞`

Step 6 of the proof of Lemma M (`w2p:lemM:step6`): for `0 < ρ < 1`, `w ∈ C³(Ω)`, `D^k w_j → D^k w`
uniformly on `Ω_ρ` for `k ≤ 3`, `det D²w = 1`, and the bounds of (wjD2) (Step 3 with `σ = ρ`) and of
Step 5 hold for `w` on `Ω_ρ`.

The proved inputs (F8a), (F8b), (F9) enter (through Steps 3–5) as explicit hypotheses, their public
statements verbatim. The approximating sequence is any `τ_j > 0`, `τ_j → 0` with domains `Ω^j` as in
Step 1 and solutions `w_j` of (F7) on them (the source takes `τ_j = 1/(4j)`). Derivatives of order
`2` and `3` are stated through the gradient: `D²w = fderiv (gradient w)`,
`D³w ≅ fderiv (fderiv (gradient w))`.

## Main results

* `exists_limit_contDiffOn_and_bounds` (`w2p:lemM:step6`).
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology InnerProductSpace
open scoped InnerProductSpace ContDiff

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

private theorem tendsto_inner_apply₁ {H : ℕ → E →L[ℝ] E} {H₀ : E →L[ℝ] E}
    (h : Tendsto H atTop (𝓝 H₀)) (a b : E) :
    Tendsto (fun j => ⟪H j a, b⟫_ℝ) atTop (𝓝 ⟪H₀ a, b⟫_ℝ) :=
  ((continuous_id.clm_apply continuous_const).tendsto H₀ |>.comp h).inner tendsto_const_nhds

private theorem tendsto_inner_apply₂ {T : ℕ → E →L[ℝ] E →L[ℝ] E} {T₀ : E →L[ℝ] E →L[ℝ] E}
    (h : Tendsto T atTop (𝓝 T₀)) (a b c : E) :
    Tendsto (fun j => ⟪T j a b, c⟫_ℝ) atTop (𝓝 ⟪T₀ a b, c⟫_ℝ) :=
  (((continuous_id.clm_apply continuous_const).clm_apply continuous_const).tendsto T₀
    |>.comp h).inner tendsto_const_nhds

/-- **Lemma M, Step 6** (`w2p:lemM:step6`). Let `n ≥ 2` and `0 < ρ < 1`. There are `θ ∈ (0, 1]`
(`θ_ρ` of Step 3), `ᾱ ∈ (0, 1)` and `C` (of Step 5), depending only on `n` and `ρ`, such that for
every normalized domain `Ω`, the function `w` of Step 2 (`IsWeakModelSolution`), and every sequence
`τ_j > 0`, `τ_j → 0`, of domains `Ω^j` as in Step 1 with solutions `w_j` of (F7):
`w ∈ C³(Ω)`; `w_j → w`, `∇w_j → ∇w`, `D²w_j → D²w`, `D³w_j → D³w` uniformly on `Ω_ρ`; and for
`x ∈ Ω_ρ`: `det D²w(x) = 1`, `θ I ≤ D²w(x) ≤ θ⁻¹ I`, `‖D²w(x)‖ ≤ θ⁻¹`, `|∇w(x)| ≤ M_ρ`,
`|D³w(x)[e, e₂, e₃]| ≤ C` for unit vectors, and `D²(D_e w)` is `C |·|^ᾱ`-Hölder on
`B_{ρ/6}(x)` for unit `e`. (The source's `C_P(n, ρ) = max {θ_ρ⁻¹, s⁻² C' M_{ρ/2}}` is
`max θ⁻¹ C`.) `hF8a`, `hF8b`, `hF9` are the public statements of (F8a), (F8b), (F9). -/
theorem exists_limit_contDiffOn_and_bounds
    (hF8a : ∀ {n : ℕ} [NeZero n] {M : ℝ}, 1 ≤ M →
      ∃ C : ℝ, ∀ (U : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n) → ℝ),
        MongeAmpere.IsSmoothUniformlyConvexDomain U → ContDiffOn ℝ 4 v (closure U) →
        ConvexOn ℝ (closure U) v → (∀ x ∈ U, (fderiv ℝ (gradient v) x).det = 1) →
        (∀ x ∈ frontier U, v x = 0) → (∀ x ∈ U, |v x| + ‖gradient v x‖ ≤ M) →
        ∀ x ∈ U, |v x| * ‖fderiv ℝ (gradient v) x‖ ≤ C)
    (hF8b : ∀ {n : ℕ} [NeZero n] {lam Lam : ℝ}, 0 < lam → lam ≤ Lam →
      ∃ αbar C : ℝ, 0 < αbar ∧ αbar < 1 ∧
        ∀ (F : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → ℝ)
          (v : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ),
          ConcaveOn ℝ {A | IsSelfAdjoint A} F →
          (∀ A P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n), IsSelfAdjoint A →
            P.IsPositive → lam * ‖P‖ ≤ F (A + P) - F A ∧ F (A + P) - F A ≤ Lam * ‖P‖) →
          ContDiffOn ℝ 4 v (Metric.ball 0 1) →
          (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
            F (fderiv ℝ (gradient v) x) = 0) →
          (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, |v x| ≤ M) →
          ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
            ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
              ‖fderiv ℝ (gradient v) x - fderiv ℝ (gradient v) y‖ ≤
                C * (M + |F 0|) * dist x y ^ αbar)
    (hF9 : ∀ {n : ℕ} [NeZero n] {β θ : ℝ}, 0 < β → β < 1 → 0 < θ →
      ∃ C : ℝ, ∀ (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
        (g : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ),
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4), (a x).IsSymm) →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
          ∀ ξ : EuclideanSpace ℝ (Fin n),
            θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j ∧
              ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ θ⁻¹ * ‖ξ‖ ^ 2) →
        (∀ i j, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
          ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
            ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
              |a x i j| + |a y i j - a z i j| / dist y z ^ β ≤ θ⁻¹) →
        (∀ r : ℝ, r < 3 / 4 → ∃ C' : ℝ, MongeAmpere.HasC2AlphaBound (Metric.ball 0 r) g β C') →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
          ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) = 0) →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4), |g x| ≤ M) →
        MongeAmpere.HasC2AlphaBound (Metric.ball 0 (1 / 2)) g β (C * M))
    (hn : 2 ≤ n) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ θ αbar C : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 < αbar ∧ αbar < 1 ∧
      ∀ Ω : Set (EuclideanSpace ℝ (Fin n)), IsOpen Ω → Convex ℝ Ω → ball 0 1 ⊆ Ω →
      Ω ⊆ ball 0 n → ∀ w : EuclideanSpace ℝ (Fin n) → ℝ, IsWeakModelSolution Ω w →
      ∀ (τ : ℕ → ℝ) (Ωs : ℕ → Set (EuclideanSpace ℝ (Fin n)))
        (ws : ℕ → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ j, 0 < τ j) → Tendsto τ atTop (𝓝 0) → (∀ j, IsApproximatingDomain Ω (τ j) (Ωs j)) →
      (∀ j, IsApproximatingSolution (Ωs j) (ws j)) →
      ContDiffOn ℝ 3 w Ω ∧
      TendstoUniformlyOn ws w atTop {x ∈ Ω | ρ < infDist x (frontier Ω)} ∧
      TendstoUniformlyOn (fun j => gradient (ws j)) (gradient w) atTop
        {x ∈ Ω | ρ < infDist x (frontier Ω)} ∧
      TendstoUniformlyOn (fun j => fderiv ℝ (gradient (ws j))) (fderiv ℝ (gradient w)) atTop
        {x ∈ Ω | ρ < infDist x (frontier Ω)} ∧
      TendstoUniformlyOn (fun j => fderiv ℝ (fderiv ℝ (gradient (ws j))))
        (fderiv ℝ (fderiv ℝ (gradient w))) atTop {x ∈ Ω | ρ < infDist x (frontier Ω)} ∧
      ∀ x ∈ {x ∈ Ω | ρ < infDist x (frontier Ω)},
        (fderiv ℝ (gradient w) x).det = 1 ∧
        (∀ v, θ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient w) x v, v⟫_ℝ ∧
          ⟪fderiv ℝ (gradient w) x v, v⟫_ℝ ≤ θ⁻¹ * ‖v‖ ^ 2) ∧
        ‖fderiv ℝ (gradient w) x‖ ≤ θ⁻¹ ∧ ‖gradient w x‖ ≤ lemMGradBound n ρ ∧
        (∀ e e₂ e₃ : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 → ‖e₂‖ = 1 → ‖e₃‖ = 1 →
          |fderiv ℝ (fderiv ℝ (fderiv ℝ w)) x e e₂ e₃| ≤ C) ∧
        ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 → ∀ y ∈ ball x (ρ / 6), ∀ y' ∈ ball x (ρ / 6),
          ‖fderiv ℝ (fderiv ℝ fun z => fderiv ℝ w z e) y -
              fderiv ℝ (fderiv ℝ fun z => fderiv ℝ w z e) y'‖ ≤ C * dist y y' ^ αbar := by
  have hNZ : NeZero n := ⟨by omega⟩
  have hσ0 : 0 < ρ / 2 := by positivity
  have hσ1 : ρ / 2 < 1 := by linarith
  obtain ⟨θ, hθ0, hθ1, hstep3⟩ := exists_approximant_hessian_elliptic hF8a hn hρ0 hρ1
  obtain ⟨α, C, hα0, hα1, hstep5⟩ := exists_approximant_third_deriv_bound hF8a hF8b hF9 hn hρ0 hρ1
  refine ⟨θ, α, C, hθ0, hθ1, hα0, hα1,
    fun Ω hΩo hΩc hB1 hBn w hw τ Ωs ws hτ0 hτ hΩs hws => ?_⟩
  have hs : IsApproximatingSeq Ω τ Ωs ws := ⟨hτ0, hτ, hΩs, hws⟩
  have hne : Ω ≠ univ := MongeAmpere.ne_univ_of_isBounded (isBounded_ball.subset hBn)
  have hC3 := lemMSeq_contDiffOn_domain hF8a hF8b hF9 hn hΩo hΩc hB1 hBn hw hs
  have h1 := tendstoUniformlyOn_fderiv_approximatingSeq hF8a hn hΩo hΩc hB1 hBn hw hs hρ0 hρ1
  have h2 := tendstoUniformlyOn_hessian_approximatingSeq hF8a hF8b hF9 hn hΩo hΩc hB1 hBn hw hs hρ0 hρ1
  have h3 := tendstoUniformlyOn_fderiv_hessian_approximatingSeq hF8a hF8b hF9 hn hΩo hΩc hB1 hBn hw hs hρ0 hρ1
  have h3' := tendstoUniformlyOn_fderiv_hessian_approximatingSeq hF8a hF8b hF9 hn hΩo hΩc hB1 hBn hw hs hσ0 hσ1
  have hg := tendstoUniformlyOn_gradient_of_fderiv h1.2
  refine ⟨hC3, lemMSeq_tendstoUniformlyOn hn hΩo hΩc hB1 hBn hw hs hρ0 hρ1, hg, h2.2, h3.2,
    fun x hx => ?_⟩
  have hxΩ : x ∈ Ω := hx.1
  have hw3 : ContDiffAt ℝ 3 w x := hC3.contDiffAt (hΩo.mem_nhds hxΩ)
  have hev3 := hs.eventually hBn hw (by omega) hρ0
  have hev5 := hs.eventually hBn hw (by omega) hσ0
  have hsub := hs.eventually_subset (by omega) hρ0 hρ1
  have hsub' := hs.eventually_subset (by omega) hσ0 hσ1
  have tH : Tendsto (fun j => hessian (ws j) x) atTop (𝓝 (hessian w x)) := h2.2.tendsto_at hx
  have tG : Tendsto (fun j => gradient (ws j) x) atTop (𝓝 (gradient w x)) := hg.tendsto_at hx
  have tT : Tendsto (fun j => fderiv ℝ (hessian (ws j)) x) atTop
      (𝓝 (fderiv ℝ (hessian w) x)) := h3.2.tendsto_at hx
  have hS3 : ∀ᶠ j in atTop,
      (∀ v, θ * ‖v‖ ^ 2 ≤ ⟪hessian (ws j) x v, v⟫_ℝ ∧ ⟪hessian (ws j) x v, v⟫_ℝ ≤ θ⁻¹ * ‖v‖ ^ 2) ∧
        ‖hessian (ws j) x‖ ≤ θ⁻¹ ∧ ‖gradient (ws j) x‖ ≤ lemMGradBound n ρ := by
    filter_upwards [hev3] with j hj
    exact hstep3 Ω hΩo hΩc hB1 hBn w hw (τ j) hj.1 (Ωs j) (hΩs j) (ws j) (hws j) hj.2 x hx
  refine ⟨?_, fun v => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · -- `det D²w = 1`
    have hd := (ContinuousLinearMap.continuous_det.tendsto _).comp tH
    have hd' : Tendsto (fun j => (hessian (ws j) x).det) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hsub] with j hj
      exact ((hws j).2.2.1 x (hj hx)).symm
    exact tendsto_nhds_unique hd hd'
  · exact ge_of_tendsto (tendsto_inner_apply₁ tH v v) (hS3.mono fun j hj => (hj.1 v).1)
  · exact le_of_tendsto (tendsto_inner_apply₁ tH v v) (hS3.mono fun j hj => (hj.1 v).2)
  · exact le_of_tendsto ((continuous_norm.tendsto _).comp tH) (hS3.mono fun j hj => hj.2.1)
  · exact le_of_tendsto ((continuous_norm.tendsto _).comp tG) (hS3.mono fun j hj => hj.2.2)
  · -- the third-derivative bound
    intro e e₂ e₃ he he₂ he₃
    rw [← inner_fderiv_hessian_apply hw3]
    refine le_of_tendsto ((continuous_abs.tendsto _).comp (tendsto_inner_apply₂ tT e e₂ e₃)) ?_
    filter_upwards [hev5, hs.eventually_contDiffAt (by omega) hρ0 hρ1] with j hj hjc
    change |⟪fderiv ℝ (hessian (ws j)) x e e₂, e₃⟫_ℝ| ≤ C
    rw [inner_fderiv_hessian_apply (hjc x hx)]
    exact (hstep5 Ω hΩo hΩc hB1 hBn w hw (τ j) hj.1 (Ωs j) (hΩs j) (ws j) (hws j) hj.2 x hx e
      he).1 e₂ e₃ he₂ he₃
  · -- the Hölder bound for `D²(D_e w)`
    intro e he y hy y' hy'
    have hball : ball x (ρ / 6) ⊆ {x ∈ Ω | ρ / 2 < infDist x (frontier Ω)} :=
      (ball_subset_ball (show ρ / 6 ≤ ρ / 2 by linarith)).trans
        (ball_subset_lemMInner hΩo hne hσ0.le (show ρ / 2 + ρ / 2 ≤ ρ by linarith) hx)
    have hyU := hball hy
    have hy'U := hball hy'
    have hHj : ∀ᶠ j in atTop,
        ‖fderiv ℝ (fderiv ℝ fun z => fderiv ℝ (ws j) z e) y -
          fderiv ℝ (fderiv ℝ fun z => fderiv ℝ (ws j) z e) y'‖ ≤ C * dist y y' ^ α := by
      filter_upwards [hev5] with j hj
      exact (hstep5 Ω hΩo hΩc hB1 hBn w hw (τ j) hj.1 (Ωs j) (hΩs j) (ws j) (hws j) hj.2 x hx e
        he).2 y hy y' hy'
    have hK : 0 ≤ C * dist y y' ^ α := by
      obtain ⟨j, hj⟩ := hHj.exists
      exact (ContinuousLinearMap.opNorm_nonneg _).trans hj
    refine opNorm_le_of_unit_norm₂ hK fun u v hu hv => ?_
    have hval : ∀ (f : E → ℝ) (U : Set E), IsOpen U → ContDiffOn ℝ 3 f U → y ∈ U → y' ∈ U →
        (fderiv ℝ (fderiv ℝ fun z => fderiv ℝ f z e) y -
          fderiv ℝ (fderiv ℝ fun z => fderiv ℝ f z e) y') u v =
          ⟪fderiv ℝ (hessian f) y e u, v⟫_ℝ - ⟪fderiv ℝ (hessian f) y' e u, v⟫_ℝ := by
      intro f U hU hf hyU hy'U
      simp only [sub_apply]
      rw [fderiv_fderiv_dir_apply hU hf hyU, fderiv_fderiv_dir_apply hU hf hy'U,
        inner_fderiv_hessian_apply (hf.contDiffAt (hU.mem_nhds hyU)),
        inner_fderiv_hessian_apply (hf.contDiffAt (hU.mem_nhds hy'U))]
    rw [Real.norm_eq_abs, hval w Ω hΩo hC3 hyU.1 hy'U.1]
    have tY := tendsto_inner_apply₂ (h3'.2.tendsto_at hyU) e u v
    have tY' := tendsto_inner_apply₂ (h3'.2.tendsto_at hy'U) e u v
    refine le_of_tendsto ((continuous_abs.tendsto _).comp (tY.sub tY')) ?_
    filter_upwards [hHj, hsub'] with j hj hjs
    obtain ⟨ho, hc⟩ := hs.contDiffOn j
    change |⟪fderiv ℝ (hessian (ws j)) y e u, v⟫_ℝ - ⟪fderiv ℝ (hessian (ws j)) y' e u, v⟫_ℝ| ≤ _
    rw [← hval (ws j) (Ωs j) ho (hc.of_le (by simp)) (hjs hyU) (hjs hy'U)]
    have := ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (fderiv ℝ fun z => fderiv ℝ (ws j) z e) y -
      fderiv ℝ (fderiv ℝ fun z => fderiv ℝ (ws j) z e) y') u v
    rw [hu, hv, mul_one, mul_one, Real.norm_eq_abs] at this
    exact this.trans hj

end MongeAmpere

end
