/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.ModelSolution.Approximants
public import MongeAmpere.StrictConvexity.Barrier
import MongeAmpere.Viscosity.Basic
import MongeAmpere.Viscosity.Stability
import MongeAmpere.Convex.ConvexGeometry
import MongeAmpere.Convex.LipschitzMinkowski
import MongeAmpere.Basic.DetPositive
import MongeAmpere.Viscosity.ClassicalSolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lemma M, Step 3 (first part): the level domains `U_j`

The first part of Step 3 of the proof of Lemma M (`w2p:lemM:step3#level-domain`): for `σ ∈ (0, 1)`
and `j` large, the level set `U_j = {x ∈ Ω^j : w_j(x) < -σ/(4n)}` is a smooth uniformly convex
domain in the sense of the public class `MongeAmpere.IsSmoothUniformlyConvexDomain` (defining
function `v_j = w_j + σ/(4n)` on `O = Ω^j`), contains `Ω_σ`, and `|v_j| + |∇v_j| ≤ M_σ` on `U_j`.

"`j` large" is expressed by the two conditions of the source's `j₀(σ)`: `τ_j < σ/(4n)` and
`|w| ≤ η_j ≤ σ/(8n)` on `∂Ω^j`. The second depends on `Ω` through the modulus of continuity of
`w` (`lemM_eq_wj_eta`); the constants `d_σ = lemMDist n σ` and `M_σ = lemMGradBound n σ` depend
only on `n` and `σ`.

## Main results

* `levelDomain_isSmoothUniformlyConvex` (`w2p:lemM:step3#level-domain`).
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace ContDiff

variable {n : ℕ}

/-- The distance `d_σ = (σ / (4 C_{β_n} n^{3 - β_n}))^{1/β_n}` of Lemma M, Step 3
(`w2p:lemM:step3#level-domain`). -/
@[expose] noncomputable def lemMDist (n : ℕ) (σ : ℝ) : ℝ :=
  (σ / (4 * holderBarrierConst n (betaN n) * (n : ℝ) ^ (3 - betaN n))) ^ (1 / betaN n)

/-- The bound `M_σ = n² + n² / d_σ` of Lemma M, Step 3 (`w2p:lemM:step3#level-domain`). -/
@[expose] noncomputable def lemMGradBound (n : ℕ) (σ : ℝ) : ℝ :=
  (n : ℝ) ^ 2 + (n : ℝ) ^ 2 / lemMDist n σ

theorem lemMDist_pos (hn : 1 ≤ n) {σ : ℝ} (hσ : 0 < σ) : 0 < lemMDist n σ := by
  have hb := holderBarrierConst_pos n (betaN_pos n) (betaN_lt_one n)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact Real.rpow_pos_of_pos (div_pos hσ (by positivity)) _

theorem one_le_lemMGradBound (hn : 1 ≤ n) {σ : ℝ} (hσ : 0 < σ) : 1 ≤ lemMGradBound n σ := by
  have hd := lemMDist_pos hn hσ
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold lemMGradBound
  have : 0 ≤ (n : ℝ) ^ 2 / lemMDist n σ := by positivity
  nlinarith

/-- The Hessian of `w + c` is the Hessian of `w`, everywhere. -/
theorem gradient_add_const' (w : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) :
    gradient (fun x => w x + c) = gradient w := by
  funext x
  simp only [gradient, fderiv_add_const]

/-- **Lemma M, Step 3, the level domains** (`w2p:lemM:step3#level-domain`). Let `n ≥ 2`, `Ω`
normalized, `w` the function of Step 2, `0 < σ < 1`, `Ωj` a domain as in Step 1 at a scale
`τ < σ/(4n)`, `w_j` the solution of (F7) on `Ωj`, and suppose `|w| ≤ σ/(8n)` on `∂Ωj`. Then
`U_j = {x ∈ Ωj : w_j x < -σ/(4n)}` is open and convex, contains `Ω_σ`, has `closure U_j ⊆ Ωj`,
and is a smooth uniformly convex domain; `v_j = w_j + σ/(4n)` is `C^∞` on `Ωj ⊇ closure U_j`,
convex on `closure U_j`, with `det D²v_j = 1` in `U_j` and `v_j = 0` on `∂U_j`; every point of
`U_j` has `dist(x, ∂Ωj) ≥ d_σ`, and `|v_j| + |∇v_j| ≤ M_σ` in `U_j`. -/
theorem levelDomain_isSmoothUniformlyConvex (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hB1 : ball 0 1 ⊆ Ω) (hBn : Ω ⊆ ball 0 n)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : IsWeakModelSolution Ω w) {σ : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ < 1) {τ : ℝ} (hτσ : τ < σ / (4 * n)) {Ωj : Set (EuclideanSpace ℝ (Fin n))}
    (hΩj : IsApproximatingDomain Ω τ Ωj) {wj : EuclideanSpace ℝ (Fin n) → ℝ}
    (hwj : IsApproximatingSolution Ωj wj) (hη : ∀ x ∈ frontier Ωj, |w x| ≤ σ / (8 * n)) :
    IsOpen {x ∈ Ωj | wj x < -(σ / (4 * n))} ∧ Convex ℝ {x ∈ Ωj | wj x < -(σ / (4 * n))} ∧
      {x ∈ Ω | σ < infDist x (frontier Ω)} ⊆ {x ∈ Ωj | wj x < -(σ / (4 * n))} ∧
      closure {x ∈ Ωj | wj x < -(σ / (4 * n))} ⊆ Ωj ∧
      MongeAmpere.IsSmoothUniformlyConvexDomain {x ∈ Ωj | wj x < -(σ / (4 * n))} ∧
      ContDiffOn ℝ ∞ (fun x => wj x + σ / (4 * n)) Ωj ∧
      ConvexOn ℝ (closure {x ∈ Ωj | wj x < -(σ / (4 * n))}) (fun x => wj x + σ / (4 * n)) ∧
      (∀ x ∈ {x ∈ Ωj | wj x < -(σ / (4 * n))},
        (fderiv ℝ (gradient fun x => wj x + σ / (4 * n)) x).det = 1) ∧
      (∀ x ∈ frontier {x ∈ Ωj | wj x < -(σ / (4 * n))}, wj x + σ / (4 * n) = 0) ∧
      (∀ x ∈ {x ∈ Ωj | wj x < -(σ / (4 * n))}, lemMDist n σ ≤ infDist x (frontier Ωj)) ∧
      ∀ x ∈ {x ∈ Ωj | wj x < -(σ / (4 * n))},
        |wj x + σ / (4 * n)| + ‖gradient (fun x => wj x + σ / (4 * n)) x‖ ≤ lemMGradBound n σ := by
  have hNZ : NeZero n := ⟨by omega⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  set c : ℝ := σ / (4 * n) with hc
  have hc0 : 0 < c := by positivity
  set U := {x ∈ Ωj | wj x < -c} with hU
  have hwjbd := lemM_eq_wj hn hΩo hΩc hB1 hBn hw hΩj hwj hη
  have hwdist := lemM_eq_wdist hn hΩo hΩc hB1 hBn hw
  obtain ⟨⟨hΩjo, hΩjne, hΩjb, hΩjc, -⟩, -, hclΩ, -, hsub⟩ := id hΩj
  obtain ⟨hC, hcv, hdet, hbd0⟩ := id hwj
  have hΩjΩ : Ωj ⊆ Ω := subset_closure.trans hclΩ
  have hCΩj : ContDiffOn ℝ ∞ wj Ωj := hC.mono subset_closure
  have hcont : ContinuousOn wj (closure Ωj) := hC.continuousOn
  have hCat : ∀ x ∈ Ωj, ContDiffAt ℝ 2 wj x := fun x hx =>
    (hCΩj.contDiffAt (hΩjo.mem_nhds hx)).of_le (by simp)
  -- `U` is open and convex
  have hUo : IsOpen U :=
    (hcont.mono subset_closure).isOpen_inter_preimage hΩjo isOpen_Iio
  have hUc : Convex ℝ U := (hcv.subset subset_closure hΩjc).convex_lt _
  -- `Ω_σ ⊆ U`
  have hσU : {x ∈ Ω | σ < infDist x (frontier Ω)} ⊆ U := by
    rintro x ⟨hxΩ, hxσ⟩
    have hxj : x ∈ Ωj := hsub σ hσ0 hσ1 hτσ ⟨hxΩ, hxσ⟩
    refine ⟨hxj, ?_⟩
    have h1 := (hwjbd x hxj).2.1
    have h2 := (hwdist x hxΩ).2
    have h3 : -(infDist x (frontier Ω)) / (2 * n) < -σ / (2 * n) := by
      rw [div_lt_div_iff_of_pos_right (by positivity)]; linarith
    have h4 : σ / (8 * n) < c := by
      rw [hc, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h5 : -σ / (2 * n) + σ / (8 * n) ≤ -c := by
      rw [hc]; field_simp; nlinarith
    linarith
  -- `closure U ⊆ Ωj`
  have hclU_le : ∀ x ∈ closure U, x ∈ closure Ωj ∧ wj x ≤ -c := by
    intro x hx
    have hx' : x ∈ closure Ωj := closure_mono (sep_subset _ _) hx
    refine ⟨hx', ?_⟩
    exact le_on_closure (f := wj) (g := fun _ => -c) (fun y (hy : y ∈ U) => hy.2.le)
      (hcont.mono (closure_mono (sep_subset _ _))) continuousOn_const hx
  have hclU : closure U ⊆ Ωj := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := hclU_le x hx
    by_contra hxn
    have hfr : x ∈ frontier Ωj := by rw [hΩjo.frontier_eq]; exact ⟨hx1, hxn⟩
    rw [hbd0 x hfr] at hx2
    linarith
  have hfrU : ∀ x ∈ frontier U, x ∈ Ωj ∧ wj x = -c := by
    intro x hx
    have hxcl := frontier_subset_closure hx
    have hxΩj := hclU hxcl
    refine ⟨hxΩj, le_antisymm (hclU_le x hxcl).2 ?_⟩
    rw [hUo.frontier_eq] at hx
    by_contra h
    exact hx.2 ⟨hxΩj, not_le.1 h⟩
  -- `0 ∈ Ω_σ`, so `U` is nonempty
  have h0σ : (0 : EuclideanSpace ℝ (Fin n)) ∈ {x ∈ Ω | σ < infDist x (frontier Ω)} := by
    refine ⟨hB1 (mem_ball_self one_pos), ?_⟩
    have hne : Ω ≠ univ := MongeAmpere.ne_univ_of_isBounded (isBounded_ball.subset hBn)
    have hfne := MongeAmpere.frontier_nonempty_of_ne_univ hne (hB1 (mem_ball_self one_pos))
    refine hσ1.trans_le ((le_infDist hfne).2 fun y hy => ?_)
    rw [dist_comm, dist_zero_right]
    rw [hΩo.frontier_eq] at hy
    by_contra h
    exact hy.2 (hB1 (mem_ball_zero_iff.2 (not_le.1 h)))
  have hUne : U.Nonempty := ⟨0, hσU h0σ⟩
  have hgrad := gradient_add_const' wj c
  -- Lemma A(c) and Lemma 1B: `w_j ≥ -C n^{2-β} dist^β`
  have hLE : DetHessianLE Ωj wj 1 :=
    detHessianLE_of_classical hΩjo (hCΩj.of_le (by simp)) fun x hx => by
      rw [hessian_def, hdet x hx]
  have h1B := neg_barrierConst_mul_rpow_le (R := n) (Lam := 1) hnpos one_pos hΩjo hΩjc
    (hΩjΩ.trans hBn) hcont hLE hbd0
  set β := betaN n with hβ
  set Cb := holderBarrierConst n β with hCb
  have hβ0 : 0 < β := betaN_pos n
  have hCb0 : 0 < Cb := holderBarrierConst_pos n hβ0 (betaN_lt_one n)
  have hdist : ∀ x ∈ U, lemMDist n σ ≤ infDist x (frontier Ωj) := by
    intro x hx
    have h1 := h1B x hx.1
    rw [Real.one_rpow, mul_one] at h1
    have h2 := hx.2
    set D := infDist x (frontier Ωj) with hD
    have hD0 : 0 ≤ D := infDist_nonneg
    have hnβ : 0 < (n : ℝ) ^ (2 - β) := Real.rpow_pos_of_pos hnpos _
    -- `σ / (4n) < C n^{2-β} D^β`
    have h3 : c < Cb * (n : ℝ) ^ (2 - β) * D ^ β := by linarith
    have h4 : σ / (4 * Cb * (n : ℝ) ^ (3 - β)) < D ^ β := by
      have e : (n : ℝ) ^ (3 - β) = (n : ℝ) ^ (2 - β) * n := by
        rw [show (3 : ℝ) - β = (2 - β) + 1 by ring, Real.rpow_add hnpos, Real.rpow_one]
      rw [e, div_lt_iff₀ (by positivity)]
      rw [hc, div_lt_iff₀ (by positivity)] at h3
      nlinarith
    unfold lemMDist
    rw [← hβ, ← hCb]
    have h5 : (σ / (4 * Cb * (n : ℝ) ^ (3 - β))) ^ (1 / β) ≤ (D ^ β) ^ (1 / β) :=
      Real.rpow_le_rpow (by positivity) h4.le (by positivity)
    rwa [← Real.rpow_mul hD0, mul_one_div_cancel hβ0.ne', Real.rpow_one] at h5
  have hdpos := lemMDist_pos (n := n) (by omega) hσ0
  refine ⟨hUo, hUc, hσU, hclU, ⟨hUo, hUne, hΩjb.subset (sep_subset _ _), hUc, ?_⟩,
    hCΩj.add contDiffOn_const, (hcv.subset (closure_mono (sep_subset _ _))
      hUc.closure).add_const _, ?_, ?_, hdist, ?_⟩
  · -- the defining function `v_j = w_j + c` on `O = Ωj`
    refine ⟨Ωj, fun x => wj x + c, hΩjo, hclU, hCΩj.add contDiffOn_const, ?_, ?_⟩
    · ext x; simp only [hU, mem_ofPred_eq]; constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
    intro x hx
    obtain ⟨hxΩj, hwx⟩ := hfrU x hx
    rw [hgrad]
    refine ⟨?_, fun v hv _ => ?_⟩
    · -- `∇w_j(x) ⋅ (x_m - x) < 0` at a minimum point `x_m`
      obtain ⟨xm, hxm, hmin⟩ := hΩjb.isCompact_closure.exists_isMinOn hΩjne.closure hcont
      obtain ⟨y, hy⟩ := hUne
      have hlt : wj xm < wj x := by
        have := hmin (subset_closure hy.1)
        have := hy.2
        simp only [mem_ofPred_eq] at *
        linarith
      have hsupp := convexOn_gradient_support hcv (subset_closure hxΩj) hxm
        ((hCat x hxΩj).differentiableAt (by simp))
      intro h0
      rw [h0, inner_zero_left, add_zero] at hsupp
      linarith
    · obtain ⟨κ, hκ, hκle⟩ := lemM_step2_hessian_pos hΩjo hwj x hxΩj
      have := hκle v
      have : 0 < ‖v‖ := norm_pos_iff.2 hv
      change 0 < ⟪hessian wj x v, v⟫_ℝ
      have : 0 < κ * ‖v‖ ^ 2 := by positivity
      linarith
  · intro x hx
    rw [hgrad]
    exact hdet x hx.1
  · intro x hx
    rw [(hfrU x hx).2]; ring
  · intro x hx
    rw [hgrad]
    obtain ⟨hl, hu, hlo, hup⟩ := hwjbd x hx.1
    -- the gradient bound from (F1)
    have hball : ball x (lemMDist n σ) ⊆ Ωj :=
      (ball_subset_ball (hdist x hx)).trans
        (MongeAmpere.ball_infDist_frontier_subset hΩjo
          (MongeAmpere.ne_univ_of_isBounded hΩjb) hx.1)
    have hosc : ∀ y ∈ Ωj, ∀ z ∈ Ωj, wj y - wj z ≤ (n : ℝ) ^ 2 / 2 := by
      intro y hy z hz
      have := (hwjbd y hy).2.2.2
      have := (hwjbd z hz).2.2.1
      linarith
    have hg := MongeAmpere.norm_le_div_of_forall_inner_le hdpos hball hosc
      fun y hy => convexOn_gradient_support (hcv.subset subset_closure hΩjc) hx.1 hy
        ((hCat x hx.1).differentiableAt (by simp))
    have hg' : (n : ℝ) ^ 2 / 2 / lemMDist n σ ≤ (n : ℝ) ^ 2 / lemMDist n σ := by
      apply div_le_div_of_nonneg_right _ hdpos.le; nlinarith
    have habs : |wj x + c| ≤ (n : ℝ) ^ 2 := by
      rw [abs_le]
      have : c ≤ 1 / 8 := by
        rw [hc, div_le_iff₀ (by positivity)]; nlinarith
      constructor <;> nlinarith
    unfold lemMGradBound
    linarith

end MongeAmpere

end
