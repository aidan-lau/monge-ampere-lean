/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Smooth.GlobalHolder.KrylovTools
public import MongeAmpere.Dirichlet.Smooth.GlobalHolder.KrylovGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.IntegrableOn
import MongeAmpere.Elliptic.EvansKrylov.MeasureEstimate
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Krylov boundary lemma, one-step oscillation decay of `φ / (-ρ)`

Step B1 of the global `C^{2,α}` estimate along the continuity path.

Fix Krylov geometric data `KrylovGeom U ρ δ g G M`, `xb ∈ ∂U`, `r` small, `θ = g / (9 (3g + G))`.

* `krylov_one_sided` (boundary weak Harnack): a nonnegative supersolution `tr (a D²v) ≤ F` in
  `U ∩ B_{3r}(xb)` whose `L^ε` mean on `B_{r/9}(xb - r ν(xb))` is `≳ X^ε` satisfies
  `v ≥ (c₁ X / r - C₁ F r) (-ρ)` on `U ∩ B_{θ r}(xb)`. Proof: weak Harnack
  (`weak_harnack_lower`) in the interior ball `B_r(xb - r ν(xb))`, then for each `z` the Hopf
  annulus barrier (`annulus_lower_bound`) in the interior ball `B_r(z - (r - s) ν(z))`,
  `s = -ρ(z) / (2 |∇ρ(z)|)`, whose core `B_{r/18}` lies in `B_{r/9}(xb - r ν(xb))`.
* `krylov_decay_step`: if `m (-ρ) ≤ φ ≤ M' (-ρ)` on `U ∩ B_{3r}(xb)`, `|tr (a D²φ)| ≤ F₀`, `φ = 0`
  on `∂U`, then on `U ∩ B_{θ r}(xb)` the bounds improve to `[m'', M'']` with
  `M'' - m'' ≤ γ (M' - m) + C₂ r (F₀ + |m| + |M'|)`, `γ < 1`. Apply `krylov_one_sided` to
  `φ - m (-ρ)` or `M' (-ρ) - φ`, whichever has the larger `L^ε` mean.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace ENNReal

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_mem_inter_ball_of_mem_frontier {U : Set E} {xb : E} (hxb : xb ∈ frontier U)
    {ε : ℝ} (hε : 0 < ε) : ∃ z ∈ U, z ∈ ball xb ε := by
  obtain ⟨z, hzU, hz⟩ := Metric.mem_closure_iff.1 (frontier_subset_closure hxb) ε hε
  exact ⟨z, hzU, by rw [mem_ball, dist_comm]; exact hz⟩

/-- Final algebra of `krylov_one_sided`. -/
private theorem one_sided_algebra {κ cH X F r d s μ' Gp g nl : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r)
    (hF : 0 ≤ F) (hGp : 0 < Gp) (hg : 0 < g) (hnl : 0 < nl) (hd : 0 ≤ d)
    (hμ' : cH * X - F * r ^ 2 / (2 * nl) ≤ μ') (hμ'0 : 0 ≤ μ') (hs1 : d / (2 * Gp) ≤ s)
    (hs2 : s ≤ d / (2 * g)) :
    (κ * cH / (2 * Gp) * X / r - (κ / (4 * Gp * nl) + 1 / (2 * g * nl)) * F * r) * d ≤
      κ * μ' * s / r - F * r * s / nl := by
  have heq : (κ * cH / (2 * Gp) * X / r - (κ / (4 * Gp * nl) + 1 / (2 * g * nl)) * F * r) * d =
      κ / r * (cH * X - F * r ^ 2 / (2 * nl)) * (d / (2 * Gp)) - F * r / nl * (d / (2 * g)) := by
    field_simp; ring
  rw [heq]
  have hκr : 0 ≤ κ / r := div_nonneg hκ hr.le
  have h1 : κ / r * (cH * X - F * r ^ 2 / (2 * nl)) * (d / (2 * Gp)) ≤
      κ / r * μ' * (d / (2 * Gp)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ' hκr) (by positivity)
  have h2 : κ / r * μ' * (d / (2 * Gp)) ≤ κ / r * μ' * s :=
    mul_le_mul_of_nonneg_left hs1 (mul_nonneg hκr hμ'0)
  have h3 : F * r / nl * s ≤ F * r / nl * (d / (2 * g)) :=
    mul_le_mul_of_nonneg_left hs2 (by positivity)
  have h4 : κ * μ' * s / r - F * r * s / nl = κ / r * μ' * s - F * r / nl * s := by ring
  rw [h4]; linarith

/-- **Boundary weak Harnack** (one-sided step of the Krylov boundary lemma). -/
theorem krylov_one_sided [NeZero n] {U : Set E} {ρ : E → ℝ} {δ g G M : ℝ}
    (hK : KrylovGeom U ρ δ g G M) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ ε c₁ C₁ : ℝ, 0 < ε ∧ 0 < c₁ ∧ 0 ≤ C₁ ∧ ∀ xb ∈ frontier U, ∀ r : ℝ, 0 < r → 2 * r ≤ δ →
      4 * M * r ≤ g → ∀ (v : E → ℝ) (a : E → E →L[ℝ] E) (F X : ℝ), 0 ≤ F → 0 < X →
      ContinuousOn v (closure U) → (∀ x ∈ U, ContDiffAt ℝ 2 v x) →
      (∀ x ∈ closure U ∩ ball xb (3 * r), 0 ≤ v x) →
      (∀ x ∈ U ∩ ball xb (3 * r),
        EllipticCoeff lam Lam (a x) ∧ traceComp (a x) (hessian v x) ≤ F) →
      ENNReal.ofReal (X ^ ε) * volume (ball (xb - r • KrylovGeom.nrm ρ xb) (r / 9)) ≤
        2 * ∫⁻ x in ball (xb - r • KrylovGeom.nrm ρ xb) (r / 9), ENNReal.ofReal (v x ^ ε) →
      ∀ z ∈ U ∩ ball xb (g / (9 * (3 * g + G)) * r),
        (c₁ * X / r - C₁ * F * r) * (-ρ z) ≤ v z := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  obtain ⟨κ, hκ, hAnn⟩ := annulus_lower_bound (n := n) hlam hLam
  obtain ⟨ε, cH, hε, hcH, hWH⟩ := weak_harnack_lower (n := n) (Lam := Lam) hlam
  have hg := hK.g_pos
  have hM0 := hK.M_pos
  set Gp : ℝ := |G| + g with hGp
  have hGp0 : 0 < Gp := by positivity
  refine ⟨ε, κ * cH / (2 * Gp), κ / (4 * Gp * (n * lam)) + 1 / (2 * g * (n * lam)), hε,
    by positivity, by positivity, ?_⟩
  intro xb hxb r hr h2r hMr v a F X hF hX hvc hv2 hv0 hLv hint z hz
  have hgG : g ≤ G := hK.g_le_G ⟨xb, hxb⟩
  have h3gG : 0 < 3 * g + G := by linarith
  have h9 : 0 < 9 * (3 * g + G) := by linarith
  set θ : ℝ := g / (9 * (3 * g + G)) with hθ
  have hθ0 : 0 < θ := div_pos hg h9
  have hθeq : θ * (3 * g + G) = g / 9 := by rw [hθ]; field_simp; exact div_self (by linarith)
  have hθG : θ * G ≤ g / 9 := by
    rw [← hθeq]
    have : 0 ≤ θ * (3 * g) := mul_nonneg hθ0.le (by linarith)
    have h2 : θ * (3 * g + G) = θ * (3 * g) + θ * G := by ring
    linarith
  have hθ1 : θ ≤ 1 / 27 := by
    rw [hθ, div_le_iff₀ h9]; linarith
  have hθr : θ * r ≤ r := mul_le_of_le_one_left hr.le (by linarith)
  have hxbc : xb ∈ closure U := frontier_subset_closure hxb
  have hδ0 := hK.δ_pos
  have hrδ : r ≤ δ := by linarith
  -- the base interior ball at `xb`
  have hgxb : g ≤ ‖gradient ρ xb‖ := hK.grad_ge xb hxb xb (mem_closedBall_self hδ0.le)
  have hgne₀ : gradient ρ xb ≠ 0 := norm_ne_zero_iff.1 (hg.trans_le hgxb).ne'
  set y₀ : E := xb - r • KrylovGeom.nrm ρ xb with hy₀
  have hIB0 := hK.interior_ball hxbc hgxb (s := 0) h2r hMr le_rfl hr.le
    (by rw [mul_zero]; exact hg.le)
    (by rw [hK.zero xb hxb]; ring)
  rw [sub_zero, ← hy₀] at hIB0
  have hy₀xb : ‖y₀ - xb‖ = r := by
    rw [hy₀, sub_sub_cancel_left, norm_neg, norm_smul, KrylovGeom.norm_nrm hgne₀,
      Real.norm_eq_abs, abs_of_pos hr, mul_one]
  have hcl₀ : closedBall y₀ r ⊆ closure U := by
    rw [← closure_ball y₀ hr.ne']; exact closure_mono fun x hx => (hIB0 x hx).1
  have hball₀ : ∀ x ∈ closedBall y₀ r, x ∈ ball xb (3 * r) := fun x hx => by
    rw [mem_ball, dist_eq_norm]
    have := mem_closedBall.1 hx; rw [dist_eq_norm] at this
    calc ‖x - xb‖ ≤ ‖x - y₀‖ + ‖y₀ - xb‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < 3 * r := by rw [hy₀xb]; linarith
  have hWH' := hWH y₀ r F X v a hr hF hX (hvc.mono hcl₀)
    (fun x hx => hv2 x (hIB0 x hx).1) (fun x hx => hv0 x ⟨hcl₀ hx, hball₀ x hx⟩)
    (fun x hx => hLv x ⟨(hIB0 x hx).1, hball₀ x (ball_subset_closedBall hx)⟩) hint
  set μ : ℝ := cH * X - F * r ^ 2 / (2 * n * lam) with hμ
  -- the point `z`
  obtain ⟨hzU, hzb⟩ := hz
  have hzxb : ‖z - xb‖ < θ * r := by rw [← dist_eq_norm]; exact hzb
  have hzδ : z ∈ closedBall xb δ := by
    rw [mem_closedBall, dist_eq_norm]; linarith
  have hgz : g ≤ ‖gradient ρ z‖ := hK.grad_ge xb hxb z hzδ
  set N : ℝ := ‖gradient ρ z‖ with hN
  have hN0 : 0 < N := hg.trans_le hgz
  have hgne : gradient ρ z ≠ 0 := norm_ne_zero_iff.1 hN0.ne'
  have hNG : N ≤ Gp := (hK.grad_le xb hxbc z hzδ).trans (by rw [hGp]; linarith [le_abs_self G])
  set d : ℝ := -ρ z with hd
  have hd0 : 0 < d := by have := hK.neg z hzU; linarith
  have hdG : d ≤ G * (θ * r) := by
    have h1 := hK.lip hxbc hzδ
    rw [hK.zero xb hxb, sub_zero] at h1
    have h2 : d ≤ |ρ z| := by rw [hd]; exact neg_le_abs _
    have h3 : G * ‖z - xb‖ ≤ G * (θ * r) :=
      mul_le_mul_of_nonneg_left hzxb.le (hg.le.trans hgG)
    linarith
  set s : ℝ := d / (2 * N) with hs
  have hs0 : 0 < s := by positivity
  have hsg : s ≤ d / (2 * g) := div_le_div_of_nonneg_left hd0.le (by positivity) (by linarith)
  have hsGp : d / (2 * Gp) ≤ s := div_le_div_of_nonneg_left hd0.le (by positivity) (by linarith)
  have hs18 : s ≤ r / 18 := by
    refine hsg.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h1 : θ * G * r ≤ g / 9 * r := mul_le_mul_of_nonneg_right hθG hr.le
    have h2 : G * (θ * r) = θ * G * r := by ring
    linarith
  have hsr : s ≤ r := by linarith
  have hMs : M * s ≤ g := by
    have := mul_le_mul_of_nonneg_left hsr hM0.le; linarith
  have hρz : ρ z = -(2 * ‖gradient ρ z‖ * s) := by
    rw [← hN, hs]; field_simp; rw [hd]; ring
  have hIB := hK.interior_ball (subset_closure hzU) hgz h2r hMr hs0.le hsr hMs hρz
  set y : E := z - (r - s) • KrylovGeom.nrm ρ z with hy
  have hzy : ‖z - y‖ = r - s := by
    rw [hy, sub_sub_cancel, norm_smul, KrylovGeom.norm_nrm hgne, Real.norm_eq_abs,
      abs_of_nonneg (by linarith), mul_one]
  -- `‖y - y₀‖ ≤ r / 18`
  have hyy₀ : ‖y - y₀‖ ≤ r / 18 := by
    have heq : y - y₀ = (z - xb) + s • KrylovGeom.nrm ρ z -
        r • (KrylovGeom.nrm ρ z - KrylovGeom.nrm ρ xb) := by
      rw [hy, hy₀, smul_sub, sub_smul]; abel
    have hnn : ‖KrylovGeom.nrm ρ z - KrylovGeom.nrm ρ xb‖ ≤ 2 * (M * ‖z - xb‖) / g := by
      have h1 := norm_normalize_sub_normalize_le hgne hgne₀
      have h2 := hK.grad_lip hxbc hzδ
      rw [KrylovGeom.nrm_def, KrylovGeom.nrm_def]
      exact h1.trans (div_le_div₀ (by positivity) (by linarith) hg hgz)
    have hr2 : r * (2 * (M * ‖z - xb‖) / g) ≤ ‖z - xb‖ / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hg]
      have h1 : r * (2 * (M * ‖z - xb‖)) = 4 * M * r * ‖z - xb‖ / 2 := by ring
      have h2 := mul_le_mul_of_nonneg_right hMr (norm_nonneg (z - xb))
      rw [h1]; linarith
    have hns : ‖s • KrylovGeom.nrm ρ z‖ = s := by
      rw [norm_smul, KrylovGeom.norm_nrm hgne, Real.norm_eq_abs, abs_of_pos hs0, mul_one]
    have hnr : ‖r • (KrylovGeom.nrm ρ z - KrylovGeom.nrm ρ xb)‖ ≤ ‖z - xb‖ / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      exact (mul_le_mul_of_nonneg_left hnn hr.le).trans hr2
    have hsθ : s ≤ G * (θ * r) / (2 * g) :=
      hsg.trans (div_le_div_of_nonneg_right hdG (by positivity))
    have hfin : 3 / 2 * (θ * r) + G * (θ * r) / (2 * g) = r / 18 := by
      have h1 : 3 / 2 * (θ * r) + G * (θ * r) / (2 * g) = θ * (3 * g + G) * r / (2 * g) := by
        field_simp
      rw [h1, hθeq]; field_simp; ring
    rw [heq]
    calc ‖z - xb + s • KrylovGeom.nrm ρ z - r • (KrylovGeom.nrm ρ z - KrylovGeom.nrm ρ xb)‖
        ≤ ‖z - xb + s • KrylovGeom.nrm ρ z‖ +
          ‖r • (KrylovGeom.nrm ρ z - KrylovGeom.nrm ρ xb)‖ := norm_sub_le _ _
      _ ≤ ‖z - xb‖ + s + ‖z - xb‖ / 2 := by
          have := norm_add_le (z - xb) (s • KrylovGeom.nrm ρ z); rw [hns] at this; linarith
      _ ≤ r / 18 := by linarith
  have hcore : ∀ x ∈ closedBall y (r / 18), max μ 0 ≤ v x := by
    intro x hx
    have hx₀ : x ∈ closedBall y₀ (r / 9) := by
      rw [mem_closedBall, dist_eq_norm]
      have := mem_closedBall.1 hx; rw [dist_eq_norm] at this
      calc ‖x - y₀‖ ≤ ‖x - y‖ + ‖y - y₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ r / 9 := by linarith
    have hxr : x ∈ closedBall y₀ r := closedBall_subset_closedBall (by linarith) hx₀
    refine max_le ?_ (hv0 x ⟨hcl₀ hxr, hball₀ x hxr⟩)
    have := hWH' x hx₀; rw [hμ]; exact this
  have hclB : closedBall y r ⊆ closure U := by
    rw [← closure_ball y hr.ne']; exact closure_mono fun x hx => (hIB x hx).1
  have hballB : ∀ x ∈ closedBall y r, x ∈ ball xb (3 * r) := fun x hx => by
    rw [mem_ball, dist_eq_norm]
    have := mem_closedBall.1 hx; rw [dist_eq_norm] at this
    calc ‖x - xb‖ ≤ ‖x - y‖ + ‖y - z‖ + ‖z - xb‖ := by
          have h1 := norm_sub_le_norm_sub_add_norm_sub x y xb
          have h2 := norm_sub_le_norm_sub_add_norm_sub y z xb
          linarith
      _ < 3 * r := by rw [norm_sub_rev y z, hzy]; linarith
  have hzball : z ∈ ball y r := by rw [mem_ball, dist_eq_norm, hzy]; linarith
  have hz18 : r / 18 < ‖z - y‖ := by rw [hzy]; linarith
  have hAnn' := hAnn y r F (max μ 0) v a hr hF (le_max_right _ _) (hvc.mono hclB)
    (fun x hx => hv2 x (hIB x hx).1)
    (fun x hx => hv0 x ⟨hclB (sphere_subset_closedBall hx), hballB x (sphere_subset_closedBall hx)⟩)
    hcore (fun x hx => hLv x ⟨(hIB x hx).1, hballB x (ball_subset_closedBall hx)⟩) z hzball hz18
  rw [hzy, show r - (r - s) = s by ring] at hAnn'
  have halg := one_sided_algebra (κ := κ) (cH := cH) (X := X) (F := F) (r := r) (d := d) (s := s)
    (μ' := max μ 0) (Gp := Gp) (g := g) (nl := n * lam) hκ.le hr hF hGp0 hg (by positivity)
    hd0.le (by rw [show (2 : ℝ) * (n * lam) = 2 * n * lam by ring, ← hμ]; exact le_max_left _ _)
    (le_max_right _ _) hsGp hsg
  calc (κ * cH / (2 * Gp) * X / r - (κ / (4 * Gp * (n * lam)) + 1 / (2 * g * (n * lam))) * F * r)
        * (-ρ z) ≤ κ * max μ 0 * s / r - F * r * s / (n * lam) := halg
    _ ≤ v z := hAnn'

/-- The base interior ball `B_r(x̄ - r ν(x̄))` at a boundary point. -/
theorem krylov_base_ball {U : Set E} {ρ : E → ℝ} {δ g G M : ℝ} (hK : KrylovGeom U ρ δ g G M)
    {xb : E} (hxb : xb ∈ frontier U) {r : ℝ} (hr : 0 < r) (h2r : 2 * r ≤ δ)
    (hMr : 4 * M * r ≤ g) :
    ∀ x : E, x ∈ ball (xb - r • KrylovGeom.nrm ρ xb) r →
      x ∈ U ∧ ρ x ≤ -(g / 2) * (r - ‖x - (xb - r • KrylovGeom.nrm ρ xb)‖) := by
  have hgx : g ≤ ‖gradient ρ xb‖ := hK.grad_ge xb hxb xb (mem_closedBall_self hK.δ_pos.le)
  have h := hK.interior_ball (frontier_subset_closure hxb) hgx (s := 0) h2r hMr le_rfl hr.le
    (by rw [mul_zero]; exact hK.g_pos.le) (by rw [hK.zero xb hxb]; ring)
  rwa [sub_zero] at h

/-- Splitting a lower bound for the `L^ε` mean of a sum. -/
private theorem lintegral_split {s : Set E} (hs : MeasurableSet s) {f₁ f₂ : E → ℝ≥0∞}
    (hf₁ : AEMeasurable f₁ (volume.restrict s)) {c : ℝ≥0∞} (hc : ∀ x ∈ s, c ≤ f₁ x + f₂ x) :
    c * volume s ≤ 2 * (∫⁻ x in s, f₁ x) ∨ c * volume s ≤ 2 * (∫⁻ x in s, f₂ x) := by
  have h1 : c * volume s ≤ (∫⁻ x in s, f₁ x) + ∫⁻ x in s, f₂ x := by
    rw [← setLIntegral_const]
    exact (setLIntegral_mono' hs hc).trans (le_of_eq (lintegral_add_left' hf₁ f₂))
  rcases le_total (∫⁻ x in s, f₁ x) (∫⁻ x in s, f₂ x) with h | h
  · right; rw [two_mul]; exact h1.trans (add_le_add h le_rfl)
  · left; rw [two_mul]; exact h1.trans (add_le_add le_rfl h)

private theorem aemeasurable_ofReal_rpow {s : Set E} (hs : MeasurableSet s) {v : E → ℝ}
    (hv : ContinuousOn v s) {ε : ℝ} (hε : 0 < ε) :
    AEMeasurable (fun x => ENNReal.ofReal (v x ^ ε)) (volume.restrict s) :=
  ContinuousOn.aemeasurable (f := fun x => ENNReal.ofReal (v x ^ ε))
    (ENNReal.continuous_ofReal.comp_continuousOn (hv.rpow_const fun _ _ => Or.inr hε.le)) hs

/-- Trace bound for `D²v = D²φ + k D²ρ`. -/
private theorem traceComp_add_smul_le {lam Lam : ℝ} (hlam : 0 ≤ lam) {a A B : E →L[ℝ] E}
    (ha : EllipticCoeff lam Lam a) (hB : IsSelfAdjoint B) {k F₀ K : ℝ}
    (hA : |traceComp a A| ≤ F₀) (hBK : ‖B‖ ≤ K) (hLam : 0 ≤ Lam) :
    traceComp a (A + k • B) ≤ F₀ + |k| * (n * Lam * K) := by
  rw [traceComp_add_right, traceComp_smul_right]
  have h1 := abs_traceComp_le hlam ha hB
  have h2 : |traceComp a B| ≤ n * Lam * K :=
    h1.trans (mul_le_mul_of_nonneg_left hBK (by positivity))
  have h3 : k * traceComp a B ≤ |k| * (n * Lam * K) := by
    calc k * traceComp a B ≤ |k * traceComp a B| := le_abs_self _
      _ = |k| * |traceComp a B| := abs_mul _ _
      _ ≤ |k| * (n * Lam * K) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have h4 := (abs_le.1 hA).2
  linarith

/-- **One-step decay** of the oscillation of `φ / (-ρ)` at a boundary point. -/
theorem krylov_decay_step [NeZero n] {U : Set E} {ρ : E → ℝ} {δ g G M : ℝ}
    (hK : KrylovGeom U ρ δ g G M) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ γ C₂ : ℝ, 0 ≤ γ ∧ γ < 1 ∧ 0 ≤ C₂ ∧ ∀ xb ∈ frontier U, ∀ r : ℝ, 0 < r → 2 * r ≤ δ →
      4 * M * r ≤ g → ∀ (φ : E → ℝ) (a : E → E →L[ℝ] E) (F₀ m M' : ℝ), 0 ≤ F₀ →
      ContinuousOn φ (closure U) → (∀ x ∈ U, ContDiffAt ℝ 2 φ x) →
      (∀ x ∈ frontier U, φ x = 0) →
      (∀ x ∈ U ∩ ball xb (3 * r),
        EllipticCoeff lam Lam (a x) ∧ |traceComp (a x) (hessian φ x)| ≤ F₀) →
      (∀ x ∈ U ∩ ball xb (3 * r), m * (-ρ x) ≤ φ x ∧ φ x ≤ M' * (-ρ x)) →
      ∃ m'' M'' : ℝ, m ≤ m'' ∧ m'' ≤ M'' ∧ M'' ≤ M' ∧
        (∀ x ∈ U ∩ ball xb (g / (9 * (3 * g + G)) * r),
          m'' * (-ρ x) ≤ φ x ∧ φ x ≤ M'' * (-ρ x)) ∧
        M'' - m'' ≤ γ * (M' - m) + C₂ * r * (F₀ + |m| + |M'|) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hLam0 : 0 ≤ Lam := hlam.le.trans hLam
  obtain ⟨ε, c₁, C₁, hε, hc₁, hC₁, hOS⟩ := krylov_one_sided hK hlam hLam
  have hg := hK.g_pos
  have hM0 := hK.M_pos
  set c : ℝ := min (c₁ * g / 8) (1 / 2) with hc
  have hc0 : 0 < c := lt_min (by positivity) (by norm_num)
  have hc1 : c ≤ 1 / 2 := min_le_right _ _
  have hcc : c ≤ c₁ * g / 8 := min_le_left _ _
  set K : ℝ := n * Lam * M with hKdef
  have hK0 : 0 ≤ K := by positivity
  refine ⟨1 - c, C₁ * (1 + K), by linarith, by linarith, by positivity, ?_⟩
  intro xb hxb r hr h2r hMr φ a F₀ m M' hF₀ hφc hφ2 hφ0 hLφ hmM
  have hgG : g ≤ G := hK.g_le_G ⟨xb, hxb⟩
  set θ : ℝ := g / (9 * (3 * g + G)) with hθ
  have hθ3 : θ * r ≤ 3 * r := by
    have : θ ≤ 3 := by rw [hθ, div_le_iff₀ (by linarith)]; linarith
    exact mul_le_mul_of_nonneg_right this hr.le
  have hsub : ∀ x ∈ U ∩ ball xb (θ * r), x ∈ U ∩ ball xb (3 * r) := fun x hx =>
    ⟨hx.1, ball_subset_ball hθ3 hx.2⟩
  have hd : ∀ x ∈ U, 0 < -ρ x := fun x hx => by have := hK.neg x hx; linarith
  -- `m ≤ M'`
  obtain ⟨z₀, hz₀U, hz₀b⟩ := exists_mem_inter_ball_of_mem_frontier hxb (by positivity : 0 < 3 * r)
  have hmM' : m ≤ M' := by
    have h := hmM z₀ ⟨hz₀U, hz₀b⟩
    exact le_of_mul_le_mul_right (h.1.trans h.2) (hd z₀ hz₀U)
  have hRHS : 0 ≤ C₁ * (1 + K) * r * (F₀ + |m| + |M'|) := by positivity
  rcases hmM'.eq_or_lt with heq | hlt
  · refine ⟨m, M', le_rfl, hmM', le_rfl, fun x hx => hmM x (hsub x hx), ?_⟩
    have : M' - m = 0 := by linarith
    rw [this, mul_zero, zero_add]; exact hRHS
  -- the two nonnegative supersolutions
  have hρ2 : ∀ x ∈ U, ContDiffAt ℝ 2 ρ x := fun x hx =>
    hK.smooth x (subset_closure hx) x (mem_closedBall_self hK.δ_pos.le)
  have hρc : ContinuousOn ρ (closure U) := fun x hx =>
    (hK.smooth x hx x (mem_closedBall_self hK.δ_pos.le)).continuousAt.continuousWithinAt
  have hhess : ∀ x ∈ U, ‖hessian ρ x‖ ≤ M := fun x hx =>
    hK.hess x (subset_closure hx) x (mem_closedBall_self hK.δ_pos.le)
  set F : ℝ := F₀ + (|m| + |M'|) * K with hF
  have hF0 : 0 ≤ F := by positivity
  have hFle : F ≤ (1 + K) * (F₀ + |m| + |M'|) := by
    have : 0 ≤ K * F₀ := mul_nonneg hK0 hF₀
    have e : (1 + K) * (F₀ + |m| + |M'|) = F₀ + (|m| + |M'|) * K + (|m| + |M'| + K * F₀) := by
      ring
    rw [hF, e]; linarith [abs_nonneg m, abs_nonneg M']
  have hfr : ∀ x ∈ closure U, x ∉ U → φ x = 0 ∧ ρ x = 0 := fun x hx hxU => by
    have : x ∈ frontier U := by rw [hK.isOpen.frontier_eq]; exact ⟨hx, hxU⟩
    exact ⟨hφ0 x this, hK.zero x this⟩
  set v₁ : E → ℝ := fun x => φ x + m * ρ x with hv₁
  set v₂ : E → ℝ := fun x => (-M') * ρ x + (-1) * φ x with hv₂
  have hv₁c : ContinuousOn v₁ (closure U) := hφc.add (continuousOn_const.mul hρc)
  have hv₂c : ContinuousOn v₂ (closure U) :=
    (continuousOn_const.mul hρc).add (continuousOn_const.mul hφc)
  have hv₁2 : ∀ x ∈ U, ContDiffAt ℝ 2 v₁ x := fun x hx =>
    (hφ2 x hx).add (contDiffAt_const.mul (hρ2 x hx))
  have hv₂2 : ∀ x ∈ U, ContDiffAt ℝ 2 v₂ x := fun x hx =>
    (contDiffAt_const.mul (hρ2 x hx)).add (contDiffAt_const.mul (hφ2 x hx))
  have hv₁0 : ∀ x ∈ closure U ∩ ball xb (3 * r), 0 ≤ v₁ x := by
    intro x hx
    by_cases hxU : x ∈ U
    · have := (hmM x ⟨hxU, hx.2⟩).1; simp only [hv₁]; linarith
    · obtain ⟨h1, h2⟩ := hfr x hx.1 hxU; simp only [hv₁, h1, h2]; ring_nf; rfl
  have hv₂0 : ∀ x ∈ closure U ∩ ball xb (3 * r), 0 ≤ v₂ x := by
    intro x hx
    by_cases hxU : x ∈ U
    · have := (hmM x ⟨hxU, hx.2⟩).2; simp only [hv₂]; linarith
    · obtain ⟨h1, h2⟩ := hfr x hx.1 hxU; simp only [hv₂, h1, h2]; ring_nf; rfl
  have hL₁ : ∀ x ∈ U ∩ ball xb (3 * r),
      EllipticCoeff lam Lam (a x) ∧ traceComp (a x) (hessian v₁ x) ≤ F := by
    intro x hx
    obtain ⟨hax, hφx⟩ := hLφ x hx
    refine ⟨hax, ?_⟩
    rw [hv₁, hessian_add (hφ2 x hx.1) (contDiffAt_const.mul (hρ2 x hx.1)),
      hessian_const_mul (hρ2 x hx.1)]
    refine (traceComp_add_smul_le hlam.le hax (isSelfAdjoint_hessian (hρ2 x hx.1)) hφx
      (hhess x hx.1) hLam0).trans ?_
    have e : (|m| + |M'|) * K = |m| * K + |M'| * K := by ring
    have : 0 ≤ |M'| * K := mul_nonneg (abs_nonneg _) hK0
    rw [hF, e]; linarith
  have hL₂ : ∀ x ∈ U ∩ ball xb (3 * r),
      EllipticCoeff lam Lam (a x) ∧ traceComp (a x) (hessian v₂ x) ≤ F := by
    intro x hx
    obtain ⟨hax, hφx⟩ := hLφ x hx
    refine ⟨hax, ?_⟩
    rw [hv₂, hessian_add (contDiffAt_const.mul (hρ2 x hx.1)) (contDiffAt_const.mul (hφ2 x hx.1)),
      hessian_const_mul (hρ2 x hx.1), hessian_const_mul (hφ2 x hx.1), add_comm]
    have hφx' : |traceComp (a x) ((-1 : ℝ) • hessian φ x)| ≤ F₀ := by
      rw [traceComp_smul_right, abs_mul, abs_neg, abs_one, one_mul]; exact hφx
    refine (traceComp_add_smul_le hlam.le hax (isSelfAdjoint_hessian (hρ2 x hx.1)) hφx'
      (hhess x hx.1) hLam0).trans ?_
    have e : (|m| + |M'|) * K = |m| * K + |M'| * K := by ring
    have : 0 ≤ |m| * K := mul_nonneg (abs_nonneg _) hK0
    rw [hF, abs_neg, e]; linarith
  -- the dichotomy on `B_{r/9}(x̄ - r ν(x̄))`
  set y₀ : E := xb - r • KrylovGeom.nrm ρ xb with hy₀
  have hbase := krylov_base_ball hK hxb hr h2r hMr
  have hy₀x : ‖y₀ - xb‖ = r := by
    have hgne : gradient ρ xb ≠ 0 := norm_ne_zero_iff.1
      (hg.trans_le (hK.grad_ge xb hxb xb (mem_closedBall_self hK.δ_pos.le))).ne'
    rw [hy₀, sub_sub_cancel_left, norm_neg, norm_smul, KrylovGeom.norm_nrm hgne,
      Real.norm_eq_abs, abs_of_pos hr, mul_one]
  set Y : ℝ := (M' - m) * g * r / 8 with hY
  have hY0 : 0 < Y := by have : 0 < M' - m := by linarith
                         positivity
  have hpt : ∀ x ∈ ball y₀ (r / 9), ENNReal.ofReal (Y ^ ε) ≤
      ENNReal.ofReal (v₁ x ^ ε) + ENNReal.ofReal (v₂ x ^ ε) := by
    intro x hx
    have hxr : x ∈ ball y₀ r := ball_subset_ball (by linarith) hx
    obtain ⟨hxU, hρx⟩ := hbase x hxr
    have hx3 : x ∈ ball xb (3 * r) := by
      rw [mem_ball, dist_eq_norm]
      have := mem_ball.1 hx; rw [dist_eq_norm] at this
      calc ‖x - xb‖ ≤ ‖x - y₀‖ + ‖y₀ - xb‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < 3 * r := by rw [hy₀x]; linarith
    have hdx : g * r / 4 ≤ -ρ x := by
      have := mem_ball.1 hx; rw [dist_eq_norm] at this
      have h1 : g / 2 * (8 * r / 9) ≤ g / 2 * (r - ‖x - y₀‖) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e : g / 2 * (8 * r / 9) = 4 / 9 * (g * r) := by ring
      have : 0 ≤ g * r := by positivity
      linarith
    have hsum : v₁ x + v₂ x = (M' - m) * (-ρ x) := by simp only [hv₁, hv₂]; ring
    have h1 := hv₁0 x ⟨subset_closure hxU, hx3⟩
    have h2 := hv₂0 x ⟨subset_closure hxU, hx3⟩
    have h3 : 2 * Y ≤ v₁ x + v₂ x := by
      rw [hsum, hY]
      have := mul_le_mul_of_nonneg_left hdx (by linarith : 0 ≤ M' - m)
      have e : 2 * ((M' - m) * g * r / 8) = (M' - m) * (g * r / 4) := by ring
      linarith
    rcases le_total Y (v₁ x) with h | h
    · exact le_add_right (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hY0.le h hε.le))
    · have h' : Y ≤ v₂ x := by linarith
      exact le_add_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hY0.le h' hε.le))
  have hball_sub : ball y₀ (r / 9) ⊆ U := fun x hx =>
    (hbase x (ball_subset_ball (by linarith) hx)).1
  have hv₁cb : ContinuousOn v₁ (ball y₀ (r / 9)) := fun x hx =>
    (hv₁2 x (hball_sub hx)).continuousAt.continuousWithinAt
  have hY' : c₁ * Y / r = c₁ * g / 8 * (M' - m) := by rw [hY]; field_simp
  have hCFr : C₁ * F * r ≤ C₁ * (1 + K) * r * (F₀ + |m| + |M'|) := by
    have := mul_le_mul_of_nonneg_left hFle hC₁
    calc C₁ * F * r ≤ C₁ * ((1 + K) * (F₀ + |m| + |M'|)) * r :=
          mul_le_mul_of_nonneg_right this hr.le
      _ = C₁ * (1 + K) * r * (F₀ + |m| + |M'|) := by ring
  have hcM : c * (M' - m) ≤ c₁ * g / 8 * (M' - m) :=
    mul_le_mul_of_nonneg_right hcc (by linarith)
  rcases lintegral_split measurableSet_ball (aemeasurable_ofReal_rpow measurableSet_ball hv₁cb hε)
    hpt with hA | hA
  · -- `φ - m (-ρ)` has the larger mean: raise the lower bound
    have hOS' := hOS xb hxb r hr h2r hMr v₁ a F Y hF0 hY0 hv₁c hv₁2 hv₁0 hL₁ hA
    rw [hY'] at hOS'
    refine ⟨max m (m + c * (M' - m) - C₁ * F * r), M', le_max_left _ _, max_le hmM' ?_, le_rfl,
      fun x hx => ⟨?_, (hmM x (hsub x hx)).2⟩, ?_⟩
    · have : c * (M' - m) ≤ M' - m := mul_le_of_le_one_left (by linarith) (by linarith)
      have : 0 ≤ C₁ * F * r := by positivity
      linarith
    · rw [max_mul_of_nonneg _ _ (hd x hx.1).le]
      refine max_le (hmM x (hsub x hx)).1 ?_
      have h1 := hOS' x hx
      have h3 : (c * (M' - m) - C₁ * F * r) * -ρ x ≤
          (c₁ * g / 8 * (M' - m) - C₁ * F * r) * -ρ x :=
        mul_le_mul_of_nonneg_right (by linarith) (hd x hx.1).le
      have e1 : (m + c * (M' - m) - C₁ * F * r) * -ρ x =
          (c * (M' - m) - C₁ * F * r) * -ρ x - m * ρ x := by ring
      simp only [hv₁] at h1
      linarith
    · have hmax := le_max_right m (m + c * (M' - m) - C₁ * F * r)
      have e2 : M' - (m + c * (M' - m) - C₁ * F * r) = (1 - c) * (M' - m) + C₁ * F * r := by
        ring
      linarith
  · -- `M' (-ρ) - φ` has the larger mean: lower the upper bound
    have hOS' := hOS xb hxb r hr h2r hMr v₂ a F Y hF0 hY0 hv₂c hv₂2 hv₂0 hL₂ hA
    rw [hY'] at hOS'
    refine ⟨m, min M' (M' - c * (M' - m) + C₁ * F * r), le_rfl, le_min hmM' ?_, min_le_left _ _,
      fun x hx => ⟨(hmM x (hsub x hx)).1, ?_⟩, ?_⟩
    · have : c * (M' - m) ≤ M' - m := mul_le_of_le_one_left (by linarith) (by linarith)
      have : 0 ≤ C₁ * F * r := by positivity
      linarith
    · rw [min_mul_of_nonneg _ _ (hd x hx.1).le]
      refine le_min (hmM x (hsub x hx)).2 ?_
      have h1 := hOS' x hx
      have h3 : (c₁ * g / 8 * (M' - m) - C₁ * F * r) * -ρ x ≥
          (c * (M' - m) - C₁ * F * r) * -ρ x :=
        mul_le_mul_of_nonneg_right (by linarith) (hd x hx.1).le
      have e1 : (M' - c * (M' - m) + C₁ * F * r) * -ρ x =
          -(M' * ρ x) - (c * (M' - m) - C₁ * F * r) * -ρ x := by ring
      simp only [hv₂] at h1
      linarith
    · have hmin := min_le_right M' (M' - c * (M' - m) + C₁ * F * r)
      have e2 : M' - c * (M' - m) + C₁ * F * r - m = (1 - c) * (M' - m) + C₁ * F * r := by
        ring
      linarith

end MongeAmpere

end
