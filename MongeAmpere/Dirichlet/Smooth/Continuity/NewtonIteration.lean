/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Smooth.Continuity.CofactorCoefficients
public import MongeAmpere.Dirichlet.Smooth.Continuity.C2AlphaCompactness
import MongeAmpere.Elliptic.LinearDirichlet.HalfBallLaplace
import MongeAmpere.Elliptic.LinearDirichlet.BoundaryFlattening
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The simplified Newton iteration

Part of the openness step of the continuity method for (F7). With `A₀ = D²w₀`,
`L v = linOp (cofCoeff w₀) 0 v = ∑ adj(A₀)ₗₖ D²v[eₖ, eₗ]` (the linearization of `det` at `A₀`) and a
right-hand side perturbation `g`, the fixed point problem `det (A₀ + D²v) = det A₀ + g`, `v = 0` on
`∂U`, is solved by the Picard iteration
`L v_{j+1} = newtonRhs w₀ g v_j = g - (det(A₀ + D²v_j) - det A₀ - L v_j)` (this is the Newton
iteration `w_{j+1} = w_j + L⁻¹(f_t - det D²w_j)`, written for `v_j = w_j - w₀`). The
quadratic remainder estimate `HolAlg.det_rem` makes it a contraction in `C^{2,α}(U)` for small
`C^{2,α}` radius `r` and small `‖g‖_α`; the limit is taken with `exists_limit_of_hasC2AlphaBound`
(no Banach space of Hölder functions).

## Main results

* `holAlg_d2Mat_of_hasC2AlphaBound`, `linOp_cofCoeff`, `holAlg_newtonRhs_sub`.
* `exists_newton_limit`: given the solution operator of `L` with its estimate, a solution
  `v ∈ C(closure U) ∩ C^{2,α}(U)` with `‖v‖_{C^{2,α}(U)} ≤ r` of
  `det (A₀ + D²v) = g + det A₀` in `U`, `v = 0` on `∂U`.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology MongeAmpere
open scoped InnerProductSpace ContDiff

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

theorem hasC2AlphaBound_zero_fun {U : Set E} (hUo : IsOpen U) {α : ℝ} :
    MongeAmpere.HasC2AlphaBound U (fun _ => (0 : ℝ)) α 0 := by
  refine ⟨hUo, contDiffOn_const, fun x _ y _ => ?_⟩
  have h0 : ‖(0 : E →L[ℝ] E →L[ℝ] ℝ)‖ = 0 := ContinuousLinearMap.opNorm_zero
  simp [h0]

theorem d2Mat_zero_fun (x : E) : d2Mat (fun _ => (0 : ℝ)) x = 0 := by
  ext i j; simp [d2Mat_apply]

/-- `C^α` bounds of the entries of `D²v` from a `C^{2,α}` bound. -/
theorem holAlg_d2Mat_of_hasC2AlphaBound {U : Set E} {v : E → ℝ} {α r : ℝ} (hr : 0 ≤ r)
    (hv : MongeAmpere.HasC2AlphaBound U v α r) (i j : Fin n) :
    HolAlg U (fun x => d2Mat v x i j) α (2 * r) := by
  refine HolAlg.of_cAlphaBound (fun x hx y hy => ⟨?_, ?_⟩) hr
  · obtain ⟨-, -, h3, -⟩ := hv.2.2 x hx y hy
    exact (abs_bilin_stdE_le _ i j).trans h3
  · obtain ⟨-, -, -, h4⟩ := hv.2.2 x hx y hy
    have := abs_bilin_stdE_le (fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y) i j
    simp only [sub_apply] at this
    exact this.trans h4

theorem d2Mat_sub_of_isOpen {U : Set E} (hUo : IsOpen U) {v v' : E → ℝ}
    (hv : ContDiffOn ℝ 2 v U) (hv' : ContDiffOn ℝ 2 v' U) {x : E} (hx : x ∈ U) (i j : Fin n) :
    d2Mat (fun y => v y - v' y) x i j = d2Mat v x i j - d2Mat v' x i j := by
  simp only [d2Mat_apply, fderiv_fderiv_sub_of_isOpen hUo hv hv' hx,
    sub_apply]

/-- The linearized operator `L v = ∑ adj(D²w₀)ₗₖ D²v[eₖ, eₗ]`. -/
theorem linOp_cofCoeff (w₀ v : E → ℝ) (x : E) :
    linOp (cofCoeff w₀) (fun _ => (0 : E)) v x =
      ∑ k, ∑ l, (d2Mat w₀ x).adjugate l k * d2Mat v x k l := by
  simp only [linOp, cofCoeff_apply, d2Mat_apply, PiLp.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero]

/-- Right-hand side of the iteration: `g - (det(A₀ + D²v) - det A₀ - L v)`. -/
@[expose] noncomputable def newtonRhs (w₀ g v : E → ℝ) (x : E) : ℝ :=
  g x - ((d2Mat w₀ x + d2Mat v x).det - (d2Mat w₀ x).det -
    ∑ k, ∑ l, (d2Mat w₀ x).adjugate l k * d2Mat v x k l)

theorem newtonRhs_zero_fun (w₀ g : E → ℝ) (x : E) : newtonRhs w₀ g (fun _ => 0) x = g x := by
  simp [newtonRhs, d2Mat_zero_fun]

/-- **Contraction estimate**: `‖newtonRhs v - newtonRhs v'‖_α ≤ C_R r δ`. -/
theorem holAlg_newtonRhs_sub {U : Set E} (hUo : IsOpen U) {w₀ g v v' : E → ℝ}
    {α M₀ r δ : ℝ} (hM₀ : 0 ≤ M₀) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ : 0 ≤ δ)
    (hA : ∀ i j, HolAlg U (fun x => d2Mat w₀ x i j) α M₀)
    (hv : MongeAmpere.HasC2AlphaBound U v α r)
    (hv' : MongeAmpere.HasC2AlphaBound U v' α r)
    (hvv : MongeAmpere.HasC2AlphaBound U (fun x => v x - v' x) α δ) :
    HolAlg U (fun x => newtonRhs w₀ g v x - newtonRhs w₀ g v' x) α
      ((Fintype.card (Equiv.Perm (Fin n)) * ((n : ℝ) ^ 2 * (M₀ + 3) ^ n * 4)) * r * δ) := by
  have hBB : ∀ k l, HolAlg U (fun x => d2Mat v x k l - d2Mat v' x k l) α (2 * δ) := fun k l =>
    (holAlg_d2Mat_of_hasC2AlphaBound hδ hvv k l).congr_set fun x hx =>
      d2Mat_sub_of_isOpen hUo hv.2.1 hv'.2.1 hx k l
  have h := HolAlg.det_rem (A := d2Mat w₀) (B := d2Mat v) (B' := d2Mat v') (N := M₀ + 3) hM₀
    (by positivity) (by positivity) (by linarith) hA
    (holAlg_d2Mat_of_hasC2AlphaBound hr0 hv) (holAlg_d2Mat_of_hasC2AlphaBound hr0 hv') hBB
  refine (h.neg.congr fun x => ?_).mono (le_of_eq (by ring))
  simp only [newtonRhs, mul_sub, Finset.sum_sub_distrib]
  ring

/-- The constant of the contraction estimate. -/
theorem newtonRemC_nonneg (M₀ : ℝ) (hM₀ : 0 ≤ M₀) :
    0 ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ((n : ℝ) ^ 2 * (M₀ + 3) ^ n * 4) := by
  positivity

/-- **The Newton–Picard limit.** -/
theorem exists_newton_limit {U : Set E} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUc : Convex ℝ U) {w₀ g : E → ℝ} {α M₀ G CL r : ℝ} (hα₀ : 0 < α) (hM₀ : 0 ≤ M₀)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hA : ∀ i j, HolAlg U (fun x => d2Mat w₀ x i j) α M₀) (hg : HolAlg U g α G)
    (hex : ∀ (h : E → ℝ) (K : ℝ), CAlphaBound U h α K → ∃ u : E → ℝ,
      ContinuousOn u (closure U) ∧ ContDiffOn ℝ 2 u U ∧
      (∀ x ∈ U, linOp (cofCoeff w₀) (fun _ => (0 : E)) u x = h x) ∧
      ∀ x ∈ frontier U, u x = 0)
    (hest : ∀ (u h : E → ℝ) (K : ℝ), ContinuousOn u (closure U) → ContDiffOn ℝ 2 u U →
      (∀ x ∈ U, linOp (cofCoeff w₀) (fun _ => (0 : E)) u x = h x) →
      (∀ x ∈ frontier U, u x = 0) → CAlphaBound U h α K →
      MongeAmpere.HasC2AlphaBound U u α (CL * K))
    (hGr : CL * G ≤ r / 2)
    (hCr : CL * ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ((n : ℝ) ^ 2 * (M₀ + 3) ^ n * 4)) *
      r ≤ 1 / 2) :
    ∃ v : E → ℝ, ContinuousOn v (closure U) ∧ MongeAmpere.HasC2AlphaBound U v α r ∧
      (∀ x ∈ U, (d2Mat w₀ x + d2Mat v x).det = g x + (d2Mat w₀ x).det) ∧
      ∀ x ∈ frontier U, v x = 0 := by
  set CR : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ((n : ℝ) ^ 2 * (M₀ + 3) ^ n * 4)
    with hCRdef
  have hCR : 0 ≤ CR := newtonRemC_nonneg M₀ hM₀
  set L : (E → ℝ) → E → ℝ := fun u => linOp (cofCoeff w₀) (fun _ => (0 : E)) u with hLdef
  set Good : (E → ℝ) → Prop := fun u => ContinuousOn u (closure U) ∧ ContDiffOn ℝ 2 u U ∧
    ∀ x ∈ frontier U, u x = 0 with hGood
  have hG0 : 0 ≤ G := hg.nonneg
  have h0 : MongeAmpere.HasC2AlphaBound U (fun _ => (0 : ℝ)) α 0 := hasC2AlphaBound_zero_fun hUo
  have hgood0 : Good fun _ => 0 :=
    ⟨continuousOn_const, contDiffOn_const, fun _ _ => rfl⟩
  -- bound of the right-hand side
  have hrhs : ∀ v s, 0 ≤ s → s ≤ r → MongeAmpere.HasC2AlphaBound U v α s →
      HolAlg U (newtonRhs w₀ g v) α (G + CR * r * s) := fun v s hs hsr hv => by
    have h1 := holAlg_newtonRhs_sub (g := g) hUo hM₀ hr0 hr1 hs hA
      (hasC2AlphaBound_mono_const hv hsr) (hasC2AlphaBound_mono_const h0 hr0)
      (hasC2AlphaBound_congr hv fun x _ => by simp)
    have h2 := hg.add h1
    refine h2.congr fun x => ?_
    rw [newtonRhs_zero_fun]; ring
  -- the step map
  have hstep : ∀ v : E → ℝ, ∃ u : E → ℝ, ∀ K, CAlphaBound U (newtonRhs w₀ g v) α K →
      Good u ∧ ∀ x ∈ U, L u x = newtonRhs w₀ g v x := fun v => by
    by_cases hK : ∃ K, CAlphaBound U (newtonRhs w₀ g v) α K
    · obtain ⟨K, hK⟩ := hK
      obtain ⟨u, hu1, hu2, hu3, hu4⟩ := hex _ K hK
      exact ⟨u, fun _ _ => ⟨⟨hu1, hu2, hu4⟩, hu3⟩⟩
    · exact ⟨fun _ => 0, fun K hK' => absurd ⟨K, hK'⟩ hK⟩
  choose step hstep using hstep
  have hS : ∀ v s, 0 ≤ s → s ≤ r → MongeAmpere.HasC2AlphaBound U v α s →
      Good (step v) ∧ (∀ x ∈ U, L (step v) x = newtonRhs w₀ g v x) ∧
        MongeAmpere.HasC2AlphaBound U (step v) α (r / 2 + s / 2) := by
    intro v s hs hsr hv
    have hb := hrhs v s hs hsr hv
    obtain ⟨hgood, hL⟩ := hstep v _ hb.cAlphaBound
    refine ⟨hgood, hL, hasC2AlphaBound_mono_const
      (hest _ _ _ hgood.1 hgood.2.1 hL hgood.2.2 hb.cAlphaBound) ?_⟩
    have : CL * (CR * r * s) ≤ s / 2 := by
      have := mul_le_mul_of_nonneg_right hCr hs
      nlinarith
    nlinarith
  have hD : ∀ v v' δ, 0 ≤ δ → Good v → Good v' → MongeAmpere.HasC2AlphaBound U v α r →
      MongeAmpere.HasC2AlphaBound U v' α r →
      MongeAmpere.HasC2AlphaBound U (fun x => v x - v' x) α δ →
      MongeAmpere.HasC2AlphaBound U (fun x => step v x - step v' x) α (δ / 2) := by
    intro v v' δ hδ hgv hgv' hv hv' hvv
    obtain ⟨hg1, hL1, hb1⟩ := hS v r hr0 le_rfl hv
    obtain ⟨hg2, hL2, hb2⟩ := hS v' r hr0 le_rfl hv'
    have hb := holAlg_newtonRhs_sub (g := g) hUo hM₀ hr0 hr1 hδ hA hv hv' hvv
    have hLu : ∀ x ∈ U, L (fun x => step v x - step v' x) x =
        newtonRhs w₀ g v x - newtonRhs w₀ g v' x := fun x hx => by
      simp only [hLdef]
      rw [linOp_sub _ _ (hg1.2.1.contDiffAt (hUo.mem_nhds hx))
        (hg2.2.1.contDiffAt (hUo.mem_nhds hx))]
      exact congrArg₂ (· - ·) (hL1 x hx) (hL2 x hx)
    have := hest _ _ _ (hg1.1.sub hg2.1) (hg1.2.1.sub hg2.2.1) hLu
      (fun x hx => by simp [hg1.2.2 x hx, hg2.2.2 x hx]) hb.cAlphaBound
    refine hasC2AlphaBound_mono_const this ?_
    have := mul_le_mul_of_nonneg_right hCr hδ
    nlinarith
  -- the iterates
  set seq : ℕ → E → ℝ := fun j => step^[j] fun _ => 0 with hseq
  have hsucc : ∀ j, seq (j + 1) = step (seq j) := fun j => by
    simp only [hseq]; exact Function.iterate_succ_apply' _ _ _
  have I1 : ∀ j, Good (seq j) ∧ MongeAmpere.HasC2AlphaBound U (seq j) α r := by
    intro j
    induction j with
    | zero => exact ⟨hgood0, hasC2AlphaBound_mono_const h0 hr0⟩
    | succ j ih =>
      obtain ⟨hg1, -, hb1⟩ := hS (seq j) r hr0 le_rfl ih.2
      rw [hsucc]
      exact ⟨hg1, hasC2AlphaBound_mono_const hb1 (by linarith)⟩
  have I2 : ∀ j, MongeAmpere.HasC2AlphaBound U (fun x => seq (j + 1) x - seq j x) α
      (r * (1 / 2) ^ (j + 1)) := by
    intro j
    induction j with
    | zero =>
      obtain ⟨-, -, hb1⟩ := hS (fun _ => 0) 0 le_rfl hr0 h0
      have e1 : seq (0 + 1) = step (fun _ => 0) := hsucc 0
      refine hasC2AlphaBound_congr (hasC2AlphaBound_mono_const hb1 (le_of_eq (by ring)))
        fun x _ => ?_
      rw [e1]; simp [hseq]
    | succ j ih =>
      have := hD (seq (j + 1)) (seq j) _ (by positivity) (I1 (j + 1)).1 (I1 j).1 (I1 (j + 1)).2
        (I1 j).2 ih
      refine hasC2AlphaBound_congr (hasC2AlphaBound_mono_const this (le_of_eq (by ring)))
        fun x _ => ?_
      rw [hsucc (j + 1), hsucc j]
  -- the limit
  obtain ⟨φ, hφ, v, hvc, hvb, hunif, hpt⟩ := exists_limit_of_hasC2AlphaBound hUb hUc hα₀
    (fun k => (I1 k).1.1) (fun k => (I1 k).2)
  refine ⟨v, hvc, hvb, fun x hx => ?_, fun x hx => ?_⟩
  · -- the equation
    set e : ℕ → ℝ := fun j => ∑ k, ∑ l, (d2Mat w₀ x).adjugate l k *
      (d2Mat (seq (j + 1)) x k l - d2Mat (seq j) x k l) with he
    have hj : ∀ j, (d2Mat w₀ x + d2Mat (seq j) x).det = g x + (d2Mat w₀ x).det - e j := by
      intro j
      have h1 := (hS (seq j) r hr0 le_rfl (I1 j).2).2.1 x hx
      rw [← hsucc] at h1
      simp only [hLdef, linOp_cofCoeff, newtonRhs] at h1
      simp only [he, mul_sub, Finset.sum_sub_distrib]
      linarith
    set c : ℝ := ∑ k, ∑ l, |(d2Mat w₀ x).adjugate l k| with hc
    have hent : ∀ j k l, |d2Mat (seq (j + 1)) x k l - d2Mat (seq j) x k l| ≤
        r * (1 / 2) ^ (j + 1) := fun j k l => by
      rw [← d2Mat_sub_of_isOpen hUo (I1 (j + 1)).1.2.1 (I1 j).1.2.1 hx]
      obtain ⟨-, -, h3, -⟩ := (I2 j).2.2 x hx x hx
      exact (abs_bilin_stdE_le _ k l).trans h3
    have hebound : ∀ j, ‖e j‖ ≤ c * r * (1 / 2) ^ (j + 1) := fun j => by
      rw [Real.norm_eq_abs, he]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [hc, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hent j k l) (abs_nonneg _)
    have hlim0 : Tendsto (fun j => c * r * (1 / 2 : ℝ) ^ (j + 1)) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).comp (tendsto_add_atTop_nat 1)
      simpa using this.const_mul (c * r)
    have he0 : Tendsto e atTop (𝓝 0) := squeeze_zero_norm hebound hlim0
    have h1 : Tendsto (fun k => (d2Mat w₀ x + d2Mat (seq (φ k)) x).det) atTop
        (𝓝 (g x + (d2Mat w₀ x).det)) := by
      have := (tendsto_const_nhds (x := g x + (d2Mat w₀ x).det)).sub
        (he0.comp hφ.tendsto_atTop)
      rw [sub_zero] at this
      exact this.congr fun k => (hj (φ k)).symm
    have hcont : Continuous fun M : E →L[ℝ] E →L[ℝ] ℝ =>
        (d2Mat w₀ x + Matrix.of fun i j => M (stdE i) (stdE j)).det := by
      refine Continuous.matrix_det (continuous_const.add ?_)
      exact continuous_pi fun i => continuous_pi fun j =>
        (continuous_id.clm_apply continuous_const).clm_apply continuous_const
    have h2 := (hcont.tendsto _).comp (hpt x hx).2
    exact tendsto_nhds_unique h2 h1
  · -- boundary values
    have h1 : Tendsto (fun k => seq (φ k) x) atTop (𝓝 (v x)) :=
      hunif.tendsto_at (frontier_subset_closure hx)
    refine tendsto_nhds_unique h1 ?_
    exact tendsto_const_nhds.congr fun k => ((I1 (φ k)).1.2.2 x hx).symm

end MongeAmpere

end
