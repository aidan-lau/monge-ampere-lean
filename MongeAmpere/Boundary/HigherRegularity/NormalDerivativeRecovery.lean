/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.HigherRegularity.DifferenceQuotientEquation
import MongeAmpere.Basic.Determinant.CofactorBounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Normal derivative recovery on the closure of the flattened domain -/

public section

open Set Matrix Finset Filter
open scoped Topology ContDiff

namespace MongeAmpere

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

set_option hygiene false in
local notation "e" => (fun k : Fin d => (EuclideanSpace.single k (1 : ℝ) : E))

private theorem contDiffOn_det_of_entries {S : Set E} {m : ℕ∞ω} {A : E → Mat}
    (hA : ∀ i j, ContDiffOn ℝ m (fun x => A x i j) S) :
    ContDiffOn ℝ m (fun x => (A x).det) S := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
    (contDiffOn_prod fun i _ => hA (σ i) i)

/-- The normal entry inherits the regularity of the other Hessian entries and the
determinant right-hand side when its cofactor stays nonzero. All regularity is on the same
domain `S`, which may include the flat boundary. -/
theorem contDiffOn_normal_diagonal_of_det_update {S : Set E} {m : ℕ∞ω} (n : Fin d)
    {A : E → Mat} {t b : E → ℝ} (hA : ∀ i j, ContDiffOn ℝ m (fun x => A x i j) S)
    (hb : ContDiffOn ℝ m b S) (hcof : ∀ x ∈ S, (A x).adjugate n n ≠ 0)
    (hdet : ∀ x ∈ S, ((A x).updateRow n (Function.update (A x n) n (t x))).det = b x) :
    ContDiffOn ℝ m t S := by
  classical
  have hD : ContDiffOn ℝ m (fun x => (A x).det) S := contDiffOn_det_of_entries hA
  have hC : ContDiffOn ℝ m (fun x => (A x).adjugate n n) S := by
    simp only [Matrix.adjugate_apply]
    apply contDiffOn_det_of_entries (A := fun x => (A x).updateRow n (Pi.single n (1 : ℝ)))
    intro i j
    by_cases hij : i = n
    · subst i
      simp only [Matrix.updateRow_self]
      exact contDiffOn_const
    · simpa only [Matrix.updateRow_ne hij] using hA i j
  exact ((hA n n).add ((hb.sub hD).div hC hcof)).congr
    fun x hx => normal_diagonal_eq_of_det_update (A x) (hcof x hx) (hdet x hx)

private theorem euclidean_eq_sum_basis (a : E) : a = ∑ i, a i • e i := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

/-- The regularity of all within-domain Hessian entries implies regularity of the
whole Hessian in the operator norm. -/
theorem contDiffOn_of_within_hessian_entries {S : Set E} {m : ℕ} (hS : UniqueDiffOn ℝ S)
    {f : E → ℝ} (hf : ContDiffOn ℝ 2 f S)
    (hentry : ∀ i j, ContDiffOn ℝ m
      (fun x => fderivWithin ℝ (fderivWithin ℝ f S) S x (e i) (e j)) S) :
    ContDiffOn ℝ ((m : ℕ∞ω) + 1 + 1) f S := by
  let G := fderivWithin ℝ f S
  let H := fderivWithin ℝ G S
  let p (i : Fin d) : E →L[ℝ] ℝ := EuclideanSpace.proj i
  let A (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
    ∑ i, ∑ j, H x (e i) (e j) • (p i).smulRight (p j)
  have hA : ContDiffOn ℝ m A S := by
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (hentry i j).smul_const ((p i).smulRight (p j))
  have hEq (x : E) : H x = A x := by
    ext1 a
    ext1 b
    conv_lhs => rw [euclidean_eq_sum_basis a, euclidean_eq_sum_basis b]
    simp only [A, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, p,
      ContinuousLinearMap.smulRight_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change b j * (a i * H x (e i) (e j)) = H x (e i) (e j) * (a i * b j)
    ring
  have hH : ContDiffOn ℝ m H S := hA.congr fun x _ => hEq x
  have hG : ContDiffOn ℝ 1 G S := hf.fderivWithin hS (by norm_num)
  have hG₂ : ContDiffOn ℝ ((m : ℕ∞ω) + 1) G S := by
    rw [contDiffOn_succ_iff_fderivWithin hS]
    exact ⟨hG.differentiableOn one_ne_zero, by simp, hH⟩
  rw [contDiffOn_succ_iff_fderivWithin hS]
  exact ⟨hf.differentiableOn two_ne_zero, by simp, hG₂⟩

/-- A twice differentiable function has one further derivative on the closure if every
within-domain Hessian entry does. This repackages the scalar estimates into a derivative in
the operator norm. -/
theorem contDiffOn_three_of_within_hessian_entries {S : Set E} (hS : UniqueDiffOn ℝ S)
    {f : E → ℝ} (hf : ContDiffOn ℝ 2 f S)
    (hentry : ∀ i j, ContDiffOn ℝ 1
      (fun x => fderivWithin ℝ (fderivWithin ℝ f S) S x (e i) (e j)) S) :
    ContDiffOn ℝ 3 f S := by
  have h := contDiffOn_of_within_hessian_entries (m := 1) hS hf hentry
  norm_num at h
  exact h

private theorem contDiffOn_tangential_hessian_entries {U : Set E} {m : ℕ} (hU : IsOpen U)
    (hc : Convex ℝ U) (hne : U.Nonempty) (n : Fin d) {f : E → ℝ}
    (hf : ContDiffOn ℝ 2 f (closure U))
    (htan : ∀ j : Fin d, j ≠ n → ContDiffOn ℝ ((m : ℕ∞ω) + 1)
      (fun x => fderivWithin ℝ f (closure U) x (e j)) (closure U))
    (i j : Fin d) (hij : i ≠ n ∨ j ≠ n) : ContDiffOn ℝ (m : ℕ∞ω)
      (fun x => fderivWithin ℝ (fderivWithin ℝ f (closure U)) (closure U) x (e i) (e j))
      (closure U) := by
  let S := closure U
  let G := fderivWithin ℝ f S
  let H := fderivWithin ℝ G S
  have hSopen : U ⊆ interior S := interior_maximal subset_closure hU
  have hS := uniqueDiffOn_convex hc.closure (hne.mono hSopen)
  have hsymm (x) (hx : x ∈ S) (i j : Fin d) : H x (e i) (e j) = H x (e j) (e i) := by
    exact (hf x hx).isSymmSndFDerivWithinAt (by simp) hS (closure_mono hSopen hx) hx (e i) (e j)
  have hreg (j : Fin d) (hjn : j ≠ n) (i : Fin d) :
      ContDiffOn ℝ (m : ℕ∞ω) (fun x => H x (e i) (e j)) S := by
    let ev := ContinuousLinearMap.apply ℝ ℝ (e j)
    have hDer := (htan j hjn).fderivWithin hS (m := (m : ℕ∞ω)) le_rfl
    have hEval := hDer.clm_apply (g := fun _ => e i) contDiffOn_const
    refine hEval.congr fun x hx => ?_
    change H x (e i) (e j) = fderivWithin ℝ (ev ∘ G) S x (e i)
    have hG : DifferentiableWithinAt ℝ G S x :=
      ((hf.fderivWithin hS (m := 1) (by norm_num)) x hx).differentiableWithinAt one_ne_zero
    rw [ev.fderivWithin_comp_left hG (hS x hx)]
    rfl
  rcases hij with hi | hj
  · exact (hreg i hi j).congr fun x hx => hsymm x hx i j
  · exact hreg j hj i

/-- The second derivative estimates of the tangential first derivatives control all
Hessian entries except the normal diagonal. Once that entry has been recovered, the entire
solution is `C³` on the closure. -/
theorem contDiffOn_three_of_tangential_and_normal {U : Set E} (hU : IsOpen U)
    (hc : Convex ℝ U) (hne : U.Nonempty) (n : Fin d) {f : E → ℝ}
    (hf : ContDiffOn ℝ 2 f (closure U))
    (htan : ∀ j : Fin d, j ≠ n → ContDiffOn ℝ 2
      (fun x => fderivWithin ℝ f (closure U) x (e j)) (closure U))
    (hnormal : ContDiffOn ℝ 1
      (fun x => fderivWithin ℝ (fderivWithin ℝ f (closure U)) (closure U) x (e n) (e n))
      (closure U)) : ContDiffOn ℝ 3 f (closure U) := by
  have huniq := uniqueDiffOn_convex hc.closure (hne.mono (interior_maximal subset_closure hU))
  refine contDiffOn_three_of_within_hessian_entries huniq hf fun i j => ?_
  by_cases h : i = n ∧ j = n
  · obtain ⟨rfl, rfl⟩ := h
    exact hnormal
  · exact contDiffOn_tangential_hessian_entries (m := 1) hU hc hne n hf
      (fun k hk => by convert htan k hk using 1; norm_num) i j (not_and_or.mp h)

/-- After the second tangential Schauder step, the linear equation for a first directional
derivative recovers its missing normal Hessian entry on the closed half-ball. -/
theorem contDiffOn_three_of_tangential_and_linear_chart_equation {U : Set E} (hU : IsOpen U)
    (hc : Convex ℝ U) (hne : U.Nonempty) (n : Fin d) {q F : E → ℝ}
    (a : E → Mat) (b : E → Fin d → ℝ) (hq : ContDiffOn ℝ 2 q (closure U))
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) (closure U))
    (hb : ∀ k, ContDiffOn ℝ 1 (fun x => b x k) (closure U))
    (hF : ContDiffOn ℝ 1 F (closure U))
    (htan : ∀ k : Fin d, k ≠ n → ContDiffOn ℝ 2
      (fun x => fderivWithin ℝ q (closure U) x (e k)) (closure U))
    {lam : ℝ} (hlam : 0 < lam) (hEll : ∀ x ∈ U, lam ≤ a x n n)
    (hEq : ∀ x ∈ U, (∑ i, ∑ j, a x i j * hessianMatrix q x i j) +
      (∑ k, b x k * fderiv ℝ q x (e k)) = F x) : ContDiffOn ℝ 3 q (closure U) := by
  classical
  let S := closure U
  let G := fderivWithin ℝ q S
  let H (x : E) : Mat := fun i j => fderivWithin ℝ G S x (e i) (e j)
  let B (x : E) : ℝ := ∑ k, b x k * G x (e k)
  let T := (univ : Finset (Fin d × Fin d)).erase (n, n)
  let A (x : E) : ℝ := ∑ p ∈ T, a x p.1 p.2 * H x p.1 p.2
  have hS := uniqueDiffOn_convex hc.closure (hne.mono (interior_maximal subset_closure hU))
  have hG : ContDiffOn ℝ 1 G S := hq.fderivWithin hS (by norm_num)
  have hH : ContDiffOn ℝ 0 (fderivWithin ℝ G S) S := hG.fderivWithin hS (by norm_num)
  have hB : ContDiffOn ℝ 1 B S := ContDiffOn.sum fun k _ =>
    (hb k).mul (hG.clm_apply contDiffOn_const)
  have hA : ContDiffOn ℝ 1 A S := by
    refine ContDiffOn.sum fun p hp => (ha p.1 p.2).mul ?_
    have hother : p.1 ≠ n ∨ p.2 ≠ n := by
      by_contra! h
      exact (mem_erase.1 hp).1 (Prod.ext h.1 h.2)
    exact contDiffOn_tangential_hessian_entries (m := 1) hU hc hne n hq
      (fun k hk => by convert htan k hk using 1; norm_num) p.1 p.2 hother
  have hL : ∀ x ∈ S, lam ≤ a x n n := fun x hx => ContinuousWithinAt.closure_le hx
    continuousWithinAt_const (((ha n n).continuousOn x hx).mono subset_closure) hEll
  have hAgg : EqOn (fun x => a x n n * H x n n + A x + B x) F U := by
    intro x hx
    have hGerm : G =ᶠ[𝓝 x] fderiv ℝ q := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact fderivWithin_of_mem_nhds (mem_of_superset (hU.mem_nhds hy) subset_closure)
    have hHx : H x = hessianMatrix q x := by
      ext i j
      change fderivWithin ℝ G S x (e i) (e j) = fderiv ℝ (fderiv ℝ q) x (e i) (e j)
      rw [fderivWithin_of_mem_nhds (mem_of_superset (hU.mem_nhds hx) subset_closure),
        hGerm.fderiv_eq]
    have hsplit : (∑ i, ∑ j, a x i j * H x i j) = a x n n * H x n n + A x := by
      calc
        _ = ∑ p ∈ (univ : Finset (Fin d)) ×ˢ (univ : Finset (Fin d)),
            a x p.1 p.2 * H x p.1 p.2 := (Finset.sum_product' _ _ _).symm
        _ = _ := by
          rw [Finset.univ_product_univ]
          exact (Finset.add_sum_erase _ _ (Finset.mem_univ (n, n))).symm
    change (a x n n * H x n n + A x) + B x = F x
    rw [← hsplit, hHx]
    have he : B x = ∑ k, b x k * fderiv ℝ q x (e k) := by
      change (∑ k, b x k * G x (e k)) = _
      rw [hGerm.eq_of_nhds]
    rw [he]
    exact hEq x hx
  have hHnn : ContinuousOn (fun x => H x n n) S :=
    ((hH.clm_apply (g := fun _ => e n) contDiffOn_const).clm_apply
      (g := fun _ => e n) contDiffOn_const).continuousOn
  have hAggCl := hAgg.of_subset_closure
    ((((ha n n).continuousOn.mul hHnn).add hA.continuousOn).add hB.continuousOn)
    hF.continuousOn subset_closure subset_rfl
  have hnn : ContDiffOn ℝ 1 (fun x => H x n n) S := by
    refine (((hF.sub hA).sub hB).div (ha n n) fun x hx => (hlam.trans_le (hL x hx)).ne').congr
      fun x hx => ?_
    symm
    apply (div_eq_iff ((hlam.trans_le (hL x hx)).ne')).2
    rw [mul_comm]
    linarith only [hAggCl hx]
  exact contDiffOn_three_of_tangential_and_normal hU hc hne n hq htan hnn

/-- The flattened determinant equation recovers the missing normal entry
on the closure. The Hessian and gradient in this equation are within-domain derivatives. -/
theorem contDiffOn_of_tangential_and_chart_equation {U : Set E} {m : ℕ} (hU : IsOpen U)
    (hc : Convex ℝ U) (hne : U.Nonempty) (n : Fin d) {f g : E → ℝ} (P : E → Fin d → Mat)
    (hf : ContDiffOn ℝ 2 f (closure U))
    (hfG : ContDiffOn ℝ ((m : ℕ∞ω) + 1) f (closure U))
    (hg : ContDiffOn ℝ (m : ℕ∞ω) g (closure U))
    (hP : ∀ i j k, ContDiffOn ℝ (m : ℕ∞ω) (fun x => P x k i j) (closure U))
    (htan : ∀ j : Fin d, j ≠ n → ContDiffOn ℝ ((m : ℕ∞ω) + 1)
      (fun x => fderivWithin ℝ f (closure U) x (e j)) (closure U))
    (hEq : ∀ x ∈ closure U,
      let G := fderivWithin ℝ f (closure U)
      let H : Mat := fun i j => fderivWithin ℝ G (closure U) x (e i) (e j)
      let D := H - ∑ k, G x (e k) • P x k
      D.PosDef ∧ D.det = g x) : ContDiffOn ℝ ((m : ℕ∞ω) + 1 + 1) f (closure U) := by
  classical
  let S := closure U
  let G := fderivWithin ℝ f S
  let H (x : E) : Mat := fun i j => fderivWithin ℝ G S x (e i) (e j)
  let B (x : E) : Mat := ∑ k, G x (e k) • P x k
  let D (x : E) := H x - B x
  let A (x : E) : Mat := fun i j => if i = n ∧ j = n then 0 else D x i j
  have hS := uniqueDiffOn_convex hc.closure (hne.mono (interior_maximal subset_closure hU))
  have hG := hfG.fderivWithin hS (m := (m : ℕ∞ω)) le_rfl
  have hB (i j : Fin d) : ContDiffOn ℝ (m : ℕ∞ω) (fun x => B x i j) S := by
    simp only [B, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact ContDiffOn.sum fun k _ =>
      (hG.clm_apply (g := fun _ => e k) contDiffOn_const).mul (hP i j k)
  have hA (i j : Fin d) : ContDiffOn ℝ (m : ℕ∞ω) (fun x => A x i j) S := by
    by_cases h : i = n ∧ j = n
    · simpa only [A, ite_eq_left h] using
        (contDiffOn_const : ContDiffOn ℝ (m : ℕ∞ω) (fun _ : E => (0 : ℝ)) S)
    · simpa only [A, ite_eq_right h, D, Matrix.sub_apply] using
        (contDiffOn_tangential_hessian_entries (m := m) hU hc hne n hf htan i j
          (not_and_or.mp h)).sub
          (hB i j)
  have hcof (x : E) (hx : x ∈ S) : (A x).adjugate n n ≠ 0 := by
    have hAdj : (A x).adjugate n n = (D x).adjugate n n := by
      simp only [Matrix.adjugate_apply]
      congr 1
      ext i j
      by_cases hi : i = n
      · subst i
        simp only [Matrix.updateRow_self]
      · rw [Matrix.updateRow_ne hi, Matrix.updateRow_ne hi]
        simp [A, hi]
    rw [hAdj]
    have h := (posDef_adjugate_transpose (hEq x hx).1).diag_pos (i := n)
    exact h.ne'
  have hdet (x : E) (hx : x ∈ S) :
      ((A x).updateRow n (Function.update (A x n) n (D x n n))).det = g x := by
    have hrow : (A x).updateRow n (Function.update (A x n) n (D x n n)) = D x := by
      ext i j
      by_cases hi : i = n
      · subst i
        rw [Matrix.updateRow_self]
        by_cases hj : j = n <;> simp [A, hj]
      · rw [Matrix.updateRow_ne hi]
        simp [A, hi]
    rw [hrow]
    exact (hEq x hx).2
  have hnormal := contDiffOn_normal_diagonal_of_det_update n hA hg hcof hdet
  have hnn : ContDiffOn ℝ (m : ℕ∞ω) (fun x => H x n n) S :=
    (hnormal.add (hB n n)).congr fun x _ => by simp [D, Matrix.sub_apply]
  refine contDiffOn_of_within_hessian_entries hS hf fun i j => ?_
  by_cases h : i = n ∧ j = n
  · obtain ⟨rfl, rfl⟩ := h
    exact hnn
  · exact contDiffOn_tangential_hessian_entries (m := m) hU hc hne n hf htan i j (not_and_or.mp h)

/-- The flattened determinant equation gives the missing normal entry and hence `C³`
on the closure. The Hessian and gradient in this equation are within-domain derivatives. -/
theorem contDiffOn_three_of_tangential_and_chart_equation {U : Set E} (hU : IsOpen U)
    (hc : Convex ℝ U) (hne : U.Nonempty) (n : Fin d) {f g : E → ℝ} (P : E → Fin d → Mat)
    (hf : ContDiffOn ℝ 2 f (closure U)) (hg : ContDiffOn ℝ 1 g (closure U))
    (hP : ∀ i j k, ContDiffOn ℝ 1 (fun x => P x k i j) (closure U))
    (htan : ∀ j : Fin d, j ≠ n → ContDiffOn ℝ 2
      (fun x => fderivWithin ℝ f (closure U) x (e j)) (closure U))
    (hEq : ∀ x ∈ closure U,
      let G := fderivWithin ℝ f (closure U)
      let H : Mat := fun i j => fderivWithin ℝ G (closure U) x (e i) (e j)
      let D := H - ∑ k, G x (e k) • P x k
      D.PosDef ∧ D.det = g x) : ContDiffOn ℝ 3 f (closure U) := by
  have h := contDiffOn_of_tangential_and_chart_equation (m := 1) hU hc hne n P hf
    (by convert hf using 1; norm_num) hg hP
    (fun k hk => by convert htan k hk using 1; norm_num) hEq
  norm_num at h
  exact h

open scoped Matrix.Norms.Elementwise in
/-- The determinant equation and the strict lower bound of its matrix extend to the
closure of the half-ball, where the derivatives are taken within the closure. -/
theorem chart_equation_posDef_on_closure {U : Set E} (hU : IsOpen U)
    (hc : Convex ℝ U) (hne : U.Nonempty) {f g : E → ℝ} (P : E → Fin d → Mat)
    (hf : ContDiffOn ℝ 2 f (closure U)) (hg : ContinuousOn g (closure U))
    (hP : ∀ i j k, ContDiffOn ℝ 0 (fun x => P x k i j) (closure U))
    {μ : ℝ} (hμ : 0 < μ)
    (hell : ∀ x ∈ U, (chartCorrectedHessian P f x - μ • (1 : Mat)).PosSemidef)
    (hdet : ∀ x ∈ U, (chartCorrectedHessian P f x).det = g x) :
    ∀ x ∈ closure U,
      let G := fderivWithin ℝ f (closure U)
      let H : Mat := fun i j => fderivWithin ℝ G (closure U) x (e i) (e j)
      let D := H - ∑ k, G x (e k) • P x k
      D.PosDef ∧ D.det = g x := by
  let S := closure U
  let G := fderivWithin ℝ f S
  let H (x : E) : Mat := fun i j => fderivWithin ℝ G S x (e i) (e j)
  let B (x : E) : Mat := ∑ k, G x (e k) • P x k
  let D (x : E) := H x - B x
  have hS := uniqueDiffOn_convex hc.closure (hne.mono (interior_maximal subset_closure hU))
  have hG := hf.fderivWithin hS (m := 1) (by norm_num)
  have hH := hG.fderivWithin hS (m := 0) (by norm_num)
  have hentry (i j : Fin d) : ContDiffOn ℝ 0 (fun x => D x i j) S := by
    simp only [D, Matrix.sub_apply, B, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine ((hH.clm_apply (g := fun _ => e i) contDiffOn_const).clm_apply
      (g := fun _ => e j) contDiffOn_const).sub ?_
    exact ContDiffOn.sum fun k _ => ((hG.clm_apply (g := fun _ => e k) contDiffOn_const).of_le
      (by simp)).mul ((hP i j k).of_le (by simp))
  have hcont : ContinuousOn D S := continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
    (hentry i j).continuousOn
  have heq (x : E) (hx : x ∈ U) : D x = chartCorrectedHessian P f x := by
    have hGerm : G =ᶠ[𝓝 x] fderiv ℝ f := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact fderivWithin_of_mem_nhds (mem_of_superset (hU.mem_nhds hy) subset_closure)
    have hh : H x = hessianMatrix f x := by
      ext i j
      change fderivWithin ℝ G S x (e i) (e j) = fderiv ℝ (fderiv ℝ f) x (e i) (e j)
      have hSnh : S ∈ 𝓝 x := mem_of_superset (hU.mem_nhds hx) subset_closure
      rw [fderivWithin_of_mem_nhds hSnh, hGerm.fderiv_eq]
    have hBx : B x = ∑ k, fderiv ℝ f x (e k) • P x k := by
      change (∑ k, G x (e k) • P x k) = _
      rw [hGerm.eq_of_nhds]
    change H x - B x = _
    rw [hh, hBx, chartCorrectedHessian]
  have hdetCl : EqOn (fun x => (D x).det) g S :=
    (show EqOn (fun x => (D x).det) g U from fun x hx => (congrArg Matrix.det (heq x hx)).trans
      (hdet x hx)).of_subset_closure (contDiffOn_det_of_entries hentry).continuousOn
        hg subset_closure subset_rfl
  have hSD : MapsTo (fun x => D x - μ • (1 : Mat)) S {M | M.PosSemidef} := by
    have hUmap : MapsTo (fun x => D x - μ • (1 : Mat)) U {M | M.PosSemidef} :=
      fun x hx => by simpa only [mem_ofPred_eq, heq x hx] using hell x hx
    have hclosure := hUmap.closure_of_continuousOn (hcont.sub continuousOn_const)
    rwa [isClosed_setOfPred_posSemidef.closure_eq] at hclosure
  intro x hx
  refine ⟨?_, hdetCl hx⟩
  have hpos := PosDef.posSemidef_add (show (D x - μ • (1 : Mat)).PosSemidef from hSD hx)
    (PosDef.one.smul hμ)
  simpa only [sub_add_cancel] using hpos

open scoped Matrix.Norms.Elementwise in
/-- The interior determinant equation and uniform lower Hessian bound extend to the
closed chart by continuity of the within-domain Hessian. The first tangential estimates
therefore give `C³` regularity on the closed chart. -/
theorem contDiffOn_three_of_tangential_and_interior_chart_equation {U : Set E} (hU : IsOpen U)
    (hc : Convex ℝ U) (hne : U.Nonempty) (n : Fin d) {f g : E → ℝ} (P : E → Fin d → Mat)
    (hf : ContDiffOn ℝ 2 f (closure U)) (hg : ContDiffOn ℝ 1 g (closure U))
    (hP : ∀ i j k, ContDiffOn ℝ 1 (fun x => P x k i j) (closure U))
    (htan : ∀ j : Fin d, j ≠ n → ContDiffOn ℝ 2
      (fun x => fderivWithin ℝ f (closure U) x (e j)) (closure U))
    {μ : ℝ} (hμ : 0 < μ)
    (hell : ∀ x ∈ U, (chartCorrectedHessian P f x - μ • (1 : Mat)).PosSemidef)
    (hdet : ∀ x ∈ U, (chartCorrectedHessian P f x).det = g x) : ContDiffOn ℝ 3 f (closure U) := by
  exact contDiffOn_three_of_tangential_and_chart_equation hU hc hne n P hf hg hP htan
    (chart_equation_posDef_on_closure hU hc hne P hf hg.continuousOn
      (fun i j k => (hP i j k).of_le (by simp)) hμ hell hdet)

end MongeAmpere

end
