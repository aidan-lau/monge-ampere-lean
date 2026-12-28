/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.StrictConvexity.StrictConvexAt
public import MongeAmpere.Statements.StrictConvexity.DetHessianGE
public import MongeAmpere.Statements.StrictConvexity.DetHessianLE
public import MongeAmpere.Statements.InteriorW2p.DetHessianGEFun
public import MongeAmpere.Statements.InteriorW2p.DetHessianLEFun
public import MongeAmpere.Statements.InteriorW2p.HasW2qBound
public import MongeAmpere.Statements.InteriorW2p.HasC2AlphaBound
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import MongeAmpere.Viscosity.ConstantBounds
import MongeAmpere.W2p.Sobolev.WeakDerivative
import MongeAmpere.W2p.Sobolev.AffineWeakDerivative
import MongeAmpere.W2p.Sobolev.LocalPatching
import MongeAmpere.W2p.LocalC2AlphaPatching
import MongeAmpere.W2p.InnerParallelSet
import MongeAmpere.W2p.SectionLocalization
import MongeAmpere.W2p.OneDimensional
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Theorem L, assembled from Theorems 1(a) and 2

Theorem L (`w2p:thm:L`), conditional on the proved Theorem 1(a) (`w2p:thm:1a`) and Theorem 2
(`w2p:thm:2`), which enter as explicit hypotheses whose types are verbatim the public statements.

* `n = 1` (`w2p:thm:L#n1`): `u ∈ C²(U)` with `|u''(x) - u''(y)| ≤ |f x - f y|`
  (`W2p/OneDimensional.lean`).
* `n ≥ 2` (`w2p:thm:L#localize`, `#part-a`, `#part-b`): around every `x₀ ∈ U` a section of
  `u` is normalized by an affine map `T` (`exists_normalized_section`,
  `W2p/SectionLocalization.lean`), with `|f / f(x₀) - 1| ≤ ε` on it. As `ε₀` of Theorem 1(a) does
  not depend on `ρ`, `ρ` is chosen after `T`, so small that `T x₀ ∈ Ω_ρ`; then `N = T⁻¹(Ω_ρ)` is an
  open neighbourhood of `x₀` on which Theorem 1(a) (resp. Theorem 2) gives `W^{2,q}` (resp.
  `C^{2,α}`). A compactness patching (`W2p/Sobolev/LocalPatching.lean`,
  `W2p/LocalC2AlphaPatching.lean`) concludes. No form of Lemma N(b) is needed.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace

variable {n : ℕ}

/-- The local chart of `w2p:thm:L#localize`: an open neighbourhood `N` of `x₀` mapped by an
affine `T x = A x + b` onto `Ω_ρ` of a normalized `Ω`, where `u = c⁻¹ v ∘ T + affine`, `v`
solves `det D²v = f(T⁻¹ ·)/f(x₀)` in `Ω` with zero boundary values, and `f(T⁻¹ ·)/f(x₀)` is
`ε`-close to `1` (its arguments stay in a compact `K₀ ⊆ U`). -/
theorem exists_local_chart [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hf_cont : ContinuousOn f U) (hf_pos : ∀ x ∈ U, 0 < f x) (hu_conv : ConvexOn ℝ U u)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ U) (hu_strict : StrictConvexAt U u x₀)
    (hu_ge : MongeAmpere.DetHessianGEFun U u f) (hu_le : MongeAmpere.DetHessianLEFun U u f) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (N K₀ Ω : Set (EuclideanSpace ℝ (Fin n)))
      (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
      (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) (p : EuclideanSpace ℝ (Fin n)) (a ρ : ℝ)
      (v : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen N ∧ x₀ ∈ N ∧ IsCompact (closure N) ∧ 0 < c ∧
      (∀ x, u x = c⁻¹ * v (A x + b) + (⟪p, x⟫_ℝ + a)) ∧
      (fun x => A x + b) '' N = {X ∈ Ω | ρ < infDist X (frontier Ω)} ∧
      IsOpen Ω ∧ Convex ℝ Ω ∧ ball 0 1 ⊆ Ω ∧ Ω ⊆ ball 0 n ∧ ContinuousOn v (closure Ω) ∧
      ConvexOn ℝ Ω v ∧ (∀ X ∈ frontier Ω, v X = 0) ∧ 0 < ρ ∧ ρ ≤ 1 / 2 ∧
      MongeAmpere.DetHessianGEFun Ω v (fun X => f (A.symm (X - b)) / f x₀) ∧
      MongeAmpere.DetHessianLEFun Ω v (fun X => f (A.symm (X - b)) / f x₀) ∧
      IsCompact K₀ ∧ K₀ ⊆ U ∧ (∀ X ∈ closure Ω, A.symm (X - b) ∈ K₀) ∧
      ∀ y ∈ K₀, |f y / f x₀ - 1| ≤ ε := by
  obtain ⟨S, A, b, c, p, a, v, hSo, hx₀S, hSc, hSU, hc, hu_eq, hΩo, hΩc, hball, hΩn, hvc,
    hvconv, hv0, hGE, hLE, hfS⟩ :=
    exists_normalized_section hU_open hU_conv hf_cont hf_pos hu_conv hx₀ hu_strict hu_ge hu_le hε
  set T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => A x + b with hT
  set Ω := T '' S
  have hTc : Continuous T := A.continuous.add continuous_const
  have hTinj : Function.Injective T := fun x y h => A.injective (add_right_cancel h)
  have hTsurj : Function.Surjective T := fun X => ⟨A.symm (X - b), by simp [T]⟩
  -- `ρ`, so small that `T x₀ ∈ Ω_ρ`
  have hΩne : Ω ≠ univ := by
    intro h
    have : Bornology.IsBounded (univ : Set (EuclideanSpace ℝ (Fin n))) :=
      isBounded_ball.subset (h ▸ hΩn)
    exact NormedSpace.unbounded_univ ℝ _ this
  have hfr : (frontier Ω).Nonempty :=
    nonempty_frontier_iff.2 ⟨⟨0, hball (mem_ball_self one_pos)⟩, hΩne⟩
  have hX₀ : T x₀ ∈ Ω := mem_image_of_mem _ hx₀S
  have hX₀f : T x₀ ∉ frontier Ω := by
    rw [hΩo.frontier_eq]
    exact fun h => h.2 hX₀
  have hd : 0 < infDist (T x₀) (frontier Ω) :=
    (isClosed_frontier.notMem_iff_infDist_pos hfr).1 hX₀f
  set ρ := min (1 / 2) (infDist (T x₀) (frontier Ω) / 2)
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  set N := T ⁻¹' {X ∈ Ω | ρ < infDist X (frontier Ω)}
  have hNS : N ⊆ S := by
    intro x hx
    obtain ⟨s, hs, hsx⟩ := hx.1
    rw [← hTinj hsx]
    exact hs
  have hK₀ : ∀ X ∈ closure Ω, A.symm (X - b) ∈ closure S := by
    have hsub : Ω ⊆ (fun X => A.symm (X - b)) ⁻¹' closure S := by
      rintro _ ⟨s, hs, rfl⟩
      simp only [mem_preimage, T, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
      exact subset_closure hs
    exact closure_minimal hsub (isClosed_closure.preimage
      (A.symm.continuous.comp (continuous_id.sub continuous_const)))
  refine ⟨N, closure S, Ω, A, b, c, p, a, ρ, v, (isOpen_innerParallel hΩo ρ).preimage hTc,
    ⟨hX₀, (min_le_right _ _).trans_lt (half_lt_self hd)⟩,
    hSc.of_isClosed_subset isClosed_closure (closure_mono hNS), hc, hu_eq,
    image_preimage_eq _ hTsurj, hΩo, hΩc, hball, hΩn, hvc, hvconv, hv0, hρ, min_le_left _ _,
    hGE, hLE, hSc, hSU, hK₀, hfS⟩

/-- **Theorem L** (`w2p:thm:L`), conditional on the proved Theorem 1(a) (`w2p:thm:1a`) and Theorem 2
(`w2p:thm:2`), entered verbatim as the hypotheses `h1a` and `h2`. -/
theorem regularity_of_strictConvexAt_of_inputs [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_conv : Convex ℝ U) (hf_cont : ContinuousOn f U) (hf_pos : ∀ x ∈ U, 0 < f x)
    (hu_conv : ConvexOn ℝ U u) (hu_strict : ∀ x₀ ∈ U, StrictConvexAt U u x₀)
    (hu_ge : MongeAmpere.DetHessianGEFun U u f) (hu_le : MongeAmpere.DetHessianLEFun U u f)
    (h1a : ∀ {n : ℕ}, 2 ≤ n → ∀ {q : ℝ}, 1 < q →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → ∃ C : ℝ,
        ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ),
          IsOpen Ω → Convex ℝ Ω → Metric.ball 0 1 ⊆ Ω → Ω ⊆ Metric.ball 0 n →
          ContinuousOn u (closure Ω) → ConvexOn ℝ Ω u → (∀ x ∈ frontier Ω, u x = 0) →
          ε ≤ ε₀ → DetHessianGE Ω u (1 - ε) → DetHessianLE Ω u (1 + ε) →
          MongeAmpere.HasW2qBound {x ∈ Ω | ρ < Metric.infDist x (frontier Ω)} u q C)
    (h2 : ∀ {n : ℕ}, 2 ≤ n → ∀ {α : ℝ}, 0 < α → α < 1 →
      ∀ {lam₁ lam₂ F ρ : ℝ}, 0 < lam₁ → 0 < ρ → ρ ≤ 1 / 2 →
      ∃ C : ℝ, ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) (f u : EuclideanSpace ℝ (Fin n) → ℝ),
        IsOpen Ω → Convex ℝ Ω → Metric.ball 0 1 ⊆ Ω → Ω ⊆ Metric.ball 0 n →
        ContinuousOn f (closure Ω) → (∀ x ∈ closure Ω, lam₁ ≤ f x ∧ f x ≤ lam₂) →
        (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |f x - f y| ≤ F * dist x y ^ α) →
        ContinuousOn u (closure Ω) → ConvexOn ℝ Ω u →
        MongeAmpere.DetHessianGEFun Ω u f → MongeAmpere.DetHessianLEFun Ω u f →
            (∀ x ∈ frontier Ω, u x = 0) →
        MongeAmpere.HasC2AlphaBound {x ∈ Ω | ρ < Metric.infDist x (frontier Ω)} u α C) :
    (∀ q : ℝ, 1 ≤ q → ∀ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V →
      IsCompact (closure V) → closure V ⊆ U → ∃ C : ℝ, MongeAmpere.HasW2qBound V u q C) ∧
    (∀ α : ℝ, 0 < α → α < 1 →
      (∀ K ⊆ U, IsCompact K → ∃ F : ℝ, ∀ x ∈ K, ∀ y ∈ K, |f x - f y| ≤ F * dist x y ^ α) →
      ∀ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V → IsCompact (closure V) →
        closure V ⊆ U → ∃ C : ℝ, MongeAmpere.HasC2AlphaBound V u α C) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · -- `n = 1` (`w2p:thm:L#n1`)
    obtain rfl : n = 1 := by have := NeZero.ne n; omega
    obtain ⟨hC2, hD⟩ := contDiffOn_two_and_norm_fderiv_fderiv_sub_le_of_dim_one hU_open hU_conv
      hf_cont hf_pos hu_conv hu_ge hu_le
    refine ⟨fun q _ V hV hVc hVU =>
      exists_hasW2qBound_iff.2 (hasW2q_of_contDiffOn hV hVc hU_open hVU hC2 q),
      fun α hα _ hHol V hV hVc hVU => ?_⟩
    refine exists_hasC2AlphaBound_of_forall_mem_compact hVc subset_closure hV hα
      fun x₀ hx₀ => ?_
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU_open x₀ (hVU hx₀)
    have hcl : closedBall x₀ (r / 2) ⊆ U :=
      (closedBall_subset_ball (half_lt_self hr)).trans hrU
    obtain ⟨F₀, hF₀⟩ := hHol _ hcl (isCompact_closedBall x₀ (r / 2))
    refine ⟨ball x₀ (r / 2), mem_ball_self (half_pos hr), isOpen_ball,
      hC2.mono (ball_subset_closedBall.trans hcl), F₀, fun x hx y hy => ?_⟩
    exact (hD x (hcl (ball_subset_closedBall hx)) y (hcl (ball_subset_closedBall hy))).trans
      (hF₀ x (ball_subset_closedBall hx) y (ball_subset_closedBall hy))
  · -- `n ≥ 2`
    have hbd : ∀ {x₀ ε : ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {K₀ Ω : Set (EuclideanSpace ℝ (Fin n))}
        (_ : ∀ X ∈ closure Ω, g X ∈ K₀) (_ : ∀ y ∈ K₀, |f y / x₀ - 1| ≤ ε),
        ∀ X ∈ closure Ω, 1 - ε ≤ f (g X) / x₀ ∧ f (g X) / x₀ ≤ 1 + ε := by
      intro x₀ ε g K₀ Ω hK hf X hX
      have := abs_le.1 (hf _ (hK X hX))
      constructor <;> linarith [this.1, this.2]
    refine ⟨fun q hq V hV hVc hVU => ?_, fun α hα hα1 hHol V hV hVc hVU => ?_⟩
    · -- part (a) (`w2p:thm:L#part-a`)
      obtain ⟨ε₀, hε₀, hρC⟩ := h1a hn (q := q + 1) (by linarith)
      refine exists_hasW2qBound_iff.2 (hasW2q_of_forall_mem_compact hVc subset_closure
        fun x₀ hx₀ => ?_)
      have hx₀U := hVU hx₀
      obtain ⟨N, K₀, Ω, A, b, c, p, a, ρ, v, hNo, hx₀N, hNc, hc, hu_eq, hTN, hΩo, hΩc, hball,
        hΩn, hvc, hvconv, hv0, hρ, hρ1, hGE, hLE, hK₀c, hK₀U, hK₀, hfK₀⟩ :=
        exists_local_chart hU_open hU_conv hf_cont hf_pos hu_conv hx₀U (hu_strict x₀ hx₀U)
          hu_ge hu_le (ε := min ε₀ (1 / 2)) (lt_min hε₀ (by norm_num))
      have hb := hbd hK₀ hfK₀
      obtain ⟨C, hC⟩ := hρC ρ hρ hρ1
      have hW := hC Ω v (min ε₀ (1 / 2)) hΩo hΩc hball hΩn hvc hvconv hv0 (min_le_left _ _)
        (detHessianGE_of_detHessianGEFun hGE fun X hX => (hb X (subset_closure hX)).1)
        (detHessianLE_of_detHessianLEFun hLE fun X hX => (hb X (subset_closure hX)).2)
      have h1 : HasW2q ((fun x => A x + b) '' N) v (q + 1) := by
        rw [hTN]
        exact exists_hasW2qBound_iff.1 ⟨C, hW⟩
      have h2 := HasW2q.const_mul (HasW2q.comp_affine A b hNo h1) c⁻¹
      have h3 : HasW2q N (fun x => ⟪p, x⟫_ℝ + a) (q + 1) :=
        hasW2q_of_contDiffOn hNo hNc isOpen_univ (subset_univ _)
          (((innerSL ℝ p).contDiff.add contDiff_const).contDiffOn) _
      have h5 : HasW2q N u (q + 1) :=
        HasW2q.congr hNo.measurableSet (HasW2q.add h2 h3) fun x _ => by
          simp only [Pi.add_apply]
          rw [hu_eq x]
      exact ⟨N, hNo, hx₀N, HasW2q.mono_exponent h5 (by linarith)
        ((MeasureTheory.measure_mono subset_closure).trans_lt hNc.measure_lt_top).ne⟩
    · -- part (b) (`w2p:thm:L#part-b`)
      refine exists_hasC2AlphaBound_of_forall_mem_compact hVc subset_closure hV hα
        fun x₀ hx₀ => ?_
      have hx₀U := hVU hx₀
      have hfx₀ := hf_pos x₀ hx₀U
      obtain ⟨N, K₀, Ω, A, b, c, p, a, ρ, v, hNo, hx₀N, hNc, hc, hu_eq, hTN, hΩo, hΩc, hball,
        hΩn, hvc, hvconv, hv0, hρ, hρ1, hGE, hLE, hK₀c, hK₀U, hK₀, hfK₀⟩ :=
        exists_local_chart hU_open hU_conv hf_cont hf_pos hu_conv hx₀U (hu_strict x₀ hx₀U)
          hu_ge hu_le (ε := 1 / 2) (by norm_num)
      have hb := hbd hK₀ hfK₀
      obtain ⟨F₀, hF₀⟩ := hHol K₀ hK₀U hK₀c
      set L := ‖(A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖
      obtain ⟨C, hC⟩ := h2 hn hα hα1 (lam₁ := 1 - 1 / 2) (lam₂ := 1 + 1 / 2)
        (F := |F₀| * L ^ α / f x₀) (by norm_num) hρ hρ1
      have hfc : ContinuousOn (fun X => f (A.symm (X - b)) / f x₀) (closure Ω) :=
        (hf_cont.comp (A.symm.continuous.comp (continuous_id.sub continuous_const)).continuousOn
          fun X hX => hK₀U (hK₀ X hX)).div_const _
      have hHol' : ∀ X ∈ closure Ω, ∀ Y ∈ closure Ω,
          |f (A.symm (X - b)) / f x₀ - f (A.symm (Y - b)) / f x₀| ≤
            |F₀| * L ^ α / f x₀ * dist X Y ^ α := by
        intro X hX Y hY
        have hd : dist (A.symm (X - b)) (A.symm (Y - b)) ≤ L * dist X Y := by
          rw [dist_eq_norm, dist_eq_norm, ← map_sub, sub_sub_sub_cancel_right]
          exact (A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).le_opNorm _
        have h1 := hF₀ _ (hK₀ X hX) _ (hK₀ Y hY)
        have h2 : F₀ * dist (A.symm (X - b)) (A.symm (Y - b)) ^ α ≤
            |F₀| * (L ^ α * dist X Y ^ α) := by
          rw [← Real.mul_rpow (norm_nonneg _) dist_nonneg]
          exact mul_le_mul (le_abs_self _)
            (Real.rpow_le_rpow dist_nonneg hd hα.le) (by positivity) (abs_nonneg _)
        rw [← sub_div, abs_div, abs_of_pos hfx₀, div_le_iff₀ hfx₀]
        calc |f (A.symm (X - b)) - f (A.symm (Y - b))| ≤ |F₀| * (L ^ α * dist X Y ^ α) :=
              h1.trans h2
          _ = |F₀| * L ^ α / f x₀ * dist X Y ^ α * f x₀ := by field_simp
      have hW := hC Ω _ v hΩo hΩc hball hΩn hfc hb hHol' hvc hvconv hGE hLE hv0
      rw [← hTN] at hW
      have hloc := locC2Alpha_affine_comp hNo A b hα.le hW c⁻¹ p a
      have hu' : (fun x => c⁻¹ * v (A x + b) + (⟪p, x⟫_ℝ + a)) = u := funext fun x =>
        (hu_eq x).symm
      rw [hu'] at hloc
      exact ⟨N, hx₀N, hloc⟩

end MongeAmpere

end
