/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Defs.IsUniformlyConvexDomain
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Basic API for `IsUniformlyConvexDomain`

* `IsUniformlyConvexDomain.of_lt`: a `C^{k,α}` uniformly convex domain is `C^{k',α'}` for
  `k' < k` and any `α' ≤ 1` (the `k'`-th derivative of a `C^k` function is `C¹`, hence
  Lipschitz on closed balls).
* `IsUniformlyConvexDomain.mono_exponent`: lowering the Hölder exponent at fixed `k`
  (Hölder on a bounded set).
* `IsUniformlyConvexDomain.mono`: the combination of the two.
* `IsUniformlyConvexDomain.smul`: dilation `Ω ↦ R • Ω`, `R > 0`, with defining function
  `ρ (R⁻¹ • x)`.
* `fderiv_fderiv_comp_continuousLinearEquiv`: the second derivative of `f ∘ e` for a continuous
  linear equivalence `e` (no differentiability hypothesis needed).
-/

public section

open Set Metric
open scoped NNReal ENNReal Pointwise

namespace MongeAmpere

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- Two points of `closedBall 0 r` are at extended distance at most `2r`. -/
theorem edist_le_of_mem_closedBall_zero {r : ℝ} {x y : E d} (hx : x ∈ closedBall (0 : E d) r)
    (hy : y ∈ closedBall (0 : E d) r) : edist x y ≤ ((2 * r).toNNReal : ℝ≥0∞) := by
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := dist_triangle x 0 y
  rw [mem_closedBall] at hx hy
  rw [dist_comm] at hy
  linarith

/-- Lowering the Hölder exponent of the defining function at fixed regularity `k`. -/
theorem IsUniformlyConvexDomain.mono_exponent {k : ℕ} {α α' : ℝ≥0} {Ω : Set (E d)}
    (h : IsUniformlyConvexDomain k α Ω) (hα : α' ≤ α) : IsUniformlyConvexDomain k α' Ω := by
  obtain ⟨ρ, hρ, hhol, hΩ, hgrad, hhess⟩ := h.exists_definingFunction
  refine ⟨h.isOpen, h.nonempty, h.isBounded, h.convex, ρ, hρ, fun r => ?_, hΩ, hgrad, hhess⟩
  obtain ⟨C, hC⟩ := hhol r
  exact ⟨_, hC.of_le (fun x hx y hy => edist_le_of_mem_closedBall_zero hx hy) hα⟩

/-- Lowering the regularity: a `C^{k,α}` uniformly convex domain is `C^{k',α'}` for every `k' < k`
and every Hölder exponent `α' ≤ 1`. -/
theorem IsUniformlyConvexDomain.of_lt {k k' : ℕ} {α α' : ℝ≥0} {Ω : Set (E d)}
    (h : IsUniformlyConvexDomain k α Ω) (hk : k' < k) (hα : α' ≤ 1) :
    IsUniformlyConvexDomain k' α' Ω := by
  obtain ⟨ρ, hρ, -, hΩ, hgrad, hhess⟩ := h.exists_definingFunction
  replace hρ : ContDiff ℝ k ρ := hρ
  refine ⟨h.isOpen, h.nonempty, h.isBounded, h.convex, ρ,
    hρ.of_le (by exact_mod_cast hk.le), fun r => ?_, hΩ, hgrad, hhess⟩
  have hf : ContDiff ℝ 1 (iteratedFDeriv ℝ k' ρ) :=
    hρ.iteratedFDeriv_right (by exact_mod_cast (show 1 + k' ≤ k by omega))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E d) r).exists_bound_of_continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
  have hlip : LipschitzOnWith C.toNNReal (iteratedFDeriv ℝ k' ρ) (closedBall 0 r) :=
    (convex_closedBall (0 : E d) r).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ => hf.differentiable one_ne_zero x) fun x hx => by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hC x hx).trans (Real.le_coe_toNNReal C)
  exact ⟨_, hlip.holderOnWith.of_le (fun x hx y hy => edist_le_of_mem_closedBall_zero hx hy) hα⟩

/-- Lowering the regularity or the Hölder exponent of a uniformly convex domain. -/
theorem IsUniformlyConvexDomain.mono {k k' : ℕ} {α α' : ℝ≥0} {Ω : Set (E d)}
    (h : IsUniformlyConvexDomain k α Ω) (hk : k' < k ∧ α' ≤ 1 ∨ k' = k ∧ α' ≤ α) :
    IsUniformlyConvexDomain k' α' Ω := by
  rcases hk with ⟨hk, hα⟩ | ⟨rfl, hα⟩
  · exact h.of_lt hk hα
  · exact h.mono_exponent hα

/-- The second derivative of `f ∘ e` for a continuous linear equivalence `e`. No
differentiability of `f` is needed. -/
theorem fderiv_fderiv_comp_continuousLinearEquiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (e : F ≃L[ℝ] F) (f : F → ℝ) (x v w : F) :
    fderiv ℝ (fderiv ℝ (f ∘ e)) x v w = fderiv ℝ (fderiv ℝ f) (e x) (e v) (e w) := by
  have h1 : fderiv ℝ (f ∘ e) =
      (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) ∘ fderiv ℝ f ∘ e := by
    funext y
    rw [e.comp_right_fderiv]
    ext z
    simp
  rw [h1, ContinuousLinearEquiv.comp_fderiv, e.comp_right_fderiv]
  simp

/-- Dilation of a uniformly convex domain: if `Ω = {ρ < 0}` then `R • Ω = {ρ (R⁻¹ • ·) < 0}`. -/
theorem IsUniformlyConvexDomain.smul {k : ℕ} {α : ℝ≥0} {Ω : Set (E d)}
    (h : IsUniformlyConvexDomain k α Ω) {R : ℝ} (hR : 0 < R) :
    IsUniformlyConvexDomain k α (R • Ω) := by
  obtain ⟨ρ, hρ, hhol, hΩ, hgrad, c, hc, hhess⟩ := h.exists_definingFunction
  replace hρ : ContDiff ℝ k ρ := hρ
  have hR' : R⁻¹ ≠ 0 := inv_ne_zero hR.ne'
  let e : (E d) ≃L[ℝ] (E d) :=
    LinearEquiv.toContinuousLinearEquiv (LinearEquiv.smulOfNeZero ℝ (E d) R⁻¹ hR')
  have he : ∀ x, e x = R⁻¹ • x := fun _ => rfl
  refine ⟨h.isOpen.smul₀ hR.ne', h.nonempty.smul_set, h.isBounded.smul₀ R, h.convex.smul R,
    ρ ∘ e, hρ.comp e.contDiff, fun r => ?_, ?_, fun x hx => ?_, c * R⁻¹ ^ 2, by positivity,
    fun x hx v => ?_⟩
  · obtain ⟨C, hC⟩ := hhol (R⁻¹ * r)
    let Φ := ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := ℝ) (F := ℝ)
      (fun _ : Fin k => (e : (E d) →L[ℝ] (E d)))
    have hfun : iteratedFDeriv ℝ k (ρ ∘ e) = Φ ∘ (iteratedFDeriv ℝ k ρ ∘ e) := by
      funext x
      exact (e : (E d) →L[ℝ] (E d)).iteratedFDeriv_comp_right hρ x le_rfl
    have hmaps : MapsTo e (closedBall 0 r) (closedBall 0 (R⁻¹ * r)) := fun x hx => by
      rw [mem_closedBall_zero_iff] at hx ⊢
      rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
      exact mul_le_mul_of_nonneg_left hx (inv_nonneg.2 hR.le)
    have := Φ.lipschitzWith.holderWith.comp_holderOnWith
      (hC.comp ((e : (E d) →L[ℝ] (E d)).lipschitzWith.holderWith.holderOnWith _) hmaps)
    rw [hfun]
    exact ⟨_, by simpa using this⟩
  · rw [hΩ]
    ext x
    simp only [mem_smul_set_iff_inv_smul_mem₀ hR.ne', mem_ofPred_eq, Function.comp_apply, he]
  · rw [e.comp_right_fderiv]
    intro h0
    apply hgrad (e x) hx
    ext v
    simpa using congrArg (fun L => L (e.symm v)) h0
  · rw [fderiv_fderiv_comp_continuousLinearEquiv]
    refine le_trans (le_of_eq ?_) (hhess (e x) hx (e v))
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
    ring

end MongeAmpere

end
