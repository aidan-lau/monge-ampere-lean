/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.HigherRegularity.WithinDerivativesOnClosure
public import MongeAmpere.Defs.HessianMatrix
public import MongeAmpere.Defs.IsLocallyHolderOn
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! # Passing the boundary Schauder bounds from tangential quotients to derivatives

The open part of the boundary chart is smooth by the interior bootstrap. On this open part
the derivatives of the quotients converge pointwise in operator norm, and the uniform bounds
pass to the limit. The within-domain closure lemmas apply to the resulting estimate.
-/

public section

open Set Filter Metric Matrix
open scoped Topology NNReal ENNReal ContDiff

namespace MongeAmpere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On an open set, taking a directional derivative commutes with iterated differentiation. -/
theorem iteratedFDeriv_directional_eq {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (v : E) (j : ℕ) (hf : ContDiffOn ℝ ((j : ℕ∞ω) + 1) f U) {x : E} (hx : x ∈ U) :
    iteratedFDeriv ℝ j (fun y => fderiv ℝ f y v) x =
      fderiv ℝ (iteratedFDeriv ℝ j f) x v := by
  induction j generalizing x with
  | zero =>
    ext m
    rw [iteratedFDeriv_zero_apply, iteratedFDeriv_zero_eq_comp]
    let C := (continuousMultilinearCurryFin0 ℝ E ℝ).symm
      |>.toContinuousLinearEquiv.toContinuousLinearMap
    change fderiv ℝ f x v = fderiv ℝ (C ∘ f) x v m
    have hdiff := ((hf x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    rw [C.fderiv_comp_left hdiff]
    rfl
  | succ j ih =>
    let A := iteratedFDeriv ℝ j f
    let C := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) ℝ).symm
      |>.toContinuousLinearEquiv.toContinuousLinearMap
    let ev := ContinuousLinearMap.apply ℝ (E [×j]→L[ℝ] ℝ) v
    have hA : ContDiffAt ℝ 2 A x :=
      ((hf x hx).contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right (by
        rw [Nat.cast_succ, add_comm (2 : ℕ∞ω), add_assoc, one_add_one_eq_two])
    have hDA : DifferentiableAt ℝ (fderiv ℝ A) x :=
      (hA.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hlocal : iteratedFDeriv ℝ j (fun y => fderiv ℝ f y v) =ᶠ[𝓝 x] ev ∘ fderiv ℝ A := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih (hf.of_le (by rw [Nat.cast_succ]; exact le_add_of_nonneg_right (by simp))) hy
    ext m
    rw [iteratedFDeriv_succ_apply_left, hlocal.fderiv_eq, ev.fderiv_comp_left hDA]
    change (fderiv ℝ (fderiv ℝ A) x (m 0) v) (Fin.tail m) =
      fderiv ℝ (iteratedFDeriv ℝ (j + 1) f) x v m
    have hsymm := hA.isSymmSndFDerivAt (by simp)
    rw [hsymm (m 0) v, iteratedFDeriv_succ_eq_comp_left (n := j) (f := f)]
    change (fderiv ℝ (fderiv ℝ A) x v (m 0)) (Fin.tail m) =
      fderiv ℝ (C ∘ fderiv ℝ A) x v m
    rw [C.fderiv_comp_left hDA]
    rfl

/-- In the open region, each derivative of a directional difference quotient
converges in multilinear operator norm to the corresponding derivative of the directional
derivative. -/
theorem tendsto_iteratedFDeriv_directional_quotient {U : Set E} (hU : IsOpen U)
    {f : E → ℝ} (v : E) (j : ℕ) (hf : ContDiffOn ℝ ((j : ℕ∞ω) + 1) f U)
    {x : E} (hx : x ∈ U) :
    Tendsto (fun t : ℝ => iteratedFDeriv ℝ j
      (fun y => t⁻¹ • (f (y + t • v) - f y)) x) (𝓝[≠] 0)
      (𝓝 (iteratedFDeriv ℝ j (fun y => fderiv ℝ f y v) x)) := by
  have hfx := (hf x hx).contDiffAt (hU.mem_nhds hx)
  have hj : (j : ℕ∞ω) < (j : ℕ∞ω) + 1 := by
    rw [← Nat.cast_one, ← Nat.cast_add]
    exact_mod_cast Nat.lt_succ_self j
  have hdiff := hfx.differentiableAt_iteratedFDeriv hj
  have hline := (hdiff.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero
  rw [iteratedFDeriv_directional_eq hU v j hf hx]
  refine hline.congr' ?_
  have hmove : Tendsto (fun t : ℝ => x + t • v) (𝓝[≠] 0) (𝓝 x) := by
    have hcont : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    simpa only [zero_smul, add_zero] using hcont.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  filter_upwards [hmove.eventually (hU.mem_nhds hx)] with t ht
  have htrans : ContDiffAt ℝ j (fun y => f (y + t • v)) x :=
    (((hf _ ht).contDiffAt (hU.mem_nhds ht)).of_le hj.le).comp x
      (contDiffAt_id.add contDiffAt_const)
  have hfj : ContDiffAt ℝ j f x := hfx.of_le (by simp)
  rw [iteratedFDeriv_const_smul_apply' (htrans.sub hfj), fun_iteratedFDeriv_sub_apply htrans hfj,
    iteratedFDeriv_comp_add_right]

/-- Uniform two-derivative Schauder bounds on the difference quotients pass to the directional
derivative with the same constant. The quotients may be restricted to sufficiently small
nonzero steps. -/
theorem holderNormLE_directional_of_quotients {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 3 f U)
    (v : EuclideanSpace ℝ (Fin d)) {α K : ℝ≥0}
    (hquot : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      HolderNormLE 2 α U (fun y => t⁻¹ • (f (y + t • v) - f y)) K) :
    HolderNormLE 2 α U (fun y => fderiv ℝ f y v) K := by
  refine ⟨fun x hx => ?_, fun j hj x hx => ?_, fun x hx y hy => ?_⟩
  · have hd := ((hf x hx).contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 2) (by norm_num)
    exact (hd.clm_apply contDiffAt_const).contDiffWithinAt
  · have hj' : (j : ℕ∞ω) + 1 ≤ 3 := by exact_mod_cast Nat.succ_le_succ hj
    exact le_of_tendsto (tendsto_iteratedFDeriv_directional_quotient hU v j (hf.of_le hj') hx).norm
      (hquot.mono fun _ h => h.2.1 j hj x hx)
  · exact le_of_tendsto
      ((tendsto_iteratedFDeriv_directional_quotient hU v 2 (hf.of_le (by norm_num)) hx).edist
        (tendsto_iteratedFDeriv_directional_quotient hU v 2 (hf.of_le (by norm_num)) hy))
      (hquot.mono fun _ h => h.2.2.edist_le hx hy)

/-- On a convex open chart, the tangential derivative has the same bounds on the closure.
The derivative on the boundary is taken within the closure of the chart. -/
theorem holderNormLE_directionalWithin_closure {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hc : Convex ℝ U) (hne : U.Nonempty)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₂ : ContDiffOn ℝ 2 f (closure U)) (v : EuclideanSpace ℝ (Fin d))
    {α K : ℝ≥0} (hα : 0 < α)
    (hdir : HolderNormLE 2 α U (fun y => fderiv ℝ f y v) K) :
    let g := fun y => fderivWithin ℝ f (closure U) y v
    ContDiffOn ℝ 2 g (closure U) ∧
      (∀ j ≤ 2, ∀ x ∈ closure U, ‖iteratedFDerivWithin ℝ j g (closure U) x‖ ≤ K) ∧
      HolderOnWith K α (iteratedFDerivWithin ℝ 2 g (closure U)) (closure U) := by
  intro g
  have huniq : UniqueDiffOn ℝ (closure U) := uniqueDiffOn_convex hc.closure
    (hne.mono (interior_maximal subset_closure hU))
  have hcont : ContinuousOn g (closure U) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn
      (hf₂.continuousOn_fderivWithin huniq (by norm_num))
  have heq (x) (hx : x ∈ U) : g x = fderiv ℝ f x v := by
    dsimp only [g]
    rw [fderivWithin_of_mem_nhds (mem_of_superset (hU.mem_nhds hx) subset_closure)]
  have hD (j : ℕ) (x) (hx : x ∈ U) : iteratedFDeriv ℝ j g x =
      iteratedFDeriv ℝ j (fun y => fderiv ℝ f y v) x :=
    ((Filter.eventuallyEq_of_mem (hU.mem_nhds hx) heq).iteratedFDeriv ℝ j).eq_of_nhds
  have hg : HolderNormLE 2 α U g K := by
    refine ⟨hdir.1.congr heq, fun j hj x hx => ?_, fun x hx y hy => ?_⟩
    · rw [hD j x hx]
      exact hdir.2.1 j hj x hx
    · rw [hD 2 x hx, hD 2 y hy]
      exact hdir.2.2.edist_le hx hy
  exact ⟨hg.contDiffOn_closure_two hU hc hne hcont hα,
    hg.iteratedFDerivWithin_closure_two hU hc hne hcont hα⟩

/-- The within-closure estimates obtained from uniformly bounded tangential quotients. -/
theorem holderNormLE_directionalWithin_closure_of_quotients {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hc : Convex ℝ U) (hne : U.Nonempty)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 3 f U)
    (hf₂ : ContDiffOn ℝ 2 f (closure U)) (v : EuclideanSpace ℝ (Fin d))
    {α K : ℝ≥0} (hα : 0 < α)
    (hquot : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      HolderNormLE 2 α U (fun y => t⁻¹ • (f (y + t • v) - f y)) K) :
    let g := fun y => fderivWithin ℝ f (closure U) y v
    ContDiffOn ℝ 2 g (closure U) ∧
      (∀ j ≤ 2, ∀ x ∈ closure U, ‖iteratedFDerivWithin ℝ j g (closure U) x‖ ≤ K) ∧
      HolderOnWith K α (iteratedFDerivWithin ℝ 2 g (closure U)) (closure U) :=
  holderNormLE_directionalWithin_closure hU hc hne hf₂ v hα
    (holderNormLE_directional_of_quotients hU hf v hquot)

set_option linter.unusedVariables false in
/-- Apply the exact GT §6.2 input to tangential quotients with uniform equation bounds, and
pass the Schauder estimate on the half-radius open half-ball to the directional derivative. -/
theorem holderNormLE_directional_of_boundary_schauder_quotients
    (hGT : ∀ (d : ℕ) (α : ℝ≥0) (hα : α ∈ Ioo (0 : ℝ≥0) 1) (lam : ℝ)
      (Λ : ℝ≥0) (r : ℝ) (hlam : 0 < lam) (hr : 0 < r),
      ∃ C : ℝ≥0, ∀ (n : Fin d) (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (c u f : EuclideanSpace ℝ (Fin d) → ℝ) (Mu Kf : ℝ≥0),
        ContDiffOn ℝ 2 u (ball 0 r ∩ {x | 0 ≤ x n}) →
        IsLocallyHolderOn α (ball 0 r ∩ {x | 0 ≤ x n})
          (iteratedFDerivWithin ℝ 2 u (ball 0 r ∩ {x | 0 ≤ x n})) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r, x n = 0 → u x = 0) →
        (∀ x ∈ ball 0 r ∩ {x | 0 < x n}, ∀ ξ : Fin d → ℝ,
          lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (a x *ᵥ ξ)) →
        (∀ x ∈ ball 0 r ∩ {x | 0 < x n},
          (∀ i j, |a x i j| ≤ Λ) ∧ (∀ i, |b x i| ≤ Λ) ∧ |c x| ≤ Λ) →
        (∀ i j, HolderOnWith Λ α (fun x => a x i j) (ball 0 r ∩ {x | 0 < x n})) →
        (∀ i, HolderOnWith Λ α (fun x => b x i) (ball 0 r ∩ {x | 0 < x n})) →
        HolderOnWith Λ α c (ball 0 r ∩ {x | 0 < x n}) →
        (∀ x ∈ ball 0 r ∩ {x | 0 < x n}, |u x| ≤ Mu) →
        (∀ x ∈ ball 0 r ∩ {x | 0 < x n}, |f x| ≤ Kf) →
        HolderOnWith Kf α f (ball 0 r ∩ {x | 0 < x n}) →
        (∀ x ∈ ball 0 r ∩ {x | 0 < x n}, ∑ i, ∑ j, a x i j * hessianMatrix u x i j +
          ∑ i, b x i * fderiv ℝ u x (EuclideanSpace.single i 1) + c x * u x = f x) →
        HolderNormLE 2 α (ball 0 (r / 2) ∩ {x | 0 < x n}) u (C * (Mu + Kf)))
    {d : ℕ} (n : Fin d) {α : ℝ≥0} (hα : α ∈ Ioo (0 : ℝ≥0) 1)
    {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) {Λ Mu Kf : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (v : EuclideanSpace ℝ (Fin d))
    (hf : ContDiffOn ℝ 3 f (ball 0 (r / 2) ∩ {x | 0 < x n}))
    (hquot : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      let q (y : EuclideanSpace ℝ (Fin d)) := t⁻¹ • (f (y + t • v) - f y)
      let U : Set (EuclideanSpace ℝ (Fin d)) := ball 0 r ∩ {x | 0 < x n}
      let V : Set (EuclideanSpace ℝ (Fin d)) := ball 0 r ∩ {x | 0 ≤ x n}
      ContDiffOn ℝ 2 q V ∧ IsLocallyHolderOn α V (iteratedFDerivWithin ℝ 2 q V) ∧
        (∀ x ∈ ball 0 r, x n = 0 → q x = 0) ∧ (∀ x ∈ U, |q x| ≤ Mu) ∧
        ∃ (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
          (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
          (rhs : EuclideanSpace ℝ (Fin d) → ℝ),
          (∀ x ∈ U, ∀ ξ : Fin d → ℝ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (a x *ᵥ ξ)) ∧
          (∀ x ∈ U, (∀ i j, |a x i j| ≤ Λ) ∧ (∀ i, |b x i| ≤ Λ)) ∧
          (∀ i j, HolderOnWith Λ α (fun x => a x i j) U) ∧
          (∀ i, HolderOnWith Λ α (fun x => b x i) U) ∧
          (∀ x ∈ U, |rhs x| ≤ Kf) ∧ HolderOnWith Kf α rhs U ∧
          (∀ x ∈ U, ∑ i, ∑ j, a x i j * hessianMatrix q x i j +
            ∑ i, b x i * fderiv ℝ q x (EuclideanSpace.single i 1) = rhs x)) :
    ∃ C : ℝ≥0, HolderNormLE 2 α (ball 0 (r / 2) ∩ {x | 0 < x n})
      (fun y => fderiv ℝ f y v) C := by
  obtain ⟨C, hSchauder⟩ := hGT d α hα lam Λ r hlam hr
  have hopen : IsOpen (ball 0 (r / 2) ∩ {x : EuclideanSpace ℝ (Fin d) | 0 < x n}) :=
    isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj n).continuous)
  refine ⟨C * (Mu + Kf), holderNormLE_directional_of_quotients hopen hf v ?_⟩
  filter_upwards [hquot] with t h
  dsimp only at h
  obtain ⟨hC2, hHolder, hboundary, hMu, a, b, rhs, hell, hab, haα, hbα, hKf, hKfα, hEq⟩ := h
  have hzero : HolderOnWith Λ α (fun _ : EuclideanSpace ℝ (Fin d) => (0 : ℝ))
      (ball 0 r ∩ {x | 0 < x n}) := HolderWith.const.holderOnWith _
  refine hSchauder n a b (fun _ => 0) _ rhs Mu Kf hC2 hHolder hboundary hell ?_ haα hbα hzero
    hMu hKf hKfα ?_
  · intro x hx
    exact ⟨(hab x hx).1, (hab x hx).2, by simp⟩
  · intro x hx
    simpa only [zero_mul, add_zero] using hEq x hx

end MongeAmpere

end
