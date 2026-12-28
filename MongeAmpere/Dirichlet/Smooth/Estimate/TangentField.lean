/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import MongeAmpere.Basic.Hessian
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Uniform `C²` bounds for families of fields

* `exists_bound_param`: if `(p, x) ↦ F p x` is `C²` at every point of `P × V`, then
  `F p`, `D(F p)`, `D²(F p)` are bounded on `K` uniformly in `p ∈ Q` (`K ⊆ V`, `Q` compact).
* `tangentField ρ e x = |∇ρ(x)|² e - ⟪e, ∇ρ(x)⟫ ∇ρ(x)`: a smooth vector field tangent to the
  level sets of `ρ`, with `tangentField ρ e x = |∇ρ(x)|² e` when `e ⊥ ∇ρ(x)`.
-/

public section

namespace MongeAmpere

open Set Filter Topology
open scoped InnerProductSpace ContDiff

section Param

variable {P E G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem contDiffAt_param_fderiv {V : Set E} {F : P → E → G}
    (hF : ∀ p, ∀ x ∈ V, ContDiffAt ℝ 2 (fun q : P × E => F q.1 q.2) (p, x))
    {p : P} {x : E} (hx : x ∈ V) :
    ContDiffAt ℝ 1 (fun q : P × E => fderiv ℝ (F q.1) q.2) (p, x) := by
  have hm : ContDiff ℝ 2 fun r : (P × E) × E => (r.1.1, r.2) := by fun_prop
  have hf : ContDiffAt ℝ 2 (Function.uncurry fun q : P × E => F q.1) ((p, x), x) :=
    ContDiffAt.comp (g := fun q : P × E => F q.1 q.2) ((p, x), x) (hF p x hx) hm.contDiffAt
  exact ContDiffAt.fderiv (f := fun q : P × E => F q.1) (g := Prod.snd) hf contDiffAt_snd
    (by norm_num)

theorem contDiffAt_param_fderiv_fderiv {V : Set E} {F : P → E → G}
    (hF : ∀ p, ∀ x ∈ V, ContDiffAt ℝ 2 (fun q : P × E => F q.1 q.2) (p, x))
    {p : P} {x : E} (hx : x ∈ V) :
    ContinuousAt (fun q : P × E => fderiv ℝ (fderiv ℝ (F q.1)) q.2) (p, x) := by
  have hm : ContDiff ℝ 2 fun r : (P × E) × E => (r.1.1, r.2) := by fun_prop
  have h1 : ContDiffAt ℝ 1 (Function.uncurry fun q : P × E => fderiv ℝ (F q.1)) ((p, x), x) :=
    ContDiffAt.comp (g := fun q : P × E => fderiv ℝ (F q.1) q.2) ((p, x), x)
      (contDiffAt_param_fderiv hF hx) (hm.contDiffAt.of_le (by norm_num))
  exact (ContDiffAt.fderiv (f := fun q : P × E => fderiv ℝ (F q.1)) (g := Prod.snd) (m := 0) h1
    contDiffAt_snd (by norm_num)).continuousAt

/-- **Uniform bounds for a smooth family.** -/
theorem exists_bound_param {V K : Set E} (hK : IsCompact K) (hKV : K ⊆ V)
    {Q : Set P} (hQ : IsCompact Q) {F : P → E → G}
    (hF : ∀ p, ∀ x ∈ V, ContDiffAt ℝ 2 (fun q : P × E => F q.1 q.2) (p, x)) :
    ∃ M : ℝ, ∀ p ∈ Q, ∀ x ∈ K, ‖F p x‖ ≤ M ∧ ‖fderiv ℝ (F p) x‖ ≤ M ∧
      ‖fderiv ℝ (fderiv ℝ (F p)) x‖ ≤ M := by
  have hQK : IsCompact (Q ×ˢ K) := hQ.prod hK
  obtain ⟨M0, h0⟩ := hQK.exists_bound_of_continuousOn (f := fun q : P × E => F q.1 q.2)
    fun q hq => (hF q.1 q.2 (hKV hq.2)).continuousAt.continuousWithinAt
  obtain ⟨M1, h1⟩ := hQK.exists_bound_of_continuousOn
    (f := fun q : P × E => fderiv ℝ (F q.1) q.2)
    fun q hq => (contDiffAt_param_fderiv hF (hKV hq.2)).continuousAt.continuousWithinAt
  obtain ⟨M2, h2⟩ := hQK.exists_bound_of_continuousOn
    (f := fun q : P × E => fderiv ℝ (fderiv ℝ (F q.1)) q.2)
    fun q hq => (contDiffAt_param_fderiv_fderiv hF (hKV hq.2)).continuousWithinAt
  refine ⟨max M0 (max M1 M2), fun p hp x hx => ⟨?_, ?_, ?_⟩⟩
  · exact (h0 (p, x) ⟨hp, hx⟩).trans (le_max_left _ _)
  · exact (h1 (p, x) ⟨hp, hx⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h2 (p, x) ⟨hp, hx⟩).trans ((le_max_right _ _).trans (le_max_right _ _))

end Param

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The tangential field `|∇ρ|² e - ⟪e, ∇ρ⟫ ∇ρ`. -/
@[expose] noncomputable def levelSetTangentField (ρ : E → ℝ) (e x : E) : E :=
  ‖gradient ρ x‖ ^ 2 • e - ⟪e, gradient ρ x⟫_ℝ • gradient ρ x

theorem levelSetTangentField_def (ρ : E → ℝ) (e x : E) :
    levelSetTangentField ρ e x = ‖gradient ρ x‖ ^ 2 • e - ⟪e, gradient ρ x⟫_ℝ • gradient ρ x := rfl

theorem inner_gradient_tangentField (ρ : E → ℝ) (e x : E) :
    ⟪gradient ρ x, levelSetTangentField ρ e x⟫_ℝ = 0 := by
  rw [levelSetTangentField_def, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm]
  ring

theorem tangentField_of_inner_eq_zero (ρ : E → ℝ) {e x : E} (he : ⟪e, gradient ρ x⟫_ℝ = 0) :
    levelSetTangentField ρ e x = ‖gradient ρ x‖ ^ 2 • e := by
  rw [levelSetTangentField_def, he, zero_smul, sub_zero]

/-- `(e, x) ↦ tangentField ρ e x` is `C^k` where `ρ` is `C^(k+1)`. -/
theorem contDiffAt_tangentField {O : Set E} (hO : IsOpen O) {ρ : E → ℝ} {k : ℕ}
    (hρ : ContDiffOn ℝ (k + 1) ρ O) (e : E) {x : E} (hx : x ∈ O) :
    ContDiffAt ℝ k (fun q : E × E => levelSetTangentField ρ q.1 q.2) (e, x) := by
  have hg : ContDiffAt ℝ k (gradient ρ) x := by
    have h1 : ContDiffAt ℝ k (fderiv ℝ ρ) x :=
      (hρ.contDiffAt (hO.mem_nhds hx)).fderiv_right (m := k) le_rfl
    exact (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp x h1
  have hgq : ContDiffAt ℝ k (fun q : E × E => gradient ρ q.2) (e, x) :=
    ContDiffAt.comp (g := gradient ρ) (f := (Prod.snd : E × E → E)) (e, x) hg contDiffAt_snd
  simp only [levelSetTangentField_def]
  exact ((hgq.norm_sq ℝ).smul contDiffAt_fst).sub
    ((contDiffAt_fst.inner ℝ hgq).smul hgq)

end MongeAmpere

end
