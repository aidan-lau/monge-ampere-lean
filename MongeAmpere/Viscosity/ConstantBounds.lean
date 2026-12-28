/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Topology.Order.Compact
public import MongeAmpere.Statements.StrictConvexity.DetHessianGE
public import MongeAmpere.Statements.StrictConvexity.DetHessianLE
public import MongeAmpere.Statements.InteriorW2p.DetHessianGEFun
public import MongeAmpere.Statements.InteriorW2p.DetHessianLEFun

/-!
# Lemma A(d): constant bounds for viscosity solutions

Lemma A(d) (`w2p:lem:A`): if `u` is a viscosity solution of `det D²u ≥ f` (resp. `≤ f`) in `U`
(Definition 0.3, `w2p:def:visc`) and `f ≥ λ` (resp. `f ≤ Λ`) on `U`, then `det D²u ≥ λ` (resp.
`≤ Λ`) in `U` in the sense of (V1) (resp. (V2)) of the 1990 restatement. With `f` continuous and
positive on a compact closure this gives the constant bounds `λ₁ = min f`, `λ₂ = max f` used in the
proof of Theorem 5 (`w2p:thm:5`).

## Main results

* `detHessianGE_of_detHessianGEFun`, `detHessianLE_of_detHessianLEFun`: Lemma A(d).
* `exists_detHessianGE_detHessianLE_of_continuousOn`: the constant bounds for a continuous
  positive right-hand side on a bounded domain.
-/

public section

namespace MongeAmpere

open Set

variable {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {u f : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Lemma A(d) (`w2p:lem:A`), lower bound: if `det D²u ≥ f` in `U` in the viscosity sense and
`lam ≤ f` on `U`, then `det D²u ≥ lam` in `U` in the sense of (V1). -/
theorem detHessianGE_of_detHessianGEFun {lam : ℝ} (hu : MongeAmpere.DetHessianGEFun U u f)
    (hf : ∀ x ∈ U, lam ≤ f x) : DetHessianGE U u lam :=
  fun x₀ hx₀ φ hφ hmax => (hf x₀ hx₀).trans (hu x₀ hx₀ φ hφ hmax)

/-- Lemma A(d) (`w2p:lem:A`), upper bound: if `det D²u ≤ f` in `U` in the viscosity sense and
`f ≤ Lam` on `U`, then `det D²u ≤ Lam` in `U` in the sense of (V2). -/
theorem detHessianLE_of_detHessianLEFun {Lam : ℝ} (hu : MongeAmpere.DetHessianLEFun U u f)
    (hf : ∀ x ∈ U, f x ≤ Lam) : DetHessianLE U u Lam :=
  fun x₀ hx₀ φ hφ hconv hmin => (hu x₀ hx₀ φ hφ hconv hmin).trans (hf x₀ hx₀)

/-- Lemma A(d) (`w2p:lem:A`) with `λ₁ = min f`, `λ₂ = max f`, as used in the proof of
Theorem 5 (`w2p:thm:5`): if `U` is bounded and nonempty, `f` is continuous and positive on
`closure U`, and `u` is a viscosity solution of `det D²u = f` in `U`, then `u` satisfies (V1)
and (V2) with constants `0 < lam₁ ≤ lam₂`. -/
theorem exists_detHessianGE_detHessianLE_of_continuousOn (hU_ne : U.Nonempty)
    (hU_bdd : Bornology.IsBounded U) (hf_cont : ContinuousOn f (closure U))
    (hf_pos : ∀ x ∈ closure U, 0 < f x) (hu_ge : MongeAmpere.DetHessianGEFun U u f)
    (hu_le : MongeAmpere.DetHessianLEFun U u f) :
    ∃ lam₁ lam₂ : ℝ, 0 < lam₁ ∧ 0 < lam₂ ∧ lam₁ ≤ lam₂ ∧
      DetHessianGE U u lam₁ ∧ DetHessianLE U u lam₂ := by
  have hK : IsCompact (closure U) := hU_bdd.isCompact_closure
  have hne : (closure U).Nonempty := hU_ne.closure
  obtain ⟨a, ha, hamin⟩ := hK.exists_isMinOn hne hf_cont
  obtain ⟨b, hb, hbmax⟩ := hK.exists_isMaxOn hne hf_cont
  have hpos : 0 < f a := hf_pos a ha
  have hab : f a ≤ f b := hamin hb
  refine ⟨f a, f b, hpos, hpos.trans_le hab, hab, ?_, ?_⟩
  · exact detHessianGE_of_detHessianGEFun hu_ge fun x hx => hamin (subset_closure hx)
  · exact detHessianLE_of_detHessianLEFun hu_le fun x hx => hbmax (subset_closure hx)

end MongeAmpere

end
