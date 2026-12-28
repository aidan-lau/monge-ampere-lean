/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Evans–Krylov: commuting directional derivatives

Infrastructure for the linearization of a concave equation
(`MongeAmpere.Elliptic.EvansKrylov.Linearization`): the directional
derivative `ddir a g y = Dg(y) a`, its locality on open sets, and the commutation of directional
derivatives (Schwarz) up to order four for `C⁴` functions, obtained from the second-order symmetry
`ContDiffAt.isSymmSndFDerivAt` applied to iterated directional derivatives.

## Main results

* `ddir_ddir_eq`: `∂_a ∂_b g = D²g (a, b)`.
* `eqOn_ddir_comm`: `∂_a ∂_b g = ∂_b ∂_a g` on `U` for `g ∈ C²(U)`.
* `eqOn_ddir4_swap`: `∂_a ∂_b ∂_c ∂_d v = ∂_c ∂_d ∂_a ∂_b v` on `U` for `v ∈ C⁴(U)`.
-/

@[expose] public section

namespace MongeAmpere

open Set Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The directional derivative `∂_a g (y) = Dg(y) a`. -/
noncomputable def ddir (a : E) (g : E → F) : E → F := fun y => fderiv ℝ g y a

theorem ddir_apply (a : E) (g : E → F) (y : E) : ddir a g y = fderiv ℝ g y a := rfl

/-- Locality: functions equal on an open set have equal directional derivatives there. -/
theorem eqOn_ddir {U : Set E} (hU : IsOpen U) {g₁ g₂ : E → F} (h : EqOn g₁ g₂ U) (a : E) :
    EqOn (ddir a g₁) (ddir a g₂) U := fun y hy => by
  simp only [ddir, (h.eventuallyEq_of_mem (hU.mem_nhds hy)).fderiv_eq]

/-- Directional derivatives lower the smoothness by one. -/
theorem contDiffOn_ddir {U : Set E} (hU : IsOpen U) {g : E → F} {m k : WithTop ℕ∞}
    (hg : ContDiffOn ℝ k g U) (hmk : m + 1 ≤ k) (a : E) : ContDiffOn ℝ m (ddir a g) U :=
  (hg.fderiv_of_isOpen hU hmk).clm_apply contDiffOn_const

/-- `∂_a ∂_b g (y) = D²g(y) (a, b)`. -/
theorem ddir_ddir_eq {g : E → F} {y : E} (hg : DifferentiableAt ℝ (fderiv ℝ g) y) (a b : E) :
    ddir a (ddir b g) y = fderiv ℝ (fderiv ℝ g) y a b := by
  change fderiv ℝ (fun z => fderiv ℝ g z b) y a = _
  rw [fderiv_clm_apply hg (differentiableAt_const b)]
  simp

/-- **Schwarz** for directional derivatives on an open set. -/
theorem eqOn_ddir_comm {U : Set E} (hU : IsOpen U) {g : E → F} (hg : ContDiffOn ℝ 2 g U)
    (a b : E) : EqOn (ddir a (ddir b g)) (ddir b (ddir a g)) U := fun y hy => by
  have hgy : ContDiffAt ℝ 2 g y := hg.contDiffAt (hU.mem_nhds hy)
  have hd : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hgy.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [ddir_ddir_eq hd, ddir_ddir_eq hd]
  exact (hgy.isSymmSndFDerivAt (by simp)).eq a b

/-- Order-four commutation: `∂_a ∂_b ∂_c ∂_d v = ∂_c ∂_d ∂_a ∂_b v` on `U` for `v ∈ C⁴(U)`. -/
theorem eqOn_ddir4_swap {U : Set E} (hU : IsOpen U) {v : E → F} (hv : ContDiffOn ℝ 4 v U)
    (a b c d : E) :
    EqOn (ddir a (ddir b (ddir c (ddir d v)))) (ddir c (ddir d (ddir a (ddir b v)))) U := by
  have h3 : ∀ x : E, ContDiffOn ℝ 3 (ddir x v) U := fun x =>
    contDiffOn_ddir hU hv (by norm_num) x
  have h2 : ∀ x y : E, ContDiffOn ℝ 2 (ddir x (ddir y v)) U := fun x y =>
    contDiffOn_ddir hU (h3 y) (by norm_num) x
  have hv2 : ContDiffOn ℝ 2 v U := hv.of_le (by norm_num)
  have h32 : ∀ x : E, ContDiffOn ℝ 2 (ddir x v) U := fun x => (h3 x).of_le (by norm_num)
  -- swap in the middle: `a b c d → a c b d`
  have s1 : EqOn (ddir a (ddir b (ddir c (ddir d v)))) (ddir a (ddir c (ddir b (ddir d v)))) U :=
    eqOn_ddir hU (eqOn_ddir_comm hU (h32 d) b c) a
  -- swap at the front: `a c b d → c a b d`
  have s2 : EqOn (ddir a (ddir c (ddir b (ddir d v)))) (ddir c (ddir a (ddir b (ddir d v)))) U :=
    eqOn_ddir_comm hU (h2 b d) a c
  -- swap at the back: `c a b d → c a d b`
  have s3 : EqOn (ddir c (ddir a (ddir b (ddir d v)))) (ddir c (ddir a (ddir d (ddir b v)))) U :=
    eqOn_ddir hU (eqOn_ddir hU (eqOn_ddir_comm hU hv2 b d) a) c
  -- swap in the middle: `c a d b → c d a b`
  have s4 : EqOn (ddir c (ddir a (ddir d (ddir b v)))) (ddir c (ddir d (ddir a (ddir b v)))) U :=
    eqOn_ddir hU (eqOn_ddir_comm hU (h32 b) a d) c
  exact s1.trans (s2.trans (s3.trans s4))

/-- Directional derivatives commute with continuous linear maps. -/
theorem ddir_clm_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (T : F →L[ℝ] G)
    {g : E → F} {y : E} (hg : DifferentiableAt ℝ g y) (a : E) :
    ddir a (fun z => T (g z)) y = T (ddir a g y) := by
  change fderiv ℝ (T ∘ g) y a = T (fderiv ℝ g y a)
  rw [(T.hasFDerivAt.comp y hg.hasFDerivAt).fderiv]
  rfl

/-- Directional derivatives of finite sums. -/
theorem ddir_sum {ι : Type*} (s : Finset ι) {g : ι → E → F} {y : E}
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) y) (a : E) :
    ddir a (fun z => ∑ i ∈ s, g i z) y = ∑ i ∈ s, ddir a (g i) y := by
  have e : (fun z => ∑ i ∈ s, g i z) = ∑ i ∈ s, g i := by
    ext z; simp [Finset.sum_apply]
  simp only [ddir]
  rw [e, fderiv_sum hg]
  simp

end MongeAmpere

end
