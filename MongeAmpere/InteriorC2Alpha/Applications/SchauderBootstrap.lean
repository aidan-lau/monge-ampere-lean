/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Defs.IsLocallyHolderOn
public import MongeAmpere.Defs.HessianMatrix
public import MongeAmpere.Compat.Holder
public import MongeAmpere.Compat.Hessian
public import MongeAmpere.Compat.Convexity
public import MongeAmpere.Dirichlet.Smooth.InteriorRegularity.MongeAmpereBootstrap

/-!
# Schauder bootstrap for `det D²u = f` (Gilbarg–Trudinger, Lemma 17.16)

Adapter for `contDiffOn_infty_of_det_hessianMatrix_eq_one` and
`contDiffOn_infty_and_strictConvexOn_of_det_eq`. The library's `contDiffOn_of_det_hessian_eq`
(Caffarelli–Nirenberg–Spruck interior regularity) needs `u` convex on its open set; a positive
definite Hessian gives convexity only on convex sets, so it is applied on balls inside `Ω` and the
conclusion is glued (`ContDiffOn` is local).

* `contDiffOn_of_det_hessianMatrix_eq`: a `C²` function with a positive definite, locally
  `C^α` Hessian and `det D²u = f` (`f` smooth and positive) on an open set is `C^∞` there
  (`d = 0` is trivial);
* `contDiffOn_of_det_hessianMatrix_eq_one`: the statement of
  `contDiffOn_infty_of_det_hessianMatrix_eq_one` (`f ≡ 1`).
-/

public section

open Set Metric
open scoped NNReal ContDiff

namespace MongeAmpere.InteriorSmoothness

variable {d : ℕ}

/-- On a point space every function is `C^∞`. -/
theorem contDiffOn_of_subsingleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Subsingleton E] (u : E → ℝ) (Ω : Set E) : ContDiffOn ℝ ∞ u Ω := by
  rcases isEmpty_or_nonempty E with hE | ⟨⟨e⟩⟩
  · exact fun x => isEmptyElim x
  · have : u = fun _ => u e := funext fun y => congrArg u (Subsingleton.elim _ _)
    rw [this]
    exact contDiffOn_const

/-- Schauder bootstrap: a `C²` function on an open set `Ω` whose Hessian is positive definite and
locally `α`-Hölder (`0 < α < 1`), with `det D²u = f` for a smooth `f > 0`, is `C^∞` on `Ω`. -/
theorem contDiffOn_of_det_hessianMatrix_eq {α : ℝ≥0} (hα : α ∈ Ioo (0 : ℝ≥0) 1)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u f : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (huα : IsLocallyHolderOn α Ω (iteratedFDeriv ℝ 2 u))
    (hf : ContDiffOn ℝ ∞ f Ω) (hfpos : ∀ x ∈ Ω, 0 < f x)
    (hpos : ∀ x ∈ Ω, (hessianMatrix u x).PosDef) (hdet : ∀ x ∈ Ω, (hessianMatrix u x).det = f x) :
    ContDiffOn ℝ ∞ u Ω := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact contDiffOn_of_subsingleton u Ω
  have : NeZero d := ⟨hd.ne'⟩
  have hloc := Compat.forall_exists_hasC2AlphaBound_ball hΩ hu huα
  refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
  refine ⟨ball x ε, isOpen_ball, mem_ball_self hε, ?_⟩
  refine ContDiffOn.mono ?_ inter_subset_right
  have hB2 : ContDiffOn ℝ 2 u (ball x ε) := hu.mono hεΩ
  refine MongeAmpere.contDiffOn_of_det_hessian_eq isOpen_ball
    (α := (α : ℝ)) (f := f) (mod_cast hα.1) (mod_cast hα.2) (hf.mono hεΩ)
    (fun y hy => hfpos y (hεΩ hy)) (fun y hy => hloc y (hεΩ hy))
    (Compat.convexOn_of_posDef_hessianMatrix isOpen_ball (convex_ball x ε) hB2
      fun y hy => hpos y (hεΩ hy)) fun y hy => ?_
  rw [Compat.det_fderiv_gradient_eq_det_hessianMatrix hΩ hu (hεΩ hy)]
  exact hdet y (hεΩ hy)

/-- Gilbarg–Trudinger, Lemma 17.16 specialized to `det D²u = 1`: the statement of
`contDiffOn_infty_of_det_hessianMatrix_eq_one`. -/
theorem contDiffOn_of_det_hessianMatrix_eq_one (α : ℝ≥0) (hα : α ∈ Ioo (0 : ℝ≥0) 1)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ) (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (huα : IsLocallyHolderOn α Ω (iteratedFDeriv ℝ 2 u))
    (hpos : ∀ x ∈ Ω, (hessianMatrix u x).PosDef) (hdet : ∀ x ∈ Ω, (hessianMatrix u x).det = 1) :
    ContDiffOn ℝ ∞ u Ω :=
  contDiffOn_of_det_hessianMatrix_eq (f := fun _ => 1) hα hΩ hu huα contDiffOn_const
    (fun _ _ => one_pos) hpos hdet

end MongeAmpere.InteriorSmoothness

end
