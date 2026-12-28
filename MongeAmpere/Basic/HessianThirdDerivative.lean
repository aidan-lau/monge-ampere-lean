/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Basic.HessianAlgebra
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Derivatives of the Hessian matrix

`∂_v (D²f)_{kl} = D³f(v, e_k, e_l)` where `f` is `C³`, and the rows of a Hessian field are curl free
(`fderiv_hessianMatrix_apply_comm`).
-/

public section

open Matrix Finset

namespace MongeAmpere

variable {d : ℕ}

local notation "Ed" => EuclideanSpace ℝ (Fin d)

/-- `fderiv (fun y => G y a) x v = fderiv G x v a` for a field `G` of continuous linear maps. -/
theorem fderiv_apply_const_apply {E' F G : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {H : E' → F →L[ℝ] G} {x : E'} (hH : DifferentiableAt ℝ H x) (a : F) (v : E') :
    fderiv ℝ (fun y => H y a) x v = fderiv ℝ H x v a := by
  rw [fderiv_clm_apply hH (differentiableAt_const a)]
  simp

/-- Third derivatives: `∂_v (D²f(·) a b) = D³f(x) v a b`. -/
theorem fderiv_fderiv_fderiv_apply {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : E' → ℝ} {x : E'} (hf : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x) (a b v : E') :
    fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ f) y a b) x v
      = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v a b := by
  rw [fderiv_apply_const_apply (hf.clm_apply (differentiableAt_const a)) b v,
    fderiv_apply_const_apply hf a v]

/-- For `f` `C³` at `x`, `D³f(x) v a b` is symmetric in `(v, b)`. -/
theorem fderiv_fderiv_fderiv_apply_comm {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : E' → ℝ} {x : E'} (hf : ContDiffAt ℝ 3 f x) (a b v : E') :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v a b = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x b a v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  -- symmetry in the last two arguments, from the symmetry of `D²f` near `x`
  have hlast : ∀ p q w : E', fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x w p q
      = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x w q p := by
    intro p q w
    rw [← fderiv_fderiv_fderiv_apply hd, ← fderiv_fderiv_fderiv_apply hd]
    have hev : (fun y => fderiv ℝ (fderiv ℝ f) y p q) =ᶠ[nhds x]
        fun y => fderiv ℝ (fderiv ℝ f) y q p := by
      filter_upwards [hf.eventually (by simp)] with y hy
      exact hy.isSymmSndFDerivAt (by simp; norm_num) p q
    rw [hev.fderiv_eq]
  -- symmetry in the first two arguments: `Df` is `C²` at `x`
  have hfirst : ∀ p q w : E', fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x p q w
      = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x q p w := by
    intro p q w
    rw [(hf.fderiv_right (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp) p q]
  rw [hlast, hfirst, hlast]

/-- `∂_v (D²f)_{kl}(x) = D³f(x) v e_k e_l`. -/
theorem fderiv_hessianMatrix_apply {f : Ed → ℝ} {x : Ed}
    (hf : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x) (k l : Fin d) (v : Ed) :
    fderiv ℝ (fun y => hessianMatrix f y k l) x v
      = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v (EuclideanSpace.single k 1)
        (EuclideanSpace.single l 1) :=
  fderiv_fderiv_fderiv_apply hf _ _ v

/-- The entries of `D²f` are differentiable at `x` when `D²f` is. -/
theorem differentiableAt_hessianMatrix_apply {f : Ed → ℝ} {x : Ed}
    (hf : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x) (k l : Fin d) :
    DifferentiableAt ℝ (fun y => hessianMatrix f y k l) x :=
  (hf.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)

/-- `D²f` is differentiable at points where `f` is `C³`. -/
theorem differentiableAt_fderiv_fderiv_of_contDiffAt {f : Ed → ℝ} {x : Ed}
    (hf : ContDiffAt ℝ 3 f x) : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
  ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)

/-- The rows of a Hessian field are curl free: `∂_j (D²f)_{kl} = ∂_l (D²f)_{kj}` at points where
`f` is `C³`. -/
theorem fderiv_hessianMatrix_apply_comm {f : Ed → ℝ} {x : Ed} (hf : ContDiffAt ℝ 3 f x)
    (k j l : Fin d) :
    fderiv ℝ (fun y => hessianMatrix f y k l) x (EuclideanSpace.single j 1)
      = fderiv ℝ (fun y => hessianMatrix f y k j) x (EuclideanSpace.single l 1) := by
  have hd := differentiableAt_fderiv_fderiv_of_contDiffAt hf
  rw [fderiv_hessianMatrix_apply hd, fderiv_hessianMatrix_apply hd,
    fderiv_fderiv_fderiv_apply_comm hf]

end MongeAmpere
