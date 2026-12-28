/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Basic.HessianAlgebra
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Entries of the Hessian matrix and the norm of the second derivative

`|∂_i∂_j u| ≤ ‖D²u‖ ≤ d² max |∂_i∂_j u|`, the same for differences, and the converse of
`HolderOnWith.dist_le` (`holderOnWith_of_forall_dist_le`).
-/

public section

open Set Metric
open scoped NNReal ENNReal

namespace MongeAmpere

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `∂_i∂_j u(x) = D²u(x)[e_i, e_j]`. -/
theorem hessianMatrix_eq_iteratedFDeriv (u : E → ℝ) (x : E) (i j : Fin d) :
    hessianMatrix u x i j =
      iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
  rw [iteratedFDeriv_two_apply]
  rfl

private theorem prod_norm_single_two (i j : Fin d) :
    ∏ l : Fin 2, ‖(![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j 1] : Fin 2 → E) l‖
      = 1 := by
  simp [Fin.prod_univ_two, PiLp.norm_single]

/-- `|∂_i∂_j u(x)| ≤ ‖D²u(x)‖`. -/
theorem abs_hessianMatrix_le (u : E → ℝ) (x : E) (i j : Fin d) :
    |hessianMatrix u x i j| ≤ ‖iteratedFDeriv ℝ 2 u x‖ := by
  rw [hessianMatrix_eq_iteratedFDeriv, ← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ 2 u x).le_opNorm _).trans (le_of_eq ?_)
  rw [prod_norm_single_two, mul_one]

/-- `|∂_i∂_j u(x) - ∂_i∂_j u(y)| ≤ ‖D²u(x) - D²u(y)‖`. -/
theorem abs_hessianMatrix_sub_le (u : E → ℝ) (x y : E) (i j : Fin d) :
    |hessianMatrix u x i j - hessianMatrix u y i j| ≤
      ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ := by
  rw [hessianMatrix_eq_iteratedFDeriv, hessianMatrix_eq_iteratedFDeriv,
    ← _root_.sub_apply, ← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y).le_opNorm _).trans (le_of_eq ?_)
  rw [prod_norm_single_two, mul_one]

/-- A bilinear form on `ℝ^d` with entries bounded by `c` has norm at most `d² c`. -/
theorem norm_le_of_forall_abs_apply_single
    {T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j, |T ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤ c) :
    ‖T‖ ≤ d ^ 2 * c := by
  refine T.opNorm_le_bound (by positivity) fun m => ?_
  have hm : ∀ k, m k = ∑ j, m k j • EuclideanSpace.single j (1 : ℝ) := fun k => by
    have := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.sum_repr (m k)
    simpa [EuclideanSpace.basisFun_apply] using this.symm
  have hT : T m = ∑ r : Fin 2 → Fin d, (∏ k, m k (r k)) *
      T fun k => EuclideanSpace.single (r k) (1 : ℝ) := by
    conv_lhs => rw [show m = fun k => ∑ j, m k j • EuclideanSpace.single j (1 : ℝ) from
      funext hm]
    rw [T.map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [T.map_smul_univ, smul_eq_mul]
  have hr : ∀ r : Fin 2 → Fin d, |T fun k => EuclideanSpace.single (r k) (1 : ℝ)| ≤ c := by
    intro r
    have e : (fun k => EuclideanSpace.single (r k) (1 : ℝ)) =
        ![EuclideanSpace.single (r 0) 1, EuclideanSpace.single (r 1) 1] := by
      funext k
      fin_cases k <;> rfl
    rw [e]
    exact h _ _
  rw [hT, Real.norm_eq_abs]
  calc |∑ r : Fin 2 → Fin d, (∏ k, m k (r k)) * T fun k => EuclideanSpace.single (r k) 1|
      ≤ ∑ r : Fin 2 → Fin d, |(∏ k, m k (r k)) * T fun k => EuclideanSpace.single (r k) 1| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : Fin 2 → Fin d, (∏ k, ‖m k‖) * c := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [abs_mul, Finset.abs_prod]
        refine mul_le_mul (Finset.prod_le_prod₀ (fun k _ => abs_nonneg _) fun k _ => ?_) (hr r)
          (abs_nonneg _) (Finset.prod_nonneg fun k _ => norm_nonneg _)
        rw [← Real.norm_eq_abs]
        exact PiLp.norm_apply_le (m k) (r k)
    _ = d ^ 2 * c * ∏ k, ‖m k‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- `‖D²u(x)‖ ≤ d² c` if all Hessian entries at `x` are bounded by `c`. -/
theorem norm_iteratedFDeriv_two_le_of_abs_hessianMatrix_le (u : E → ℝ) (x : E) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i j, |hessianMatrix u x i j| ≤ c) :
    ‖iteratedFDeriv ℝ 2 u x‖ ≤ d ^ 2 * c :=
  norm_le_of_forall_abs_apply_single hc fun i j => by
    rw [← hessianMatrix_eq_iteratedFDeriv]
    exact h i j

/-- `‖D²u(x) - D²u(y)‖ ≤ d² c` if all Hessian entries of `D²u(x) - D²u(y)` are bounded by `c`. -/
theorem norm_iteratedFDeriv_two_sub_le_of_abs_hessianMatrix_sub_le (u : E → ℝ) (x y : E) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i j, |hessianMatrix u x i j - hessianMatrix u y i j| ≤ c) :
    ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤ d ^ 2 * c :=
  norm_le_of_forall_abs_apply_single hc fun i j => by
    rw [_root_.sub_apply, ← hessianMatrix_eq_iteratedFDeriv, ← hessianMatrix_eq_iteratedFDeriv]
    exact h i j

/-- The converse of `HolderOnWith.dist_le`. -/
theorem holderOnWith_of_forall_dist_le {Y : Type*} [PseudoMetricSpace Y] {f : E → Y}
    {s : Set E} {K γ : ℝ≥0} (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ K * dist x y ^ (γ : ℝ)) :
    HolderOnWith K γ f s := by
  intro x hx y hy
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg γ.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

end MongeAmpere
