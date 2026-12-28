/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import MongeAmpere.Elliptic.LinearDirichlet.MaximumPrinciple

/-!
# The polynomial Dirichlet problem for `Δ` on the unit ball

Step L3 of the linear Schauder theory used in the continuity method for (F7).
Existence for the base operator of the continuity method without potential theory: for a
polynomial `p` of degree `≤ d`, the linear map `q ↦ Δ((|x|² - 1) q)` sends the
finite-dimensional space of polynomials of degree `≤ d` into itself (homogeneous components and
`MvPolynomial.IsHomogeneous.pderiv`), it is injective by the maximum principle
(`eqOn_of_linOp_eq`, a polynomial vanishing on a small cube is zero by
`MvPolynomial.funext_set`), hence surjective; so `Δ v = p` in `E n`, `v = 0` on the unit sphere
has a polynomial solution `v = (|x|² - 1) q`.

## Main results

* `polyEval`, `hasFDerivAt_polyEval`, `contDiff_polyEval`, `fderiv_fderiv_polyEval_apply`,
  `sum_fderiv_fderiv_polyEval` (`Δ (polyEval p) = polyEval (polyLap p)`).
* `polyRho` (`|x|² - 1`), `polyT` (`q ↦ Δ(polyRho q)`), `polyT_mem`, `polyT_injective`.
* `exists_poly_dirichlet_ball`.
-/

@[expose] public section

namespace MongeAmpere

open MvPolynomial

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- Evaluation of a polynomial on `E n`. -/
noncomputable def polyEval (p : MvPolynomial (Fin n) ℝ) (x : E n) : ℝ := eval (fun i => x i) p

/-- Evaluation is additive. -/
theorem polyEval_add (p q : MvPolynomial (Fin n) ℝ) (x : E n) :
    polyEval (p + q) x = polyEval p x + polyEval q x := by simp [polyEval]

/-- Evaluation is multiplicative. -/
theorem polyEval_mul (p q : MvPolynomial (Fin n) ℝ) (x : E n) :
    polyEval (p * q) x = polyEval p x * polyEval q x := by simp [polyEval]

/-- Evaluation of a variable. -/
theorem polyEval_X (i : Fin n) (x : E n) : polyEval (X i) x = x i := by simp [polyEval]

/-- Evaluation of a constant. -/
theorem polyEval_C (a : ℝ) (x : E n) : polyEval (C a : MvPolynomial (Fin n) ℝ) x = a := by
  simp [polyEval]

/-- The derivative of a polynomial: `D p = ∑ᵢ (∂ᵢ p) dxᵢ`. -/
theorem hasFDerivAt_polyEval (p : MvPolynomial (Fin n) ℝ) (x : E n) :
    HasFDerivAt (polyEval p)
      (∑ i, polyEval (pderiv i p) x • (EuclideanSpace.proj i : (E n) →L[ℝ] ℝ)) x := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : polyEval (C a : MvPolynomial (Fin n) ℝ) = fun _ => a := funext fun y => polyEval_C a y
    rw [this]
    have hz : polyEval (0 : MvPolynomial (Fin n) ℝ) x = 0 := by simp [polyEval]
    simpa [pderiv_C, hz] using hasFDerivAt_const (𝕜 := ℝ) a x
  | add p q hp hq =>
    have : polyEval (p + q) = fun y => polyEval p y + polyEval q y :=
      funext fun y => polyEval_add p q y
    rw [this]
    convert hp.add hq using 1
    simp [map_add, polyEval_add, add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have : polyEval (p * X i) = fun y => polyEval p y * y i :=
      funext fun y => by rw [polyEval_mul, polyEval_X]
    rw [this]
    have hi : HasFDerivAt (fun y : E n => y i) (EuclideanSpace.proj i : (E n) →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj i : (E n) →L[ℝ] ℝ).hasFDerivAt
    convert hp.mul hi using 1
    ext v
    have hz : polyEval (0 : MvPolynomial (Fin n) ℝ) x = 0 := by simp [polyEval]
    simp [pderiv_X, polyEval_add, polyEval_mul, polyEval_X, add_mul,
      Finset.sum_add_distrib, Pi.single_apply, Finset.mul_sum, apply_ite (fun q => polyEval q x),
      hz, ite_mul, mul_assoc]


open scoped ContDiff

/-- Polynomials are `C^∞`. -/
theorem contDiff_polyEval (p : MvPolynomial (Fin n) ℝ) : ContDiff ℝ ∞ (polyEval p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : polyEval (C a : MvPolynomial (Fin n) ℝ) = fun _ => a := funext fun y => polyEval_C a y
    rw [this]; exact contDiff_const
  | add p q hp hq =>
    have : polyEval (p + q) = fun y => polyEval p y + polyEval q y :=
      funext fun y => polyEval_add p q y
    rw [this]; exact hp.add hq
  | mul_X p i hp =>
    have : polyEval (p * X i) = fun y => polyEval p y * y i :=
      funext fun y => by rw [polyEval_mul, polyEval_X]
    rw [this]
    exact hp.mul (EuclideanSpace.proj i : (E n) →L[ℝ] ℝ).contDiff

/-- The derivative of a polynomial as a function. -/
theorem fderiv_polyEval (p : MvPolynomial (Fin n) ℝ) :
    fderiv ℝ (polyEval p) =
      fun x => ∑ i, polyEval (pderiv i p) x • (EuclideanSpace.proj i : (E n) →L[ℝ] ℝ) :=
  funext fun x => (hasFDerivAt_polyEval p x).fderiv

/-- The second derivative of a polynomial. -/
theorem fderiv_fderiv_polyEval_apply (p : MvPolynomial (Fin n) ℝ) (x v w : E n) :
    fderiv ℝ (fderiv ℝ (polyEval p)) x v w =
      ∑ i, ∑ j, polyEval (pderiv j (pderiv i p)) x * v j * w i := by
  have h : HasFDerivAt (fun y => ∑ i, polyEval (pderiv i p) y •
      (EuclideanSpace.proj i : (E n) →L[ℝ] ℝ))
      (∑ i, (∑ j, polyEval (pderiv j (pderiv i p)) x •
        (EuclideanSpace.proj j : (E n) →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.proj i : (E n) →L[ℝ] ℝ)) x :=
    HasFDerivAt.fun_sum fun i _ =>
      (hasFDerivAt_polyEval (pderiv i p) x).smul_const (EuclideanSpace.proj i : (E n) →L[ℝ] ℝ)
  rw [fderiv_polyEval, h.fderiv]
  simp [Finset.mul_sum, mul_comm, mul_left_comm]

/-- The polynomial Laplacian. -/
noncomputable def polyLap : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  ∑ i, (pderiv i).toLinearMap ∘ₗ (pderiv i).toLinearMap

/-- Unfolding `polyLap`. -/
theorem polyLap_apply (p : MvPolynomial (Fin n) ℝ) : polyLap p = ∑ i, pderiv i (pderiv i p) := by
  simp [polyLap]

/-- The Laplacian of a polynomial function is the evaluation of `polyLap`. -/
theorem sum_fderiv_fderiv_polyEval (p : MvPolynomial (Fin n) ℝ) (x : E n) :
    ∑ k, fderiv ℝ (fderiv ℝ (polyEval p)) x (EuclideanSpace.single k 1)
      (EuclideanSpace.single k 1) = polyEval (polyLap p) x := by
  simp only [fderiv_fderiv_polyEval_apply, polyLap_apply, PiLp.single_apply]
  simp [polyEval, map_sum]


/-- The defining polynomial `|x|² - 1` of the unit ball. -/
noncomputable def polyRho : MvPolynomial (Fin n) ℝ := ∑ i, X i * X i - 1

/-- `polyRho` evaluates to `|y|² - 1`. -/
theorem polyEval_rho (y : E n) : polyEval polyRho y = ‖y‖ ^ 2 - 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [polyRho, polyEval, Real.norm_eq_abs, sq]

/-- `q ↦ Δ((|x|² - 1) q)` on polynomials. -/
noncomputable def polyT : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  polyLap ∘ₗ LinearMap.mulLeft ℝ polyRho

/-- Unfolding `polyT`. -/
theorem polyT_apply (q : MvPolynomial (Fin n) ℝ) : polyT q = polyLap (polyRho * q) := rfl

/-- A homogeneous polynomial of degree `k ≤ d` has total degree `≤ d`. -/
theorem mem_of_isHomogeneous {r : MvPolynomial (Fin n) ℝ} {k d : ℕ} (h : r.IsHomogeneous k)
    (hk : k ≤ d) : r ∈ restrictTotalDegree (Fin n) ℝ d :=
  (mem_restrictTotalDegree _ _ _).2 (h.totalDegree_le.trans hk)

/-- `Δ` lowers the degree of homogeneous polynomials by `2`. -/
theorem polyLap_mem_of_isHomogeneous {r : MvPolynomial (Fin n) ℝ} {k d : ℕ}
    (h : r.IsHomogeneous k) (hk : k ≤ d + 2) : polyLap r ∈ restrictTotalDegree (Fin n) ℝ d := by
  rw [polyLap_apply]
  refine Submodule.sum_mem _ fun i _ => mem_of_isHomogeneous (h.pderiv.pderiv) (by omega)

/-- `polyT` preserves the degree of homogeneous polynomials. -/
theorem polyT_mem_of_isHomogeneous {q : MvPolynomial (Fin n) ℝ} {k : ℕ} (h : q.IsHomogeneous k) :
    polyT q ∈ restrictTotalDegree (Fin n) ℝ k := by
  rw [polyT_apply, polyRho, sub_mul, one_mul, map_sub, Finset.sum_mul, map_sum]
  refine Submodule.sub_mem _ (Submodule.sum_mem _ fun j _ => ?_)
    (polyLap_mem_of_isHomogeneous h (by omega))
  have hj := (isHomogeneous_X ℝ j).mul ((isHomogeneous_X ℝ j).mul h)
  rw [← mul_assoc] at hj
  exact polyLap_mem_of_isHomogeneous hj (by omega)

/-- `polyT` preserves `restrictTotalDegree d`. -/
theorem polyT_mem {q : MvPolynomial (Fin n) ℝ} {d : ℕ}
    (hq : q ∈ restrictTotalDegree (Fin n) ℝ d) : polyT q ∈ restrictTotalDegree (Fin n) ℝ d := by
  rw [mem_restrictTotalDegree] at hq
  rw [← sum_homogeneousComponent q, map_sum]
  refine Submodule.sum_mem _ fun k hk => ?_
  have hk' : k ≤ d := by rw [Finset.mem_range] at hk; omega
  have := polyT_mem_of_isHomogeneous (homogeneousComponent_isHomogeneous k q)
  rw [mem_restrictTotalDegree] at this ⊢
  exact this.trans hk'

/-- The restriction of `polyT` to polynomials of degree `≤ d`. -/
noncomputable def polyTd (d : ℕ) :
    restrictTotalDegree (Fin n) ℝ d →ₗ[ℝ] restrictTotalDegree (Fin n) ℝ d :=
  polyT.restrict fun _ hq => polyT_mem hq

/-- `linOp` with `a = I`, `b = 0` is the Laplacian. -/
theorem linOp_one_zero (u : (E n) → ℝ) (x : E n) :
    linOp (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ => 0) u x =
      ∑ k, fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) := by
  simp [linOp, Matrix.one_apply]

/-- The identity matrix is `1`-elliptic. -/
theorem elliptic_one (ξ : E n) :
    1 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j * ξ i * ξ j := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Matrix.one_apply, Real.norm_eq_abs, sq]

/-- `polyT` is injective: maximum principle on the unit ball. -/
theorem polyT_injective [NeZero n] (q : MvPolynomial (Fin n) ℝ) (hq : polyT q = 0) : q = 0 := by
  set v : (E n) → ℝ := polyEval (polyRho * q) with hv
  have hvc : ContDiff ℝ ∞ v := contDiff_polyEval _
  have h0 : Set.EqOn v (fun _ => 0) (closure (Metric.ball (0 : E n) 1)) := by
    refine eqOn_of_linOp_eq (a := fun _ => 1) (b := fun _ => 0) (θ := 1) (B := 0)
      Metric.isOpen_ball Metric.isBounded_ball one_pos (fun x _ ξ => elliptic_one ξ)
      (fun _ _ _ => by simp) hvc.continuous.continuousOn
      (hvc.of_le (by norm_num)).contDiffOn continuousOn_const contDiffOn_const
      (fun x _ => ?_) (fun x hx => ?_)
    · rw [linOp_one_zero, linOp_one_zero, sum_fderiv_fderiv_polyEval, ← polyT_apply, hq]
      simp [polyEval]
    · rw [frontier_ball (0 : E n) one_ne_zero, mem_sphere_zero_iff_norm] at hx
      rw [hv, polyEval_mul, polyEval_rho, hx]; ring
  have hc : (0 : ℝ) < 1 / (n + 1) := by positivity
  refine MvPolynomial.funext_set (fun _ => Set.Ioo (-(1 / (n + 1 : ℝ))) (1 / (n + 1)))
    (fun _ => Set.Ioo_infinite (by linarith)) fun x hx => ?_
  set y : E n := WithLp.toLp 2 x
  have hy : ‖y‖ ^ 2 < 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hlt : ∀ i, ‖y i‖ ^ 2 < 1 / (n + 1) := by
      intro i
      have := hx i (Set.mem_univ i)
      simp only [Set.mem_Ioo] at this
      have hyi : y i = x i := rfl
      rw [Real.norm_eq_abs, sq_abs, hyi]
      have h1 : x i ^ 2 < (1 / (n + 1)) ^ 2 := by
        rw [sq_lt_sq, abs_of_pos hc]; exact abs_lt.2 this
      have h2 : (1 / (n + 1 : ℝ)) ^ 2 ≤ 1 / (n + 1) := by
        rw [sq]
        exact mul_le_of_le_one_left hc.le (by rw [div_le_one (by positivity)]; linarith)
      linarith
    calc ∑ i, ‖y i‖ ^ 2 < ∑ _i : Fin n, 1 / (n + 1 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hlt i
      _ = n / (n + 1) := by simp [div_eq_mul_inv]
      _ < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hyB : y ∈ closure (Metric.ball (0 : E n) 1) := by
    refine subset_closure ?_
    rw [mem_ball_zero_iff]
    nlinarith [norm_nonneg y]
  have h1 := h0 hyB
  rw [hv, polyEval_mul, polyEval_rho] at h1
  have h2 : polyEval q y = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · linarith
    · exact h
  simpa [polyEval, y] using h2

/-- **Polynomial Dirichlet problem on the unit ball.** For every polynomial `p` there is a
polynomial `v` (in particular `C^∞`) with `Δ v = p` on `E n` and `v = 0` on the unit sphere. -/
theorem exists_poly_dirichlet_ball [NeZero n] (p : MvPolynomial (Fin n) ℝ) :
    ∃ q : MvPolynomial (Fin n) ℝ, ContDiff ℝ ∞ (polyEval (polyRho * q)) ∧
      (∀ x, ∑ k, fderiv ℝ (fderiv ℝ (polyEval (polyRho * q))) x (EuclideanSpace.single k 1)
        (EuclideanSpace.single k 1) = polyEval p x) ∧
      ∀ x ∈ Metric.sphere (0 : E n) 1, polyEval (polyRho * q) x = 0 := by
  set d := p.totalDegree
  have hinj : Function.Injective (polyTd (n := n) d) := by
    intro q₁ q₂ h
    have h' : polyT ((q₁ : MvPolynomial (Fin n) ℝ) - (q₂ : MvPolynomial (Fin n) ℝ)) = 0 := by
      have := congrArg Subtype.val h
      simp only [polyTd, LinearMap.restrict_apply] at this
      rw [map_sub, this, sub_self]
    exact Subtype.ext (sub_eq_zero.1 (polyT_injective _ h'))
  obtain ⟨q, hq⟩ := (LinearMap.injective_iff_surjective.1 hinj)
    ⟨p, (mem_restrictTotalDegree _ _ _).2 le_rfl⟩
  have hTq : polyT (q : MvPolynomial (Fin n) ℝ) = p := by
    have := congrArg Subtype.val hq
    simpa [polyTd, LinearMap.restrict_apply] using this
  refine ⟨q, contDiff_polyEval _, fun x => ?_, fun x hx => ?_⟩
  · rw [sum_fderiv_fderiv_polyEval, ← polyT_apply, hTq]
  · rw [mem_sphere_zero_iff_norm] at hx
    rw [polyEval_mul, polyEval_rho, hx]; ring

end MongeAmpere

end
