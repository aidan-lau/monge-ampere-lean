/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Smooth.Domain.DiffeomorphismBounds
public import MongeAmpere.Elliptic.LinearDirichlet.BoundaryFlattening
public import MongeAmpere.Dirichlet.Smooth.Domain.BallDiffeomorphism
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Transfer of the linear Dirichlet problem between `B` and `U`

Part of step L9 of the linear Schauder theory used in the continuity method for (F7). For mutually
inverse `C^∞` maps `Ψ, Φ` with `Ψ(B) = U`, `Ψ(∂B) = ∂U`, `Ψ(B̄) = closure U` (`exists_diffeo_ball`,
`Dirichlet/Smooth/Domain/BallDiffeomorphism.lean`), the problem `linOp a b v = h` in `U`, `v = φ` on
`∂U` is equivalent to `linOp a' b' w = h ∘ Ψ` in `B`, `w = φ ∘ Ψ` on `∂B`, `v = w ∘ Φ`, with
`a' y = chartA a Φ (Ψ y)`, `b' y = chartB a b Φ (Ψ y)` (`linOp_comp` of
`Elliptic/LinearDirichlet/BoundaryFlattening.lean`).

## Main results

* `linOp_comp_diffeo`: `linOp a b (w ∘ Φ) x = linOp a' b' w (Φ x)` on `U`.
* `exists_chart_coeff_diffeo`: `a'` is symmetric, `θ'`-elliptic and `a'`, `b'` are `C^α(B̄)` with
  constant `θ'⁻¹`, `θ'` depending only on `Ψ, Φ, U, α, θ` (ellipticity via the adjoint:
  `η = DΦ(Ψ y)* ξ`, `ξ = DΨ(y)* η`).
* `exists_solution_transfer_diffeo`: a `C^{2,α}(B)` solution of the pulled-back problem gives a
  `C^{2,α}(U)` solution on `U`, with a constant depending only on `U`, `Φ`, `α`.
* `exists_data_pullback_diffeo`: `h ∘ Ψ ∈ C^α(B̄)` and `φ ∘ Ψ ∈ C^{2,α}` on an open
  neighbourhood of `B̄`, with constants depending only on `Ψ`, `α`.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped ContDiff

variable {n : ℕ}

/-- Finite sums of `C^α` functions. -/
theorem CAlphaBound.finset_sum_diffeo {X ι : Type*} [PseudoMetricSpace X] {s : Set X} {α : ℝ}
    (t : Finset ι) {F : ι → X → ℝ} {K : ι → ℝ} (h : ∀ i ∈ t, CAlphaBound s (F i) α (K i)) :
    CAlphaBound s (fun x => ∑ i ∈ t, F i x) α (∑ i ∈ t, K i) := by
  classical
  induction t using Finset.induction_on with
  | empty => intro x _ y _; simp
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i t)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem abs_clm_apply_coord_le_diffeo (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (i k : Fin n) : |A (stdE i) k| ≤ ‖A‖ := by
  refine (abs_apply_le_norm _ k).trans ?_
  have := A.le_opNorm (stdE i)
  rwa [norm_stdE, mul_one] at this

theorem abs_bilin_apply_coord_le_diffeo
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (i j k : Fin n) : |B (stdE i) (stdE j) k| ≤ ‖B‖ := by
  refine (abs_apply_le_norm _ k).trans ?_
  have h1 := (B (stdE i)).le_opNorm (stdE j)
  have h2 := B.le_opNorm (stdE i)
  rw [norm_stdE, mul_one] at h1 h2
  exact h1.trans h2

/-- **Transformation of `linOp` under the inverse diffeomorphism.** If `w` is `C²` on the unit
ball, `v = w ∘ Φ` satisfies `linOp a b v x = linOp a' b' w (Φ x)` on `U`, with the pulled-back
coefficients `a' y = chartA a Φ (Ψ y)`, `b' y = chartB a b Φ (Ψ y)`. -/
theorem linOp_comp_diffeo {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {Ψ Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΦ : ContDiff ℝ 2 Φ)
    (hΨΦ : ∀ x, Ψ (Φ x) = x) (hΦU : MapsTo Φ U (ball 0 1)) {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContDiffOn ℝ 2 w (ball 0 1)) (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ U) :
    linOp a b (fun x => w (Φ x)) x =
      linOp (fun y => chartA a Φ (Ψ y)) (fun y => chartB a b Φ (Ψ y)) w (Φ x) := by
  rw [linOp_comp isOpen_ball hUo hw hΦ.contDiffOn hΦU a b hx]
  simp only [linOp, hΨΦ]

/-- `D(Φ ∘ Ψ) = id` for `Φ ∘ Ψ = id`: `DΦ(Ψ y) ∘ DΨ(y) = id`. -/
theorem fderiv_comp_eq_id_diffeo {Ψ Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΨ : Differentiable ℝ Ψ) (hΦ : Differentiable ℝ Φ) (h : ∀ y, Φ (Ψ y) = y)
    (y : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ Φ (Ψ y) ∘L fderiv ℝ Ψ y = ContinuousLinearMap.id ℝ _ := by
  have hc : HasFDerivAt (fun z => Φ (Ψ z)) (fderiv ℝ Φ (Ψ y) ∘L fderiv ℝ Ψ y) y :=
    (hΦ (Ψ y)).hasFDerivAt.comp y (hΨ y).hasFDerivAt
  have hid : HasFDerivAt (fun z => Φ (Ψ z)) (ContinuousLinearMap.id ℝ _) y := by
    have : (fun z => Φ (Ψ z)) = id := funext h
    rw [this]; exact hasFDerivAt_id y
  exact hc.unique hid

theorem dist_le_two_of_mem_closedBall_diffeo {y z : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) (hz : z ∈ closedBall 0 1) :
    dist y z ≤ 2 := by
  have h1 := mem_closedBall_zero_iff.1 hy
  have h2 := mem_closedBall_zero_iff.1 hz
  rw [dist_eq_norm]
  calc ‖y - z‖ ≤ ‖y‖ + ‖z‖ := norm_sub_le _ _
    _ ≤ 2 := by linarith

/-- **Transfer of the coefficients (L9).** For `Ψ, Φ` mutually inverse `C³` maps with
`Ψ(B̄) ⊆ closure U`, the pulled-back coefficients `a' y = chartA a Φ (Ψ y)`,
`b' y = chartB a b Φ (Ψ y)` of symmetric, `θ`-elliptic, `C^α(closure U)` coefficients `a, b` are
symmetric, `θ'`-elliptic and `C^α(B̄)` with constant `θ'⁻¹`, where `θ'` depends only on
`Ψ, Φ, U, α, θ`. -/
theorem exists_chart_coeff_diffeo {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUb : Bornology.IsBounded U) {Ψ Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΨ : ContDiff ℝ 3 Ψ) (hΦ : ContDiff ℝ 3 Φ) (hΦΨ : ∀ y, Φ (Ψ y) = y)
    (hΨB : MapsTo Ψ (closedBall 0 1) (closure U)) {α θ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hθ : 0 < θ) :
    ∃ θ', 0 < θ' ∧ ∀ (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
      (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      (∀ x ∈ closure U, (a x).IsSymm) →
      (∀ x ∈ closure U, ∀ ξ : EuclideanSpace ℝ (Fin n),
        θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
      (∀ i j, CAlphaBound (closure U) (fun x => a x i j) α θ⁻¹) →
      (∀ i, CAlphaBound (closure U) (fun x => b x i) α θ⁻¹) →
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, (chartA a Φ (Ψ y)).IsSymm) ∧
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ ξ : EuclideanSpace ℝ (Fin n),
        θ' * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, chartA a Φ (Ψ y) i j * ξ i * ξ j) ∧
      (∀ i j, CAlphaBound (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
        (fun y => chartA a Φ (Ψ y) i j) α θ'⁻¹) ∧
      (∀ i, CAlphaBound (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
        (fun y => chartB a b Φ (Ψ y) i) α θ'⁻¹) := by
  obtain ⟨LΨ, hLΨ1, hLΨ⟩ := exists_c3_bounds_diffeo hΨ 1
  obtain ⟨R₁, hR₁⟩ := hUb.closure.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  obtain ⟨LΦ, hLΦ1, hLΦ⟩ := exists_c3_bounds_diffeo hΦ R₁
  set B := closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
  have hΨin : ∀ y ∈ B, Ψ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R₁ := fun y hy =>
    hR₁ (hΨB hy)
  have hΨlip : ∀ y ∈ B, ∀ z ∈ B, dist (Ψ y) (Ψ z) ≤ LΨ * dist y z := fun y hy z hz => by
    rw [dist_eq_norm (Ψ y)]; exact (hLΨ y hy z hz).1
  have hDB : ∀ y ∈ B, ∀ z ∈ B, dist y z ≤ 2 := fun y hy z hz =>
    dist_le_two_of_mem_closedBall_diffeo hy hz
  have hLL : 0 ≤ LΦ * LΨ := by positivity
  set Kg := max LΦ (LΦ * LΨ * 2 ^ (1 - α))
  have hg : ∀ i k, CAlphaBound B (fun y => fderiv ℝ Φ (Ψ y) (stdE i) k) α Kg := fun i k =>
    CAlphaBound.of_lipschitz hα₀ hα₁ hLL
      (fun y hy => (abs_clm_apply_coord_le_diffeo _ i k).trans
        (hLΦ (Ψ y) (hΨin y hy) (Ψ y) (hΨin y hy)).2.1)
      (fun y hy z hz => by
        have e : fderiv ℝ Φ (Ψ y) (stdE i) k - fderiv ℝ Φ (Ψ z) (stdE i) k =
            (fderiv ℝ Φ (Ψ y) - fderiv ℝ Φ (Ψ z)) (stdE i) k := by simp
        rw [e]
        refine (abs_clm_apply_coord_le_diffeo _ i k).trans
          (((hLΦ (Ψ y) (hΨin y hy) (Ψ z) (hΨin z hz)).2.2.1).trans ?_)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hΨlip y hy z hz) (by linarith))
      hDB
  have hh : ∀ i j k, CAlphaBound B
      (fun y => fderiv ℝ (fderiv ℝ Φ) (Ψ y) (stdE i) (stdE j) k) α Kg := fun i j k =>
    CAlphaBound.of_lipschitz hα₀ hα₁ hLL
      (fun y hy => (abs_bilin_apply_coord_le_diffeo _ i j k).trans
        (hLΦ (Ψ y) (hΨin y hy) (Ψ y) (hΨin y hy)).2.2.2.1)
      (fun y hy z hz => by
        have e : fderiv ℝ (fderiv ℝ Φ) (Ψ y) (stdE i) (stdE j) k -
            fderiv ℝ (fderiv ℝ Φ) (Ψ z) (stdE i) (stdE j) k =
            (fderiv ℝ (fderiv ℝ Φ) (Ψ y) - fderiv ℝ (fderiv ℝ Φ) (Ψ z)) (stdE i) (stdE j) k := by
          simp
        rw [e]
        refine (abs_bilin_apply_coord_le_diffeo _ i j k).trans
          (((hLΦ (Ψ y) (hΨin y hy) (Ψ z) (hΨin z hz)).2.2.2.2).trans ?_)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hΨlip y hy z hz) (by linarith))
      hDB
  set Ka := θ⁻¹ * max 1 (LΨ ^ α)
  set Q : ℝ := n * n * (2 * (2 * (Ka * Kg) * Kg)) + (n * n * (2 * (Ka * Kg)) + n * (2 * (Ka * Kg)))
    + 1
  have hKa : 0 ≤ Ka := by positivity
  have hKg : 0 ≤ Kg := le_trans (by linarith) (le_max_left _ _)
  have hQ : 0 < Q := by positivity
  set θ' := min (θ / LΨ ^ 2) Q⁻¹
  have hθ' : 0 < θ' := lt_min (by positivity) (inv_pos.2 hQ)
  have hθ'Q : Q ≤ θ'⁻¹ := (le_inv_comm₀ hθ' hQ).1 (min_le_right _ _)
  have hQ1 : n * n * (2 * (2 * (Ka * Kg) * Kg)) ≤ θ'⁻¹ := by
    refine le_trans ?_ hθ'Q
    have : 0 ≤ n * n * (2 * (Ka * Kg)) + n * (2 * (Ka * Kg)) := by positivity
    linarith
  have hQ2 : n * n * (2 * (Ka * Kg)) + n * (2 * (Ka * Kg)) ≤ θ'⁻¹ := by
    refine le_trans ?_ hθ'Q
    have : 0 ≤ n * n * (2 * (2 * (Ka * Kg) * Kg)) := by positivity
    linarith
  refine ⟨θ', hθ', fun a b hsym hell ha hb => ⟨fun y hy => chartA_isSymm (hsym _ (hΨB hy)),
    fun y hy ξ => ?_, fun k l => ?_, fun k => ?_⟩⟩
  · -- ellipticity
    set P := fderiv ℝ Φ (Ψ y)
    set Qd := fderiv ℝ Ψ y
    have hPQ : P ∘L Qd = ContinuousLinearMap.id ℝ _ :=
      fderiv_comp_eq_id_diffeo (hΨ.differentiable (by norm_num))
        (hΦ.differentiable (by norm_num)) hΦΨ y
    set η := ContinuousLinearMap.adjoint P ξ
    have hη : ∀ i, η i = ∑ k, P (stdE i) k * ξ k := fun i => by
      rw [← inner_stdE η i, ContinuousLinearMap.adjoint_inner_right, inner_eq_sum_mul]
    have hsum : ∑ k, ∑ l, chartA a Φ (Ψ y) k l * ξ k * ξ l =
        ∑ i, ∑ j, a (Ψ y) i j * η i * η j := by
      simp only [chartA, Matrix.of_apply, Finset.sum_mul]
      rw [sum_four_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hη i, hη j, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    have hξ : ξ = ContinuousLinearMap.adjoint Qd η := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp, hPQ,
        ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
    have hξη : ‖ξ‖ ≤ LΨ * ‖η‖ := by
      calc ‖ξ‖ = ‖ContinuousLinearMap.adjoint Qd η‖ := by rw [← hξ]
        _ ≤ ‖ContinuousLinearMap.adjoint Qd‖ * ‖η‖ := (ContinuousLinearMap.adjoint Qd).le_opNorm η
        _ = ‖Qd‖ * ‖η‖ := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ LΨ * ‖η‖ := mul_le_mul_of_nonneg_right (hLΨ y hy y hy).2.1 (norm_nonneg _)
    have h1 := hell (Ψ y) (hΨB hy) η
    have hL0 : 0 < LΨ := by linarith
    have h2 : ‖ξ‖ ^ 2 ≤ LΨ ^ 2 * ‖η‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hξη 2
    have h3 : θ' * ‖ξ‖ ^ 2 ≤ θ / LΨ ^ 2 * ‖ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    have h4 : θ / LΨ ^ 2 * ‖ξ‖ ^ 2 ≤ θ * ‖η‖ ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    rw [hsum]
    linarith
  · -- second-order coefficients
    have haΨ : ∀ i j, CAlphaBound B (fun y => a (Ψ y) i j) α Ka := fun i j =>
      (ha i j).comp_lipschitz hα₀.le (by linarith) (fun y hy => hΨB hy) hΨlip
    have hs := CAlphaBound.finset_sum_diffeo (s := B) (α := α) Finset.univ
      (F := fun i y => ∑ j, a (Ψ y) i j * fderiv ℝ Φ (Ψ y) (stdE i) k *
        fderiv ℝ Φ (Ψ y) (stdE j) l)
      (K := fun _ => ∑ _j : Fin n, 2 * (2 * (Ka * Kg) * Kg)) fun i _ =>
      CAlphaBound.finset_sum_diffeo Finset.univ fun j _ =>
        ((haΨ i j).mul (hg i k)).mul (hg j l)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have e : (fun y => chartA a Φ (Ψ y) k l) = fun y => ∑ i, ∑ j, a (Ψ y) i j *
        fderiv ℝ Φ (Ψ y) (stdE i) k * fderiv ℝ Φ (Ψ y) (stdE j) l := by
      funext y; simp [chartA]
    rw [e]
    exact hs.mono (by rw [← mul_assoc]; exact hQ1)
  · -- first-order coefficients
    have haΨ : ∀ i j, CAlphaBound B (fun y => a (Ψ y) i j) α Ka := fun i j =>
      (ha i j).comp_lipschitz hα₀.le (by linarith) (fun y hy => hΨB hy) hΨlip
    have hbΨ : ∀ i, CAlphaBound B (fun y => b (Ψ y) i) α Ka := fun i =>
      (hb i).comp_lipschitz hα₀.le (by linarith) (fun y hy => hΨB hy) hΨlip
    have hs1 := CAlphaBound.finset_sum_diffeo (s := B) (α := α) Finset.univ
      (F := fun i y => ∑ j, a (Ψ y) i j * fderiv ℝ (fderiv ℝ Φ) (Ψ y) (stdE i) (stdE j) k)
      (K := fun _ => ∑ _j : Fin n, 2 * (Ka * Kg)) fun i _ =>
      CAlphaBound.finset_sum_diffeo Finset.univ fun j _ => (haΨ i j).mul (hh i j k)
    have hs2 := CAlphaBound.finset_sum_diffeo (s := B) (α := α) Finset.univ
      (F := fun i y => b (Ψ y) i * fderiv ℝ Φ (Ψ y) (stdE i) k)
      (K := fun _ => 2 * (Ka * Kg)) fun i _ => (hbΨ i).mul (hg i k)
    have hs := hs1.add hs2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have e : (fun y => chartB a b Φ (Ψ y) k) = fun y =>
        (∑ i, ∑ j, a (Ψ y) i j * fderiv ℝ (fderiv ℝ Φ) (Ψ y) (stdE i) (stdE j) k) +
          ∑ i, b (Ψ y) i * fderiv ℝ Φ (Ψ y) (stdE i) k := by
      funext y
      simp only [chartB, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
        smul_eq_mul]
    rw [e]
    exact hs.mono (by rw [← mul_assoc]; exact hQ2)

section Transfer

variable {U : Set (EuclideanSpace ℝ (Fin n))}
  {Ψ Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- **Transfer of a solution from the ball to `U` (L9).** For the diffeomorphism of
`exists_diffeo_ball`, a solution `w ∈ C^{2,α}(B)` of the pulled-back problem
`linOp a' b' w = h ∘ Ψ` in `B`, `w = φ ∘ Ψ` on `∂B` (`a' y = chartA a Φ (Ψ y)`,
`b' y = chartB a b Φ (Ψ y)`) gives the solution `v = w ∘ Φ` of `linOp a b v = h` in `U`, `v = φ`
on `∂U`, with `‖v‖_{C^{2,α}(U)} ≤ C ‖w‖_{C^{2,α}(B)}`, `C` depending only on `U`, `Φ`, `α`. -/
theorem exists_solution_transfer_diffeo
    (hU : MongeAmpere.IsSmoothUniformlyConvexDomain U) (hΦ : ContDiff ℝ 3 Φ)
    (hΨΦ : ∀ x, Ψ (Φ x) = x) (hU1 : ∀ y, Ψ y ∈ U ↔ ‖y‖ < 1)
    (hU2 : ∀ y, Ψ y ∈ closure U ↔ ‖y‖ ≤ 1) (hU3 : ∀ y, Ψ y ∈ frontier U ↔ ‖y‖ = 1) {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    ∃ C, 0 ≤ C ∧ ∀ (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
      (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (h φ w : EuclideanSpace ℝ (Fin n) → ℝ) (A : ℝ),
      ContinuousOn w (closedBall 0 1) → MongeAmpere.HasC2AlphaBound (ball 0 1) w α A →
      (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        linOp (fun y => chartA a Φ (Ψ y)) (fun y => chartB a b Φ (Ψ y)) w y = h (Ψ y)) →
      (∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ = 1 → w y = φ (Ψ y)) →
      ContinuousOn (fun x => w (Φ x)) (closure U) ∧ ContDiffOn ℝ 2 (fun x => w (Φ x)) U ∧
      (∀ x ∈ U, linOp a b (fun x => w (Φ x)) x = h x) ∧
      (∀ x ∈ frontier U, w (Φ x) = φ x) ∧
      MongeAmpere.HasC2AlphaBound U (fun x => w (Φ x)) α (C * A) := by
  have hΦU : MapsTo Φ U (ball 0 1) := fun x hx => by
    rw [mem_ball_zero_iff, ← hU1, hΨΦ]; exact hx
  obtain ⟨C, hC, hCb⟩ := exists_hasC2AlphaBound_comp_diffeo hΦ hU.1 hU.2.2.2.1 hU.2.2.1 hΦU
    hα₀ hα₁
  refine ⟨C, hC, fun a b h φ w A hwc hw hL hbd => ⟨?_, (hCb w A hw).2.1, fun x hx => ?_,
    fun x hx => ?_, hCb w A hw⟩⟩
  · refine hwc.comp hΦ.continuous.continuousOn fun x hx => ?_
    rw [mem_closedBall_zero_iff, ← hU2, hΨΦ]; exact hx
  · rw [linOp_comp_diffeo hU.1 (hΦ.of_le (by norm_num)) hΨΦ hΦU hw.2.1 a b hx, hL _ (hΦU hx), hΨΦ]
  · have h1 : ‖Φ x‖ = 1 := by rw [← hU3, hΨΦ]; exact hx
    rw [hbd _ h1, hΨΦ]

/-- **Pull-back of the data to the ball (L9).** `h ∘ Ψ` is `C^α` on `B̄` and `φ ∘ Ψ` is
`C^{2,α}` on an open neighbourhood of `B̄`, with constants depending only on `Ψ` and `α`. -/
theorem exists_data_pullback_diffeo (hΨ : ContDiff ℝ 3 Ψ)
    (hU2 : ∀ y, Ψ y ∈ closure U ↔ ‖y‖ ≤ 1) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    ∃ C₁ C₂, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ (h : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ), CAlphaBound (closure U) h α K →
        CAlphaBound (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) (fun y => h (Ψ y)) α
          (C₁ * K)) ∧
      (∀ (O : Set (EuclideanSpace ℝ (Fin n))) (φ : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ),
        IsOpen O → closure U ⊆ O → MongeAmpere.HasC2AlphaBound O φ α K →
        ∃ O' : Set (EuclideanSpace ℝ (Fin n)), IsOpen O' ∧ closedBall 0 1 ⊆ O' ∧
          MongeAmpere.HasC2AlphaBound O' (fun y => φ (Ψ y)) α (C₂ * K)) := by
  obtain ⟨LΨ, hLΨ1, hLΨ⟩ := exists_c3_bounds_diffeo hΨ 1
  obtain ⟨C₂, hC₂, hC₂b⟩ := exists_hasC2AlphaBound_comp_unif_diffeo hΨ (R := 2) (by norm_num)
    hα₀ hα₁
  have hB : MapsTo Ψ (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) (closure U) := fun y hy => by
    rw [hU2]; exact mem_closedBall_zero_iff.1 hy
  refine ⟨max 1 (LΨ ^ α), C₂, zero_le_one.trans (le_max_left _ _), hC₂, fun h K hh => ?_,
    fun O φ K hO hUO hφ => ?_⟩
  · have := hh.comp_lipschitz (L := LΨ) hα₀.le (by linarith) (fun y hy => hB hy) fun y hy z hz => by
      rw [dist_eq_norm (Ψ y)]; exact (hLΨ y hy z hz).1
    rwa [mul_comm] at this
  · have hopen : IsOpen (Ψ ⁻¹' O) := hO.preimage hΨ.continuous
    have hsub : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ Ψ ⁻¹' O := fun y hy =>
      hUO (hB hy)
    obtain ⟨δ, hδ, hδs⟩ := IsCompact.exists_thickening_subset_open
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) hopen hsub
    set r := min δ 1
    have hr : 0 < r := lt_min hδ one_pos
    have hball : ball (0 : EuclideanSpace ℝ (Fin n)) (r + 1) ⊆ Ψ ⁻¹' O := by
      rw [thickening_closedBall hδ zero_le_one (0 : EuclideanSpace ℝ (Fin n))] at hδs
      exact (ball_subset_ball (by linarith [min_le_left δ 1])).trans hδs
    refine ⟨ball 0 (r + 1), isOpen_ball, closedBall_subset_ball (by linarith), ?_⟩
    refine hC₂b _ O φ K isOpen_ball (convex_ball _ _) ?_ hball hφ
    exact ball_subset_closedBall.trans (closedBall_subset_closedBall (by
      linarith [min_le_right δ 1]))

end Transfer

end MongeAmpere

end
