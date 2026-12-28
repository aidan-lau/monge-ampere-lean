/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Basic.Hessian
public import MongeAmpere.Elliptic.EvansKrylov.Defs
public import MongeAmpere.Elliptic.EvansKrylov.Supergradient
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
import MongeAmpere.Pogorelov.Eigenbasis
import MongeAmpere.Basic.EllipticInverse
import MongeAmpere.Dirichlet.Smooth.Estimate.LinearizedOperatorField
import MongeAmpere.Dirichlet.Smooth.Estimate.BoundaryLinearAlgebra
import MongeAmpere.Elliptic.EvansKrylov.InteriorC11
import MongeAmpere.Elliptic.EvansKrylov.Directions
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Auxiliary lemmas for the boundary Hölder estimate

Steps B2 and B5 of the global `C^{2,α}` estimate along the continuity path.

* `norm_hessian_sub`: `‖D²φ x - D²φ y‖` is the same for `hessian` and `fderiv (fderiv ·)`;
* `abs_sum_inv_mul_hessian_field_le`: two-sided form of `sum_inv_mul_hessian_field_le`;
* `exists_inverse_elliptic`: for `μ ≤ H ≤ K` the inverse `Ring.inverse H` is elliptic with
  constants `K⁻¹, μ⁻¹` and `tr (H⁻¹ X) = ∑ λᵢ⁻¹ ⟪X bᵢ, bᵢ⟫` in an eigenbasis;
* `norm_sub_rankOne_le`: a self-adjoint `M` small on `ν^⊥ × ℝⁿ` is small up to its `νν` entry;
* `le_mul_rpow_of_small`: from a power bound for small `R` and a global bound to a power bound;
* `ball_subset_of_convex`, `exists_frontier_ball`: interior balls of a convex domain and nearest
  boundary points.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

theorem hessian_eq_comp_bdry (φ : E → ℝ) (x : E) :
    hessian φ x = ((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap).comp
      (fderiv ℝ (fderiv ℝ φ) x) := by
  ext1 v
  exact hessian_apply φ x v

theorem norm_hessian_sub (φ : E → ℝ) (x y : E) :
    ‖hessian φ x - hessian φ y‖ = ‖fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ φ) y‖ := by
  rw [hessian_eq_comp_bdry, hessian_eq_comp_bdry, ← ContinuousLinearMap.comp_sub,
    LinearIsometry.norm_toContinuousLinearMap_comp]

theorem norm_hessian_eq (φ : E → ℝ) (x : E) :
    ‖hessian φ x‖ = ‖fderiv ℝ (fderiv ℝ φ) x‖ := by
  rw [hessian_eq_comp_bdry, LinearIsometry.norm_toContinuousLinearMap_comp]

/-- Two-sided bound for `∑ λᵢ⁻¹ D²(Dw(·)(a ·))[bᵢ, bᵢ]` (`λᵢ > 0`). -/
theorem abs_sum_inv_mul_hessian_field_le {V : Set E} (hV : IsOpen V) {w : E → ℝ} {a : E → E}
    (hw : ContDiffOn ℝ 3 w V) (ha : ContDiffOn ℝ 2 a V) {x : E} (hx : x ∈ V)
    (hdet : 0 < (hessian w x).det) {b : OrthonormalBasis (Fin n) ℝ E} {lam : Fin n → ℝ}
    (hb : ∀ i, hessian w x (b i) = lam i • b i) (hlam : ∀ i, 0 < lam i) :
    |∑ i, (lam i)⁻¹ * ⟪hessian (fun z => fderiv ℝ w z (a z)) x (b i), b i⟫_ℝ| ≤
      ‖fderiv ℝ (fun y => Real.log (hessian w y).det) x‖ * ‖a x‖ + 2 * n * ‖fderiv ℝ a x‖ +
        ‖fderiv ℝ w x‖ * ‖fderiv ℝ (fderiv ℝ a) x‖ * ∑ i, (lam i)⁻¹ := by
  rw [sum_inv_mul_hessian_field_eq hV hw ha hx hdet hb fun i => (hlam i).ne']
  have h1 := (fderiv ℝ (fun y => Real.log (hessian w y).det) x).le_opNorm (a x)
  rw [Real.norm_eq_abs] at h1
  have h2 : |∑ i, ⟪fderiv ℝ a x (b i), b i⟫_ℝ| ≤ n * ‖fderiv ℝ a x‖ := by
    have : ∀ i, |⟪fderiv ℝ a x (b i), b i⟫_ℝ| ≤ ‖fderiv ℝ a x‖ := by
      intro i
      calc |⟪fderiv ℝ a x (b i), b i⟫_ℝ| ≤ ‖fderiv ℝ a x (b i)‖ * ‖b i‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖fderiv ℝ a x‖ * ‖b i‖ * ‖b i‖ := by gcongr; exact (fderiv ℝ a x).le_opNorm _
        _ = ‖fderiv ℝ a x‖ := by rw [b.norm_eq_one]; ring
    calc |∑ i, ⟪fderiv ℝ a x (b i), b i⟫_ℝ| ≤ ∑ i, |⟪fderiv ℝ a x (b i), b i⟫_ℝ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, ‖fderiv ℝ a x‖ := Finset.sum_le_sum fun i _ => this i
      _ = n * ‖fderiv ℝ a x‖ := by simp
  have h3 : |∑ i, (lam i)⁻¹ * fderiv ℝ w x (fderiv ℝ (fderiv ℝ a) x (b i) (b i))| ≤
      ∑ i, (lam i)⁻¹ * (‖fderiv ℝ w x‖ * ‖fderiv ℝ (fderiv ℝ a) x‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_pos (inv_pos.2 (hlam i))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (hlam i).le)
    rw [← Real.norm_eq_abs]
    calc ‖fderiv ℝ w x (fderiv ℝ (fderiv ℝ a) x (b i) (b i))‖
        ≤ ‖fderiv ℝ w x‖ * ‖fderiv ℝ (fderiv ℝ a) x (b i) (b i)‖ := (fderiv ℝ w x).le_opNorm _
      _ ≤ ‖fderiv ℝ w x‖ * (‖fderiv ℝ (fderiv ℝ a) x‖ * ‖b i‖ * ‖b i‖) := by
          gcongr
          exact ((fderiv ℝ (fderiv ℝ a) x).le_opNorm₂ _ _)
      _ = ‖fderiv ℝ w x‖ * ‖fderiv ℝ (fderiv ℝ a) x‖ := by rw [b.norm_eq_one]; ring
  rw [← Finset.sum_mul, mul_comm (∑ i, (lam i)⁻¹)] at h3
  have := abs_add_three (fderiv ℝ (fun y => Real.log (hessian w y).det) x (a x))
    (2 * ∑ i, ⟪fderiv ℝ a x (b i), b i⟫_ℝ)
    (∑ i, (lam i)⁻¹ * fderiv ℝ w x (fderiv ℝ (fderiv ℝ a) x (b i) (b i)))
  rw [abs_mul, abs_two] at this
  linarith

/-- **The inverse of a uniformly positive symmetric map is elliptic.** -/
theorem exists_inverse_elliptic {H : E →L[ℝ] E} (hH : ∀ u v, ⟪H u, v⟫_ℝ = ⟪u, H v⟫_ℝ)
    {μ K : ℝ} (hμ : 0 < μ) (hlo : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ)
    (hhi : ∀ v, ⟪H v, v⟫_ℝ ≤ K * ‖v‖ ^ 2) :
    ∃ (b : OrthonormalBasis (Fin n) ℝ E) (lam : Fin n → ℝ), (∀ i, H (b i) = lam i • b i) ∧
      (∀ i, μ ≤ lam i ∧ lam i ≤ K) ∧ MongeAmpere.EllipticCoeff K⁻¹ μ⁻¹ (Ring.inverse H) ∧
      ∀ X : E →L[ℝ] E, MongeAmpere.traceComp (Ring.inverse H) X = ∑ i, (lam i)⁻¹ * ⟪X (b i),
          b i⟫_ℝ := by
  obtain ⟨b, lam, -, hb, hdet⟩ := exists_eigenbasis finrank_euclideanSpace_fin hH
  have hlamb : ∀ i, μ ≤ lam i ∧ lam i ≤ K := by
    intro i
    have h1 := hlo (b i)
    have h2 := hhi (b i)
    rw [inner_apply_eigen hb i, b.norm_eq_one, one_pow, mul_one] at h1 h2
    exact ⟨h1, h2⟩
  have hpos : ∀ i, 0 < lam i := fun i => hμ.trans_le (hlamb i).1
  have hdet0 : H.det ≠ 0 := by
    rw [hdet]; exact (Finset.prod_pos fun i _ => hpos i).ne'
  obtain ⟨B, hBA, hAB⟩ := exists_mul_eq_one_of_det_ne_zero hdet0
  let u : (E →L[ℝ] E)ˣ := ⟨H, B, hAB, hBA⟩
  have hinv : Ring.inverse H = B := by
    change Ring.inverse (u : E →L[ℝ] E) = _
    rw [Ring.inverse_unit]
    rfl
  refine ⟨b, lam, hb, hlamb, ?_, ?_⟩
  · intro ξ
    rw [hinv, inner_inv_apply_self hH hb (fun i => (hpos i).ne') hBA hAB ξ]
    have hsum : ‖ξ‖ ^ 2 = ∑ j, ⟪ξ, b j⟫_ℝ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner ξ ξ]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_comm (b j) ξ, sq]
    constructor
    · rw [hsum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact inv_anti₀ (hpos j) (hlamb j).2
    · rw [hsum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact inv_anti₀ hμ (hlamb j).1
  · intro X
    rw [hinv]
    exact trace_inv_mul_eq hH hb (fun i => (hpos i).ne') hBA hAB X

/-- A self-adjoint `M` with `|⟪M v, u⟫| ≤ ε |v| |u|` for `u ⊥ ν` is `2ε`-close to
`⟪M ν, ν⟫ ν ⊗ ν`. -/
theorem norm_sub_rankOne_le {M : E →L[ℝ] E} (hM : IsSelfAdjoint M) {ν : E} (hν : ‖ν‖ = 1)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ v u : E, ⟪ν, u⟫_ℝ = 0 → |⟪M v, u⟫_ℝ| ≤ ε * ‖v‖ * ‖u‖) :
    ‖M - ⟪M ν, ν⟫_ℝ • MongeAmpere.rankOneSymm ν‖ ≤ 2 * ε := by
  have hMs : ∀ u v, ⟪M u, v⟫_ℝ = ⟪u, M v⟫_ℝ := fun u v =>
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hM u v
  have hR : IsSelfAdjoint (MongeAmpere.rankOneSymm ν) :=
      (MongeAmpere.isPositive_rankOne ν).isSelfAdjoint
  refine MongeAmpere.norm_le_of_abs_inner_le (MongeAmpere.isSA_sub hM (MongeAmpere.isSA_smul _ hR))
      (by positivity)
    fun v => ?_
  set c : ℝ := ⟪ν, v⟫_ℝ with hc
  set p : E := v - c • ν with hp
  have hpν : ⟪ν, p⟫_ℝ = 0 := inner_tangentPart hν v
  have hnorm := norm_sq_eq_tangentPart hν v
  have hp_le : ‖p‖ ≤ ‖v‖ := by
    have : ‖p‖ ^ 2 ≤ ‖v‖ ^ 2 := by rw [hnorm]; linarith [sq_nonneg c]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
  have hc_le : |c| ≤ ‖v‖ := by
    have : c ^ 2 ≤ ‖v‖ ^ 2 := by rw [hnorm]; linarith [sq_nonneg ‖p‖]
    exact (sq_le_sq.1 this).trans_eq (abs_norm v)
  have hv : v = p + c • ν := by rw [hp]; abel
  have hexp : ⟪(M - ⟪M ν, ν⟫_ℝ • MongeAmpere.rankOneSymm ν) v, v⟫_ℝ = ⟪M v, p⟫_ℝ + c * ⟪M ν,
      p⟫_ℝ := by
    have e1 : ⟪(M - ⟪M ν, ν⟫_ℝ • MongeAmpere.rankOneSymm ν) v, v⟫_ℝ = ⟪M v, v⟫_ℝ - ⟪M ν,
        ν⟫_ℝ * c ^ 2 := by
      simp only [sub_apply, smul_apply, MongeAmpere.rankOneSymm_apply,
        inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]
      rw [← hc]; ring
    have e2 : ⟪M v, v⟫_ℝ = ⟪M v, p⟫_ℝ + c * ⟪M v, ν⟫_ℝ := by
      conv_lhs => rw [hv]
      rw [inner_add_right, real_inner_smul_right, ← hv]
    have e3 : ⟪M v, ν⟫_ℝ = ⟪M ν, p⟫_ℝ + c * ⟪M ν, ν⟫_ℝ := by
      rw [hMs v ν]
      conv_lhs => rw [hv]
      rw [inner_add_left, real_inner_smul_left, real_inner_comm p, real_inner_comm ν (M ν)]
    rw [e1, e2, e3]; ring
  rw [hexp]
  have h1 := h v p hpν
  have h2 := h ν p hpν
  rw [hν] at h2
  have hpn : 0 ≤ ‖p‖ := norm_nonneg _
  calc |⟪M v, p⟫_ℝ + c * ⟪M ν, p⟫_ℝ| ≤ |⟪M v, p⟫_ℝ| + |c| * |⟪M ν, p⟫_ℝ| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ ε * ‖v‖ * ‖p‖ + ‖v‖ * (ε * 1 * ‖p‖) :=
        add_le_add h1 (mul_le_mul hc_le h2 (abs_nonneg _) (norm_nonneg _))
    _ ≤ ε * ‖v‖ * ‖v‖ + ‖v‖ * (ε * 1 * ‖v‖) := by gcongr
    _ = 2 * ε * ‖v‖ ^ 2 := by ring

/-- From a power bound for small `R` and a global bound `B` to a power bound. -/
theorem le_mul_rpow_of_small {f A B R R₀ a b : ℝ} (hR : 0 ≤ R) (hR₀ : 0 < R₀) (hR₀1 : R₀ ≤ 1)
    (hb : 0 ≤ b) (hba : b ≤ a) (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : R ≤ R₀ → f ≤ A * R ^ a)
    (hf : f ≤ B) : f ≤ (A + B / R₀ ^ b) * R ^ b := by
  have hRb : 0 ≤ R ^ b := Real.rpow_nonneg hR b
  have hR₀b : 0 < R₀ ^ b := Real.rpow_pos_of_pos hR₀ b
  rcases le_or_gt R R₀ with h | h
  · have h1 : R ^ a ≤ R ^ b := Real.rpow_le_rpow_of_exponent_ge' hR (h.trans hR₀1) hb hba
    have h2 : 0 ≤ B / R₀ ^ b * R ^ b := by positivity
    calc f ≤ A * R ^ a := hs h
      _ ≤ A * R ^ b := mul_le_mul_of_nonneg_left h1 hA
      _ ≤ (A + B / R₀ ^ b) * R ^ b := by rw [add_mul]; linarith
  · have h1 : R₀ ^ b ≤ R ^ b := Real.rpow_le_rpow hR₀.le h.le hb
    have h2 : B ≤ B / R₀ ^ b * R ^ b := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hR₀b]
      exact mul_le_mul_of_nonneg_left h1 hB
    have h3 : 0 ≤ A * R ^ b := mul_nonneg hA hRb
    calc f ≤ B := hf
      _ ≤ (A + B / R₀ ^ b) * R ^ b := by rw [add_mul]; linarith

/-- Interior balls of a convex domain: `B_{t r}((1 - t) y + t z) ⊆ U` for `y ∈ closure U`,
`B_r(z) ⊆ U`, `0 < t ≤ 1`. -/
theorem ball_subset_of_convex {U : Set E} (hUo : IsOpen U) (hUc : Convex ℝ U) {z : E} {r : ℝ}
    (hz : ball z r ⊆ U) {y : E} (hy : y ∈ closure U) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ball (y + t • (z - y)) (t * r) ⊆ U := by
  intro p hp
  set q : E := z + t⁻¹ • (p - (y + t • (z - y))) with hq
  have hqz : q ∈ ball z r := by
    rw [mem_ball, dist_eq_norm, hq, add_sub_cancel_left, norm_smul, norm_inv,
      Real.norm_eq_abs, abs_of_pos ht0, inv_mul_lt_iff₀ ht0, ← dist_eq_norm]
    exact hp
  have hpq : p = (1 - t) • y + t • q := by
    rw [hq, smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul, smul_sub, sub_smul,
      one_smul]
    abel
  have hint : q ∈ interior U := by rw [hUo.interior_eq]; exact hz hqz
  have := hUc.combo_closure_interior_mem_interior (a := 1 - t) (b := t) hy hint (by linarith) ht0
    (by ring)
  rw [hUo.interior_eq] at this
  rw [hpq]; exact this

/-- Nearest boundary point of a bounded open set. -/
theorem exists_frontier_ball [NeZero n] {U : Set E} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) {x : E} (hx : x ∈ U) :
    ∃ x₀ ∈ frontier U, 0 < dist x x₀ ∧ ball x (dist x x₀) ⊆ U := by
  have hne : (Uᶜ).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
    rw [h] at hUb
    exact NormedSpace.unbounded_univ ℝ E hUb
  have hcl : IsClosed Uᶜ := hUo.isClosed_compl
  obtain ⟨x₀, hx₀, hd⟩ := hcl.exists_infDist_eq_dist hne x
  have hpos : 0 < infDist x Uᶜ := (hcl.notMem_iff_infDist_pos hne).1 (fun h => h hx)
  have hball : ball x (dist x x₀) ⊆ U := hd ▸ ball_infDist_compl_subset
  refine ⟨x₀, ?_, hd ▸ hpos, hball⟩
  rw [frontier, hUo.interior_eq]
  refine ⟨?_, hx₀⟩
  have : x₀ ∈ closedBall x (dist x x₀) := by rw [mem_closedBall, dist_comm]
  rw [← closure_ball x (hd ▸ hpos).ne'] at this
  exact closure_mono hball this

end MongeAmpere

end
