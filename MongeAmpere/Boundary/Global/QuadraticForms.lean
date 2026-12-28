/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Global.PointwiseEstimateStatements
public import MongeAmpere.Analysis.TaylorHolder
public import MongeAmpere.Section.ConvexGradientBound
public import MongeAmpere.Basic.SegmentTaylor
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Quadratic-form lemmas for the global boundary estimate

Elementary facts used by the global boundary estimate:

* `norm_le_of_abs_apply_self_le`: a symmetric bilinear form with `|B v v| ≤ k ‖v‖²` has norm
  `≤ k` (polarization; the general version `MongeAmpere.norm_le_of_abs_apply_self_le`);
* `le_inner_of_det`: a symmetric `A ≥ 0` with `‖A‖ ≤ Λ` and `det A ≥ λ > 0` satisfies
  `A ≥ (λ / Λ^{d-1}) I` (each eigenvalue lies in `[0, Λ]` and their product is `≥ λ`);
* `le_secondDiff`: a lower bound `c ‖h‖²` for `D²u(h, h)` along the segment `[m - h, m + h]`
  bounds the second difference `u(m + h) + u(m - h) - 2u(m)` from below (Taylor at `±h`);
* `le_of_convexOn_fderiv`: the tangent plane at an interior point of differentiability lies
  below a convex function on `Ω̄`;
* `secondDiff_quad`: the second difference of `c + ⟪b, x - z⟫ + ⟪A(x - z), x - z⟫/2` is
  `⟪A h, h⟫`.
-/

public section

open Set Metric
open scoped NNReal RealInnerProductSpace

namespace MongeAmpere.GlobalRegularity

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- **Polarization**: a symmetric bilinear form with `|B v v| ≤ k ‖v‖²` has norm `≤ k`. -/
theorem norm_le_of_abs_apply_self_le {B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ}
    (hB : ∀ v w, B v w = B w v) {k : ℝ} (hk : 0 ≤ k) (h : ∀ v, |B v v| ≤ k * ‖v‖ ^ 2) :
    ‖B‖ ≤ k :=
  MongeAmpere.norm_le_of_abs_apply_self_le hB hk h

/-- **Lower eigenvalue bound from the determinant**: a symmetric `A ≥ 0` with `‖A‖ ≤ Λ` and
`det A ≥ λ > 0` satisfies `⟪A v, v⟫ ≥ λ / Λ^{d-1} ‖v‖²`. -/
theorem le_inner_of_det {A : (E d) →L[ℝ] E d} (_hd : 1 ≤ d)
    (hAs : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) (hpos : ∀ v, 0 ≤ ⟪A v, v⟫) {lam Λ : ℝ} (_hlam : 0 < lam)
    (hAΛ : ‖A‖ ≤ Λ) (hdet : lam ≤ A.det) :
    ∀ v, lam / Λ ^ (d - 1) * ‖v‖ ^ 2 ≤ ⟪A v, v⟫ := by
  have hT : (A : (E d) →ₗ[ℝ] E d).IsSymmetric := fun v w => hAs v w
  have hn : Module.finrank ℝ (E d) = d := finrank_euclideanSpace_fin
  set b := hT.eigenvectorBasis hn with hbdef
  set μ := hT.eigenvalues hn with hμdef
  have hAb : ∀ i, A (b i) = μ i • b i := fun i => by
    have := hT.apply_eigenvectorBasis hn i
    rwa [RCLike.ofReal_real_eq_id, id] at this
  have hμ : ∀ i, μ i = ⟪A (b i), b i⟫ := fun i => by
    rw [hAb i, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i]
    ring
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => (hμ i).symm ▸ hpos (b i)
  have hμΛ : ∀ i, μ i ≤ Λ := fun i => by
    rw [hμ i]
    refine (real_inner_le_norm _ _).trans ?_
    rw [b.orthonormal.1 i, mul_one]
    exact (A.le_opNorm (b i)).trans (by rw [b.orthonormal.1 i, mul_one]; exact hAΛ)
  have hΛ : 0 ≤ Λ := (norm_nonneg A).trans hAΛ
  have hprod : lam ≤ ∏ i, μ i := by
    have := hT.det_eq_prod_eigenvalues hn
    rw [ContinuousLinearMap.det] at hdet
    rw [this] at hdet
    simpa using hdet
  -- every eigenvalue is at least `λ / Λ^{d-1}`
  have hmin : ∀ j, lam / Λ ^ (d - 1) ≤ μ j := by
    intro j
    have h1 : ∏ i, μ i = μ j * ∏ i ∈ Finset.univ.erase j, μ i :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    have h2 : ∏ i ∈ Finset.univ.erase j, μ i ≤ Λ ^ (d - 1) := by
      calc ∏ i ∈ Finset.univ.erase j, μ i ≤ ∏ _i ∈ Finset.univ.erase j, Λ :=
            Finset.prod_le_prod₀ (fun i _ => hμ0 i) (fun i _ => hμΛ i)
        _ = Λ ^ (d - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
              Finset.card_univ, Fintype.card_fin]
    rcases eq_or_lt_of_le (pow_nonneg hΛ (d - 1)) with h0 | hpos'
    · rw [← h0, div_zero]; exact hμ0 j
    rw [div_le_iff₀ hpos']
    calc lam ≤ μ j * ∏ i ∈ Finset.univ.erase j, μ i := h1 ▸ hprod
      _ ≤ μ j * Λ ^ (d - 1) := mul_le_mul_of_nonneg_left h2 (hμ0 j)
  intro v
  -- expansion in the eigenbasis
  have hAv : ⟪A v, v⟫ = ∑ i, μ i * (b.repr v i) ^ 2 := by
    rw [← b.repr.inner_map_map]
    have : b.repr (A v) = b.repr ((A : (E d) →ₗ[ℝ] E d) v) := rfl
    rw [this]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hT.eigenvectorBasis_apply_self_apply hn v i]
    simp only [← hbdef, ← hμdef, RCLike.ofReal_real_eq_id, id]
    ring
  have hv : ‖v‖ ^ 2 = ∑ i, (b.repr v i) ^ 2 := by
    rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
    simp
  rw [hAv, hv, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (hmin i) (sq_nonneg _)

/-- **Second differences from a lower Hessian bound**: if `D²u(h, h) ≥ c ‖h‖²` along the
segment `[m - h, m + h] ⊆ U`, then `u(m + h) + u(m - h) - 2u(m) ≥ c ‖h‖²`. -/
theorem le_secondDiff {u : (E d) → ℝ} {U : Set (E d)} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    {m h : E d} (hseg : ∀ t ∈ Icc (-1 : ℝ) 1, m + t • h ∈ U) {c : ℝ}
    (hc : ∀ t ∈ Icc (-1 : ℝ) 1, c * ‖h‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ u) (m + t • h) h h) :
    c * ‖h‖ ^ 2 ≤ u (m + h) + u (m - h) - 2 * u m := by
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Icc (-1 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
  have hI' : ∀ t ∈ Icc (0 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 :=
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h1 := MongeAmpere.taylor_two_lower hU hu (x := m) (z := h)
    (fun t ht => hseg t (hI t ht)) (a := c * ‖h‖ ^ 2) fun t ht => hc t (hI t ht)
  have h2 := MongeAmpere.taylor_two_lower hU hu (x := m) (z := -h)
    (fun t ht => by rw [smul_neg, ← neg_smul]; exact hseg (-t) (hI' t ht))
    (a := c * ‖h‖ ^ 2) fun t ht => by
      rw [smul_neg, ← neg_smul]
      simpa using hc (-t) (hI' t ht)
  simp only [map_neg, ← sub_eq_add_neg] at h2
  linarith

/-- **Tangent planes lie below**: for `u` convex on `Ω̄` and differentiable at `y ∈ Ω`, the
tangent plane at `y` lies below `u` on `Ω̄`. -/
theorem le_of_convexOn_fderiv {Ω : Set (E d)} (_hΩo : IsOpen Ω) {u : (E d) → ℝ}
    (hu : ConvexOn ℝ (closure Ω) u) {y : E d} (hy : y ∈ Ω) (hdiff : DifferentiableAt ℝ u y) :
    ∀ x ∈ closure Ω, u y + fderiv ℝ u y (x - y) ≤ u x := fun _ hx =>
  SectionGeometry.add_fderiv_le_of_convexOn hu (subset_closure hy) hx hdiff

/-- **Second differences of a quadratic polynomial**. -/
theorem secondDiff_quad {A : (E d) →L[ℝ] E d} (hAs : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) (c : ℝ)
    (b z y h : E d) :
    let P := fun x => c + ⟪b, x - z⟫ + ⟪A (x - z), x - z⟫ / 2
    P (y + h) + P (y - h) - 2 * P y = ⟪A h, h⟫ := by
  intro P
  simp only [P]
  have e1 : y + h - z = (y - z) + h := by abel
  have e2 : y - h - z = (y - z) - h := by abel
  rw [e1, e2]
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right]
  have := hAs (y - z) h
  ring

end MongeAmpere.GlobalRegularity

end
