/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Basic.ConvexOnOfHessian
public import MongeAmpere.Basic.DetLoewnerMonotone
public import MongeAmpere.AlexandrovMeasure.MeasureOfContDiff
public import MongeAmpere.Defs.IsConvexDirichletSolution
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Comparison principle for classical solutions of the Monge–Ampère equation

Gutiérrez, Theorem 1.4.6, in the classical form: if `u, v` are continuous on `closure Ω`
and `C²` in the bounded open set `Ω`, `D²v ≥ 0`, `det D²u ≤ det D²v` in `Ω` and `v ≤ u` on `∂Ω`,
then `v ≤ u` in `Ω`.

* `posSemidef_hessianMatrix_of_convexOn`: the Hessian matrix of a convex `C²` function is
  positive semidefinite.
* `det_lt_det_add_smul_one`: `det B < det (B + c • 1)` for `B ≥ 0`, `c > 0`.
* `le_of_det_hessianMatrix_le`: the comparison principle.
* `IsConvexDirichletSolution.eqOn`: uniqueness of convex classical Dirichlet solutions.

Proof of the comparison principle: if `v - u > 0` somewhere, then for small `ε > 0` the function
`g = v + ε (‖x‖² - M) - u` (with `M ≥ ‖x‖²` on `closure Ω`) is positive somewhere and `≤ 0` on
`∂Ω`, so it attains its maximum on the compact set `closure Ω` at an interior point `x̄`. There
`D²u(x̄) - D²v(x̄) - 2ε ≥ 0` (second derivative test along lines), so
`det D²u(x̄) ≥ det (D²v(x̄) + 2ε) > det D²v(x̄)`, a contradiction.
-/

public section

open Set Filter Matrix
open scoped Topology

namespace MongeAmpere

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- The Hessian matrix of a function that is convex on `S` and `C²` on an open set `U ⊆ S` is
positive semidefinite at every point of `U`. -/
theorem posSemidef_hessianMatrix_of_convexOn {S U : Set (E d)} (hUo : IsOpen U) (hUS : U ⊆ S)
    {v : (E d) → ℝ} (hv : ConvexOn ℝ S v) (hv2 : ContDiffOn ℝ 2 v U) {x : E d} (hx : x ∈ U) :
    (hessianMatrix v x).PosSemidef := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hUo x hx
  have hB : ConvexOn ℝ (Metric.ball x r) v := hv.subset (hball.trans hUS) (convex_ball x r)
  have hB2 : ContDiffOn ℝ 2 v (Metric.ball x r) := hv2.mono hball
  rw [← toMatrix_hessianCLM Metric.isOpen_ball hB2 (Metric.mem_ball_self hr)]
  exact (LinearMap.posSemidef_toMatrix_iff _).2
    (isPositive_hessianCLM Metric.isOpen_ball hB hB2 (Metric.mem_ball_self hr))

/-- The Hessian matrix of a `C²` function on an open set is symmetric. -/
theorem isHermitian_hessianMatrix {Ω : Set (E d)} (hΩo : IsOpen Ω) {u : (E d) → ℝ}
    (hu2 : ContDiffOn ℝ 2 u Ω) {x : E d} (hx : x ∈ Ω) : (hessianMatrix u x).IsHermitian :=
  IsHermitian.ext fun i j => by
    simp only [hessianMatrix, star_trivial]
    exact fderiv_fderiv_comm_of_contDiffOn hΩo hu2 hx _ _

/-- `det (B + t • 1) = ∏ᵢ (λᵢ + t)` for a Hermitian real matrix `B` with eigenvalues `λᵢ`. -/
theorem det_add_smul_one_eq_prod_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : B.IsHermitian) (t : ℝ) :
    (B + t • 1).det = ∏ i, (hB.eigenvalues i + t) := by
  have e := congrArg (Polynomial.eval (-t)) hB.charpoly_eq
  rw [eval_charpoly, Polynomial.eval_prod] at e
  have hneg : scalar n (-t) - B = -(B + t • 1) := by
    ext i j
    by_cases h : i = j <;> simp [h]; ring
  rw [hneg, det_neg] at e
  have key : (-1) ^ Fintype.card n * (B + t • 1).det =
      (-1) ^ Fintype.card n * ∏ i, (hB.eigenvalues i + t) := by
    rw [e, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    simp only [RCLike.ofReal_real_eq_id, id]
    ring
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) key

/-- Adding a positive multiple of the identity strictly increases the determinant of a positive
semidefinite real matrix (of positive size). -/
theorem det_lt_det_add_smul_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {B : Matrix n n ℝ} (hB : B.PosSemidef) {c : ℝ} (hc : 0 < c) : B.det < (B + c • 1).det := by
  have h0 : B.det = ∏ i, (hB.isHermitian.eigenvalues i + 0) := by
    rw [← det_add_smul_one_eq_prod_eigenvalues hB.isHermitian 0, zero_smul, add_zero]
  rw [h0, det_add_smul_one_eq_prod_eigenvalues hB.isHermitian c]
  have hnn : ∀ i, 0 ≤ hB.isHermitian.eigenvalues i := hB.eigenvalues_nonneg
  by_cases hpos : ∀ i, 0 < hB.isHermitian.eigenvalues i
  · refine Finset.prod_lt_prod_of_nonempty₀ (fun i _ => by simpa using hpos i)
      (fun i _ => by linarith) Finset.univ_nonempty
  · push Not at hpos
    obtain ⟨i, hi⟩ := hpos
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by linarith [hnn i])]
    exact Finset.prod_pos fun j _ => by linarith [hnn j]

/-- Second derivative test, necessary form: if `f` has a local maximum at `0`, `f` has
derivative `f' t` at every `t` near `0`, and `f'` has derivative `c` at `0`, then `c ≤ 0`. -/
theorem le_zero_of_isLocalMax_of_hasDerivAt {f f' : ℝ → ℝ} {c : ℝ} (hmax : IsLocalMax f 0)
    (hf : ∀ᶠ t in 𝓝 0, HasDerivAt f (f' t) t) (hf' : HasDerivAt f' c 0) : c ≤ 0 := by
  by_contra hc
  push Not at hc
  have h0 : f' 0 = 0 := hmax.hasDerivAt_eq_zero hf.self_of_nhds
  have hs := (hasDerivAt_iff_tendsto_slope.1 hf').mono_left (nhdsGT_le_nhdsNE 0)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < f' t ∧ HasDerivAt f (f' t) t ∧ f t ≤ f 0 := by
    filter_upwards [hs.eventually (eventually_gt_nhds hc), self_mem_nhdsWithin,
      nhdsWithin_le_nhds hf, nhdsWithin_le_nhds hmax] with t ht htpos htd htm
    refine ⟨?_, htd, htm⟩
    rw [slope_def_field, h0, sub_zero, sub_zero] at ht
    exact (div_pos_iff_of_pos_right htpos).1 ht
  obtain ⟨b, hb, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev
  have hb0 : (0 : ℝ) < b := hb
  have hmid : b / 2 ∈ Ioo 0 b := ⟨by linarith, by linarith⟩
  have hder : ∀ t ∈ Icc 0 (b / 2), HasDerivAt f (f' t) t := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst h; exact hf.self_of_nhds
    · exact (hsub ⟨h, by linarith [ht.2]⟩).2.1
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope f f' hmid.1
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => hder t (Ioo_subset_Icc_self ht))
  have hpos := (hsub ⟨hξ.1, by linarith [hξ.2]⟩).1
  have hle := (hsub hmid).2.2
  rw [hξeq] at hpos
  have : 0 < f (b / 2) - f 0 := by
    have h2 : (0 : ℝ) < b / 2 - 0 := by linarith
    exact (div_pos_iff_of_pos_right h2).1 hpos
  linarith

/-- At a local maximum of `v + ε (‖·‖² - M) - u`, with `u, v` of class `C²` near the point, the
second derivatives satisfy `D²v(x)(w, w) + 2ε‖w‖² - D²u(x)(w, w) ≤ 0`. -/
theorem fderiv_fderiv_sub_le_of_isLocalMax {Ω : Set (E d)} (hΩo : IsOpen Ω) {u v : (E d) → ℝ}
    (hu2 : ContDiffOn ℝ 2 u Ω) (hv2 : ContDiffOn ℝ 2 v Ω) {ε M : ℝ} {x : E d} (hx : x ∈ Ω)
    (hmax : IsLocalMax (fun y => v y + ε * (‖y‖ ^ 2 - M) - u y) x) (w : E d) :
    fderiv ℝ (fderiv ℝ v) x w w + 2 * ε * ‖w‖ ^ 2 - fderiv ℝ (fderiv ℝ u) x w w ≤ 0 := by
  have hγ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • w) w s := fun s => by
    exact (((hasDerivAt_id s).smul_const w).const_add x).congr_deriv (one_smul ℝ w)
  have hγc : Continuous fun s : ℝ => x + s • w := by fun_prop
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • w ∈ Ω :=
    hγc.continuousAt.preimage_mem_nhds (by simpa using hΩo.mem_nhds hx)
  have hmax' : IsLocalMax (fun t : ℝ => v (x + t • w) + ε * (‖x + t • w‖ ^ 2 - M) - u (x + t • w))
      0 := by
    have h : IsLocalMax (fun y => v y + ε * (‖y‖ ^ 2 - M) - u y) (x + (0 : ℝ) • w) := by
      simpa using hmax
    exact h.comp_continuous (g := fun s : ℝ => x + s • w) (b := 0) hγc.continuousAt
  have h0 : x + (0 : ℝ) • w ∈ Ω := by simpa using hx
  have hv1 := (hasDerivAt_segment_of_contDiffOn hΩo hv2 x w h0).2
  have hu1 := (hasDerivAt_segment_of_contDiffOn hΩo hu2 x w h0).2
  have hi := (((hγ 0).inner ℝ (hasDerivAt_const (0 : ℝ) w)).const_mul 2).const_mul ε
  have key := le_zero_of_isLocalMax_of_hasDerivAt hmax' ?_ ((hv1.add hi).sub hu1)
  · simp only [zero_smul, add_zero, inner_zero_right, zero_add, real_inner_self_eq_norm_sq]
      at key
    linarith
  · filter_upwards [hnear] with t ht
    have hv1 := (hasDerivAt_segment_of_contDiffOn hΩo hv2 x w ht).1
    have hu1 := (hasDerivAt_segment_of_contDiffOn hΩo hu2 x w ht).1
    have hq := ((hγ t).norm_sq.sub_const M).const_mul ε
    rw [← hv1.deriv] at hv1
    rw [← hu1.deriv] at hu1
    exact (hv1.add hq).sub hu1

/-- At a local maximum of `v + ε (‖·‖² - M) - u`, with `u, v` of class `C²` near the point,
`D²u(x) - (D²v(x) + 2ε)` is positive semidefinite. -/
theorem posSemidef_hessianMatrix_sub_of_isLocalMax {Ω : Set (E d)} (hΩo : IsOpen Ω)
    {u v : (E d) → ℝ} (hu2 : ContDiffOn ℝ 2 u Ω) (hv2 : ContDiffOn ℝ 2 v Ω) {ε M : ℝ} {x : E d}
    (hx : x ∈ Ω) (hmax : IsLocalMax (fun y => v y + ε * (‖y‖ ^ 2 - M) - u y) x) :
    (hessianMatrix u x - (hessianMatrix v x + (2 * ε) • 1)).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    ((isHermitian_hessianMatrix hΩo hu2 hx).sub ((isHermitian_hessianMatrix hΩo hv2 hx).add
      (IsHermitian.ext fun i j => by
        by_cases h : i = j
        · simp [h]
        · simp [h, Ne.symm h]))) fun z => ?_
  have h := fderiv_fderiv_sub_le_of_isLocalMax hΩo hu2 hv2 hx hmax (WithLp.toLp 2 z)
  rw [fderiv_fderiv_apply_eq_dotProduct_hessianMatrix,
    fderiv_fderiv_apply_eq_dotProduct_hessianMatrix, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct] at h
  simp only [star_trivial] at h ⊢
  simp only [sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  linarith

/-- **Comparison principle** for classical solutions of the Monge–Ampère equation
(Gutiérrez, Theorem 1.4.6, classical form): let `Ω ⊆ ℝ^d` (`d > 0`) be bounded and open, `u, v`
continuous on `closure Ω` and `C²` in `Ω`, with `D²v ≥ 0` and `det D²u ≤ det D²v` in `Ω`. If
`v ≤ u` on `∂Ω`, then `v ≤ u` in `Ω`. -/
theorem le_of_det_hessianMatrix_le {d : ℕ} (hd : 0 < d) {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {u v : (E d) → ℝ}
    (huc : ContinuousOn u (closure Ω)) (hvc : ContinuousOn v (closure Ω))
    (hu2 : ContDiffOn ℝ 2 u Ω) (hv2 : ContDiffOn ℝ 2 v Ω)
    (hv : ∀ x ∈ Ω, (hessianMatrix v x).PosSemidef)
    (hdet : ∀ x ∈ Ω, (hessianMatrix u x).det ≤ (hessianMatrix v x).det)
    (hbd : ∀ x ∈ frontier Ω, v x ≤ u x) :
    ∀ x ∈ Ω, v x ≤ u x := by
  intro x₀ hx₀
  by_contra hlt
  push Not at hlt
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hΩb.closure
  set M : ℝ := R ^ 2 with hM
  have hRnn : 0 ≤ R := (norm_nonneg x₀).trans (hR x₀ (subset_closure hx₀))
  have hM0 : 0 ≤ M := sq_nonneg R
  have hnM : ∀ x ∈ closure Ω, ‖x‖ ^ 2 ≤ M := fun x hx =>
    pow_le_pow_left₀ (norm_nonneg x) (hR x hx) 2
  set δ := v x₀ - u x₀ with hδ
  have hδ0 : 0 < δ := sub_pos.2 hlt
  set ε := δ / (2 * (M + 1)) with hε
  have hε0 : 0 < ε := div_pos hδ0 (by linarith)
  have hεM : ε * M ≤ δ / 2 := by
    have : ε * (2 * (M + 1)) = δ := div_mul_cancel₀ δ (by linarith)
    nlinarith
  set g : (E d) → ℝ := fun y => v y + ε * (‖y‖ ^ 2 - M) - u y with hg
  have hg0 : 0 < g x₀ := by
    have : 0 ≤ ε * ‖x₀‖ ^ 2 := mul_nonneg hε0.le (sq_nonneg _)
    simp only [g]
    nlinarith
  have hgc : ContinuousOn g (closure Ω) :=
    (hvc.add (continuousOn_const.mul ((continuous_norm.pow 2).continuousOn.sub
      continuousOn_const))).sub huc
  obtain ⟨xb, hxb, hmax⟩ :=
    hΩb.isCompact_closure.exists_isMaxOn ⟨x₀, subset_closure hx₀⟩ hgc
  have hxbΩ : xb ∈ Ω := by
    by_contra hn
    have hfr : xb ∈ frontier Ω := ⟨hxb, by rwa [hΩo.interior_eq]⟩
    have h1 := hbd xb hfr
    have h2 : ε * (‖xb‖ ^ 2 - M) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hε0.le (sub_nonpos.2 (hnM xb hxb))
    have h3 : g x₀ ≤ g xb := hmax (subset_closure hx₀)
    simp only [g] at h3 hg0
    linarith
  have hloc : IsLocalMax g xb :=
    hmax.isLocalMax (Filter.mem_of_superset (hΩo.mem_nhds hxbΩ) subset_closure)
  have hP := posSemidef_hessianMatrix_sub_of_isLocalMax hΩo hu2 hv2 hxbΩ hloc
  have hB : (hessianMatrix v xb + (2 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    (hv xb hxbΩ).add (PosSemidef.one.smul (by linarith))
  have h1 := det_le_det_of_posSemidef hB hP
  have h2 := det_lt_det_add_smul_one (hv xb hxbΩ) (c := 2 * ε) (by linarith)
  have h3 := hdet xb hxbΩ
  linarith

/-- **Comparison principle**, convex form: as `le_of_det_hessianMatrix_le`, with `v` convex on
`closure Ω` in place of `D²v ≥ 0`. -/
theorem le_of_det_hessianMatrix_le_of_convexOn {d : ℕ} (hd : 0 < d) {Ω : Set (E d)}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {u v : (E d) → ℝ}
    (huc : ContinuousOn u (closure Ω)) (hvc : ContinuousOn v (closure Ω))
    (hu2 : ContDiffOn ℝ 2 u Ω) (hv2 : ContDiffOn ℝ 2 v Ω)
    (hv : ConvexOn ℝ (closure Ω) v)
    (hdet : ∀ x ∈ Ω, (hessianMatrix u x).det ≤ (hessianMatrix v x).det)
    (hbd : ∀ x ∈ frontier Ω, v x ≤ u x) :
    ∀ x ∈ Ω, v x ≤ u x :=
  le_of_det_hessianMatrix_le hd hΩo hΩb huc hvc hu2 hv2
    (fun _ hx => posSemidef_hessianMatrix_of_convexOn hΩo subset_closure hv hv2 hx) hdet hbd

/-- **Monotonicity** of convex classical Dirichlet solutions in the right-hand side: if `u` solves
`det D²u = f` and `v` solves `det D²v = g` with zero boundary values and `f ≤ g` in `Ω`, then
`v ≤ u` in `Ω`. -/
theorem IsConvexDirichletSolution.le_of_le {d : ℕ} (hd : 0 < d) {Ω : Set (E d)}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {f g u v : (E d) → ℝ}
    (hu : IsConvexDirichletSolution Ω f u) (hv : IsConvexDirichletSolution Ω g v)
    (hfg : ∀ x ∈ Ω, f x ≤ g x) : ∀ x ∈ Ω, v x ≤ u x :=
  le_of_det_hessianMatrix_le_of_convexOn hd hΩo hΩb hu.continuousOn hv.continuousOn
    hu.contDiffOn hv.contDiffOn hv.convexOn
    (fun x hx => by rw [hu.det_hessian x hx, hv.det_hessian x hx]; exact hfg x hx)
    (fun x hx => by rw [hu.eq_zero_of_mem_frontier x hx, hv.eq_zero_of_mem_frontier x hx])

/-- **Uniqueness** of convex classical solutions of the Dirichlet problem `det D²u = f` in `Ω`,
`u = 0` on `∂Ω`, for a bounded open `Ω ⊆ ℝ^d`, `d > 0`. -/
theorem IsConvexDirichletSolution.eqOn {d : ℕ} (hd : 0 < d) {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {f u v : (E d) → ℝ} (hu : IsConvexDirichletSolution Ω f u)
    (hv : IsConvexDirichletSolution Ω f v) : EqOn u v (closure Ω) := by
  intro x hx
  by_cases hxΩ : x ∈ Ω
  · exact le_antisymm (hv.le_of_le hd hΩo hΩb hu (fun _ _ => le_rfl) x hxΩ)
      (hu.le_of_le hd hΩo hΩb hv (fun _ _ => le_rfl) x hxΩ)
  · have hfr : x ∈ frontier Ω := ⟨hx, by rwa [hΩo.interior_eq]⟩
    rw [hu.eq_zero_of_mem_frontier x hfr, hv.eq_zero_of_mem_frontier x hfr]

end MongeAmpere

end
