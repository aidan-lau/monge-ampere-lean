/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pointwise.RescaledSetting
public import MongeAmpere.Viscosity.ClassicalSolution
public import MongeAmpere.Basic.Hessian
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Savin's Lemma 7.5 needs `0 ∈ ∂Ω_h`: a counterexample to the class of Lemma 7.4 alone

Source: Savin, arXiv 1101.5436, Lemma 7.5 (pp. 31–32).

The conclusion `RescaledSetting` of Lemma 7.4 does **not** record that the origin lies on `∂Ω_h` (in
[S] this is part of the setting: `0 ∈ ∂Ω`, `Ω_h = h^{-1/2} A_h Ω`), nor any bound on the face
quadratic `p`. Without these, the compactness statement of Lemma 7.5 fails: a thin box `D` near the
origin, not touching it, with `w = N|x'|² + M x_n²` (`det D²w = λ`) and `p = N|x'|²` satisfies a)–c)
of Lemma 7.4 for every `σ > 0`, while on the bottom face of the rescaled box `ũ = N|x'|²`, which is
incompatible with `P₀(x') ≤ C₀|x'|²` and `|ũ - P₀(x')| ≤ ε₀δ₀|x|^{2+α}` as soon as `N > C₀ + ε₀δ₀`.

* `exists_bad_rescaled`: the counterexample (`n = m + 1 ≥ 2`, any `k > 0`, `α ≥ 0`,
  `0 < λ ≤ Λ`, `σ > 0`, `ϱ > 0`, `C₀ ≥ 0`).
* `not_exists_quadratic_approximation`: the conclusion of Lemma 7.5 (`P₀(x') ≤ C₀|x'|²` and
  `bdry_p`) fails for it.
* `ApproximationData`, `UnanchoredQuadraticApproximation`: copies (with `RescaledSetting`, `tp`) of
  `BoundaryExpansion.PtData` and premise `BoundaryExpansion.QuadraticApproximation`.
* `not_unanchoredQuadraticApproximation`: `¬ UnanchoredQuadraticApproximation m k α λ Λ` for
  `m ≥ 1`, `k > 0`, `0 ≤ α`, `0 < λ ≤ Λ`.
-/

public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryPointwise.Counterexample

open MongeAmpere

variable {m : ℕ}

local notation "F" => EuclideanSpace ℝ (Fin (m + 1))

/-! ### Quadratic functions -/

/-- `x ↦ ⟪A x, x⟫ / 2`. -/
@[expose] noncomputable def qf (A : F →L[ℝ] F) (x : F) : ℝ := ⟪A x, x⟫ / 2

theorem hasGradientAt_qf {A : F →L[ℝ] F} (hA : ∀ v w : F, ⟪A v, w⟫ = ⟪v, A w⟫) (x : F) :
    HasGradientAt (qf A) (A x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun y : F => ⟪A y, y⟫)
      ((fderivInnerCLM ℝ (A x, x)).comp ((A : F →L[ℝ] F).prod (ContinuousLinearMap.id ℝ F))) x :=
    (A.hasFDerivAt).inner ℝ (hasFDerivAt_id x)
  have h3 := HasFDerivAt.const_smul h1 (1 / 2 : ℝ)
  have hfun : qf A = fun y => (1 / 2 : ℝ) • ⟪A y, y⟫ := by
    funext y; rw [qf, smul_eq_mul]; ring
  rw [hfun]
  convert h3 using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id_eq,
    fderivInnerCLM_apply, smul_apply, smul_eq_mul]
  rw [hA v x, real_inner_comm (A x) v]
  ring

theorem hessian_qf {A : F →L[ℝ] F} (hA : ∀ v w : F, ⟪A v, w⟫ = ⟪v, A w⟫) (x : F) :
    hessian (qf A) x = A := by
  rw [hessian_def, show gradient (qf A) = fun y => A y from
    funext fun y => (hasGradientAt_qf hA y).gradient]
  exact A.hasFDerivAt.fderiv

theorem contDiff_qf (A : F →L[ℝ] F) {k : WithTop ℕ∞} : ContDiff ℝ k (qf A) := by
  unfold qf
  exact (A.contDiff.inner ℝ contDiff_id).div_const 2

/-! ### The rank-one operator and its determinant -/

/-- `e ⊗ e : v ↦ ⟪e, v⟫ e`. -/
@[expose] noncomputable def rk1 (e : F) : F →L[ℝ] F := (innerSL ℝ e).smulRight e

theorem rk1_apply (e v : F) : rk1 e v = ⟪e, v⟫ • e := rfl

/-- `det(I + t e ⊗ e) = 1 + t` for a unit vector `e` (same proof as `det_id_add_smul_eProj`). -/
theorem det_id_add_smul_rk1 {e : F} (he : ‖e‖ = 1) (t : ℝ) :
    (ContinuousLinearMap.id ℝ F + t • rk1 e).det = 1 + t := by
  set b := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis with hb
  have hmat : LinearMap.toMatrix b b
      ((ContinuousLinearMap.id ℝ F + t • rk1 e : F →L[ℝ] F) : F →ₗ[ℝ] F) =
      1 + Matrix.replicateCol Unit (fun i => t * e i) *
        Matrix.replicateRow Unit (fun i => e i) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp only [hb, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, ContinuousLinearMap.toLinearMap_add,
      ContinuousLinearMap.toLinearMap_smul, LinearMap.add_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.id_apply, rk1_apply,
      EuclideanSpace.inner_single_right, Matrix.add_apply,
      Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      Finset.univ_unique, Finset.sum_singleton, Matrix.one_apply]
    simp
    ring
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, hmat,
    Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hsq : ∑ i, e i * e i = 1 := by
    have h1 : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
    rw [← h1, PiLp.inner_apply]
    simp [sq]
  simp only [dotProduct]
  have hsum : ∑ i, e i * (t * e i) = t * ∑ i, e i * e i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, hsq, mul_one]

theorem det_smul_op (c : ℝ) (A : F →L[ℝ] F) : (c • A).det = c ^ (m + 1) * A.det := by
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
    finrank_euclideanSpace_fin, ← ContinuousLinearMap.det]

/-! ### The tangential part -/

theorem tp_apply (e x : F) : tp e x = x - ⟪x, e⟫ • e := rfl

theorem norm_sq_eq_tp {e : F} (he : ‖e‖ = 1) (x : F) :
    ‖x‖ ^ 2 = ‖tp e x‖ ^ 2 + ⟪x, e⟫ ^ 2 := by
  have h1 : x = tp e x + ⟪x, e⟫ • e := by rw [tp]; abel
  have h2 := norm_add_sq_real (tp e x) (⟪x, e⟫ • e)
  rw [real_inner_smul_right, inner_tp he, ← h1] at h2
  rw [h2, norm_smul, he, Real.norm_eq_abs, mul_one, sq_abs]
  ring

theorem norm_le_tp_add {e : F} (he : ‖e‖ = 1) (x : F) : ‖x‖ ≤ ‖tp e x‖ + |⟪x, e⟫| := by
  have h1 : x = tp e x + ⟪x, e⟫ • e := by rw [tp]; abel
  calc ‖x‖ = ‖tp e x + ⟪x, e⟫ • e‖ := by rw [← h1]
    _ ≤ ‖tp e x‖ + ‖⟪x, e⟫ • e‖ := norm_add_le _ _
    _ = ‖tp e x‖ + |⟪x, e⟫| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]

theorem continuous_tp (e : F) : Continuous (tp e) := by
  unfold tp; fun_prop

/-- `tp e` as a continuous linear map. -/
@[expose] noncomputable def tpL (e : F) : F →L[ℝ] F := ContinuousLinearMap.id ℝ F - rk1 e

theorem tpL_apply (e x : F) : tpL e x = tp e x := by
  change x - ⟪e, x⟫ • e = x - ⟪x, e⟫ • e
  rw [real_inner_comm]

/-! ### The operator `H = 2N I + 2(M - N) e ⊗ e` and `w = N|x'|² + M x_n²` -/

/-- `D²(N|x'|² + M x_n²)`. -/
@[expose] noncomputable def opH (N M : ℝ) (e : F) : F →L[ℝ] F :=
  (2 * N) • (ContinuousLinearMap.id ℝ F + ((M - N) / N) • rk1 e)

theorem inner_opH {N : ℝ} (hN : N ≠ 0) (M : ℝ) (e x y : F) :
    ⟪opH N M e x, y⟫ = 2 * N * ⟪x, y⟫ + 2 * (M - N) * (⟪e, x⟫ * ⟪e, y⟫) := by
  simp only [opH, smul_apply, add_apply,
    ContinuousLinearMap.id_apply, rk1_apply, inner_add_left, real_inner_smul_left]
  field_simp

theorem opH_symm {N : ℝ} (hN : N ≠ 0) (M : ℝ) (e : F) :
    ∀ v w : F, ⟪opH N M e v, w⟫ = ⟪v, opH N M e w⟫ := fun v w => by
  rw [inner_opH hN, real_inner_comm (opH N M e w) v, inner_opH hN, real_inner_comm w v]; ring

theorem qf_opH {N : ℝ} (hN : N ≠ 0) (M : ℝ) {e : F} (he : ‖e‖ = 1) (x : F) :
    qf (opH N M e) x = N * ‖tp e x‖ ^ 2 + M * ⟪x, e⟫ ^ 2 := by
  have h := norm_sq_eq_tp he x
  rw [qf, inner_opH hN, real_inner_self_eq_norm_sq, h, real_inner_comm e x]; ring

theorem inner_opH_self_nonneg {N M : ℝ} (hN : 0 < N) (hM : 0 ≤ M) {e : F} (he : ‖e‖ = 1)
    (v : F) : 0 ≤ ⟪opH N M e v, v⟫ := by
  have h := qf_opH hN.ne' M he v
  rw [qf] at h
  have : 0 ≤ N * ‖tp e v‖ ^ 2 + M * ⟪v, e⟫ ^ 2 := by positivity
  linarith

theorem det_opH {N : ℝ} (hN : 0 < N) (M : ℝ) {e : F} (he : ‖e‖ = 1) :
    (opH N M e).det = 2 ^ (m + 1) * N ^ m * M := by
  rw [opH, det_smul_op, det_id_add_smul_rk1 he, mul_pow, pow_succ N]
  field_simp
  ring

/-! ### The box `{|x' - c| < r, 0 < x_n < τ}` -/

/-- The box `{|x' - c| < r, 0 < x_n < τ}`. -/
@[expose] noncomputable def box (e c : F) (r τ : ℝ) : Set F :=
  tpL e ⁻¹' ball c r ∩ ({x | 0 < ⟪x, e⟫} ∩ {x | ⟪x, e⟫ < τ})

theorem isOpen_box (e c : F) (r τ : ℝ) : IsOpen (box e c r τ) :=
  (isOpen_ball.preimage (tpL e).continuous).inter
    ((isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const))

theorem isLinearMap_inner_right (e : F) : IsLinearMap ℝ (fun x : F => ⟪x, e⟫) :=
  ⟨fun x y => inner_add_left x y e, fun c x => real_inner_smul_left x e c⟩

theorem convex_box (e c : F) (r τ : ℝ) : Convex ℝ (box e c r τ) :=
  ((convex_ball c r).linear_preimage (tpL e).toLinearMap).inter
    ((convex_halfSpace_gt (isLinearMap_inner_right e) 0).inter
      (convex_halfSpace_lt (isLinearMap_inner_right e) τ))

theorem mem_box {e c : F} {r τ : ℝ} {x : F} :
    x ∈ box e c r τ ↔ ‖tp e x - c‖ < r ∧ 0 < ⟪x, e⟫ ∧ ⟪x, e⟫ < τ := by
  simp only [box, mem_inter_iff, mem_preimage, mem_ball, dist_eq_norm, tpL_apply, mem_ofPred_eq]

theorem closure_box_subset (e c : F) (r τ : ℝ) {x : F} (hx : x ∈ closure (box e c r τ)) :
    ‖tp e x - c‖ ≤ r ∧ 0 ≤ ⟪x, e⟫ ∧ ⟪x, e⟫ ≤ τ := by
  have hc : Continuous fun x : F => ‖tp e x - c‖ := by
    have := continuous_tp e; fun_prop
  have hK : IsClosed ({x : F | ‖tp e x - c‖ ≤ r} ∩ ({x | 0 ≤ ⟪x, e⟫} ∩ {x | ⟪x, e⟫ ≤ τ})) :=
    (isClosed_le hc continuous_const).inter
      ((isClosed_le continuous_const (by fun_prop)).inter (isClosed_le (by fun_prop)
        continuous_const))
  have hsub : box e c r τ ⊆
      {x : F | ‖tp e x - c‖ ≤ r} ∩ ({x | 0 ≤ ⟪x, e⟫} ∩ {x | ⟪x, e⟫ ≤ τ}) := fun x hx => by
    obtain ⟨h1, h2, h3⟩ := mem_box.1 hx
    exact ⟨h1.le, h2.le, h3.le⟩
  have := closure_minimal hsub hK hx
  exact ⟨this.1, this.2.1, this.2.2⟩

/-! ### The counterexample -/

/-- **The class of Lemma 7.4 alone does not force closeness to a bounded quadratic.** For every
`σ > 0`, `ϱ > 0` and `C₀ ≥ 0` there is a `w` satisfying a)–c) of Lemma 7.4
(`RescaledSetting`, with `f₀ = λ`) and a point `y` on the boundary of the rescaled domain
`{x | ϱ x ∈ D}`, on the face `{x_n = 0}`, with `0 < |y| < 1` and `w(ϱ y)/ϱ² = (C₀ + 2)|y|²`.
The domain is a thin box near the origin; `0 ∉ ∂D`. -/
theorem exists_bad_rescaled (hm : 1 ≤ m) {k α lam Lam C₀ σ ϱ : ℝ} (hk : 0 < k) (hα : 0 ≤ α)
    (hlam : 0 < lam) (hle : lam ≤ Lam) (hC₀ : 0 ≤ C₀) (hσ : 0 < σ) (hϱ : 0 < ϱ) :
    ∃ (e : F) (D : Set F) (w g : F → ℝ) (Bq Bp : F →L[ℝ] F →L[ℝ] ℝ),
      RescaledSetting k σ α lam lam Lam e D w g Bq Bp ∧
      ∃ y ∈ frontier {x | ϱ • x ∈ D}, ‖y‖ < 1 ∧ 0 < ‖y‖ ∧ ⟪y, e⟫ = 0 ∧
        w (ϱ • y) / ϱ ^ 2 = (C₀ + 2) * ‖y‖ ^ 2 := by
  -- the directions
  set e : F := EuclideanSpace.single 0 1 with he_def
  set u₁ : F := EuclideanSpace.single ⟨1, by omega⟩ 1 with hu₁_def
  have he : ‖e‖ = 1 := by simp [he_def]
  have hu₁ : ‖u₁‖ = 1 := by simp [hu₁_def]
  have heu : ⟪u₁, e⟫ = 0 := by
    have h10 : (⟨1, by omega⟩ : Fin (m + 1)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp at this
    simp [he_def, hu₁_def, EuclideanSpace.inner_single_left, h10]
  -- the constants
  set N : ℝ := C₀ + 2 with hN_def
  have hN : 0 < N := by linarith
  set M : ℝ := lam / (2 ^ (m + 1) * N ^ m) with hM_def
  have hM : 0 < M := by positivity
  have hki : 0 < k⁻¹ := inv_pos.2 hk
  set s : ℝ := min ϱ (min (1 / N) (k⁻¹ / 2)) with hs_def
  have hs0 : 0 < s := lt_min hϱ (lt_min (by positivity) (by positivity))
  have hsϱ : s ≤ ϱ := min_le_left _ _
  have hsN : s ≤ 1 / N := (min_le_right _ _).trans (min_le_left _ _)
  have hsk : s ≤ k⁻¹ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set τ : ℝ := min (σ * (s / 4) ^ (2 + α)) (min (1 / (4 * (M + 1))) (k⁻¹ / 4)) with hτ_def
  have hτ0 : 0 < τ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hτσ : τ ≤ σ * (s / 4) ^ (2 + α) := min_le_left _ _
  have hτM : τ ≤ 1 / (4 * (M + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hτk : τ ≤ k⁻¹ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hMτ : M * τ ≤ 1 / 4 := by
    have h1 : M * τ ≤ M * (1 / (4 * (M + 1))) := mul_le_mul_of_nonneg_left hτM hM.le
    have h2 : M * (1 / (4 * (M + 1))) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hτ1 : τ ≤ 1 / 4 := hτM.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
  -- the centre of the box
  set c : F := (s / 2) • u₁ with hc_def
  have hc : ‖c‖ = s / 2 := by
    rw [hc_def, norm_smul, hu₁, mul_one, Real.norm_of_nonneg (by positivity)]
  have hce : ⟪c, e⟫ = 0 := by rw [hc_def, real_inner_smul_left, heu, mul_zero]
  have htpc : tp e c = c := by rw [tp_apply, hce, zero_smul, sub_zero]
  -- the function
  set H : F →L[ℝ] F := opH N M e with hH_def
  have hHs : ∀ v w : F, ⟪H v, w⟫ = ⟪v, H w⟫ := opH_symm hN.ne' M e
  have hHdet : H.det = lam := by
    rw [hH_def, det_opH hN M he, hM_def]; field_simp
  set w : F → ℝ := qf H with hw_def
  have hw : ∀ x, w x = N * ‖tp e x‖ ^ 2 + M * ⟪x, e⟫ ^ 2 := qf_opH hN.ne' M he
  have hw2 : ContDiff ℝ 2 w := contDiff_qf H
  have hwconv : ConvexOn ℝ univ w :=
    convexOn_of_hessian_nonneg isOpen_univ convex_univ hw2.contDiffOn fun x _ v => by
      rw [hw_def, hessian_qf hHs]; exact inner_opH_self_nonneg hN hM.le he v
  -- the domain
  set D : Set F := box e c (s / 4) τ with hD_def
  have hDo : IsOpen D := isOpen_box e c _ _
  have hDc : Convex ℝ D := convex_box e c _ _
  have htp_up : ∀ x ∈ closure D, ‖tp e x‖ ≤ 3 * s / 4 := fun x hx => by
    have h1 := (closure_box_subset e c _ _ hx).1
    have h2 := norm_sub_norm_le (tp e x) c
    linarith
  have htp_lo : ∀ x ∈ closure D, s / 4 ≤ ‖tp e x‖ := fun x hx => by
    have h1 := (closure_box_subset e c _ _ hx).1
    have h2 := norm_sub_norm_le c (tp e x)
    rw [norm_sub_rev] at h2
    linarith
  have hx_lo : ∀ x ∈ closure D, s / 4 ≤ ‖x‖ := fun x hx =>
    (htp_lo x hx).trans (norm_tp_le he x)
  have hxn : ∀ x ∈ closure D, 0 ≤ ⟪x, e⟫ ∧ ⟪x, e⟫ ≤ τ := fun x hx =>
    (closure_box_subset e c _ _ hx).2
  have hx_up : ∀ x ∈ closure D, ‖x‖ < k⁻¹ := fun x hx => by
    have h1 := norm_le_tp_add he x
    have h2 := htp_up x hx
    obtain ⟨h3, h4⟩ := hxn x hx
    rw [abs_of_nonneg h3] at h1
    linarith
  have hMx : ∀ x ∈ closure D, M * ⟪x, e⟫ ^ 2 ≤ τ / 4 := fun x hx => by
    obtain ⟨h3, h4⟩ := hxn x hx
    have h5 : ⟪x, e⟫ ^ 2 ≤ τ * τ := by nlinarith
    have h6 : M * ⟪x, e⟫ ^ 2 ≤ M * τ * τ := by nlinarith
    nlinarith
  have hw_lt : ∀ x ∈ closure D, w x < 1 := fun x hx => by
    rw [hw]
    have h1 := htp_up x hx
    have h2 := hMx x hx
    have h3 : ‖tp e x‖ ^ 2 ≤ (3 * s / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h4 : N * s ≤ 1 := by rwa [le_div_iff₀ hN, mul_comm] at hsN
    have h5 : N * (3 * s / 4) ^ 2 ≤ 9 / 16 := by
      have : N * (3 * s / 4) ^ 2 = 9 / 16 * ((N * s) * s) := by ring
      rw [this]
      have : (N * s) * s ≤ 1 := by nlinarith
      linarith
    have h6 : N * ‖tp e x‖ ^ 2 ≤ N * (3 * s / 4) ^ 2 := mul_le_mul_of_nonneg_left h3 hN.le
    linarith
  have hpow : ∀ x ∈ closure D, τ ≤ σ * ‖x‖ ^ (2 + α) := fun x hx =>
    hτσ.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (hx_lo x hx) (by linarith)) hσ.le)
  -- the rescaled boundary point
  set y : F := ϱ⁻¹ • c with hy_def
  have hϱy : ϱ • y = c := by rw [hy_def, smul_smul, mul_inv_cancel₀ hϱ.ne', one_smul]
  have hye : ⟪y, e⟫ = 0 := by rw [hy_def, real_inner_smul_left, hce, mul_zero]
  have hy_norm : ‖y‖ = ϱ⁻¹ * (s / 2) := by
    rw [hy_def, norm_smul, hc, Real.norm_of_nonneg (inv_pos.2 hϱ).le]
  set S : Set F := {x | ϱ • x ∈ D} with hS_def
  have hSo : IsOpen S := hDo.preimage (continuous_const_smul ϱ)
  have hyS : y ∈ frontier S := by
    rw [hSo.frontier_eq]
    refine ⟨Metric.mem_closure_iff.2 fun ε hε => ?_, fun hmem => ?_⟩
    · set t : ℝ := min (ε / 2) (τ / (2 * ϱ)) with ht_def
      have ht0 : 0 < t := lt_min (by positivity) (by positivity)
      have htε : t < ε := (min_le_left _ _).trans_lt (by linarith)
      have htτ : ϱ * t ≤ τ / 2 := by
        have : t ≤ τ / (2 * ϱ) := min_le_right _ _
        rw [le_div_iff₀ (by positivity)] at this
        linarith
      refine ⟨y + t • e, ?_, ?_⟩
      · change ϱ • (y + t • e) ∈ D
        have hpt : ϱ • (y + t • e) = c + (ϱ * t) • e := by
          rw [smul_add, hϱy, smul_smul]
        have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
        have hin : ⟪c + (ϱ * t) • e, e⟫ = ϱ * t := by
          rw [inner_add_left, hce, real_inner_smul_left, hee]; ring
        rw [hpt, hD_def, mem_box, hin]
        refine ⟨?_, by positivity, by linarith⟩
        rw [tp_apply, hin, add_sub_cancel_right, sub_self, norm_zero]
        positivity
      · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, he, mul_one,
          Real.norm_of_nonneg ht0.le]
        exact htε
    · have hmem' : ϱ • y ∈ D := hmem
      rw [hϱy, hD_def, mem_box, hce] at hmem'
      exact lt_irrefl _ hmem'.2.1
  refine ⟨e, D, w, fun _ => lam, 0, N • (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ), ?_,
    y, hyS, ?_, ?_, hye, ?_⟩
  · have hGE : DetHessianGE D w lam :=
      MongeAmpere.detHessianGE_of_classical hDo hw2.contDiffOn
        (hwconv.subset (subset_univ _) hDc) fun x _ => by rw [hw_def, hessian_qf hHs, hHdet]
    have hLE : DetHessianLE D w Lam :=
      MongeAmpere.detHessianLE_of_classical hDo hw2.contDiffOn
        fun x _ => by rw [hw_def, hessian_qf hHs, hHdet]; exact hle
    have hLE' : DetHessianLE D w lam :=
      MongeAmpere.detHessianLE_of_classical hDo hw2.contDiffOn
        fun x _ => by rw [hw_def, hessian_qf hHs, hHdet]
    exact
      { norm_e := he
        k_pos := hk
        isOpen := hDo
        convex := hDc
        inner_pos := fun x hx => (mem_box.1 hx).2.1
        continuousOn := hw2.continuous.continuousOn
        convexOn := hwconv.subset (subset_univ _) hDc.closure
        nonneg := fun x _ => by rw [hw]; positivity
        zero := by rw [hw]; simp [tp_apply]
        detGE_lam := hGE
        detLE_Lam := hLE
        detGE := fun x hx φ h1 h2 => hGE x hx φ h1 h2
        detLE := fun x hx φ h1 h2 h3 => hLE' x hx φ h1 h2 h3
        sec_inner := fun x hx _ => hw_lt x hx
        sec_outer := fun x hx _ => hx_up x hx
        rhs := fun x _ _ => by rw [sub_self, abs_zero]; positivity
        bdry_q := fun x hx _ => by
          have hx' := frontier_subset_closure hx
          obtain ⟨h3, h4⟩ := hxn x hx'
          simp only [zero_apply, sub_zero, abs_of_nonneg h3]
          exact h4.trans (hpow x hx')
        q_small := by rw [norm_zero]; exact hσ.le
        bdry_p := fun x hx _ => by
          have hx' := frontier_subset_closure hx
          have hval : (N • (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ)) (tp e x) (tp e x) =
              N * ‖tp e x‖ ^ 2 := by
            simp
          rw [hval, hw, add_sub_cancel_left, abs_of_nonneg (by positivity)]
          have := hMx x hx'
          have := hpow x hx'
          linarith }
  · rw [hy_norm]
    have : ϱ⁻¹ * (s / 2) ≤ 1 / 2 := by
      rw [inv_mul_le_iff₀ hϱ]; linarith
    linarith
  · rw [hy_norm]; positivity
  · rw [hϱy, hw, htpc, hce, hy_norm, hc]
    field_simp
    ring

/-! ### The premise `QuadraticApproximation` is false -/

/-- **The conclusion of Lemma 7.5 fails on the class of Lemma 7.4**, in the form used by any
version of the premise: for every `C₀ ≥ 0`, `σ > 0`, `ϱ > 0` there is `w` in the class with
`f₀ = λ` such that for no `γ` and no `A` with `P₀(x') ≤ C₀|x'|²` can
`|ũ - P₀(x')| ≤ η|x|^{2+α}` hold on `∂Ω̃ ∩ B₁` (`ũ = (w - γ x_n)(ϱ x)/ϱ²`), for any `η ≤ 1`. -/
theorem not_exists_quadratic_approximation (hm : 1 ≤ m) {k α lam Lam C₀ σ ϱ η : ℝ} (hk : 0 < k)
    (hα : 0 ≤ α)
    (hlam : 0 < lam) (hle : lam ≤ Lam) (hC₀ : 0 ≤ C₀) (hσ : 0 < σ) (hϱ : 0 < ϱ) (hη : η ≤ 1) :
    ∃ (e : F) (D : Set F) (w g : F → ℝ) (Bq Bp : F →L[ℝ] F →L[ℝ] ℝ),
      RescaledSetting k σ α lam lam Lam e D w g Bq Bp ∧
      ∀ (γ : ℝ) (A : F →L[ℝ] F), (∀ x, ⟪A (tp e x), tp e x⟫ / 2 ≤ C₀ * ‖tp e x‖ ^ 2) →
        ¬ ∀ x ∈ frontier {x | ϱ • x ∈ D}, ‖x‖ < 1 →
          |(w (ϱ • x) - γ * ⟪ϱ • x, e⟫) / ϱ ^ 2 - ⟪A (tp e x), tp e x⟫ / 2| ≤
            η * ‖x‖ ^ (2 + α) := by
  obtain ⟨e, D, w, g, Bq, Bp, hR, y, hy, hy1, hy0, hye, hwy⟩ :=
    exists_bad_rescaled hm hk hα hlam hle hC₀ hσ hϱ
  refine ⟨e, D, w, g, Bq, Bp, hR, fun γ A h2 hP => ?_⟩
  have h1 := hP y hy hy1
  have h2 := h2 y
  have htp : tp e y = y := by rw [tp_apply, hye, zero_smul, sub_zero]
  rw [htp] at h1 h2
  have hin : ⟪ϱ • y, e⟫ = 0 := by rw [real_inner_smul_left, hye, mul_zero]
  rw [hin, mul_zero, sub_zero, hwy] at h1
  have hpow : ‖y‖ ^ (2 + α) ≤ ‖y‖ ^ 2 := by
    have := Real.rpow_le_rpow_of_exponent_ge hy0 hy1.le (by linarith : (2 : ℝ) ≤ 2 + α)
    rwa [Real.rpow_two] at this
  have hy2 : 0 < ‖y‖ ^ 2 := by positivity
  have hp0 : 0 ≤ ‖y‖ ^ (2 + α) := by positivity
  have h3 := (le_abs_self _).trans h1
  have h4 : η * ‖y‖ ^ (2 + α) ≤ ‖y‖ ^ 2 := by nlinarith
  nlinarith

/-- Copy of `BoundaryExpansion.PtData` (`Boundary/Pointwise/ApproximationStatements.lean`, version
of 2026-12-22 with the field `psd`), with `tp` for `tanPart` (same body). -/
structure ApproximationData (C₀ δ ε α f₀ : ℝ) (e : F) (D : Set F) (w g : F → ℝ) (A : F →L[ℝ] F)
    (Bq : F →L[ℝ] F →L[ℝ] ℝ) : Prop where
  rhs : ∀ x ∈ D, ‖x‖ < 1 → |g x - f₀| ≤ ε * δ * ‖x‖ ^ α
  close : ∀ x ∈ D, ‖x‖ < 1 → |w x - ⟪A x, x⟫ / 2| ≤ δ
  symm : ∀ v v', ⟪A v, v'⟫ = ⟪v, A v'⟫
  psd : ∀ v, 0 ≤ ⟪A v, v⟫
  det_eq : A.det = f₀
  norm_le : ‖A‖ ≤ C₀
  p_lower : ∀ x, C₀⁻¹ * ‖tp e x‖ ^ 2 ≤ ⟪A (tp e x), tp e x⟫ / 2
  p_upper : ∀ x, ⟪A (tp e x), tp e x⟫ / 2 ≤ C₀ * ‖tp e x‖ ^ 2
  bdry_q : ∀ x ∈ frontier D, ‖x‖ < 1 →
    |⟪x, e⟫ - Bq (tp e x) (tp e x)| ≤ ε * δ * ‖x‖ ^ (2 + α)
  q_small : ‖Bq‖ ≤ ε * δ
  bdry_p : ∀ x ∈ frontier D, ‖x‖ < 1 →
    |w x - ⟪A (tp e x), tp e x⟫ / 2| ≤ ε * δ * ‖x‖ ^ (2 + α)

variable (m) in
/-- Copy of the premise `BoundaryExpansion.QuadraticApproximation`
(`Boundary/Pointwise/ApproximationStatements.lean`), with `RescaledSetting` for `RescaledData` (same
fields) and `ApproximationData` for `PtData`. -/
def UnanchoredQuadraticApproximation (k α lam Lam : ℝ) : Prop :=
  ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ σ > 0, ∃ ϱ > 0, ϱ ≤ 1 ∧
    ∀ (f₀ : ℝ) (e : F) (D : Set F) (w g : F → ℝ) (Bq Bp : F →L[ℝ] F →L[ℝ] ℝ),
      lam ≤ f₀ → f₀ ≤ Lam → RescaledSetting k σ α f₀ lam Lam e D w g Bq Bp →
      ∃ γ : ℝ, |γ| ≤ C₀ ∧ ∃ (A : F →L[ℝ] F) (Bq' : F →L[ℝ] F →L[ℝ] ℝ),
        ApproximationData C₀ δ ε α f₀ e {x | ϱ • x ∈ D}
          (fun x => (w (ϱ • x) - γ * ⟪ϱ • x, e⟫) / ϱ ^ 2) (fun x => g (ϱ • x)) A Bq'

/-- **The premise for Lemma 7.5 is false** in every dimension `n = m + 1 ≥ 2`, for every `k > 0`,
`α ≥ 0`, `0 < λ ≤ Λ` (already with `δ₀ = ε₀ = 1`). Only `p_upper` and `bdry_p` of the conclusion are
used. -/
theorem not_unanchoredQuadraticApproximation (hm : 1 ≤ m) {k α lam Lam : ℝ} (hk : 0 < k)
    (hα : 0 ≤ α)
    (hlam : 0 < lam) (hle : lam ≤ Lam) : ¬ UnanchoredQuadraticApproximation m k α lam Lam := by
  rintro ⟨C₀, hC₀, H⟩
  obtain ⟨σ, hσ, ϱ, hϱ, -, H'⟩ := H 1 1 one_pos one_pos
  obtain ⟨e, D, w, g, Bq, Bp, hR, hbad⟩ :=
    not_exists_quadratic_approximation (η := 1 * 1) hm hk hα hlam hle
        (by linarith : (0 : ℝ) ≤ C₀) hσ hϱ (by norm_num)
  obtain ⟨γ, -, A, Bq', hP⟩ := H' lam e D w g Bq Bp le_rfl hle hR
  exact hbad γ A hP.p_upper hP.bdry_p

end MongeAmpere.BoundaryPointwise.Counterexample

end
