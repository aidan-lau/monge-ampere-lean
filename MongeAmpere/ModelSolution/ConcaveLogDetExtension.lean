/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import MongeAmpere.Basic.DetPositive

/-!
# Lemma M, Step 4: the concave elliptic extension of `log det`

The concave extension `F̃` of `log det` used in Step 4 of the proof of Lemma M
(`w2p:lemM:step4#concave-extension`). With `K = {N : θ I ≤ N ≤ θ⁻¹ I}` the source puts
`F̃(N') = min_{N ∈ K} [log det N + tr(N⁻¹(N' - N))]`. Since `K` is closed under inversion we use the
equivalent form `F̃(X) = inf_{M ∈ K} [tr(M X) - log det M - n]` (substitute `M = N⁻¹`).

## Main results

* `concaveLogDetExt_concaveOn_and_elliptic` (`w2p:lemM:step4#concave-extension`): `F̃` is concave on
  symmetric operators, uniformly elliptic with constants `θ` and `n θ⁻¹` in the sense of (F8b), and
  equal to `log det` on `K`.
-/

public section

namespace MongeAmpere

open Matrix
open scoped InnerProductSpace

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-! ### A matrix inequality: `log det A + log det B ≤ tr (A B) - n` -/

private theorem log_det_add_log_det_le_trace {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hB : B.PosDef) : Real.log A.det + Real.log B.det ≤ (A * B).trace - n := by
  open scoped MatrixOrder in
  set S := CFC.sqrt B with hS_def
  have hSS : S * S = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hSh : Sᴴ = S := (CFC.sqrt_nonneg B).isSelfAdjoint
  set T := S * A * S with hT_def
  have hT : T.PosSemidef := by
    have := hA.posSemidef.conjTranspose_mul_mul_same S
    rwa [hSh] at this
  have hdetT : T.det = A.det * B.det := by
    rw [hT_def, det_mul, det_mul, ← hSS, det_mul]; ring
  have htr : T.trace = (A * B).trace := by
    rw [hT_def, ← hSS, trace_mul_cycle, ← mul_assoc, mul_assoc A, trace_mul_comm A]
  have hdpos : 0 < T.det := by rw [hdetT]; exact mul_pos hA.det_pos hB.det_pos
  set μ := hT.1.eigenvalues with hμ
  have hprod : T.det = ∏ i, μ i := by
    rw [hT.1.det_eq_prod_eigenvalues]; simp [hμ]
  have hsum : T.trace = ∑ i, μ i := by
    rw [hT.1.trace_eq_sum_eigenvalues]; simp [hμ]
  have hμ0 : ∀ i, 0 ≤ μ i := hT.eigenvalues_nonneg
  have hμne : ∀ i, μ i ≠ 0 := by
    intro i hi
    have : ∏ j, μ j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [← hprod] at this
    exact hdpos.ne' this
  rw [← Real.log_mul hA.det_pos.ne' hB.det_pos.ne', ← hdetT, hprod,
    Real.log_prod fun i _ => hμne i, ← htr, hsum]
  have : ∑ i, Real.log (μ i) ≤ ∑ i, (μ i - 1) :=
    Finset.sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (lt_of_le_of_ne (hμ0 i) (hμne i).symm)
  simpa [Finset.sum_sub_distrib] using this

/-! ### The set `K` -/

/-- The set `K = {N : θ I ≤ N ≤ θ⁻¹ I}` of Step 4 (`w2p:lemM:step4#concave-extension`). -/
@[expose] def lemMEllK (θ : ℝ) : Set (E →L[ℝ] E) :=
  {N | IsSelfAdjoint N ∧ ∀ v, θ * ‖v‖ ^ 2 ≤ ⟪N v, v⟫_ℝ ∧ ⟪N v, v⟫_ℝ ≤ θ⁻¹ * ‖v‖ ^ 2}

private theorem isSA_iff {A : E →L[ℝ] E} :
    IsSelfAdjoint A ↔ ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; rfl

/-- Cauchy–Schwarz for a positive operator with `⟪N v, v⟫ ≤ c ‖v‖²`: `‖N u‖² ≤ c ⟪N u, u⟫`. -/
private theorem norm_sq_le_of_inner_le {N : E →L[ℝ] E} (hN : IsSelfAdjoint N)
    (hpos : ∀ v, 0 ≤ ⟪N v, v⟫_ℝ) {c : ℝ} (hc : ∀ v, ⟪N v, v⟫_ℝ ≤ c * ‖v‖ ^ 2) (u : E) :
    ‖N u‖ ^ 2 ≤ c * ⟪N u, u⟫_ℝ := by
  have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hN)
  set w := N u
  set a := ⟪N u, u⟫_ℝ
  set b := ⟪N u, w⟫_ℝ
  set d := ⟪N w, w⟫_ℝ
  have hb : b = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
  have hq : ∀ t : ℝ, 0 ≤ d * (t * t) + (-2 * b) * t + a := by
    intro t
    have h := hpos (u - t • w)
    have hs : ⟪N w, u⟫_ℝ = b := by
      rw [show ⟪N w, u⟫_ℝ = ⟪w, N u⟫_ℝ from hsym w u, real_inner_comm]
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right] at h
    rw [hs] at h
    nlinarith [h]
  have hdisc := discrim_le_zero hq
  unfold discrim at hdisc
  have hd : d ≤ c * ‖w‖ ^ 2 := hc w
  have ha : 0 ≤ a := hpos u
  rw [hb] at hdisc
  rcases eq_or_lt_of_le (sq_nonneg ‖w‖) with h0 | h0
  · rw [← h0]
    rcases eq_or_lt_of_le ha with ha0 | ha0
    · rw [← ha0, mul_zero]
    · have h1 : 0 < c * ‖u‖ ^ 2 := lt_of_lt_of_le ha0 (hc u)
      have hc0 : 0 < c := by
        by_contra hneg; push Not at hneg
        nlinarith [sq_nonneg ‖u‖]
      positivity
  · have h1 : d * a ≤ c * ‖w‖ ^ 2 * a := mul_le_mul_of_nonneg_right hd ha
    have h2 : ‖w‖ ^ 2 * ‖w‖ ^ 2 ≤ (c * a) * ‖w‖ ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right h2 h0

private theorem mem_lemMEllK_pos {θ : ℝ} (hθ : 0 < θ) {N : E →L[ℝ] E} (hN : N ∈ lemMEllK θ)
    (v : E) : 0 ≤ ⟪N v, v⟫_ℝ := le_trans (by positivity) (hN.2 v).1

/-- `‖N u‖² ≤ θ⁻¹ ⟪N u, u⟫` for `N ∈ K`. -/
private theorem lemMEllK_norm_sq {θ : ℝ} (hθ : 0 < θ) {N : E →L[ℝ] E} (hN : N ∈ lemMEllK θ)
    (u : E) : ‖N u‖ ^ 2 ≤ θ⁻¹ * ⟪N u, u⟫_ℝ :=
  norm_sq_le_of_inner_le hN.1 (mem_lemMEllK_pos hθ hN) (fun v => (hN.2 v).2) u

/-- Elements of `K` are positive operators. -/
private theorem lemMEllK_isPositive {θ : ℝ} (hθ : 0 < θ) {N : E →L[ℝ] E}
    (hN : N ∈ lemMEllK θ) : N.IsPositive :=
  isPositive_of_inner hN.1 (mem_lemMEllK_pos hθ hN)

/-- `θ^n ≤ det N ≤ θ^{-n}` on `K`. -/
private theorem lemMEllK_det {θ : ℝ} (hθ : 0 < θ) {N : E →L[ℝ] E} (hN : N ∈ lemMEllK θ) :
    θ ^ n ≤ N.det ∧ N.det ≤ θ⁻¹ ^ n := by
  have hid : ∀ c : ℝ, (c • ContinuousLinearMap.id ℝ E).det = c ^ n := by
    intro c
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
      LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  have hsa : ∀ c : ℝ, IsSelfAdjoint (c • ContinuousLinearMap.id ℝ E) := fun c =>
    (IsSelfAdjoint.all c).smul (IsSelfAdjoint.one (E →L[ℝ] E))
  constructor
  · rw [← hid]
    refine det_le_det_of_isPositive (isPositive_of_inner (hsa θ) fun v => ?_)
      (isPositive_of_inner (isSA_iff.2 fun x y => ?_) fun v => ?_)
    · simp [real_inner_smul_left]; positivity
    · simp [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        isSA_iff.1 hN.1 x y]
    · simp only [sub_apply, inner_sub_left, smul_apply,
        ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
      linarith [(hN.2 v).1]
  · rw [← hid]
    refine det_le_det_of_isPositive (lemMEllK_isPositive hθ hN)
      (isPositive_of_inner (isSA_iff.2 fun x y => ?_) fun v => ?_)
    · simp [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        isSA_iff.1 hN.1 x y]
    simp only [sub_apply, inner_sub_left, smul_apply,
      ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith [(hN.2 v).2]

/-! ### Traces -/

/-- `θ ‖P‖ ≤ tr(M P) ≤ n θ⁻¹ ‖P‖` for `M ∈ K` and `P ≥ 0`. -/
private theorem lemMEllK_trace {θ : ℝ} (hθ : 0 < θ) {M : E →L[ℝ] E} (hM : M ∈ lemMEllK θ)
    {P : E →L[ℝ] E} (hP : P.IsPositive) :
    θ * ‖P‖ ≤ LinearMap.trace ℝ E ((M.comp P : E →L[ℝ] E) : E →ₗ[ℝ] E) ∧
      LinearMap.trace ℝ E ((M.comp P : E →L[ℝ] E) : E →ₗ[ℝ] E) ≤ n * θ⁻¹ * ‖P‖ := by
  have hT : (P : E →ₗ[ℝ] E).IsSymmetric := hP.1
  have hfr : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  set p := hT.eigenvalues hfr with hp
  set b := hT.eigenvectorBasis hfr with hb
  have hPb : ∀ i, P (b i) = p i • b i := fun i => hT.apply_eigenvectorBasis hfr i
  have hb1 : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
  have hp_eq : ∀ i, p i = ⟪P (b i), b i⟫_ℝ := by
    intro i; rw [hPb, real_inner_smul_left, real_inner_self_eq_norm_sq, hb1]; ring
  have hp0 : ∀ i, 0 ≤ p i := by
    intro i; rw [hp_eq]
    simpa [ContinuousLinearMap.reApplyInnerSelf] using
      (ContinuousLinearMap.isPositive_def'.1 hP).2 (b i)
  have htr : LinearMap.trace ℝ E ((M.comp P : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      ∑ i, p i * ⟪M (b i), b i⟫_ℝ := by
    rw [LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe]
    rw [hPb, map_smul, real_inner_smul_right, real_inner_comm]
  -- `‖P‖ ≤ Σ p_i ≤ n ‖P‖`
  have hpP : ∀ i, p i ≤ ‖P‖ := by
    intro i; rw [hp_eq]
    calc ⟪P (b i), b i⟫_ℝ ≤ ‖P (b i)‖ * ‖b i‖ := real_inner_le_norm _ _
      _ ≤ ‖P‖ * ‖b i‖ * ‖b i‖ := by gcongr; exact P.le_opNorm _
      _ = ‖P‖ := by rw [hb1]; ring
  have hPsum : ‖P‖ ≤ ∑ i, p i := by
    refine P.opNorm_le_bound (Finset.sum_nonneg fun i _ => hp0 i) fun v => ?_
    have hv : v = ∑ i, b.repr v i • b i := (b.sum_repr v).symm
    have hPv : P v = ∑ i, (b.repr v i * p i) • b i := by
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hPb, smul_smul]
    rw [hPv]
    calc ‖∑ i, (b.repr v i * p i) • b i‖ ≤ ∑ i, ‖(b.repr v i * p i) • b i‖ := norm_sum_le _ _
      _ = ∑ i, |b.repr v i| * p i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_smul, hb1, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp0 i)]
      _ ≤ ∑ i, ‖v‖ * p i := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hp0 i)
          have := b.repr.norm_map v
          rw [← this]
          exact (PiLp.norm_apply_le (p := 2) (b.repr v) i).trans_eq' (Real.norm_eq_abs _).symm
      _ = (∑ i, p i) * ‖v‖ := by rw [← Finset.mul_sum, mul_comm]
  have hsumP : ∑ i, p i ≤ n * ‖P‖ := by
    calc ∑ i, p i ≤ ∑ _i : Fin n, ‖P‖ := Finset.sum_le_sum fun i _ => hpP i
      _ = n * ‖P‖ := by simp
  have hMb : ∀ i, θ ≤ ⟪M (b i), b i⟫_ℝ ∧ ⟪M (b i), b i⟫_ℝ ≤ θ⁻¹ := by
    intro i; have := hM.2 (b i); rw [hb1] at this; simpa using this
  rw [htr]
  constructor
  · calc θ * ‖P‖ ≤ θ * ∑ i, p i := mul_le_mul_of_nonneg_left hPsum hθ.le
      _ = ∑ i, p i * θ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ ≤ ∑ i, p i * ⟪M (b i), b i⟫_ℝ :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hMb i).1 (hp0 i)
  · calc ∑ i, p i * ⟪M (b i), b i⟫_ℝ ≤ ∑ i, p i * θ⁻¹ :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hMb i).2 (hp0 i)
      _ = θ⁻¹ * ∑ i, p i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ ≤ θ⁻¹ * (n * ‖P‖) := mul_le_mul_of_nonneg_left hsumP (by positivity)
      _ = n * θ⁻¹ * ‖P‖ := by ring

/-- `|tr(M X)| ≤ n θ⁻¹ ‖X‖` for `M ∈ K`. -/
private theorem lemMEllK_abs_trace {θ : ℝ} (hθ : 0 < θ) {M : E →L[ℝ] E} (hM : M ∈ lemMEllK θ)
    (X : E →L[ℝ] E) :
    |LinearMap.trace ℝ E ((M.comp X : E →L[ℝ] E) : E →ₗ[ℝ] E)| ≤ n * θ⁻¹ * ‖X‖ := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hM.1
  rw [LinearMap.trace_eq_sum_inner _ b]
  have hMe : ∀ i, ‖M (b i)‖ ≤ θ⁻¹ := by
    intro i
    have h1 := lemMEllK_norm_sq hθ hM (b i)
    have h2 := (hM.2 (b i)).2
    have hb1 : ‖b i‖ = 1 := b.orthonormal.1 i
    rw [hb1] at h2
    have h3 : ‖M (b i)‖ ^ 2 ≤ θ⁻¹ ^ 2 := by
      calc ‖M (b i)‖ ^ 2 ≤ θ⁻¹ * ⟪M (b i), b i⟫_ℝ := h1
        _ ≤ θ⁻¹ * θ⁻¹ := mul_le_mul_of_nonneg_left (by simpa using h2) (by positivity)
        _ = θ⁻¹ ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h3
  calc |∑ i, ⟪b i, ((M.comp X : E →L[ℝ] E) : E →ₗ[ℝ] E) (b i)⟫_ℝ|
      ≤ ∑ i, |⟪b i, ((M.comp X : E →L[ℝ] E) : E →ₗ[ℝ] E) (b i)⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, θ⁻¹ * ‖X‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_comp,
          Function.comp_apply]
        rw [← isSA_iff.1 hM.1]
        calc |⟪M (b i), X (b i)⟫_ℝ| ≤ ‖M (b i)‖ * ‖X (b i)‖ := abs_real_inner_le_norm _ _
          _ ≤ θ⁻¹ * (‖X‖ * ‖b i‖) := by gcongr; exacts [hMe i, X.le_opNorm _]
          _ = θ⁻¹ * ‖X‖ := by rw [show ‖b i‖ = 1 from b.orthonormal.1 i]; ring
    _ = n * θ⁻¹ * ‖X‖ := by simp; ring

/-! ### Inverses in `K` -/

private theorem lemMEllK_inv {θ : ℝ} (hθ : 0 < θ) {N : E →L[ℝ] E} (hN : N ∈ lemMEllK θ) :
    ∃ Ni ∈ lemMEllK θ, N.comp Ni = ContinuousLinearMap.id ℝ E ∧
      Ni.comp N = ContinuousLinearMap.id ℝ E := by
  have hinj : Function.Injective (N : E →ₗ[ℝ] E) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have := (hN.2 v).1
    simp only [ContinuousLinearMap.coe_coe] at hv
    rw [hv, inner_zero_left] at this
    have : ‖v‖ ^ 2 ≤ 0 := by nlinarith
    exact norm_eq_zero.1 (by nlinarith [norm_nonneg v])
  set e := (LinearEquiv.ofInjectiveEndo (N : E →ₗ[ℝ] E) hinj).toContinuousLinearEquiv
  have he : ∀ v, e v = N v := fun v => rfl
  set Ni : E →L[ℝ] E := (e.symm : E →L[ℝ] E)
  have hNNi : ∀ v, N (Ni v) = v := fun v => by rw [← he]; exact e.apply_symm_apply v
  have hNiN : ∀ v, Ni (N v) = v := fun v => by rw [← he]; exact e.symm_apply_apply v
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hN.1
  have hsa : IsSelfAdjoint Ni := by
    refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun x y => ?_
    simp only [ContinuousLinearMap.coe_coe]
    calc ⟪Ni x, y⟫_ℝ = ⟪Ni x, N (Ni y)⟫_ℝ := by rw [hNNi]
      _ = ⟪N (Ni x), Ni y⟫_ℝ := (hsym _ _).symm
      _ = ⟪x, Ni y⟫_ℝ := by rw [hNNi]
  refine ⟨Ni, ⟨hsa, fun v => ?_⟩, ContinuousLinearMap.ext hNNi, ContinuousLinearMap.ext hNiN⟩
  set u := Ni v
  have hv : v = N u := (hNNi v).symm
  have hiu : ⟪Ni v, v⟫_ℝ = ⟪N u, u⟫_ℝ := by rw [hv, hNiN, real_inner_comm]
  rw [hiu, hv]
  have h1 := lemMEllK_norm_sq hθ hN u
  have h2 := (hN.2 u).1
  have hpos := mem_lemMEllK_pos hθ hN u
  constructor
  · -- `θ ‖N u‖² ≤ ⟪N u, u⟫`
    have : θ * (θ⁻¹ * ⟪N u, u⟫_ℝ) = ⟪N u, u⟫_ℝ := by field_simp
    nlinarith
  · -- `⟪N u, u⟫ ≤ θ⁻¹ ‖N u‖²`, from `⟪N u, u⟫ ≤ ‖N u‖ ‖u‖` and `θ ‖u‖² ≤ ⟪N u, u⟫`
    have h3 : ⟪N u, u⟫_ℝ ≤ ‖N u‖ * ‖u‖ := real_inner_le_norm _ _
    have h4 : ⟪N u, u⟫_ℝ ^ 2 ≤ ‖N u‖ ^ 2 * (θ⁻¹ * ⟪N u, u⟫_ℝ) := by
      have h5 : ‖u‖ ^ 2 ≤ θ⁻¹ * ⟪N u, u⟫_ℝ := by
        rw [le_inv_mul_iff₀ hθ]; exact h2
      calc ⟪N u, u⟫_ℝ ^ 2 ≤ (‖N u‖ * ‖u‖) ^ 2 := pow_le_pow_left₀ hpos h3 2
        _ = ‖N u‖ ^ 2 * ‖u‖ ^ 2 := by ring
        _ ≤ ‖N u‖ ^ 2 * (θ⁻¹ * ⟪N u, u⟫_ℝ) := mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
    rcases eq_or_lt_of_le hpos with h0 | h0
    · rw [← h0]; positivity
    · have : ⟪N u, u⟫_ℝ * ⟪N u, u⟫_ℝ ≤ (θ⁻¹ * ‖N u‖ ^ 2) * ⟪N u, u⟫_ℝ := by nlinarith
      exact le_of_mul_le_mul_right this h0

/-! ### The extension -/

/-- The affine functions `ℓ_M(X) = tr(M X) - log det M - n` whose infimum over `M ∈ K` is `F̃`. -/
@[expose] noncomputable def lemMEllAff (M X : E →L[ℝ] E) : ℝ :=
  LinearMap.trace ℝ E ((M.comp X : E →L[ℝ] E) : E →ₗ[ℝ] E) - Real.log M.det - n

/-- The concave elliptic extension `F̃(X) = inf_{M ∈ K} ℓ_M(X)` of `log det`
(`w2p:lemM:step4#concave-extension`). -/
@[expose] noncomputable def concaveLogDetExt (θ : ℝ) (X : E →L[ℝ] E) : ℝ :=
  ⨅ M : lemMEllK (n := n) θ, lemMEllAff (M : E →L[ℝ] E) X

private theorem lemMEllAff_add (M X Y : E →L[ℝ] E) :
    lemMEllAff M (X + Y) =
      lemMEllAff M X + LinearMap.trace ℝ E ((M.comp Y : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
  unfold lemMEllAff
  rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.toLinearMap_add, map_add]
  ring

private theorem lemMEllAff_bdd {θ : ℝ} (hθ : 0 < θ) (X : E →L[ℝ] E) :
    BddBelow (Set.range fun M : lemMEllK (n := n) θ => lemMEllAff (M : E →L[ℝ] E) X) := by
  refine ⟨-(n * θ⁻¹ * ‖X‖) - Real.log (θ⁻¹ ^ n) - n, ?_⟩
  rintro _ ⟨⟨M, hM⟩, rfl⟩
  have h1 := lemMEllK_abs_trace hθ hM X
  have h2 := (lemMEllK_det hθ hM)
  have h3 : Real.log M.det ≤ Real.log (θ⁻¹ ^ n) :=
    Real.log_le_log (lt_of_lt_of_le (pow_pos hθ n) h2.1) h2.2
  simp only [lemMEllAff]
  have := neg_abs_le (LinearMap.trace ℝ E ((M.comp X : E →L[ℝ] E) : E →ₗ[ℝ] E))
  linarith

private theorem id_mem_lemMEllK {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ContinuousLinearMap.id ℝ E ∈ lemMEllK (n := n) θ := by
  refine ⟨IsSelfAdjoint.one _, fun v => ?_⟩
  simp only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  have : 1 ≤ θ⁻¹ := one_le_inv₀ hθ0 |>.2 hθ1
  constructor <;> nlinarith [sq_nonneg ‖v‖]

/-- **The concave elliptic extension of `log det`** (`w2p:lemM:step4#concave-extension`). For
`0 < θ ≤ 1`, `F̃ = concaveLogDetExt θ` is concave on symmetric operators, satisfies
`θ ‖P‖ ≤ F̃(A + P) - F̃(A) ≤ n θ⁻¹ ‖P‖` for symmetric `A` and `P ≥ 0` (the ellipticity hypothesis of
(F8b) with `λ = θ`, `Λ = n θ⁻¹`), and `F̃ = log det` on `K = {N : θ I ≤ N ≤ θ⁻¹ I}`. -/
theorem concaveLogDetExt_concaveOn_and_elliptic {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ConcaveOn ℝ {A : E →L[ℝ] E | IsSelfAdjoint A} (concaveLogDetExt θ) ∧
      (∀ A P : E →L[ℝ] E, IsSelfAdjoint A → P.IsPositive →
        θ * ‖P‖ ≤ concaveLogDetExt θ (A + P) - concaveLogDetExt θ A ∧
          concaveLogDetExt θ (A + P) - concaveLogDetExt θ A ≤ n * θ⁻¹ * ‖P‖) ∧
      ∀ N ∈ lemMEllK (n := n) θ, concaveLogDetExt θ N = Real.log N.det := by
  have hne : Nonempty (lemMEllK (n := n) θ) := ⟨⟨_, id_mem_lemMEllK hθ0 hθ1⟩⟩
  have hbdd := lemMEllAff_bdd (n := n) hθ0
  refine ⟨⟨?_, fun X _ Y _ a c ha hc hac => ?_⟩, fun A P _ hP => ⟨?_, ?_⟩, fun N hN => ?_⟩
  · intro X hX Y hY a c _ _ _
    have hX' := isSA_iff.1 hX
    have hY' := isSA_iff.1 hY
    refine isSA_iff.2 fun x y => ?_
    simp [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hX' x y,
      hY' x y]
  · -- concavity: an infimum of affine functions
    refine le_ciInf fun M => ?_
    have hX := ciInf_le (hbdd X) M
    have hY := ciInf_le (hbdd Y) M
    have heq : lemMEllAff (M : E →L[ℝ] E) (a • X + c • Y) =
        a * lemMEllAff (M : E →L[ℝ] E) X + c * lemMEllAff (M : E →L[ℝ] E) Y := by
      unfold lemMEllAff
      rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.comp_smul, ContinuousLinearMap.toLinearMap_add,
        ContinuousLinearMap.toLinearMap_smul,
        ContinuousLinearMap.toLinearMap_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      linear_combination (Real.log (M : E →L[ℝ] E).det + n) * hac
    rw [smul_eq_mul, smul_eq_mul, heq]
    exact add_le_add (mul_le_mul_of_nonneg_left hX ha) (mul_le_mul_of_nonneg_left hY hc)
  · -- lower ellipticity
    rw [le_sub_iff_add_le]
    refine le_ciInf fun M => ?_
    rw [lemMEllAff_add]
    have h1 : concaveLogDetExt θ A ≤ lemMEllAff (M : E →L[ℝ] E) A := ciInf_le (hbdd A) M
    have h2 := (lemMEllK_trace hθ0 M.2 hP).1
    linarith
  · -- upper ellipticity
    rw [sub_le_iff_le_add]
    have : concaveLogDetExt θ (A + P) - n * θ⁻¹ * ‖P‖ ≤ concaveLogDetExt θ A := by
      refine le_ciInf fun M => ?_
      have h1 : concaveLogDetExt θ (A + P) ≤ lemMEllAff (M : E →L[ℝ] E) (A + P) :=
        ciInf_le (hbdd (A + P)) M
      rw [lemMEllAff_add] at h1
      have h2 := (lemMEllK_trace hθ0 M.2 hP).2
      linarith
    linarith
  · -- equality with `log det` on `K`
    obtain ⟨Ni, hNi, hNNi, hNiN⟩ := lemMEllK_inv hθ0 hN
    have hdN := lemMEllK_det hθ0 hN
    have hdNi := lemMEllK_det hθ0 hNi
    have hdNpos : 0 < N.det := lt_of_lt_of_le (pow_pos hθ0 n) hdN.1
    have hdNipos : 0 < Ni.det := lt_of_lt_of_le (pow_pos hθ0 n) hdNi.1
    have hdprod : Ni.det * N.det = 1 := by
      have := congrArg ContinuousLinearMap.det hNiN
      have e1 : ((Ni.comp N : E →L[ℝ] E) : E →ₗ[ℝ] E) = (Ni : E →ₗ[ℝ] E).comp (N : E →ₗ[ℝ] E) :=
        rfl
      have e2 : ((ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E) = LinearMap.id := rfl
      rw [ContinuousLinearMap.det, ContinuousLinearMap.det, e1, LinearMap.det_comp, e2,
        LinearMap.det_id] at this
      exact this
    apply le_antisymm
    · -- `F̃(N) ≤ ℓ_{N⁻¹}(N) = log det N`
      have h1 := ciInf_le (hbdd N) ⟨Ni, hNi⟩
      unfold concaveLogDetExt
      refine h1.trans (le_of_eq ?_)
      simp only [lemMEllAff]
      rw [hNiN, ContinuousLinearMap.coe_id, LinearMap.trace_id, finrank_euclideanSpace_fin]
      have : Real.log Ni.det = -Real.log N.det := by
        rw [eq_neg_iff_add_eq_zero, ← Real.log_mul hdNipos.ne' hdNpos.ne', hdprod, Real.log_one]
      rw [this]; ring
    · -- `log det N ≤ ℓ_M(N)` for every `M ∈ K`
      refine le_ciInf fun M => ?_
      set b := EuclideanSpace.basisFun (Fin n) ℝ
      have hMp := (LinearMap.posSemidef_toMatrix_iff b).2 (lemMEllK_isPositive hθ0 M.2)
      have hNp := (LinearMap.posSemidef_toMatrix_iff b).2 (lemMEllK_isPositive hθ0 hN)
      have hdM := lemMEllK_det hθ0 M.2
      have hdMpos : 0 < (M : E →L[ℝ] E).det := lt_of_lt_of_le (pow_pos hθ0 n) hdM.1
      have hdetM : (LinearMap.toMatrix b.toBasis b.toBasis
          ((M : E →L[ℝ] E) : E →ₗ[ℝ] E)).det = (M : E →L[ℝ] E).det := LinearMap.det_toMatrix _ _
      have hdetN : (LinearMap.toMatrix b.toBasis b.toBasis (N : E →ₗ[ℝ] E)).det = N.det :=
        LinearMap.det_toMatrix _ _
      have hMpd := hMp.posDef_iff_det_ne_zero.2 (by rw [hdetM]; exact hdMpos.ne')
      have hNpd := hNp.posDef_iff_det_ne_zero.2 (by rw [hdetN]; exact hdNpos.ne')
      have key := log_det_add_log_det_le_trace hMpd hNpd
      rw [hdetM, hdetN, ← LinearMap.toMatrix_mul, ← LinearMap.trace_eq_matrix_trace] at key
      simp only [lemMEllAff]
      have : ((M : E →L[ℝ] E).comp N : E →ₗ[ℝ] E) =
          ((M : E →L[ℝ] E) : E →ₗ[ℝ] E) * (N : E →ₗ[ℝ] E) := rfl
      rw [this]
      linarith

end MongeAmpere

end
