/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pointwise.QuadraticPolynomials
public import MongeAmpere.Basic.DetPositive
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Determinants of rank-one perturbations (Savin Lemma 7.6)

Source: Savin, arXiv 1101.5436, Lemma 7.6 (pp. 34–36). Savin's barrier `φ_y` and the choice of
`σ_m` in `P_{m+1}` use the first-order behaviour of `det` near a matrix `A` with `det A = 1`.
We only need it for perturbations of the form `(1 ∓ bε) A ± aε e ⊗ e`, and prove it by
monotonicity of the determinant (MA `det_le_det_of_isPositive`) against `(1 ∓ b'ε) T A T` with
the stretch `T = I ± Kε e ⊗ e` (`det T = 1 ± Kε`), avoiding inverses and eigenvalues.

* `det_id_add_smul_eProj`: `det(I + t e ⊗ e) = 1 + t` for `‖e‖ = 1`;
* `inner_sq_le_mul`: Cauchy–Schwarz for a positive semidefinite symmetric form;
* `exists_det_rankOne_bounds`: for `A` in `QuadClass lam Lam` and `b ≥ 0` there are `a, ε₁ > 0`
  with `det((1 - bε)A + aε e⊗e) ≥ 1 + ε` and `det((1 + bε)A - aε e⊗e) ≤ 1 - ε` for
  `0 ≤ ε ≤ ε₁`, both operators `≥ lam/2`.
-/

public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryPointwise

open MongeAmpere

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- `det(I + t e ⊗ e) = 1 + t` for a unit vector `e`. -/
theorem det_id_add_smul_eProj {e : E} (he : ‖e‖ = 1) (t : ℝ) :
    (ContinuousLinearMap.id ℝ E + t • eProj e).det = 1 + t := by
  set b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis with hb
  have hmat : LinearMap.toMatrix b b
      ((ContinuousLinearMap.id ℝ E + t • eProj e : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      1 + Matrix.replicateCol Unit (fun i => t * e i) * Matrix.replicateRow Unit (fun i => e i) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp only [hb, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr,
      EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_add,
      ContinuousLinearMap.coe_smul, LinearMap.add_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.id_apply, eProj_apply,
      EuclideanSpace.inner_single_right, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.add_apply, Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      Finset.univ_unique, Finset.sum_singleton, PiLp.single_apply, Matrix.one_apply]
    simp
    ring
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, hmat,
    Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hsq : ∑ i, e i * e i = 1 := by
    have h1 : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
    rw [← h1, PiLp.inner_apply]
    simp [mul_comm, sq]
  simp only [dotProduct]
  have hsum : ∑ i, e i * (t * e i) = t * ∑ i, e i * e i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, hsq, mul_one]

/-- `det(c • (T ∘ A ∘ T)) = cⁿ (det T)² det A`. -/
theorem det_smul_comp (c : ℝ) (T A : E →L[ℝ] E) :
    (c • (T ∘L A ∘L T)).det = c ^ n * T.det ^ 2 * A.det := by
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.coe_smul, LinearMap.det_smul,
    finrank_euclideanSpace_fin]
  rw [show ((T ∘L A ∘L T : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      (T : E →ₗ[ℝ] E) ∘ₗ (A : E →ₗ[ℝ] E) ∘ₗ (T : E →ₗ[ℝ] E) from rfl,
    LinearMap.det_comp, LinearMap.det_comp]
  ring

/-- **Cauchy–Schwarz for a positive semidefinite symmetric form**:
`⟪A x, y⟫² ≤ ⟪A x, x⟫ ⟪A y, y⟫`. -/
theorem inner_sq_le_mul {A : E →L[ℝ] E} (hA : IsSymmOp A) (hpos : ∀ v, 0 ≤ ⟪A v, v⟫)
    (x y : E) : ⟪A x, y⟫ ^ 2 ≤ ⟪A x, x⟫ * ⟪A y, y⟫ := by
  have hq : ∀ t : ℝ, 0 ≤ ⟪A y, y⟫ * (t * t) + (2 * ⟪A x, y⟫) * t + ⟪A x, x⟫ := by
    intro t
    have h := hpos (x + t • y)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right] at h
    have h1 : ⟪A y, x⟫ = ⟪A x, y⟫ := by rw [hA y x, real_inner_comm (A x) y]
    rw [h1] at h
    nlinarith [h]
  have := discrim_le_zero hq
  unfold discrim at this
  nlinarith [this]

/-- `(1 + x)ⁿ ≤ 1 + 2 n x` for `0 ≤ x`, `2 n x ≤ 1`. -/
theorem one_add_pow_le {x : ℝ} (hx : 0 ≤ x) : ∀ m : ℕ, 2 * m * x ≤ 1 →
    (1 + x) ^ m ≤ 1 + 2 * m * x
  | 0, _ => by simp
  | m + 1, h => by
    have h' : 2 * (m : ℝ) * x ≤ 1 := by push_cast at h; nlinarith
    have ih := one_add_pow_le hx m h'
    rw [pow_succ]
    push_cast at h ⊢
    have h2 : 2 * (m : ℝ) * x * x ≤ x := by nlinarith
    calc (1 + x) ^ m * (1 + x) ≤ (1 + 2 * m * x) * (1 + x) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
      _ ≤ 1 + 2 * (m + 1) * x := by nlinarith

/-- The quadratic form of `T A T` with `T = I + s e ⊗ e`: `⟪A (ξ + s⟪e,ξ⟫ e), ξ + s⟪e,ξ⟫ e⟫`. -/
theorem inner_stretch {A : E →L[ℝ] E} (hA : IsSymmOp A) (e ξ : E) (s : ℝ) :
    ⟪((ContinuousLinearMap.id ℝ E + s • eProj e) ∘L A ∘L
        (ContinuousLinearMap.id ℝ E + s • eProj e)) ξ, ξ⟫ =
      ⟪A ξ, ξ⟫ + 2 * (s * ⟪e, ξ⟫) * ⟪A e, ξ⟫ + (s * ⟪e, ξ⟫) ^ 2 * ⟪A e, e⟫ := by
  have hT : IsSymmOp (ContinuousLinearMap.id ℝ E + s • eProj e) :=
    isSymmOp_id.add ((isSymmOp_eProj e).smul s)
  simp only [ContinuousLinearMap.comp_apply]
  rw [hT]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smul_apply, eProj_apply, smul_smul, map_add, map_smul, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right]
  have h1 : ⟪A ξ, e⟫ = ⟪A e, ξ⟫ := by rw [hA ξ e, real_inner_comm (A e) ξ]
  rw [h1]
  ring

/-- `⟪e, ξ⟫² ≤ ‖ξ‖²` for a unit vector `e`. -/
theorem inner_sq_le_norm_sq {e : E} (he : ‖e‖ = 1) (ξ : E) : ⟪e, ξ⟫ ^ 2 ≤ ‖ξ‖ ^ 2 := by
  have := abs_real_inner_le_norm e ξ
  rw [he, one_mul] at this
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) this 2

/-- The quadratic form of `c • A + d • (e ⊗ e)`. -/
theorem inner_smul_add_eProj (A : E →L[ℝ] E) (c d : ℝ) (e ξ : E) :
    ⟪(c • A + d • eProj e) ξ, ξ⟫ = c * ⟪A ξ, ξ⟫ + d * ⟪e, ξ⟫ ^ 2 := by
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_left,
    real_inner_smul_left, inner_eProj_left]
  ring

theorem inner_smul_sub_eProj (A : E →L[ℝ] E) (c d : ℝ) (e ξ : E) :
    ⟪(c • A - d • eProj e) ξ, ξ⟫ = c * ⟪A ξ, ξ⟫ - d * ⟪e, ξ⟫ ^ 2 := by
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, inner_sub_left,
    real_inner_smul_left, inner_eProj_left]
  ring

/-! ### Real inequalities -/

/-- The quadratic-form inequality behind the lower determinant bound. -/
theorem lower_form_aux {q m c s ε K L b : ℝ} (hq : 0 ≤ q) (hm : m ^ 2 ≤ L * q) (hc0 : 0 ≤ c)
    (hcL : c ≤ L) (hL : 0 < L) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hf0 : 0 ≤ 1 - (b + 1) * ε)
    (hf1 : 1 - (b + 1) * ε ≤ 1) :
    (1 - (b + 1) * ε) * (q + 2 * (K * ε * s) * m + (K * ε * s) ^ 2 * c) ≤
      (1 - b * ε) * q + 4 * K ^ 2 * L * ε * s ^ 2 := by
  have hQ : 0 ≤ q + K ^ 2 * L * s ^ 2 := by positivity
  have amgm : 2 * K * s * m ≤ q + K ^ 2 * L * s ^ 2 := by
    have h1 := sq_nonneg (m - K * L * s)
    have h2 : L * (2 * K * s * m) ≤ L * (q + K ^ 2 * L * s ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left h2 hL
  have t2 : (1 - (b + 1) * ε) * (ε * (2 * K * s * m)) ≤ ε * (q + K ^ 2 * L * s ^ 2) := by
    calc (1 - (b + 1) * ε) * (ε * (2 * K * s * m))
        ≤ (1 - (b + 1) * ε) * (ε * (q + K ^ 2 * L * s ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left amgm hε) hf0
      _ ≤ 1 * (ε * (q + K ^ 2 * L * s ^ 2)) :=
          mul_le_mul_of_nonneg_right hf1 (mul_nonneg hε hQ)
      _ = _ := one_mul _
  have t3 : (1 - (b + 1) * ε) * ((K * ε * s) ^ 2 * c) ≤ ε * (K ^ 2 * L * s ^ 2) := by
    have e1 : (K * ε * s) ^ 2 * c ≤ (K * ε * s) ^ 2 * L := mul_le_mul_of_nonneg_left hcL (sq_nonneg _)
    have e2 : (K * ε * s) ^ 2 * L ≤ ε * (K ^ 2 * L * s ^ 2) := by
      have h3 : 0 ≤ K ^ 2 * L * s ^ 2 := by positivity
      have : (K * ε * s) ^ 2 * L = ε * ε * (K ^ 2 * L * s ^ 2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by nlinarith) h3
    calc (1 - (b + 1) * ε) * ((K * ε * s) ^ 2 * c) ≤ 1 * ((K * ε * s) ^ 2 * c) :=
          mul_le_mul_of_nonneg_right hf1 (by positivity)
      _ ≤ _ := by rw [one_mul]; exact e1.trans e2
  have e : (1 - (b + 1) * ε) * (q + 2 * (K * ε * s) * m + (K * ε * s) ^ 2 * c) =
      (1 - (b + 1) * ε) * q + (1 - (b + 1) * ε) * (ε * (2 * K * s * m)) +
        (1 - (b + 1) * ε) * ((K * ε * s) ^ 2 * c) := by ring
  rw [e]
  have h0 : 0 ≤ ε * (K ^ 2 * L * s ^ 2) := by positivity
  have e2 : 4 * K ^ 2 * L * ε * s ^ 2 = 4 * (ε * (K ^ 2 * L * s ^ 2)) := by ring
  rw [e2]
  nlinarith

/-- The quadratic-form inequality behind the upper determinant bound. -/
theorem upper_form_aux {q m c s ε K L b : ℝ} (hq : 0 ≤ q) (hm : m ^ 2 ≤ L * q) (hc0 : 0 ≤ c)
    (hL : 0 < L) (hε : 0 ≤ ε) (hf0 : 0 ≤ (b + 1) * ε) (hf1 : (b + 1) * ε ≤ 1) :
    (1 + b * ε) * q - 4 * K ^ 2 * L * ε * s ^ 2 ≤
      (1 + (b + 1) * ε) * (q + 2 * (-(K * ε) * s) * m + (-(K * ε) * s) ^ 2 * c) := by
  set t := 1 + (b + 1) * ε with ht
  have ht1 : 1 ≤ t := by linarith
  have ht2 : t ≤ 2 := by linarith
  have amgm : t * (2 * K * s * m) ≤ q + 4 * K ^ 2 * L * s ^ 2 := by
    have h1 := sq_nonneg (m - t * K * L * s)
    have h4 : t ^ 2 * (K ^ 2 * L ^ 2 * s ^ 2) ≤ 4 * (K ^ 2 * L ^ 2 * s ^ 2) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have h2 : L * (t * (2 * K * s * m)) ≤ L * (q + 4 * K ^ 2 * L * s ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left h2 hL
  have t3 : 0 ≤ t * ((-(K * ε) * s) ^ 2 * c) := by positivity
  have e : t * (q + 2 * (-(K * ε) * s) * m + (-(K * ε) * s) ^ 2 * c) =
      t * q - ε * (t * (2 * K * s * m)) + t * ((-(K * ε) * s) ^ 2 * c) := by ring
  rw [e]
  have := mul_le_mul_of_nonneg_left amgm hε
  nlinarith

/-- `(1 - b'ε)ᴺ (1 + Kε)² ≥ 1 + ε` for `K = 2Nb' + 1`, `2Nb'Kε ≤ 1`. -/
theorem det_lower_real {N : ℕ} {b' ε : ℝ} (hN : (1 : ℝ) ≤ N) (hb' : 1 ≤ b') (hε : 0 ≤ ε)
    (h : 2 * N * b' * (2 * N * b' + 1) * ε ≤ 1) :
    1 + ε ≤ (1 - b' * ε) ^ N * (1 + (2 * N * b' + 1) * ε) ^ 2 := by
  set K := 2 * (N : ℝ) * b' + 1 with hK
  have hK1 : 1 ≤ K := by nlinarith
  have hNb : 0 ≤ (N : ℝ) * b' * ε := by positivity
  have hsmall : (N : ℝ) * b' * ε ≤ 1 / 2 := by nlinarith [mul_nonneg (sub_nonneg.2 hK1) hNb]
  have hB : 1 + (N : ℝ) * (-(b' * ε)) ≤ (1 + -(b' * ε)) ^ N :=
    one_add_le_pow_of_two_add_nonneg (by nlinarith) N
  rw [← sub_eq_add_neg] at hB
  have h1 : 0 ≤ 1 - N * (b' * ε) := by nlinarith
  have h2 : 1 + 2 * (K * ε) ≤ (1 + K * ε) ^ 2 := by nlinarith [sq_nonneg (K * ε)]
  have h3 : (1 - N * (b' * ε)) * (1 + 2 * (K * ε)) ≤ (1 - b' * ε) ^ N * (1 + K * ε) ^ 2 :=
    mul_le_mul (by linarith) h2 (by positivity) (le_trans h1 (by linarith))
  have h4 : 1 + ε ≤ (1 - N * (b' * ε)) * (1 + 2 * (K * ε)) := by
    have e : (1 - N * (b' * ε)) * (1 + 2 * (K * ε)) =
        1 + (3 * N * b' + 2) * ε - (2 * N * b' * K * ε) * ε := by rw [hK]; ring
    rw [e]
    have : (2 * N * b' * K * ε) * ε ≤ ε := by nlinarith
    nlinarith
  linarith

/-- `(1 + b'ε)ᴺ (1 - Kε)² ≤ 1 - ε` for `K = 2Nb' + 1`, `2Nb'Kε ≤ 1`. -/
theorem det_upper_real {N : ℕ} {b' ε : ℝ} (hN : (1 : ℝ) ≤ N) (hb' : 1 ≤ b') (hε : 0 ≤ ε)
    (h : 2 * N * b' * (2 * N * b' + 1) * ε ≤ 1) :
    (1 + b' * ε) ^ N * (1 + -((2 * N * b' + 1) * ε)) ^ 2 ≤ 1 - ε := by
  set K := 2 * (N : ℝ) * b' + 1 with hK
  have hK1 : 1 ≤ K := by nlinarith
  have hKε : K * ε ≤ 1 := by
    have : 0 ≤ K * ε := by positivity
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ 2 * N * b' - 1) this]
  have h2nb : 2 * N * (b' * ε) ≤ 1 := by
    have : 0 ≤ 2 * (N : ℝ) * b' * ε := by positivity
    nlinarith [mul_nonneg (sub_nonneg.2 hK1) this]
  have h1 : (1 + b' * ε) ^ N ≤ 1 + 2 * N * (b' * ε) :=
    one_add_pow_le (by positivity) N h2nb
  have hKε0 : 0 ≤ K * ε := by positivity
  have h2 : (1 + -(K * ε)) ^ 2 ≤ 1 - K * ε := by nlinarith
  have h3 : (1 + b' * ε) ^ N * (1 + -(K * ε)) ^ 2 ≤ (1 + 2 * N * (b' * ε)) * (1 - K * ε) :=
    mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
  have h4 : (1 + 2 * N * (b' * ε)) * (1 - K * ε) ≤ 1 - ε := by
    have e : (1 + 2 * N * (b' * ε)) * (1 - K * ε) =
        1 - ε - 2 * N * b' * K * ε * ε := by rw [hK]; ring
    rw [e]
    have : 0 ≤ 2 * N * b' * K * ε * ε := by positivity
    linarith
  linarith

/-! ### Determinant bounds by comparison with `c T A T` -/

/-- If `c ⟪T A T ξ, ξ⟫ ≤ ⟪X ξ, ξ⟫` with `T = I + t e⊗e`, then `cⁿ (1 + t)² det A ≤ det X`. -/
theorem det_ge_of_form {e : E} (he : ‖e‖ = 1) {A X : E →L[ℝ] E} (hsA : IsSymmOp A)
    (hpos : ∀ v, 0 ≤ ⟪A v, v⟫) (hsX : IsSymmOp X) {c t : ℝ} (hc : 0 ≤ c)
    (h : ∀ ξ, c * ⟪((ContinuousLinearMap.id ℝ E + t • eProj e) ∘L A ∘L
      (ContinuousLinearMap.id ℝ E + t • eProj e)) ξ, ξ⟫ ≤ ⟪X ξ, ξ⟫) :
    c ^ n * (1 + t) ^ 2 * A.det ≤ X.det := by
  have hsT : IsSymmOp (ContinuousLinearMap.id ℝ E + t • eProj e) :=
    isSymmOp_id.add ((isSymmOp_eProj e).smul t)
  have hY : (c • ((ContinuousLinearMap.id ℝ E + t • eProj e) ∘L A ∘L
      (ContinuousLinearMap.id ℝ E + t • eProj e))).IsPositive :=
    MongeAmpere.isPositive_of_inner ((hsA.comp hsT).smul c).isSelfAdjoint fun ξ => by
      rw [ContinuousLinearMap.smul_apply, real_inner_smul_left, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, hsT]
      exact mul_nonneg hc (hpos _)
  have hXY := MongeAmpere.isPositive_of_inner (hsX.sub ((hsA.comp hsT).smul c)).isSelfAdjoint
    fun ξ => by
      rw [ContinuousLinearMap.sub_apply, inner_sub_left, ContinuousLinearMap.smul_apply,
        real_inner_smul_left]
      linarith [h ξ]
  have := MongeAmpere.det_le_det_of_isPositive hY hXY
  rwa [det_smul_comp, det_id_add_smul_eProj he] at this

/-- If `0 ≤ ⟪X ξ, ξ⟫ ≤ c ⟪T A T ξ, ξ⟫` with `T = I + t e⊗e`, then `det X ≤ cⁿ (1 + t)² det A`. -/
theorem det_le_of_form {e : E} (he : ‖e‖ = 1) {A X : E →L[ℝ] E} (hsA : IsSymmOp A)
    (hsX : IsSymmOp X) (hXpos : ∀ ξ, 0 ≤ ⟪X ξ, ξ⟫) {c t : ℝ}
    (h : ∀ ξ, ⟪X ξ, ξ⟫ ≤ c * ⟪((ContinuousLinearMap.id ℝ E + t • eProj e) ∘L A ∘L
      (ContinuousLinearMap.id ℝ E + t • eProj e)) ξ, ξ⟫) :
    X.det ≤ c ^ n * (1 + t) ^ 2 * A.det := by
  have hsT : IsSymmOp (ContinuousLinearMap.id ℝ E + t • eProj e) :=
    isSymmOp_id.add ((isSymmOp_eProj e).smul t)
  have hX := MongeAmpere.isPositive_of_inner hsX.isSelfAdjoint hXpos
  have hYX := MongeAmpere.isPositive_of_inner (((hsA.comp hsT).smul c).sub hsX).isSelfAdjoint
    fun ξ => by
      rw [ContinuousLinearMap.sub_apply, inner_sub_left, ContinuousLinearMap.smul_apply,
        real_inner_smul_left]
      linarith [h ξ]
  have := MongeAmpere.det_le_det_of_isPositive hX hYX
  rwa [det_smul_comp, det_id_add_smul_eProj he] at this

/-! ### The rank-one determinant bounds -/

/-- **Rank-one determinant bounds** (Savin p. 34, the barrier `φ_y`, and p. 36, `σ_m`): for
`A ∈ QuadClass lam Lam` and `b ≥ 0` there are `a, ε₁ > 0` with, for `0 ≤ ε ≤ ε₁`,
`det((1 - bε)A + aε e⊗e) ≥ 1 + ε` and `det((1 + bε)A - aε e⊗e) ≤ 1 - ε`, both operators having
quadratic form `≥ lam/2 |ξ|²`. -/
theorem exists_det_rankOne_bounds [NeZero n] {e : E} (he : ‖e‖ = 1) {lam Lam b : ℝ}
    (hlam : 0 < lam) (hb : 0 ≤ b) :
    ∃ a ε₁ : ℝ, 0 < a ∧ 0 < ε₁ ∧ ∀ A : E →L[ℝ] E, QuadClass lam Lam A →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₁ →
      1 + ε ≤ ((1 - b * ε) • A + (a * ε) • eProj e).det ∧
      (∀ ξ : E, lam / 2 * ‖ξ‖ ^ 2 ≤ ⟪((1 - b * ε) • A + (a * ε) • eProj e) ξ, ξ⟫) ∧
      ((1 + b * ε) • A - (a * ε) • eProj e).det ≤ 1 - ε ∧
      (∀ ξ : E, lam / 2 * ‖ξ‖ ^ 2 ≤ ⟪((1 + b * ε) • A - (a * ε) • eProj e) ξ, ξ⟫) := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = max Lam 1 := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := hL ▸ le_max_right _ _
  have hL0 : 0 < L := by linarith
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * n * (b + 1) + 1 := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hK]; nlinarith
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = 4 * K ^ 2 * L := ⟨_, rfl⟩
  have ha : 0 < a := by rw [ha_def]; positivity
  refine ⟨a, min (lam / (2 * a)) (1 / (2 * n * (b + 1) * K)), ha,
    lt_min (by positivity) (by positivity), ?_⟩
  intro A hA ε hε hεε₁
  have hε1 : ε ≤ lam / (2 * a) := hεε₁.trans (min_le_left _ _)
  have hε2 : ε ≤ 1 / (2 * n * (b + 1) * K) := hεε₁.trans (min_le_right _ _)
  have hnbK : 2 * n * (b + 1) * K * ε ≤ 1 := by
    have h0 : 0 < 2 * n * (b + 1) * K := by positivity
    rw [le_div_iff₀ h0] at hε2; linarith
  have haε : a * ε ≤ lam / 2 := by
    rw [le_div_iff₀ (by positivity)] at hε1; nlinarith
  have hbε : (b + 1) * ε ≤ 1 / 2 := by
    have h0 : 0 ≤ (b + 1) * ε := by positivity
    have h1 : 1 ≤ 2 * n * K := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 h0]
  have hε_le : ε ≤ 1 := by nlinarith
  have hpos : ∀ v, 0 ≤ ⟪A v, v⟫ := fun v => le_trans (by positivity) (hA.lower v)
  have hc : ⟪A e, e⟫ ≤ L := (hA.upper e).trans (by rw [he, hL]; simp)
  have hmq : ∀ ξ, ⟪A e, ξ⟫ ^ 2 ≤ L * ⟪A ξ, ξ⟫ := fun ξ =>
    (inner_sq_le_mul hA.symm hpos e ξ).trans (mul_le_mul_of_nonneg_right hc (hpos ξ))
  have hsA := hA.symm
  have hsE := isSymmOp_eProj e
  have hKdef : K = 2 * n * (b + 1) + 1 := hK
  have hlowX : ∀ ξ : E, lam / 2 * ‖ξ‖ ^ 2 ≤ ⟪((1 - b * ε) • A + (a * ε) • eProj e) ξ, ξ⟫ := by
    intro ξ
    rw [inner_smul_add_eProj]
    have h1 := hA.lower ξ
    have h2 : 0 ≤ a * ε * ⟪e, ξ⟫ ^ 2 := by positivity
    have h3 : b * ε ≤ 1 / 2 := by nlinarith
    have h4 : 0 ≤ lam * ‖ξ‖ ^ 2 := by positivity
    nlinarith
  have hupX : ∀ ξ : E, lam / 2 * ‖ξ‖ ^ 2 ≤ ⟪((1 + b * ε) • A - (a * ε) • eProj e) ξ, ξ⟫ := by
    intro ξ
    rw [inner_smul_sub_eProj]
    have h1 := hA.lower ξ
    have h2 := inner_sq_le_norm_sq he ξ
    have h3 : a * ε * ⟪e, ξ⟫ ^ 2 ≤ lam / 2 * ‖ξ‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left h2 (by positivity)).trans
        (mul_le_mul_of_nonneg_right haε (sq_nonneg _))
    have h4 : ⟪A ξ, ξ⟫ ≤ (1 + b * ε) * ⟪A ξ, ξ⟫ := by
      have := hpos ξ; nlinarith [mul_nonneg hb hε]
    nlinarith
  refine ⟨?_, hlowX, ?_, hupX⟩
  · have hdet := det_ge_of_form he hsA hpos (X := (1 - b * ε) • A + (a * ε) • eProj e)
      ((hsA.smul _).add (hsE.smul _)) (c := 1 - (b + 1) * ε) (t := K * ε) (by linarith) fun ξ => by
        rw [inner_stretch hsA, inner_smul_add_eProj, ha_def]
        exact lower_form_aux (hpos ξ) (hmq ξ) (hpos e) hc hL0 hε hε_le (by linarith)
          (by nlinarith)
    rw [hA.det_eq, mul_one] at hdet
    refine le_trans ?_ hdet
    rw [hKdef]
    exact det_lower_real hN (by linarith) hε (by rw [← hKdef]; exact hnbK)
  · have hdet := det_le_of_form he hsA (X := (1 + b * ε) • A - (a * ε) • eProj e)
      ((hsA.smul _).sub (hsE.smul _))
      (fun ξ => le_trans (by positivity) (hupX ξ)) (c := 1 + (b + 1) * ε) (t := -(K * ε))
      fun ξ => by
        rw [inner_stretch hsA, inner_smul_sub_eProj, ha_def]
        exact upper_form_aux (hpos ξ) (hmq ξ) (hpos e) hL0 hε (by positivity) (by linarith)
    rw [hA.det_eq, mul_one] at hdet
    refine hdet.trans ?_
    rw [hKdef]
    exact det_upper_real hN (by linarith) hε (by rw [← hKdef]; exact hnbK)

end MongeAmpere.BoundaryPointwise

end
