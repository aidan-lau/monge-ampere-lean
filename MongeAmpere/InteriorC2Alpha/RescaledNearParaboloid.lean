/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.InteriorC2Alpha.QuadraticApproximation
public import MongeAmpere.Viscosity.VariableDensity
import MongeAmpere.W2p.SectionLocalization
import MongeAmpere.Viscosity.ClassicalSolution
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Lemma T′: the rescaled pair lies in `𝒩(δ', ε)`

Lemma T′ (`w2p:lem:Tprime`).

`M^{-1/2}` is represented by any self-adjoint positive `S` with `S M S = I`; such an `S` is
the positive square root of `M⁻¹` (it is invertible, `M = S⁻²`), hence unique, and
`exists_invSqrt` constructs it from the spectral theorem.

## Main results

* `exists_invSqrt`: the inverse square root of a positive definite symmetric operator.
* `lemTprime_core`: the rescaling argument, from the conclusions (ii), (iii) of Lemma T.
* `rescaled_isNearParaboloid` (`w2p:lem:Tprime`).
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ContDiff

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-! ### The inverse square root -/

/-- **The inverse square root.** A symmetric operator `M` of `ℝⁿ` with `⟪M v, v⟫ > 0` for
`v ≠ 0` has a symmetric positive `S` with `S M S = I` (`S = M^{-1/2}`). -/
theorem exists_invSqrt {M : (E n) →L[ℝ] (E n)} (hM : ∀ u v, ⟪M u, v⟫_ℝ = ⟪u, M v⟫_ℝ)
    (hpos : ∀ v, v ≠ 0 → 0 < ⟪M v, v⟫_ℝ) :
    ∃ S : (E n) →L[ℝ] (E n), (∀ u v, ⟪S u, v⟫_ℝ = ⟪u, S v⟫_ℝ) ∧ (∀ v, 0 ≤ ⟪S v, v⟫_ℝ) ∧
      S * M * S = 1 := by
  have hT : (M : (E n) →ₗ[ℝ] (E n)).IsSymmetric := fun u v => hM u v
  have hn : Module.finrank ℝ (E n) = n := finrank_euclideanSpace_fin
  set b := hT.eigenvectorBasis hn with hb
  set lam := hT.eigenvalues hn with hlam
  have hMb : ∀ i, M (b i) = lam i • b i := fun i => by
    have := hT.apply_eigenvectorBasis hn i
    exact this
  have hlam0 : ∀ i, 0 < lam i := fun i => by
    have hbi : b i ≠ 0 := b.orthonormal.ne_zero i
    have h1 := hpos (b i) hbi
    rw [hMb, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i] at h1
    simpa using h1
  set c : Fin n → ℝ := fun i => (Real.sqrt (lam i))⁻¹ with hc
  have hc2 : ∀ i, c i * lam i * c i = 1 := fun i => by
    have hs := Real.sq_sqrt (hlam0 i).le
    have hs0 : 0 < Real.sqrt (lam i) := Real.sqrt_pos.2 (hlam0 i)
    simp only [hc]
    field_simp
    nlinarith
  set S : (E n) →L[ℝ] (E n) := ∑ i, c i • (innerSL ℝ (b i)).smulRight (b i) with hS
  have hSapp : ∀ z, S z = ∑ i, (c i * ⟪b i, z⟫_ℝ) • b i := fun z => by
    simp only [hS, sum_apply, smul_apply, smulRight_apply, innerSL_apply_apply,
      smul_smul]
  have hbS : ∀ j z, ⟪b j, S z⟫_ℝ = c j * ⟪b j, z⟫_ℝ := fun j z => by
    rw [hSapp]
    exact b.orthonormal.inner_right_sum (fun i => c i * ⟪b i, z⟫_ℝ) (Finset.mem_univ j)
  have hbM : ∀ j z, ⟪b j, M z⟫_ℝ = lam j * ⟪b j, z⟫_ℝ := fun j z => by
    rw [← hM, hMb, real_inner_smul_left]
  refine ⟨S, fun u v => ?_, fun v => ?_, ?_⟩
  · rw [hSapp, hSapp, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm u (b i)]
    ring
  · rw [hSapp, sum_inner]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [real_inner_smul_left, real_inner_comm]
    have : 0 ≤ c i := inv_nonneg.2 (Real.sqrt_nonneg _)
    have := mul_nonneg this (mul_self_nonneg ⟪v, b i⟫_ℝ)
    linarith
  · ext1 y
    have key : ∀ j, ⟪b j, (S * M * S) y⟫_ℝ = ⟪b j, y⟫_ℝ := fun j => by
      change ⟪b j, S (M (S y))⟫_ℝ = _
      rw [hbS, hbM, hbS]
      calc c j * (lam j * (c j * ⟪b j, y⟫_ℝ)) = (c j * lam j * c j) * ⟪b j, y⟫_ℝ := by ring
        _ = ⟪b j, y⟫_ℝ := by rw [hc2, one_mul]
    rw [one_apply_eq_self, ← b.sum_repr' ((S * M * S) y)]
    conv_rhs => rw [← b.sum_repr' y]
    simp_rw [key]

/-! ### The rescaling -/

/-- `S M S = I` with `S` symmetric: `⟪M (S y), S y⟫ = |y|²` and `S` is injective. -/
theorem lemTprime_SMS {M S : (E n) →L[ℝ] (E n)} (hS : ∀ v w, ⟪S v, w⟫_ℝ = ⟪v, S w⟫_ℝ)
    (hSMS : S * M * S = 1) :
    (∀ v, S (M (S v)) = v) ∧ (∀ v, M (S (S v)) = v) ∧ ∀ y, ⟪M (S y), S y⟫_ℝ = ‖y‖ ^ 2 := by
  have h1 : ∀ v, S (M (S v)) = v := fun v => by
    have := congrArg (fun T : (E n) →L[ℝ] (E n) => T v) hSMS
    simpa using this
  have hinj : ∀ x₁ x₂, S x₁ = S x₂ → x₁ = x₂ := fun x₁ x₂ hx => by
    rw [← h1 x₁, ← h1 x₂, hx]
  refine ⟨h1, fun v => hinj _ _ (h1 (S v)), fun y => ?_⟩
  rw [← hS, h1, real_inner_self_eq_norm_sq]

/-- The viscosity inequalities transfer to the rescaled function (Lemma A(b) with `c = μ⁻¹` and
the linear map `y ↦ μ^{1/2} S y` of determinant `μ^{n/2} det S`, `(det S)² = 1`). -/
theorem lemTprime_visc {μ a : ℝ} {Ω V : Set (E n)} {u : (E n) → ℝ} {b : E n}
    {M S : (E n) →L[ℝ] (E n)} (hμ0 : 0 < μ) (hdetM : M.det = 1)
    (hS : ∀ v w, ⟪S v, w⟫_ℝ = ⟪v, S w⟫_ℝ) (hSMS : S * M * S = 1) (hVo : IsOpen V)
    (hV : ∀ y ∈ V, Real.sqrt μ • S y ∈ Ω) :
    (∀ f : (E n) → ℝ, MongeAmpere.DetHessianGEFun Ω u f →
      MongeAmpere.DetHessianGEFun V (fun y => μ⁻¹ * (u (Real.sqrt μ • S y) - a -
        Real.sqrt μ * ⟪b, S y⟫_ℝ)) (fun y => f (Real.sqrt μ • S y))) ∧
    (∀ f : (E n) → ℝ, MongeAmpere.DetHessianLEFun Ω u f →
      MongeAmpere.DetHessianLEFun V (fun y => μ⁻¹ * (u (Real.sqrt μ • S y) - a -
        Real.sqrt μ * ⟪b, S y⟫_ℝ)) (fun y => f (Real.sqrt μ • S y))) := by
  obtain ⟨h1, h2, -⟩ := lemTprime_SMS hS hSMS
  set r := Real.sqrt μ with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hμ0
  have hrr : r * r = μ := Real.mul_self_sqrt hμ0.le
  have hu1 : (r • S) * (r⁻¹ • (M * S)) = 1 := by
    ext1 v
    simp only [mul_apply_eq_comp, smul_apply, map_smul, smul_smul, inv_mul_cancel₀ hr0.ne',
      one_smul, h1, one_apply_eq_self]
  have hu2 : (r⁻¹ • (M * S)) * (r • S) = 1 := by
    ext1 v
    simp only [mul_apply_eq_comp, smul_apply, map_smul, smul_smul, mul_inv_cancel₀ hr0.ne',
      one_smul, h2, one_apply_eq_self]
  set U : ((E n) →L[ℝ] (E n))ˣ := ⟨r • S, r⁻¹ • (M * S), hu1, hu2⟩ with hU
  set T : (E n) ≃L[ℝ] (E n) := ContinuousLinearEquiv.ofUnit U with hT
  have hTapp : ∀ y, T y = r • S y := fun y => rfl
  have hTcoe : (T : (E n) →L[ℝ] (E n)) = r • S := ContinuousLinearMap.ext fun y => rfl
  set A := T.symm with hA
  have hAsymm : ∀ X, A.symm (X - 0) = r • S X := fun X => by
    rw [hA, ContinuousLinearEquiv.symm_symm, sub_zero, hTapp]
  -- the determinant factor is `1`
  have hdetS : S.det * S.det = 1 := by
    have := congrArg ContinuousLinearMap.det hSMS
    rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_mul,
      ContinuousLinearMap.toLinearMap_mul, map_mul, map_mul,
      ContinuousLinearMap.toLinearMap_one, map_one] at this
    have hM' : LinearMap.det (M : (E n) →ₗ[ℝ] (E n)) = 1 := hdetM
    rw [hM'] at this
    simp only [ContinuousLinearMap.det]
    linarith
  have hfac : (μ⁻¹ : ℝ) ^ n * ((A : (E n) →L[ℝ] (E n)).det ^ 2)⁻¹ = 1 := by
    rw [hA, ContinuousLinearEquiv.det_coe_symm, hTcoe, det_smul_euclidean, inv_pow, inv_pow,
      inv_inv]
    have : (r ^ n * S.det) ^ 2 = μ ^ n := by
      rw [mul_pow, ← pow_mul, show n * 2 = 2 * n by ring, pow_mul, sq, hrr, sq, hdetS, mul_one]
    rw [this, inv_mul_cancel₀ (pow_pos hμ0 n).ne']
  set p : E n := -(μ⁻¹ * r) • S b with hp
  have hfun : (fun X => μ⁻¹ * u (A.symm (X - 0)) + (⟪p, X⟫_ℝ + -(μ⁻¹ * a))) =
      fun y => μ⁻¹ * (u (r • S y) - a - r * ⟪b, S y⟫_ℝ) := by
    funext X
    rw [hAsymm, hp, real_inner_smul_left, hS]
    ring
  have hfunf : ∀ f : (E n) → ℝ,
      (fun X => (μ⁻¹ : ℝ) ^ n * ((A : (E n) →L[ℝ] (E n)).det ^ 2)⁻¹ * f (A.symm (X - 0))) =
        fun y => f (r • S y) := fun f => by
    funext X; rw [hfac, one_mul, hAsymm]
  have hsub : V ⊆ (fun x => A x + 0) '' Ω := fun y hy =>
    ⟨r • S y, hV y hy, by
      change A (r • S y) + 0 = y
      rw [add_zero, ← hTapp, hA, ContinuousLinearEquiv.symm_apply_apply]⟩
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · have key := detHessianGEFun_affine_image hf A 0 p (-(μ⁻¹ * a)) (inv_pos.2 hμ0)
    rw [hfun, hfunf] at key
    exact detHessianGEFun_mono hVo hsub key
  · have key := detHessianLEFun_affine_image hf A 0 p (-(μ⁻¹ * a)) (inv_pos.2 hμ0)
    rw [hfun, hfunf] at key
    exact detHessianLEFun_mono hVo hsub key

/-- `|x|^{2+β} ≤ 13 μ^{1+β/2}` when `|x|² ≤ 16μ/3`, `0 < β ≤ 1` (the constant of Lemma T′:
`(16/3)^{1+β/2} ≤ (16/3)^{3/2} < 13`). -/
theorem lemTprime_rpow_le {x μ β : ℝ} (hx : 0 ≤ x) (hμ0 : 0 < μ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hxμ : x ^ 2 ≤ 16 / 3 * μ) : x ^ (2 + β) ≤ 13 * μ * μ ^ (β / 2) := by
  have h1 : x ^ (2 + β) = x ^ 2 * (x ^ 2) ^ (β / 2) := by
    rw [Real.rpow_add' hx (by linarith), Real.rpow_two, ← Real.rpow_natCast_mul hx]
    congr 2
    push_cast
    ring
  have h2 : (x ^ 2) ^ (β / 2) ≤ (16 / 3 * μ) ^ (β / 2) :=
    Real.rpow_le_rpow (sq_nonneg _) hxμ (by positivity)
  have h3 : (16 / 3 * μ) ^ (β / 2) = (16 / 3 : ℝ) ^ (β / 2) * μ ^ (β / 2) :=
    Real.mul_rpow (by norm_num) hμ0.le
  have h4 : (16 / 3 : ℝ) ^ (β / 2) ≤ (16 / 3 : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h5 : (16 / 3 : ℝ) ^ (1 / 2 : ℝ) ≤ 39 / 16 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]
    norm_num
  have hμβ : 0 ≤ μ ^ (β / 2) := Real.rpow_nonneg hμ0.le _
  rw [h1]
  calc x ^ 2 * (x ^ 2) ^ (β / 2) ≤ (16 / 3 * μ) * ((16 / 3 : ℝ) ^ (β / 2) * μ ^ (β / 2)) := by
        rw [← h3]
        exact mul_le_mul hxμ h2 (Real.rpow_nonneg (sq_nonneg _) _) (by positivity)
    _ ≤ (16 / 3 * μ) * (39 / 16 * μ ^ (β / 2)) := by
        gcongr
        exact h4.trans h5
    _ = 13 * μ * μ ^ (β / 2) := by ring

/-- **Lemma T′, the rescaling argument.** Let `(Ω, u) ∈ 𝒩(δ, ε)`, `a ∈ ℝ`, `b ∈ ℝⁿ`, `M` with
`det M = 1`, `‖M - I‖ ≤ 1/4`, and suppose (Lemma T (iii))
`|u(x) - a - b·x - x·Mx/2| ≤ 2ε + C_T δ |x|^{2+β}` for `|x| ≤ 1/2`. Let `0 < μ ≤ 1/36`,
`δ' = 2ε/μ + 13 C_T δ μ^{β/2} ≤ 1/4`, `S` symmetric with `S M S = I`,
`u'(y) = μ⁻¹[u(μ^{1/2} S y) - a - μ^{1/2} b·S y]` and `Ω' = {y ∈ B₂ : u'(y) < 1}`. Then
`(Ω', u') ∈ 𝒩(δ', ε)`, and `det D²u'` has on `Ω'` the viscosity bounds of `det D²u` at
`μ^{1/2} S y`. -/
theorem lemTprime_core {δ ε CT β μ a : ℝ} {Ω : Set (E n)} {u : (E n) → ℝ} {b : E n}
    {M S : (E n) →L[ℝ] (E n)} (h : IsNearParaboloid δ ε Ω u) (hCT : 0 ≤ CT) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hdetM : M.det = 1) (hM : ‖M - 1‖ ≤ 1 / 4)
    (hT : ∀ x : E n, ‖x‖ ≤ 1 / 2 →
      |u x - a - ⟪b, x⟫_ℝ - ⟪M x, x⟫_ℝ / 2| ≤ 2 * ε + CT * δ * ‖x‖ ^ (2 + β))
    (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 36) (hδ' : 2 * ε / μ + 13 * CT * δ * μ ^ (β / 2) ≤ 1 / 4)
    (hS : ∀ v w, ⟪S v, w⟫_ℝ = ⟪v, S w⟫_ℝ) (hSMS : S * M * S = 1) :
    IsNearParaboloid (2 * ε / μ + 13 * CT * δ * μ ^ (β / 2)) ε
        {y ∈ ball (0 : E n) 2 |
          μ⁻¹ * (u (Real.sqrt μ • S y) - a - Real.sqrt μ * ⟪b, S y⟫_ℝ) < 1}
        (fun y => μ⁻¹ * (u (Real.sqrt μ • S y) - a - Real.sqrt μ * ⟪b, S y⟫_ℝ)) ∧
      (∀ f : (E n) → ℝ, MongeAmpere.DetHessianGEFun Ω u f →
        MongeAmpere.DetHessianGEFun {y ∈ ball (0 : E n) 2 |
          μ⁻¹ * (u (Real.sqrt μ • S y) - a - Real.sqrt μ * ⟪b, S y⟫_ℝ) < 1}
          (fun y => μ⁻¹ * (u (Real.sqrt μ • S y) - a - Real.sqrt μ * ⟪b, S y⟫_ℝ))
          (fun y => f (Real.sqrt μ • S y))) ∧
      (∀ f : (E n) → ℝ, MongeAmpere.DetHessianLEFun Ω u f →
        MongeAmpere.DetHessianLEFun {y ∈ ball (0 : E n) 2 |
          μ⁻¹ * (u (Real.sqrt μ • S y) - a - Real.sqrt μ * ⟪b, S y⟫_ℝ) < 1}
          (fun y => μ⁻¹ * (u (Real.sqrt μ • S y) - a - Real.sqrt μ * ⟪b, S y⟫_ℝ))
          (fun y => f (Real.sqrt μ • S y))) ∧
      ∀ y : E n, ‖y‖ ≤ 2 → ‖Real.sqrt μ • S y‖ ≤ 1 / 2 := by
  set r := Real.sqrt μ with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hμ0
  have hrr : r * r = μ := Real.mul_self_sqrt hμ0.le
  set u' : (E n) → ℝ := fun y => μ⁻¹ * (u (r • S y) - a - r * ⟪b, S y⟫_ℝ) with hu'
  set Ω' : Set (E n) := {y ∈ ball (0 : E n) 2 | u' y < 1} with hΩ'
  set δ' := 2 * ε / μ + 13 * CT * δ * μ ^ (β / 2) with hδ'def
  obtain ⟨-, -, ⟨hΩo, hΩc, hB1, hBn⟩, -, -⟩ := isNearParaboloid_domain_inclusions h
  obtain ⟨hn, hδ, hδ4, hε, hε2, -, -, -, -, hc, hcv, -, hGE, hLE, -⟩ := h
  obtain ⟨-, -, hMS⟩ := lemTprime_SMS hS hSMS
  -- `|S y|² ≤ 4/3 |y|²`
  have hSn : ∀ y, ‖S y‖ ^ 2 ≤ 4 / 3 * ‖y‖ ^ 2 := by
    intro y
    have h1 : 3 / 4 * ‖S y‖ ^ 2 ≤ ⟪M (S y), S y⟫_ℝ := by
      have he : ⟪M (S y), S y⟫_ℝ = ‖S y‖ ^ 2 + ⟪(M - 1) (S y), S y⟫_ℝ := by
        rw [sub_apply, inner_sub_left, one_apply_eq_self, real_inner_self_eq_norm_sq]; ring
      have hb : |⟪(M - 1) (S y), S y⟫_ℝ| ≤ 1 / 4 * ‖S y‖ ^ 2 := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        calc ‖(M - 1) (S y)‖ * ‖S y‖ ≤ ‖M - 1‖ * ‖S y‖ * ‖S y‖ := by
              gcongr; exact le_opNorm _ _
          _ ≤ 1 / 4 * ‖S y‖ * ‖S y‖ := by gcongr
          _ = 1 / 4 * ‖S y‖ ^ 2 := by ring
      rw [he]; linarith [(abs_le.1 hb).1]
    rw [hMS] at h1
    linarith
  -- the image of `B̄₂` lies in `B̄_{1/2}`
  have hx2 : ∀ y : E n, ‖y‖ ≤ 2 → ‖r • S y‖ ^ 2 ≤ 16 / 3 * μ := by
    intro y hy
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, mul_pow, sq r, hrr]
    have := hSn y
    have : ‖y‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg y]
    nlinarith
  have hx12 : ∀ y : E n, ‖y‖ ≤ 2 → ‖r • S y‖ ≤ 1 / 2 := by
    intro y hy
    have := hx2 y hy
    nlinarith [norm_nonneg (r • S y)]
  have hxΩ : ∀ y : E n, ‖y‖ ≤ 2 → r • S y ∈ Ω := fun y hy =>
    hB1 (mem_ball_zero_iff.2 (by linarith [hx12 y hy]))
  -- the main estimate `|u' - P| ≤ δ'` on `B̄₂`
  have hmain : ∀ y : E n, ‖y‖ ≤ 2 → |u' y - ‖y‖ ^ 2 / 2| ≤ δ' := by
    intro y hy
    set x := r • S y with hx
    have hTx := hT x (hx12 y hy)
    have hbx : ⟪b, x⟫_ℝ = r * ⟪b, S y⟫_ℝ := by rw [hx, real_inner_smul_right]
    have hMx : ⟪M x, x⟫_ℝ = μ * ‖y‖ ^ 2 := by
      rw [hx, map_smul, real_inner_smul_left, real_inner_smul_right, hMS, ← hrr]; ring
    have heq : u' y - ‖y‖ ^ 2 / 2 = μ⁻¹ * (u x - a - ⟪b, x⟫_ℝ - ⟪M x, x⟫_ℝ / 2) := by
      rw [hbx, hMx, hu']
      field_simp
      ring
    have hpow := lemTprime_rpow_le (norm_nonneg x) hμ0 hβ0 hβ1 (hx2 y hy)
    rw [heq, abs_mul, abs_of_pos (inv_pos.2 hμ0)]
    calc μ⁻¹ * |u x - a - ⟪b, x⟫_ℝ - ⟪M x, x⟫_ℝ / 2|
        ≤ μ⁻¹ * (2 * ε + CT * δ * (13 * μ * μ ^ (β / 2))) := by
          gcongr
          exact hTx.trans (by gcongr)
      _ = δ' := by rw [hδ'def]; field_simp
  -- continuity of `u'` on `B̄₂`
  have hTc : Continuous fun y : E n => r • S y := by fun_prop
  have huc : ContinuousOn u' (closedBall 0 2) := by
    have h1 : ContinuousOn (fun y => u (r • S y)) (closedBall 0 2) :=
      (hc.mono subset_closure).comp hTc.continuousOn fun y hy =>
        hxΩ y (mem_closedBall_zero_iff.1 hy)
    exact continuousOn_const.mul ((h1.sub continuousOn_const).sub
      (continuousOn_const.mul (by fun_prop)))
  -- convexity of `u'` on `B₂`
  have hcv' : ConvexOn ℝ (ball (0 : E n) 2) u' := by
    refine ⟨convex_ball 0 2, fun y hy z hz s t hs ht hst => ?_⟩
    have hy' := hxΩ y (le_of_lt (mem_ball_zero_iff.1 hy))
    have hz' := hxΩ z (le_of_lt (mem_ball_zero_iff.1 hz))
    have key := hcv.2 hy' hz' hs ht hst
    have hlin : r • S (s • y + t • z) = s • (r • S y) + t • (r • S z) := by
      simp only [map_add, map_smul]; module
    simp only [hu', smul_eq_mul]
    rw [hlin, map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
      real_inner_smul_right]
    have hμi : 0 < μ⁻¹ := inv_pos.2 hμ0
    have ha : a = s * a + t * a := by rw [← add_mul, hst, one_mul]
    simp only [smul_eq_mul] at key
    nlinarith [mul_le_mul_of_nonneg_left key hμi.le]
  have hΩ'o : IsOpen Ω' :=
    (huc.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball isOpen_Iio
  have hΩ'cl : closure Ω' ⊆ closedBall 0 2 :=
    (closure_mono (sep_subset _ _)).trans closure_ball_subset_closedBall
  have hδ'0 : 0 < δ' := by
    have : 0 ≤ 13 * CT * δ * μ ^ (β / 2) := by
      have := Real.rpow_nonneg hμ0.le (β / 2); positivity
    have : 0 < 2 * ε / μ := by positivity
    linarith
  have hvisc := lemTprime_visc (u := u) (a := a) (b := b) hμ0 hdetM hS hSMS hΩ'o
    (fun y hy => hxΩ y (le_of_lt (mem_ball_zero_iff.1 hy.1)))
  refine ⟨⟨hn, hδ'0, hδ', hε, hε2, hΩ'o, hcv'.convex_lt 1, isBounded_ball.subset (sep_subset _ _),
    ⟨mem_ball_self two_pos, ?_⟩, huc.mono hΩ'cl, hcv'.subset (sep_subset _ _) (hcv'.convex_lt 1),
    ?_, ?_, ?_, fun y hy => hmain y (mem_closedBall_zero_iff.1 (hΩ'cl hy))⟩, hvisc.1, hvisc.2, hx12⟩
  · have := (abs_le.1 (hmain 0 (by simp))).2
    simp only [norm_zero] at this
    change u' 0 < 1
    linarith
  · intro z hz
    have hzcl : z ∈ closure Ω' := frontier_subset_closure hz
    have hzB := hΩ'cl hzcl
    have hzn : ‖z‖ ≤ 2 := mem_closedBall_zero_iff.1 hzB
    -- `u' ≤ 1` on `closure Ω'`
    have hle : u' z ≤ 1 := by
      have hcl : IsClosed {y ∈ closedBall (0 : E n) 2 | u' y ≤ 1} :=
        huc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic
      have hsub : Ω' ⊆ {y ∈ closedBall (0 : E n) 2 | u' y ≤ 1} := fun y hy =>
        ⟨ball_subset_closedBall hy.1, hy.2.le⟩
      exact (closure_minimal hsub hcl hzcl).2
    have hzlt : ‖z‖ < 2 := by
      rcases hzn.lt_or_eq with h2 | h2
      · exact h2
      · have := (abs_le.1 (hmain z hzn)).1
        rw [h2] at this
        linarith
    rcases hle.lt_or_eq with h1 | h1
    · exfalso
      have hzΩ' : z ∈ Ω' := ⟨mem_ball_zero_iff.2 hzlt, h1⟩
      have := hz.2
      rw [hΩ'o.interior_eq] at this
      exact this hzΩ'
    · exact h1
  · intro x₀ hx₀ φ hφ hmax
    exact hvisc.1 (fun _ => 1 - ε) hGE x₀ hx₀ φ hφ hmax
  · intro x₀ hx₀ φ hφ hcvφ hmin
    exact hvisc.2 (fun _ => 1 + ε) hLE x₀ hx₀ φ hφ hcvφ hmin

/-- **Lemma T′** (`w2p:lem:Tprime`). In the situation of Lemma T (`exists_quadratic_approximation`:
constants `δ_T`, `C_T`,
`(Ω, u) ∈ 𝒩(δ, ε)` with `δ ≤ δ_T`, `w = w_Ω`, `a = W(0)`, `b = ∇W(0)`, `M = D²W(0)`,
`W = 1 + w`), let `0 < μ ≤ 1/36` and `δ' = 2ε/μ + 13 C_T δ μ^{β/2} ≤ 1/4`, and let
`S = M^{-1/2}` (a symmetric positive `S` with `S M S = I`). Put
`u'(y) = μ⁻¹[u(μ^{1/2} S y) - a - μ^{1/2} b·S y]` and `Ω' = {y ∈ B₂ : u'(y) < 1}`. Then
`(Ω', u') ∈ 𝒩(δ', ε)`, and `det D²u'` has, in the viscosity sense, the same bounds on `Ω'` as
`det D²u` on `μ^{1/2} S Ω'` (for every `f`, (S1)/(S2) with `f` for `u` on `Ω` give (S1)/(S2)
with `f(μ^{1/2} S ·)` for `u'` on `Ω'`); moreover `|μ^{1/2} S y| ≤ 1/2` for `|y| ≤ 2`.
The conclusions of Lemma T are restated so that the
constants are shared. `hF7`, …, `hF9` are the public statements of (F7), (F8a), (F8b), (F8c), (F9),
verbatim. Graph dependencies: `w2p:lem:T`, `w2p:lem:A.b`, `w2p:def:N`. -/
theorem rescaled_isNearParaboloid
    (hF7 : ∀ {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))},
      MongeAmpere.IsSmoothUniformlyConvexDomain U → ∀ {Λ : ℝ}, 0 < Λ →
      ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ ∞ g →
      ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w (closure U) ∧
        ConvexOn ℝ (closure U) w ∧ (∀ x ∈ U, (fderiv ℝ (gradient w) x).det = Λ) ∧
        (∀ x ∈ frontier U, w x = g x) ∧
        ∀ w' : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w' (closure U) →
          ConvexOn ℝ (closure U) w' → (∀ x ∈ U, (fderiv ℝ (gradient w') x).det = Λ) →
          (∀ x ∈ frontier U, w' x = g x) → EqOn w' w (closure U))
    (hF8a : ∀ {n : ℕ} [NeZero n] {M : ℝ}, 1 ≤ M →
      ∃ C : ℝ, ∀ (U : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n) → ℝ),
        MongeAmpere.IsSmoothUniformlyConvexDomain U → ContDiffOn ℝ 4 v (closure U) →
        ConvexOn ℝ (closure U) v → (∀ x ∈ U, (fderiv ℝ (gradient v) x).det = 1) →
        (∀ x ∈ frontier U, v x = 0) → (∀ x ∈ U, |v x| + ‖gradient v x‖ ≤ M) →
        ∀ x ∈ U, |v x| * ‖fderiv ℝ (gradient v) x‖ ≤ C)
    (hF8b : ∀ {n : ℕ} [NeZero n] {lam Lam : ℝ}, 0 < lam → lam ≤ Lam →
      ∃ αbar C : ℝ, 0 < αbar ∧ αbar < 1 ∧
        ∀ (F : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → ℝ)
          (v : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ),
          ConcaveOn ℝ {A | IsSelfAdjoint A} F →
          (∀ A P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n), IsSelfAdjoint A →
            P.IsPositive → lam * ‖P‖ ≤ F (A + P) - F A ∧ F (A + P) - F A ≤ Lam * ‖P‖) →
          ContDiffOn ℝ 4 v (Metric.ball 0 1) →
          (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
            F (fderiv ℝ (gradient v) x) = 0) →
          (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, |v x| ≤ M) →
          ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
            ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
              ‖fderiv ℝ (gradient v) x - fderiv ℝ (gradient v) y‖ ≤
                C * (M + |F 0|) * dist x y ^ αbar)
    (hF8c : ∀ {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}, IsOpen U →
      U.Nonempty → Convex ℝ U → Bornology.IsBounded U →
      ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn w (closure U) ∧ ConvexOn ℝ U w ∧
        MongeAmpere.IsAlexandrovMeasure U w (volume.restrict U) ∧
          (∀ x ∈ frontier U, w x = 0) ∧
        ∀ w' : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn w' (closure U) → ConvexOn ℝ U w' →
          MongeAmpere.IsAlexandrovMeasure U w' (volume.restrict U) →
            (∀ x ∈ frontier U, w' x = 0) → EqOn w' w (closure U))
    (hF9 : ∀ {n : ℕ} [NeZero n] {β θ : ℝ}, 0 < β → β < 1 → 0 < θ →
      ∃ C : ℝ, ∀ (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
        (g : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ),
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4), (a x).IsSymm) →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
          ∀ ξ : EuclideanSpace ℝ (Fin n),
            θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j ∧
              ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ θ⁻¹ * ‖ξ‖ ^ 2) →
        (∀ i j, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
          ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
            ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
              |a x i j| + |a y i j - a z i j| / dist y z ^ β ≤ θ⁻¹) →
        (∀ r : ℝ, r < 3 / 4 → ∃ C' : ℝ, MongeAmpere.HasC2AlphaBound (Metric.ball 0 r) g β C') →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
          ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) = 0) →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4), |g x| ≤ M) →
        MongeAmpere.HasC2AlphaBound (Metric.ball 0 (1 / 2)) g β (C * M))
    (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ δT CT : ℝ, 0 < δT ∧ δT ≤ 1 / 64 ∧ 1 ≤ CT ∧ CT * δT ≤ 1 / 4 ∧
      ∀ (δ ε : ℝ) (Ω : Set (E n)) (u : (E n) → ℝ), IsNearParaboloid δ ε Ω u → δ ≤ δT →
      ∀ w : (E n) → ℝ, IsModelSolution Ω w →
        ((∀ x ∈ Ω, |u x - (1 + w x)| ≤ 2 * ε ∧ |1 + w x - ‖x‖ ^ 2 / 2| ≤ δ) ∧
          (fderiv ℝ (gradient fun x => 1 + w x) 0).det = 1 ∧ |1 + w 0| ≤ δ ∧
          ‖gradient (fun x => 1 + w x) 0‖ ≤ CT * δ ∧
          ‖fderiv ℝ (gradient fun x => 1 + w x) 0 - 1‖ ≤ CT * δ ∧
          ∀ x : E n, ‖x‖ ≤ 1 / 2 →
            |u x - (1 + w 0) - ⟪gradient (fun x => 1 + w x) 0, x⟫_ℝ -
                ⟪fderiv ℝ (gradient fun x => 1 + w x) 0 x, x⟫_ℝ / 2| ≤
              2 * ε + CT * δ * ‖x‖ ^ (2 + (1 + α) / 2)) ∧
        ∀ μ : ℝ, 0 < μ → μ ≤ 1 / 36 →
        2 * ε / μ + 13 * CT * δ * μ ^ ((1 + α) / 2 / 2) ≤ 1 / 4 →
        ∀ S : (E n) →L[ℝ] (E n), (∀ v v', ⟪S v, v'⟫_ℝ = ⟪v, S v'⟫_ℝ) → (∀ v, 0 ≤ ⟪S v, v⟫_ℝ) →
          S * fderiv ℝ (gradient fun x => 1 + w x) 0 * S = 1 →
          IsNearParaboloid (2 * ε / μ + 13 * CT * δ * μ ^ ((1 + α) / 2 / 2)) ε
              {y ∈ ball (0 : E n) 2 | μ⁻¹ * (u (Real.sqrt μ • S y) - (1 + w 0) -
                Real.sqrt μ * ⟪gradient (fun x => 1 + w x) 0, S y⟫_ℝ) < 1}
              (fun y => μ⁻¹ * (u (Real.sqrt μ • S y) - (1 + w 0) -
                Real.sqrt μ * ⟪gradient (fun x => 1 + w x) 0, S y⟫_ℝ)) ∧
            (∀ f : (E n) → ℝ, MongeAmpere.DetHessianGEFun Ω u f →
              MongeAmpere.DetHessianGEFun {y ∈ ball (0 : E n) 2 | μ⁻¹ * (u (Real.sqrt μ • S y) -
                  (1 + w 0) - Real.sqrt μ * ⟪gradient (fun x => 1 + w x) 0, S y⟫_ℝ) < 1}
                (fun y => μ⁻¹ * (u (Real.sqrt μ • S y) - (1 + w 0) -
                  Real.sqrt μ * ⟪gradient (fun x => 1 + w x) 0, S y⟫_ℝ))
                (fun y => f (Real.sqrt μ • S y))) ∧
            (∀ f : (E n) → ℝ, MongeAmpere.DetHessianLEFun Ω u f →
              MongeAmpere.DetHessianLEFun {y ∈ ball (0 : E n) 2 | μ⁻¹ * (u (Real.sqrt μ • S y) -
                  (1 + w 0) - Real.sqrt μ * ⟪gradient (fun x => 1 + w x) 0, S y⟫_ℝ) < 1}
                (fun y => μ⁻¹ * (u (Real.sqrt μ • S y) - (1 + w 0) -
                  Real.sqrt μ * ⟪gradient (fun x => 1 + w x) 0, S y⟫_ℝ))
                (fun y => f (Real.sqrt μ • S y))) ∧
            ∀ y : E n, ‖y‖ ≤ 2 → ‖Real.sqrt μ • S y‖ ≤ 1 / 2 := by
  obtain ⟨δT, CT, hδT0, hδT, hCT1, hCTδT, hT⟩ :=
      exists_quadratic_approximation hF7 hF8a hF8b hF8c hF9 hn hα0 hα1
  refine ⟨δT, CT, hδT0, hδT, hCT1, hCTδT, fun δ ε Ω u h hδ w hw => ?_⟩
  have hTw := hT δ ε Ω u h hδ w hw
  refine ⟨hTw, fun μ hμ0 hμ hδ' S hS _ hSMS => ?_⟩
  obtain ⟨-, hdet, -, -, hM, hiii⟩ := hTw
  have hM' : ‖fderiv ℝ (gradient fun x => 1 + w x) 0 - 1‖ ≤ 1 / 4 :=
    hM.trans ((mul_le_mul_of_nonneg_left hδ (by linarith)).trans hCTδT)
  exact lemTprime_core h (by linarith) (by positivity) (by linarith) hdet hM' hiii hμ0 hμ hδ' hS
    hSMS

end MongeAmpere

end
