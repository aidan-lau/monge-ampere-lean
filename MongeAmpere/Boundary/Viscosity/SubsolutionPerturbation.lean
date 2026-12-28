/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Viscosity.Basic
public import MongeAmpere.Convex.SupportingPlane
public import MongeAmpere.Basic.DetPositive
public import MongeAmpere.Viscosity.VariableDensity
public import MongeAmpere.Viscosity.ClassicalSolution
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Perturbations of viscosity subsolutions of `det D²u ≥ a`

Two operations on viscosity subsolutions (`MongeAmpere.DetHessianGE`) of convex functions used
in the proof of Savin's comparison principle (Prop. 2.2,
`Boundary/Viscosity/DiscontinuousComparison.lean`):

* `detHessianGE_add_quadratic`: adding `k/2 ‖x - x₁‖² + c` (`k ≥ 0`) to a convex viscosity
  subsolution of `det D²u ≥ a` gives a subsolution of `det D²u ≥ a + kⁿ`. This is the strict
  perturbation `ε(|x|² - R²)` of the standard comparison principle. It rests on the
  determinant inequality `det(A + kI) ≥ det A + kⁿ` for positive semidefinite symmetric `A`
  (`det_add_pow_le_det_add_smul_id`, by the spectral theorem) and on the fact that a `C²`
  function touching a convex function from above has positive semidefinite Hessian
  (`hessian_inner_nonneg_of_isLocalMaxOn`).
* `detHessianGE_dilate`: Savin's dilation `x ↦ (1-ε)⁻¹ u(ε x₀ + (1-ε) x) - δ` (p. 3–4) of a
  subsolution of `det D²u ≥ a` on the open convex `Ω ∋ x₀` is a subsolution of
  `det D²u ≥ a (1-ε)ⁿ` on `Ω` (Lemma A of the `MongeAmpere` library,
  `MongeAmpere.DetHessianGE.affine_image`).
-/

public section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryViscosity

variable {n : ℕ}

/-! ### `det (A + k I) ≥ det A + kⁿ` -/

/-- For a positive semidefinite real matrix `M` and `t ≥ 0`, `det M + tⁿ ≤ det (M + t • 1)`. -/
theorem _root_.Matrix.PosSemidef.det_add_pow_le_det_add_smul_one [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    M.det + t ^ n ≤ (M + t • (1 : Matrix (Fin n) (Fin n) ℝ)).det := by
  have hH := hM.isHermitian
  set ev := hH.eigenvalues with hev
  set D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (RCLike.ofReal ∘ ev) with hD
  set U := hH.eigenvectorUnitary with hU
  have hspec : M = Unitary.conjStarAlgAut ℝ _ U D := hH.spectral_theorem
  have hconj : ∀ X : Matrix (Fin n) (Fin n) ℝ, (Unitary.conjStarAlgAut ℝ _ U X).det = X.det := by
    intro X
    rw [Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul,
      mul_comm (Matrix.det (U : Matrix (Fin n) (Fin n) ℝ)), mul_assoc, ← Matrix.det_mul,
      Unitary.mul_star_self_of_mem U.property, Matrix.det_one, mul_one]
  have h1 : M + t • (1 : Matrix (Fin n) (Fin n) ℝ) = Unitary.conjStarAlgAut ℝ _ U (D + t • 1) := by
    rw [map_add, map_smul, map_one, ← hspec]
  have hdiag : D + t • (1 : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal fun i => ev i + t := by
    rw [hD, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add]
    congr 1
    funext i
    simp
  have hdetM : M.det = ∏ i, ev i := by
    rw [hH.det_eq_prod_eigenvalues]
    simp [hev]
  rw [h1, hconj, hdiag, Matrix.det_diagonal, hdetM]
  have hconst : t ^ n = ∏ _i : Fin n, t := by simp
  rw [hconst]
  have h0 : (⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
  exact Finset.prod_add_prod_le h0 le_rfl
    (fun j _ _ => le_add_of_nonneg_right ht) (fun j _ _ => le_add_of_nonneg_left
      (hM.eigenvalues_nonneg j)) (fun j _ => hM.eigenvalues_nonneg j) (fun _ _ => ht)

/-- Operator form: for a symmetric endomorphism `A` of `ℝⁿ` with `⟪A v, v⟫ ≥ 0` and `t ≥ 0`,
`det A + tⁿ ≤ det (A + t • id)`. -/
theorem det_add_pow_le_det_add_smul_id [NeZero n]
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hsymm : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) (hpsd : ∀ v, 0 ≤ ⟪A v, v⟫) {t : ℝ} (ht : 0 ≤ t) :
    A.det + t ^ n ≤ (A + t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).det := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hA : A.IsPositive := MongeAmpere.isPositive_of_inner
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 hsymm) hpsd
  have h1 := (LinearMap.posSemidef_toMatrix_iff b).2 hA
  have key := h1.det_add_pow_le_det_add_smul_one ht
  rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis,
    ← LinearMap.det_toMatrix b.toBasis]
  convert key using 2
  rw [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add,
    map_smul, ContinuousLinearMap.coe_id, LinearMap.toMatrix_id]

/-! ### Second-order condition for a test function touching a convex function from above -/

/-- If `u` is convex on the open set `U` and the `C²` function `ψ` touches `u` from above at
`x₀ ∈ U` (`u - ψ` has a local maximum on `U` at `x₀`), then `D²ψ(x₀)` is positive
semidefinite. -/
theorem hessian_inner_nonneg_of_isLocalMaxOn {U : Set (EuclideanSpace ℝ (Fin n))}
    {u ψ : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} (hU : IsOpen U)
    (hu : ConvexOn ℝ U u) (hx₀ : x₀ ∈ U) (hψ : ContDiffAt ℝ 2 ψ x₀)
    (hmax : IsLocalMaxOn (u - ψ) U x₀) (v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪MongeAmpere.hessian ψ x₀ v, v⟫ := by
  obtain ⟨p, hp⟩ := MongeAmpere.exists_isSupportingAt hU hu hx₀
  set ℓ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ⟪p, x⟫ + 0 with hℓ
  have hℓc : ContDiff ℝ 2 ℓ := by
    have := MongeAmpere.contDiff_quadratic (n := n) (m := 2) 0 0 p 0
    simpa [hℓ] using this
  have hmin : IsLocalMin (ψ - ℓ) x₀ := by
    have hmax' : ∀ᶠ y in 𝓝 x₀, (u - ψ) y ≤ (u - ψ) x₀ := by
      have := hmax
      rwa [IsLocalMaxOn, IsMaxFilter, nhdsWithin_eq_nhds.2 (hU.mem_nhds hx₀)] at this
    filter_upwards [hmax', hU.mem_nhds hx₀] with y hy hyU
    have hs := hp y hyU
    simp only [Pi.sub_apply, hℓ, add_zero] at hy ⊢
    rw [inner_sub_right] at hs
    linarith
  have key := MongeAmpere.inner_hessian_nonneg_of_isLocalMin
    (hψ.sub hℓc.contDiffAt) hmin v
  change 0 ≤ ⟪MongeAmpere.hessian (ψ - ℓ) x₀ v, v⟫ at key
  rwa [MongeAmpere.hessian_sub hψ hℓc.contDiffAt, MongeAmpere.hessian_affine,
    sub_zero] at key

/-! ### Strict perturbation by a quadratic -/

/-- **Strict perturbation.** If `u` is convex on the open set `U` and `det D²u ≥ a` in `U` in the
viscosity sense, then for `k ≥ 0`, `x ↦ u x + (k/2 ‖x - x₁‖² + c)` satisfies
`det D² ≥ a + kⁿ` in `U`. -/
theorem detHessianGE_add_quadratic [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {a k : ℝ} (hU : IsOpen U) (hu : ConvexOn ℝ U u)
    (hGE : MongeAmpere.DetHessianGE U u a) (hk : 0 ≤ k) (x₁ : EuclideanSpace ℝ (Fin n))
    (c : ℝ) :
    MongeAmpere.DetHessianGE U (fun x => u x + (k / 2 * ‖x - x₁‖ ^ 2 + c)) (a + k ^ n) := by
  intro x₀ hx₀ φ hφ hmax
  set q : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => k / 2 * ‖x - x₁‖ ^ 2 + ⟪(0 : EuclideanSpace ℝ (Fin n)), x⟫ + c with hq
  have hqc : ContDiff ℝ 2 q := MongeAmpere.contDiff_quadratic k c 0 x₁
  have hψ : ContDiffAt ℝ 2 (φ - q) x₀ := hφ.sub hqc.contDiffAt
  have hfun : u - (φ - q) = (fun x => u x + (k / 2 * ‖x - x₁‖ ^ 2 + c)) - φ := by
    funext y
    simp only [Pi.sub_apply, hq, inner_zero_left, add_zero]
    ring
  have hmax' : IsLocalMaxOn (u - (φ - q)) U x₀ := by rw [hfun]; exact hmax
  have key := hGE x₀ hx₀ (φ - q) hψ hmax'
  have hH : MongeAmpere.hessian φ x₀ = MongeAmpere.hessian (φ - q) x₀ +
      k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [MongeAmpere.hessian_sub hφ hqc.contDiffAt, hq,
      MongeAmpere.hessian_quadratic]
    abel
  have hpsd := hessian_inner_nonneg_of_isLocalMaxOn hU hu hx₀ hψ hmax'
  have hdet := det_add_pow_le_det_add_smul_id (MongeAmpere.hessian_inner_symm hψ) hpsd hk
  change a + k ^ n ≤ (MongeAmpere.hessian φ x₀).det
  rw [hH]
  change a ≤ (MongeAmpere.hessian (φ - q) x₀).det at key
  linarith

/-! ### Savin's dilation -/

/-- The scalar equivalence `x ↦ R⁻¹ • x` with inverse `x ↦ R • x`. -/
private theorem exists_scaleEquiv {R : ℝ} (hR : R ≠ 0) :
    ∃ A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n), (∀ x, A x = R⁻¹ • x) ∧
      (∀ x, A.symm x = R • x) ∧
      (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det = (R⁻¹) ^ n := by
  refine ⟨ContinuousLinearEquiv.ofContinuousLinearMap
      (R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
      (R • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
      (ContinuousLinearMap.ext fun x => by simp [smul_smul, hR])
      (ContinuousLinearMap.ext fun x => by simp [smul_smul, hR]), fun x => rfl, fun x => rfl, ?_⟩
  change (R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).det = _
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
    finrank_euclideanSpace_fin]
  simp

/-- **Savin's dilation** (p. 3–4). If `det D²u ≥ a` in the open convex set `Ω` in the viscosity
sense, `x₀ ∈ Ω`, `0 < ε < 1` and `δ ∈ ℝ`, then `x ↦ (1-ε)⁻¹ u(ε x₀ + (1-ε) x) - δ` satisfies
`det D² ≥ a (1-ε)ⁿ` in `Ω`. -/
theorem detHessianGE_dilate {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {a : ℝ} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hGE : MongeAmpere.DetHessianGE Ω u a) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (δ : ℝ) :
    MongeAmpere.DetHessianGE Ω (fun x => (1 - ε)⁻¹ * u (ε • x₀ + (1 - ε) • x) - δ)
      (a * (1 - ε) ^ n) := by
  have h1ε : (1 - ε) ≠ 0 := by linarith
  have h1εp : 0 < 1 - ε := by linarith
  obtain ⟨A, hA, hAs, hdet⟩ := exists_scaleEquiv (n := n) h1ε
  set b : EuclideanSpace ℝ (Fin n) := -((1 - ε)⁻¹ * ε) • x₀ with hb
  have key := hGE.affine_image A b 0 (-δ) (inv_pos.2 h1εp)
  have hsymm : ∀ X, A.symm (X - b) = ε • x₀ + (1 - ε) • X := by
    intro X
    have hc : (1 - ε) * -((1 - ε)⁻¹ * ε) = -ε := by field_simp
    rw [hAs, hb, smul_sub, smul_smul, hc, neg_smul, sub_neg_eq_add, add_comm]
  have hconst : a * (1 - ε)⁻¹ ^ n /
      (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det ^ 2 = a * (1 - ε) ^ n := by
    rw [hdet, inv_pow, inv_pow, ← pow_mul]
    field_simp
    ring
  rw [hconst] at key
  have hsub : Ω ⊆ (fun x => A x + b) '' Ω := by
    intro X hX
    refine ⟨ε • x₀ + (1 - ε) • X, hΩc hx₀ hX hε.le h1εp.le (by ring), ?_⟩
    rw [← hsymm X]
    change A (A.symm (X - b)) + b = X
    rw [ContinuousLinearEquiv.apply_symm_apply, sub_add_cancel]
  have key' := key.mono hΩo hsub
  refine key'.congr fun X _ => ?_
  simp only [hsymm, inner_zero_left, zero_add]
  ring

/-- Convexity of Savin's dilation on `Ω`. -/
theorem convexOn_dilate {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩc : Convex ℝ Ω) (hu : ConvexOn ℝ Ω u) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (δ : ℝ) :
    ConvexOn ℝ Ω (fun x => (1 - ε)⁻¹ * u (ε • x₀ + (1 - ε) • x) - δ) := by
  have h1εp : 0 < 1 - ε := by linarith
  refine ⟨hΩc, fun x hx y hy α β hα hβ hαβ => ?_⟩
  have hxm : ε • x₀ + (1 - ε) • x ∈ Ω := hΩc hx₀ hx hε.le h1εp.le (by ring)
  have hym : ε • x₀ + (1 - ε) • y ∈ Ω := hΩc hx₀ hy hε.le h1εp.le (by ring)
  have hcomb : ε • x₀ + (1 - ε) • (α • x + β • y) =
      α • (ε • x₀ + (1 - ε) • x) + β • (ε • x₀ + (1 - ε) • y) := by
    have hα' : α = 1 - β := by linarith
    subst hα'
    module
  have h1 := hu.2 hxm hym hα hβ hαβ
  rw [← hcomb] at h1
  simp only [smul_eq_mul] at h1 ⊢
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.2 h1εp).le
  have hα' : α = 1 - β := by linarith
  subst hα'
  nlinarith

end MongeAmpere.BoundaryViscosity

end
