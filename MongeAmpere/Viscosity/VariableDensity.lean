/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorW2p.DetHessianGEFun
public import MongeAmpere.Statements.InteriorW2p.DetHessianLEFun
public import MongeAmpere.Basic.Hessian
public import MongeAmpere.Viscosity.Basic
import MongeAmpere.Viscosity.Stability
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Instances.Matrix

/-!
# Lemma A (b), (c): affine invariance, classical solutions are viscosity solutions

Parts (b) (`w2p:lem:A.b`) and (c) (`w2p:lem:A.c`) of Lemma A (`w2p:lem:A`), for the public
predicates `MongeAmpere.DetHessianGEFun` (S1) and `MongeAmpere.DetHessianLEFun` (S2). Part (d) is
`MongeAmpere.detHessianGE_of_detHessianGEFun` and its `LE` analogue
(`Viscosity/ConstantBounds.lean`).

The proof of (c) needs two facts the source uses silently: the second-order condition at a local
maximum of `u - φ` (`D²φ(x₀) ≥ D²u(x₀)`, `inner_hessian_le_of_isLocalMax`) and the monotonicity
of the determinant on positive semidefinite symmetric matrices (`det B ≤ det A` for
`0 ≤ B ≤ A`, `Matrix.det_le_det_of_posSemidef_of_sub` and its operator form
`det_le_det_of_inner_le`).

## Main results

* `detHessianGEFun_affine_image`, `detHessianLEFun_affine_image`: Lemma A (b).
* `detHessianGEFun_of_contDiffOn`, `detHessianLEFun_of_contDiffOn`: Lemma A (c).
-/

public section

namespace MongeAmpere

open Set Filter Topology Matrix
open scoped InnerProductSpace RealInnerProductSpace

variable {n : ℕ}

/-! ### Monotonicity of the determinant -/

open scoped MatrixOrder in
/-- `det (1 + N) ≥ 1` for a positive semidefinite real matrix `N`. -/
theorem one_le_det_one_add_of_posSemidef {m : Type*} [Fintype m] [DecidableEq m]
    {N : Matrix m m ℝ} (hN : N.PosSemidef) : 1 ≤ (1 + N).det := by
  have hspec := hN.1.spectral_theorem
  set U := hN.1.eigenvectorUnitary
  set D : Matrix m m ℝ := diagonal (RCLike.ofReal ∘ hN.1.eigenvalues)
  have h1 : 1 + N = (U : Matrix m m ℝ) * (1 + D) * (star U : Matrix m m ℝ) := by
    conv_lhs => rw [hspec]
    rw [Unitary.conjStarAlgAut_apply, mul_add, add_mul, mul_one, Unitary.mul_star_self_of_mem U.2]
  have hUU : (U : Matrix m m ℝ).det * (star U : Matrix m m ℝ).det = 1 := by
    rw [← det_mul, Unitary.mul_star_self_of_mem U.2, det_one]
  rw [h1, det_mul, det_mul, mul_right_comm, hUU, one_mul]
  rw [show (1 : Matrix m m ℝ) + D = diagonal (fun i => 1 + hN.1.eigenvalues i) by
    rw [← diagonal_one, diagonal_add]; rfl, det_diagonal]
  exact Finset.one_le_prod₀ fun i _ => by linarith [hN.eigenvalues_nonneg i]

open scoped MatrixOrder in
/-- Monotonicity of the determinant, positive definite case: if `B` is positive definite and
`A - B` positive semidefinite, then `det B ≤ det A`. -/
theorem det_le_det_of_posDef_of_sub {m : Type*} [Fintype m] [DecidableEq m] {A B : Matrix m m ℝ}
    (hB : B.PosDef) (hAB : (A - B).PosSemidef) : B.det ≤ A.det := by
  set S := CFC.sqrt B with hSdef
  have hS0 : 0 ≤ S := CFC.sqrt_nonneg B
  have hSS : S * S = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hSh : Sᴴ = S := hS0.posSemidef.isHermitian.eq
  have hdetS : S.det * S.det = B.det := by rw [← det_mul, hSS]
  have hBpos : 0 < B.det := hB.det_pos
  have hSu : IsUnit S.det := by
    refine isUnit_iff_ne_zero.2 fun h => ?_
    rw [h, zero_mul] at hdetS
    exact hBpos.ne' hdetS.symm
  set T := S⁻¹ with hT
  have hTS : T * S = 1 := nonsing_inv_mul S hSu
  have hST : S * T = 1 := mul_nonsing_inv S hSu
  have hTh : Tᴴ = T := by rw [hT, conjTranspose_nonsing_inv, hSh]
  set M := T * A * T with hM
  have hA : A = S * M * S := by
    rw [hM]
    simp only [mul_assoc]
    rw [hTS, mul_one, ← mul_assoc, hST, one_mul]
  have hM1 : M - 1 = Tᴴ * (A - B) * T := by
    rw [hTh, mul_sub, sub_mul, ← hSS, hM]
    congr 1
    rw [← mul_assoc, hTS, one_mul, hST]
  have hMp : (M - 1).PosSemidef := hM1 ▸ hAB.conjTranspose_mul_mul_same T
  have hdetM : 1 ≤ M.det := by
    have := one_le_det_one_add_of_posSemidef hMp
    rwa [add_sub_cancel] at this
  rw [hA, det_mul, det_mul, mul_comm (S.det * M.det), ← mul_assoc, hdetS]
  nlinarith

/-- Monotonicity of the determinant: if `B` and `A - B` are positive semidefinite real matrices,
then `det B ≤ det A`. -/
theorem det_le_det_of_posSemidef_of_sub {m : Type*} [Fintype m] [DecidableEq m] {A B : Matrix m m ℝ}
    (hB : B.PosSemidef) (hAB : (A - B).PosSemidef) : B.det ≤ A.det := by
  have key : ∀ ε : ℝ, 0 < ε → (B + ε • 1).det ≤ (A + ε • 1).det := fun ε hε => by
    have hpd : (B + ε • (1 : Matrix m m ℝ)).PosDef :=
      PosDef.posSemidef_add hB (PosDef.one.smul hε)
    refine det_le_det_of_posDef_of_sub hpd ?_
    rwa [add_sub_add_right_eq_sub]
  have hc : ∀ C : Matrix m m ℝ, Continuous fun ε : ℝ => (C + ε • 1).det := fun C =>
    (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  have h1 := ((hc B).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have h2 := ((hc A).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simp only [zero_smul, add_zero] at h1 h2
  exact le_of_tendsto_of_tendsto h1 h2 (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)

/-- Monotonicity of the determinant, operator form: for symmetric endomorphisms `A, B` of `ℝⁿ`
with `0 ≤ ⟪B v, v⟫ ≤ ⟪A v, v⟫` for all `v`, `det B ≤ det A`. -/
theorem det_le_det_of_inner_le
    {A B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) (hB : ∀ v w, ⟪B v, w⟫ = ⟪v, B w⟫)
    (hB0 : ∀ v, 0 ≤ ⟪B v, v⟫) (hBA : ∀ v, ⟪B v, v⟫ ≤ ⟪A v, v⟫) : B.det ≤ A.det := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  have hBp : (B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsPositive :=
    (LinearMap.isPositive_iff _).2 ⟨fun v w => hB v w, fun v => hB0 v⟩
  have hABp : ((A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) - B).IsPositive := by
    refine (LinearMap.isPositive_iff _).2 ⟨fun v w => ?_, fun v => ?_⟩
    · simp only [LinearMap.sub_apply, ContinuousLinearMap.coe_coe, inner_sub_left,
        inner_sub_right, hA v w, hB v w]
    · simp only [LinearMap.sub_apply, ContinuousLinearMap.coe_coe, inner_sub_left]
      linarith [hBA v]
  rw [ContinuousLinearMap.det, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis]
  refine det_le_det_of_posSemidef_of_sub ((LinearMap.posSemidef_toMatrix_iff b).2 hBp) ?_
  rw [← map_sub]
  exact (LinearMap.posSemidef_toMatrix_iff b).2 hABp

/-! ### The second-order condition -/

private theorem hasDerivAt_line {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ v : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hd : DifferentiableAt ℝ g (x₀ + t • v)) :
    HasDerivAt (fun s : ℝ => g (x₀ + s • v)) (fderiv ℝ g (x₀ + t • v) v) t := by
  have hγ : HasDerivAt (fun s : ℝ => x₀ + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x₀
  exact hd.hasFDerivAt.comp_hasDerivAt t hγ

/-- The second-order condition at a local minimum: if `g` is `C²` at `x₀` and has a local
minimum at `x₀`, then `D²g(x₀)` is positive semidefinite. -/
theorem inner_hessian_nonneg_of_isLocalMin {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hg : ContDiffAt ℝ 2 g x₀) (hmin : IsLocalMin g x₀)
    (v : EuclideanSpace ℝ (Fin n)) : 0 ≤ ⟪hessian g x₀ v, v⟫ := by
  set h : ℝ → ℝ := fun s => g (x₀ + s • v) with hh
  have hγc : Continuous fun s : ℝ => x₀ + s • v := by fun_prop
  have hγt : Tendsto (fun s : ℝ => x₀ + s • v) (𝓝 0) (𝓝 x₀) := by
    simpa using hγc.tendsto 0
  have hevd : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ g (x₀ + s • v) :=
    hγt.eventually (eventually_differentiableAt hg)
  have hder : deriv h =ᶠ[𝓝 0] fun s => fderiv ℝ g (x₀ + s • v) v := by
    filter_upwards [hevd] with s hs using (hasDerivAt_line hs).deriv
  have hd2 : HasDerivAt (fun s : ℝ => fderiv ℝ g (x₀ + s • v) v)
      (fderiv ℝ (fderiv ℝ g) x₀ v v) 0 := by
    have hγ : HasDerivAt (fun s : ℝ => x₀ + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
    have h1 := (differentiableAt_fderiv hg).hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ))
      hγ (by simp)
    simpa using h1.clm_apply (hasDerivAt_const 0 v)
  have hdd : deriv (deriv h) 0 = fderiv ℝ (fderiv ℝ g) x₀ v v := by
    rw [hder.deriv_eq]
    exact hd2.deriv
  have hd0 : deriv h 0 = 0 := by
    rw [hder.eq_of_nhds]
    simp only [zero_smul, add_zero]
    rw [hmin.fderiv_eq_zero]
    rfl
  have hhmin : IsLocalMin h 0 := by
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), g x₀ ≤ g (x₀ + s • v) := hγt.eventually hmin
    refine h1.mono fun s hs => ?_
    simpa [hh] using hs
  have hcont : ContinuousAt h 0 :=
    (hg.continuousAt.comp_of_eq hγc.continuousAt (by simp) :
      ContinuousAt (g ∘ fun s : ℝ => x₀ + s • v) 0)
  rw [hessian_inner]
  by_contra hneg
  push Not at hneg
  have hmax := isLocalMax_of_deriv_deriv_neg (by rw [hdd]; exact hneg) hd0 hcont
  have hconst : h =ᶠ[𝓝 0] fun _ => h 0 := by
    filter_upwards [hmax, hhmin] with s h1 h2 using le_antisymm h1 h2
  have : deriv (deriv h) 0 = 0 := by
    have hd' : deriv h =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [hconst.eventuallyEq_nhds] with s hs
      rw [hs.deriv_eq, deriv_const]
    rw [hd'.deriv_eq, deriv_const]
  rw [hdd] at this
  linarith

/-- The second-order condition at a local maximum of `u - φ` (both `C²` at `x₀`):
`D²u(x₀) ≤ D²φ(x₀)` as quadratic forms. -/
theorem inner_hessian_le_of_isLocalMax {u φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x₀) (hφ : ContDiffAt ℝ 2 φ x₀)
    (hmax : IsLocalMax (u - φ) x₀) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪hessian u x₀ v, v⟫ ≤ ⟪hessian φ x₀ v, v⟫ := by
  have hmin : IsLocalMin (φ - u) x₀ :=
    Filter.Eventually.mono hmax fun y hy => by simp only [Pi.sub_apply] at hy ⊢; linarith
  have key := inner_hessian_nonneg_of_isLocalMin (hφ.sub hu) hmin v
  rw [hessian_inner] at key
  rw [hessian_inner, hessian_inner]
  have hev : fderiv ℝ (fun x => φ x - u x) =ᶠ[𝓝 x₀] fderiv ℝ φ - fderiv ℝ u := by
    filter_upwards [eventually_differentiableAt hφ, eventually_differentiableAt hu] with y h1 h2
    exact fderiv_sub h1 h2
  rw [hev.fderiv_eq, fderiv_sub (differentiableAt_fderiv hφ) (differentiableAt_fderiv hu)] at key
  simp only [sub_apply, sub_nonneg] at key
  exact key

/-! ### Lemma A (c) (`w2p:lem:A.c`) -/

/-- **Lemma A (c)** (`w2p:lem:A.c`), (S1): if `u` is convex and `C²` on the open convex set `U`
and `det D²u(x) ≥ f(x)` for all `x ∈ U`, then `det D²u ≥ f` in `U` in the viscosity sense. -/
theorem detHessianGEFun_of_contDiffOn {U : Set (EuclideanSpace ℝ (Fin n))}
    {u f : EuclideanSpace ℝ (Fin n) → ℝ} (hU : IsOpen U) (hu2 : ContDiffOn ℝ 2 u U)
    (huc : ConvexOn ℝ U u) (hdet : ∀ x ∈ U, f x ≤ (fderiv ℝ (gradient u) x).det) :
    MongeAmpere.DetHessianGEFun U u f := by
  intro x₀ hx₀ φ hφ hmax
  have hux : ContDiffAt ℝ 2 u x₀ := hu2.contDiffAt (hU.mem_nhds hx₀)
  have hle := inner_hessian_le_of_isLocalMax hux hφ (hmax.isLocalMax (hU.mem_nhds hx₀))
  have hpsd : ∀ v, 0 ≤ ⟪hessian u x₀ v, v⟫ := fun v =>
    hessian_inner_nonneg_of_convexOn hux ⟨U, hU.mem_nhds hx₀, huc⟩ v
  exact (hdet x₀ hx₀).trans (det_le_det_of_inner_le (hessian_inner_symm hφ)
    (hessian_inner_symm hux) hpsd hle)

/-- **Lemma A (c)** (`w2p:lem:A.c`), (S2): if `u` is convex and `C²` on the open convex set `U`
and `det D²u(x) ≤ f(x)` for all `x ∈ U`, then `det D²u ≤ f` in `U` in the viscosity sense. -/
theorem detHessianLEFun_of_contDiffOn {U : Set (EuclideanSpace ℝ (Fin n))}
    {u f : EuclideanSpace ℝ (Fin n) → ℝ} (hU : IsOpen U) (hu2 : ContDiffOn ℝ 2 u U)
    (hdet : ∀ x ∈ U, (fderiv ℝ (gradient u) x).det ≤ f x) :
    MongeAmpere.DetHessianLEFun U u f := by
  intro x₀ hx₀ φ hφ hconv hmin
  have hux : ContDiffAt ℝ 2 u x₀ := hu2.contDiffAt (hU.mem_nhds hx₀)
  have hmax : IsLocalMax (φ - u) x₀ :=
    Filter.Eventually.mono (hmin.isLocalMin (hU.mem_nhds hx₀)) fun y hy => by
      simp only [Pi.sub_apply] at hy ⊢; linarith
  have hle := inner_hessian_le_of_isLocalMax hφ hux hmax
  have hpsd : ∀ v, 0 ≤ ⟪hessian φ x₀ v, v⟫ := fun v => hessian_inner_nonneg_of_convexOn hφ hconv v
  exact (det_le_det_of_inner_le (hessian_inner_symm hux) (hessian_inner_symm hφ) hpsd hle).trans
    (hdet x₀ hx₀)

/-! ### Lemma A (b) (`w2p:lem:A.b`) -/

private theorem sub_affine_comp_eq' (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (b p : EuclideanSpace ℝ (Fin n)) (a : ℝ) {c : ℝ} (hc : c ≠ 0)
    (u φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (u - fun x => (φ (A x + b) - (⟪p, A x + b⟫ + a)) / c) x =
      (((fun X => c * u (A.symm (X - b)) + (⟪p, X⟫ + a)) - φ) (A x + b)) / c := by
  simp only [Pi.sub_apply, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
  field_simp
  ring

private theorem tendsto_affine_image' (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) (U : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun x => A x + b) (𝓝[U] x) (𝓝[(fun x => A x + b) '' U] (A x + b)) :=
  ContinuousWithinAt.tendsto_nhdsWithin (f := fun x => A x + b)
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) => A x + b).continuousWithinAt
        (mapsTo_image _ _)

/-- **Lemma A (b)** (`w2p:lem:A.b`), (S1): let `T x = A x + b` be an affine bijection, `c > 0`,
`ℓ X = ⟪p, X⟫ + a` affine and `ũ X = c u(T⁻¹ X) + ℓ X` on `T(U)`. If `det D²u ≥ f` in `U`, then
`det D²ũ ≥ f̃` in `T(U)` with `f̃ X = c ^ n (det A)⁻² f(T⁻¹ X)`. -/
theorem detHessianGEFun_affine_image {U : Set (EuclideanSpace ℝ (Fin n))}
    {u f : EuclideanSpace ℝ (Fin n) → ℝ} (h : MongeAmpere.DetHessianGEFun U u f)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (b p : EuclideanSpace ℝ (Fin n))
    (a : ℝ) {c : ℝ} (hc : 0 < c) :
    MongeAmpere.DetHessianGEFun ((fun x => A x + b) '' U)
      (fun X => c * u (A.symm (X - b)) + (⟪p, X⟫ + a))
      (fun X => c ^ n * ((A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det ^ 2)⁻¹ *
        f (A.symm (X - b))) := by
  rintro _ ⟨x₀, hx₀, rfl⟩ φ hφ hmax
  have key : f x₀ ≤ (hessian (fun x => (φ (A x + b) - (⟪p, A x + b⟫ + a)) / c) x₀).det := by
    refine h x₀ hx₀ _ (contDiffAt_affine_comp A b p a c hφ) ?_
    filter_upwards [(tendsto_affine_image' A b U x₀).eventually hmax] with x hx
    rw [sub_affine_comp_eq' A b p a hc.ne', sub_affine_comp_eq' A b p a hc.ne']
    exact div_le_div_of_nonneg_right hx hc.le
  have hA := det_continuousLinearEquiv_ne_zero A
  rw [det_hessian_affine_comp A b p a c hφ, le_div_iff₀ (pow_pos hc n)] at key
  simp only [add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
  rw [mul_comm (c ^ n), mul_assoc, inv_mul_le_iff₀ (by positivity)]
  rw [mul_comm] at key
  linarith

/-- **Lemma A (b)** (`w2p:lem:A.b`), (S2): with `T`, `c`, `ℓ`, `ũ` as in
`detHessianGEFun_affine_image`, if `det D²u ≤ f` in `U`, then `det D²ũ ≤ f̃` in `T(U)` with
`f̃ X = c ^ n (det A)⁻² f(T⁻¹ X)`. -/
theorem detHessianLEFun_affine_image {U : Set (EuclideanSpace ℝ (Fin n))}
    {u f : EuclideanSpace ℝ (Fin n) → ℝ} (h : MongeAmpere.DetHessianLEFun U u f)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (b p : EuclideanSpace ℝ (Fin n))
    (a : ℝ) {c : ℝ} (hc : 0 < c) :
    MongeAmpere.DetHessianLEFun ((fun x => A x + b) '' U)
      (fun X => c * u (A.symm (X - b)) + (⟪p, X⟫ + a))
      (fun X => c ^ n * ((A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det ^ 2)⁻¹ *
        f (A.symm (X - b))) := by
  rintro _ ⟨x₀, hx₀, rfl⟩ φ hφ ⟨s, hs, hconv⟩ hmin
  have hT : ∀ (x y : EuclideanSpace ℝ (Fin n)) (α β : ℝ), α + β = 1 →
      A (α • x + β • y) + b = α • (A x + b) + β • (A y + b) := fun x y α β hαβ => by
    have hα : α = 1 - β := by linarith
    simp only [map_add, map_smul, hα]
    module
  have key : (hessian (fun x => (φ (A x + b) - (⟪p, A x + b⟫ + a)) / c) x₀).det ≤ f x₀ := by
    refine h x₀ hx₀ _ (contDiffAt_affine_comp A b p a c hφ)
      ⟨(fun x => A x + b) ⁻¹' s, ?_, ?_, ?_⟩ ?_
    · have hc' : Continuous fun x : EuclideanSpace ℝ (Fin n) => A x + b := by fun_prop
      exact hc'.continuousAt.preimage_mem_nhds hs
    · intro x hx y hy α β hα hβ hαβ
      rw [mem_preimage, hT x y α β hαβ]
      exact hconv.1 hx hy hα hβ hαβ
    · intro x hx y hy α β hα hβ hαβ
      have h1 := hconv.2 hx hy hα hβ hαβ
      simp only [smul_eq_mul] at h1 ⊢
      rw [hT x y α β hαβ, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have hα' : α = 1 - β := by linarith
      rw [show α * ((φ (A x + b) - (⟪p, A x + b⟫ + a)) / c) +
          β * ((φ (A y + b) - (⟪p, A y + b⟫ + a)) / c) =
          (α * φ (A x + b) + β * φ (A y + b) -
            (α * ⟪p, A x + b⟫ + β * ⟪p, A y + b⟫ + a)) / c by rw [hα']; ring]
      exact div_le_div_of_nonneg_right (by linarith) hc.le
    · filter_upwards [(tendsto_affine_image' A b U x₀).eventually hmin] with x hx
      rw [sub_affine_comp_eq' A b p a hc.ne', sub_affine_comp_eq' A b p a hc.ne']
      exact div_le_div_of_nonneg_right hx hc.le
  have hA := det_continuousLinearEquiv_ne_zero A
  rw [det_hessian_affine_comp A b p a c hφ, div_le_iff₀ (pow_pos hc n)] at key
  simp only [add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
  rw [mul_comm (c ^ n), mul_assoc, le_inv_mul_iff₀ (by positivity)]
  rw [mul_comm] at key
  linarith

end MongeAmpere

end
