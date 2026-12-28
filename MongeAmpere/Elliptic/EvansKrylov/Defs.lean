/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Evans–Krylov: linear elliptic operators in nondivergence form

Basic objects for the proof of (F8b) (`w2p:F:evanskrylov`, [CC, Ch. 3–6]).

A linear uniformly elliptic operator in nondivergence form `L w = tr (a D²w)` is represented
pointwise: the coefficient `a(x)` is any continuous linear endomorphism with
`lam |ξ|² ≤ ⟪a ξ, ξ⟫ ≤ Lam |ξ|²` (`EllipticCoeff`). No measurability of `x ↦ a(x)` is ever needed,
since all the arguments (ABP, barriers, Krylov–Safonov, Evans–Krylov) only use the differential
inequality pointwise. The predicate `PucciSuper lam Lam H f` (resp. `PucciSub`) says that some such
`a` has `tr (a H) ≤ f` (resp. `≥ f`); for `H = D²w(x)` it is the inequality `M⁻(D²w(x)) ≤ f(x)` of
the Pucci class `S̄(lam, Lam, f)` (resp. `M⁺ ≥ f`, `S̲`) written without eigenvalues.

## Main results

* `traceComp a H`: `tr (a ∘ H)`, and `traceComp_eq_sum_inner`.
* `abs_det_le_of_isPositive`: for `H ≥ 0` and `a ≥ lam > 0`, `|det H| ≤ (t / lam) ^ n` for
  `t ≥ tr (a H)` (the pointwise step of ABP).
-/

@[expose] public section

namespace MongeAmpere

open scoped InnerProductSpace RealInnerProductSpace

variable {n : ℕ}

/-- `tr (a ∘ H)` for endomorphisms of `ℝⁿ`. -/
noncomputable def traceComp (a H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
    ((a.comp H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))

/-- Uniform ellipticity of a coefficient matrix: `lam ≤ a ≤ Lam` as quadratic forms. -/
def EllipticCoeff (lam Lam : ℝ) (a : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Prop :=
  ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ ⟪a ξ, ξ⟫ ∧ ⟪a ξ, ξ⟫ ≤ Lam * ‖ξ‖ ^ 2

/-- Pointwise supersolution inequality `M⁻(H) ≤ f` of the Pucci class `S̄(lam, Lam, f)`:
`tr (a H) ≤ f` for some coefficient `lam ≤ a ≤ Lam`. -/
def PucciSuper (lam Lam : ℝ) (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : ℝ) : Prop :=
  ∃ a, EllipticCoeff lam Lam a ∧ traceComp a H ≤ f

/-- Pointwise subsolution inequality `M⁺(H) ≥ f` of the Pucci class `S̲(lam, Lam, f)`:
`tr (a H) ≥ f` for some coefficient `lam ≤ a ≤ Lam`. -/
def PucciSub (lam Lam : ℝ) (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : ℝ) : Prop :=
  ∃ a, EllipticCoeff lam Lam a ∧ f ≤ traceComp a H

/-- The trace of `a ∘ H` in an orthonormal basis. -/
theorem traceComp_eq_sum_inner {ι : Type*} [Fintype ι]
    (a H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin n))) :
    traceComp a H = ∑ i, ⟪b i, a (H (b i))⟫ :=
  LinearMap.trace_eq_sum_inner _ b

/-- `traceComp` is additive in the second argument. -/
theorem traceComp_add_right (a H K : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    traceComp a (H + K) = traceComp a H + traceComp a K := by
  simp only [traceComp, ContinuousLinearMap.comp_add, ContinuousLinearMap.toLinearMap_add, map_add]

/-- `traceComp` is homogeneous in the second argument. -/
theorem traceComp_smul_right (a H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (c : ℝ) : traceComp a (c • H) = c * traceComp a H := by
  simp only [traceComp, ContinuousLinearMap.comp_smul, ContinuousLinearMap.toLinearMap_smul,
    map_smul, smul_eq_mul]

/-- **Pointwise step of ABP.** If `H` is positive semidefinite and `⟪a ξ, ξ⟫ ≥ lam |ξ|²` with
`lam > 0`, then `|det H| ≤ (t / lam) ^ n` for every `t ≥ tr (a H)`. (Each eigenvalue `μᵢ ≥ 0` of
`H` is at most `Σ μⱼ ≤ tr (a H) / lam`.) -/
theorem abs_det_le_of_isPositive {lam : ℝ} (hlam : 0 < lam)
    {a H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (ha : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪a ξ, ξ⟫) (hH : H.IsPositive) {t : ℝ} (ht : traceComp a H ≤ t) :
    |H.det| ≤ (t / lam) ^ n := by
  have hT : (H : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric :=
    hH.isSymmetric
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  set b := hT.eigenvectorBasis hn with hb
  set μ := hT.eigenvalues hn with hμ
  have hHb : ∀ i, H (b i) = μ i • b i := fun i => by
    have := hT.apply_eigenvectorBasis hn i
    convert this using 2
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => by
    have h1 := hH.inner_nonneg_left (b i)
    rw [hHb i, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i] at h1
    simpa using h1
  have hdet : H.det = ∏ i, μ i := by
    have := hT.det_eq_prod_eigenvalues hn
    simpa using this
  have htr : lam * ∑ i, μ i ≤ traceComp a H := by
    rw [traceComp_eq_sum_inner a H b, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hHb i, map_smul, real_inner_smul_right, real_inner_comm]
    have h1 := ha (b i)
    rw [b.orthonormal.1 i] at h1
    nlinarith [hμ0 i]
  set τ := ∑ i, μ i with hτ
  have hτ0 : 0 ≤ τ := Finset.sum_nonneg fun i _ => hμ0 i
  have hle : ∀ i, μ i ≤ τ := fun i =>
    Finset.single_le_sum (fun j _ => hμ0 j) (Finset.mem_univ i)
  have hprod : ∏ i, μ i ≤ τ ^ n := by
    calc ∏ i, μ i ≤ ∏ _i : Fin n, τ :=
          Finset.prod_le_prod₀ (fun i _ => hμ0 i) fun i _ => hle i
      _ = τ ^ n := by simp
  have hτle : τ ≤ t / lam := by
    rw [le_div_iff₀ hlam]; linarith
  rw [hdet, abs_of_nonneg (Finset.prod_nonneg fun i _ => hμ0 i)]
  exact hprod.trans (pow_le_pow_left₀ hτ0 hτle n)

end MongeAmpere

end
