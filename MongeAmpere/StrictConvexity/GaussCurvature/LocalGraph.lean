/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.StrictConvexity.HasGaussCurvatureBetween
public import MongeAmpere.Statements.StrictConvexity.DetHessianGE
public import MongeAmpere.Statements.StrictConvexity.DetHessianLE
public import MongeAmpere.Convex.LipschitzMinkowski
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Basic

/-!
# Local graphs of a convex body and Step 1 of Corollary 3

Lemma J (`lem:J`) (a), (b) and Step 1 of Corollary 3 (`cor3:step1`).

For a unit vector `e` of `ℝⁿ` and a linear isometry `J : ℝᵐ → ℝⁿ` with range orthogonal to `e`,
the height `height Γ e J y = sSup {t | J y + t • e ∈ Γ}` is the function `ψ_e` of the source
(in the frame `J`), and `v_e = -ψ_e`.

## Main results

* `exists_frame`: an orthonormal frame `J` of `e^⊥` which, together with `e`, spans `ℝⁿ`.
* `height_mem`, `le_height`, `mem_of_le_height`, `height_nonneg`, `height_le`,
  `convexOn_neg_height`: Lemma J (a).
* `norm_gradient_le_of_isLocalMin`: the gradient bound of the test function used in Step 1.
* `detHessianGE_of_hasGaussCurvatureBetween`, `detHessianLE_of_hasGaussCurvatureBetween`:
  Step 1 (`cor3:step1`): `v_e` solves `lam₁ ≤ det D²v ≤ lam₂ (1 + (2R)²)^((n+1)/2)` on the
  ball of radius `1/2`, in the viscosity sense.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped RealInnerProductSpace

variable {m n : ℕ}

/-- The height `ψ_e(y) = sup {t | J y + t e ∈ Γ}` of `Γ` above the point `J y` of `e^⊥`
(`lem:J`). -/
@[expose] noncomputable def height (Γ : Set (EuclideanSpace ℝ (Fin n)))
    (e : EuclideanSpace ℝ (Fin n))
    (J : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  sSup {t : ℝ | J y + t • e ∈ Γ}

/-! ### Frames -/

/-- An orthonormal frame of `e^⊥`: a linear isometry `J : ℝᵐ → ℝⁿ` (`m + 1 = n`) with range
orthogonal to `e`, such that every `x` is `J y + ⟪e, x⟫ e` for some `y`. -/
theorem exists_linearIsometry_orthogonal (hm : m + 1 = n) {e : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) :
    ∃ J : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ y, ⟪J y, e⟫ = 0) ∧ ∀ x, ∃ y, J y + ⟪e, x⟫ • e = x := by
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (Submodule.span ℝ {e})ᗮ with hK
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = m + 1) :=
    ⟨by rw [finrank_euclideanSpace, Fintype.card_fin, hm]⟩
  have he0 : e ≠ 0 := by
    intro h
    rw [h, norm_zero] at he
    exact zero_ne_one he
  have hKr : Module.finrank ℝ K = m := Submodule.finrank_orthogonal_span_singleton he0
  let b : OrthonormalBasis (Fin m) ℝ K := (stdOrthonormalBasis ℝ K).reindex (finCongr hKr)
  refine ⟨K.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry, fun y => ?_, fun x => ?_⟩
  · have h : ⟪e, ((b.repr.symm y : K) : EuclideanSpace ℝ (Fin n))⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 (b.repr.symm y).2
    rw [real_inner_comm]
    exact h
  · have hw : x - ⟪e, x⟫ • e ∈ K := by
      rw [hK, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, he]
      ring
    refine ⟨b.repr ⟨_, hw⟩, ?_⟩
    simp

section Frame

variable {e : EuclideanSpace ℝ (Fin n)}
  {J : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}

/-- The `e`-component of `J y + t e` is `t`. -/
theorem inner_e_add (he : ‖e‖ = 1) (hJ : ∀ y, ⟪J y, e⟫ = 0) (y : EuclideanSpace ℝ (Fin m))
    (t : ℝ) : ⟪e, J y + t • e⟫ = t := by
  rw [inner_add_right, real_inner_comm, hJ, real_inner_smul_right, real_inner_self_eq_norm_sq,
    he]
  ring

/-- `‖J y + t e‖² = ‖y‖² + t²`. -/
theorem norm_add_smul_sq (he : ‖e‖ = 1) (hJ : ∀ y, ⟪J y, e⟫ = 0)
    (y : EuclideanSpace ℝ (Fin m)) (t : ℝ) : ‖J y + t • e‖ ^ 2 = ‖y‖ ^ 2 + t ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, hJ, LinearIsometry.norm_map, norm_smul, he,
    Real.norm_eq_abs, mul_one, sq_abs]
  ring

/-- `‖y‖ ≤ ‖J y + t e‖`. -/
theorem norm_le_norm_add_smul (he : ‖e‖ = 1) (hJ : ∀ y, ⟪J y, e⟫ = 0)
    (y : EuclideanSpace ℝ (Fin m)) (t : ℝ) : ‖y‖ ≤ ‖J y + t • e‖ := by
  have h := norm_add_smul_sq he hJ y t
  nlinarith [norm_nonneg y, norm_nonneg (J y + t • e), sq_nonneg t]

/-- `J y = J z + s e` forces `y = z` and `s = 0`. -/
theorem eq_of_map_eq_add_smul (he : ‖e‖ = 1) (hJ : ∀ y, ⟪J y, e⟫ = 0)
    {y z : EuclideanSpace ℝ (Fin m)} {s : ℝ} (h : J y = J z + s • e) : y = z ∧ s = 0 := by
  have hs : s = 0 := by
    have h1 : ⟪e, J y⟫ = ⟪e, J z + s • e⟫ := by rw [h]
    rw [inner_e_add he hJ, real_inner_comm, hJ] at h1
    exact h1.symm
  refine ⟨?_, hs⟩
  rw [hs, zero_smul, add_zero] at h
  exact J.injective h

end Frame

/-! ### Lemma J (a) -/

section LemmaJ

variable {Γ : Set (EuclideanSpace ℝ (Fin n))} {e : EuclideanSpace ℝ (Fin n)}
  {J : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)} {R : ℝ}

theorem zero_mem_of_norm_le (hin : closedBall 0 1 ⊆ Γ) {y : EuclideanSpace ℝ (Fin m)}
    (hy : ‖y‖ ≤ 1) : J y + (0 : ℝ) • e ∈ Γ := by
  refine hin ?_
  rw [zero_smul, add_zero, mem_closedBall_zero_iff, LinearIsometry.norm_map]
  exact hy

theorem le_of_mem (he : ‖e‖ = 1) (hJ : ∀ y, ⟪J y, e⟫ = 0) (hout : Γ ⊆ closedBall 0 R)
    {y : EuclideanSpace ℝ (Fin m)} {t : ℝ} (ht : J y + t • e ∈ Γ) : t ≤ R := by
  have h1 := inner_e_add he hJ y t
  have h2 : ⟪e, J y + t • e⟫ ≤ ‖e‖ * ‖J y + t • e‖ := real_inner_le_norm _ _
  have h3 : ‖J y + t • e‖ ≤ R := mem_closedBall_zero_iff.1 (hout ht)
  rw [he, one_mul] at h2
  linarith

theorem bddAbove_setOf_add_smul_mem (he : ‖e‖ = 1) (hJ : ∀ y, ⟪J y, e⟫ = 0)
    (hout : Γ ⊆ closedBall 0 R)
    (y : EuclideanSpace ℝ (Fin m)) : BddAbove {t : ℝ | J y + t • e ∈ Γ} :=
  ⟨R, fun _ ht => le_of_mem he hJ hout ht⟩

/-- Every admissible height is at most `ψ_e`. -/
theorem le_height (he : ‖e‖ = 1) (hJ : ∀ y, ⟪J y, e⟫ = 0) (hout : Γ ⊆ closedBall 0 R)
    {y : EuclideanSpace ℝ (Fin m)} {t : ℝ} (ht : J y + t • e ∈ Γ) : t ≤ height Γ e J y :=
  le_csSup (bddAbove_setOf_add_smul_mem he hJ hout y) ht

/-- The supremum defining `ψ_e` is attained (`lem:J`). -/
theorem height_mem (hΓc : IsClosed Γ) (hin : closedBall 0 1 ⊆ Γ) (he : ‖e‖ = 1)
    (hJ : ∀ y, ⟪J y, e⟫ = 0) (hout : Γ ⊆ closedBall 0 R) {y : EuclideanSpace ℝ (Fin m)}
    (hy : ‖y‖ ≤ 1) : J y + height Γ e J y • e ∈ Γ := by
  have hcl : IsClosed {t : ℝ | J y + t • e ∈ Γ} :=
    hΓc.preimage (by fun_prop)
  exact hcl.csSup_mem ⟨0, zero_mem_of_norm_le hin hy⟩ (bddAbove_setOf_add_smul_mem he hJ hout y)

theorem height_nonneg (hin : closedBall 0 1 ⊆ Γ) (he : ‖e‖ = 1) (hJ : ∀ y, ⟪J y, e⟫ = 0)
    (hout : Γ ⊆ closedBall 0 R) {y : EuclideanSpace ℝ (Fin m)} (hy : ‖y‖ ≤ 1) :
    0 ≤ height Γ e J y :=
  le_height he hJ hout (zero_mem_of_norm_le hin hy)

theorem height_le (hΓc : IsClosed Γ) (hin : closedBall 0 1 ⊆ Γ) (he : ‖e‖ = 1)
    (hJ : ∀ y, ⟪J y, e⟫ = 0) (hout : Γ ⊆ closedBall 0 R) {y : EuclideanSpace ℝ (Fin m)}
    (hy : ‖y‖ ≤ 1) : height Γ e J y ≤ R :=
  le_of_mem he hJ hout (height_mem hΓc hin he hJ hout hy)

/-- The segment from `J y` to the boundary point above it lies in `Γ` (`lem:J` (a)). -/
theorem mem_of_le_height (hΓc : IsClosed Γ) (hΓ : Convex ℝ Γ) (hin : closedBall 0 1 ⊆ Γ)
    (he : ‖e‖ = 1) (hJ : ∀ y, ⟪J y, e⟫ = 0) (hout : Γ ⊆ closedBall 0 R)
    {y : EuclideanSpace ℝ (Fin m)} (hy : ‖y‖ ≤ 1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ height Γ e J y) : J y + t • e ∈ Γ := by
  set h := height Γ e J y with hh
  have h0 : J y ∈ Γ := by simpa using zero_mem_of_norm_le (e := e) (J := J) hin hy
  rcases ht0.eq_or_lt with rfl | htpos
  · simpa using h0
  have hpos : 0 < h := htpos.trans_le ht
  have hmem := height_mem hΓc hin he hJ hout hy
  have key := hΓ.add_smul_mem h0 (y := h • e) hmem (t := t / h)
    ⟨div_nonneg ht0 hpos.le, (div_le_one hpos).2 ht⟩
  rwa [smul_smul, div_mul_cancel₀ _ hpos.ne'] at key

/-- `v_e = -ψ_e` is convex on the unit ball (`lem:J` (a)). -/
theorem convexOn_neg_height (hΓc : IsClosed Γ) (hΓ : Convex ℝ Γ) (hin : closedBall 0 1 ⊆ Γ)
    (he : ‖e‖ = 1) (hJ : ∀ y, ⟪J y, e⟫ = 0) (hout : Γ ⊆ closedBall 0 R) :
    ConvexOn ℝ (ball (0 : EuclideanSpace ℝ (Fin m)) 1) (fun y => -height Γ e J y) := by
  refine ⟨convex_ball 0 1, fun y₁ hy₁ y₂ hy₂ a b ha hb hab => ?_⟩
  have h₁ := height_mem hΓc hin he hJ hout (mem_ball_zero_iff.1 hy₁).le
  have h₂ := height_mem hΓc hin he hJ hout (mem_ball_zero_iff.1 hy₂).le
  have hc := hΓ h₁ h₂ ha hb hab
  have e1 : a • (J y₁ + height Γ e J y₁ • e) + b • (J y₂ + height Γ e J y₂ • e) =
      J (a • y₁ + b • y₂) + (a * height Γ e J y₁ + b * height Γ e J y₂) • e := by
    rw [map_add, map_smul, map_smul, add_smul, mul_smul, mul_smul]
    simp only [smul_add]
    abel
  rw [e1] at hc
  have := le_height he hJ hout hc
  simp only [smul_eq_mul]
  linarith

/-- The oscillation of `v_e` on the unit ball is at most `R`. -/
theorem neg_height_sub_le (hΓc : IsClosed Γ) (hin : closedBall 0 1 ⊆ Γ) (he : ‖e‖ = 1)
    (hJ : ∀ y, ⟪J y, e⟫ = 0) (hout : Γ ⊆ closedBall 0 R) :
    ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1, ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1,
      -height Γ e J y - -height Γ e J z ≤ R := by
  intro y hy z hz
  have h1 := height_nonneg hin he hJ hout (mem_ball_zero_iff.1 hy).le
  have h2 := height_le hΓc hin he hJ hout (mem_ball_zero_iff.1 hz).le
  linarith

/-- `v_e` is `R / s`-Lipschitz on every set whose `s`-neighbourhood lies in the unit ball
(`F:lip`). -/
theorem lipschitzOnWith_neg_height (hΓc : IsClosed Γ) (hΓ : Convex ℝ Γ)
    (hin : closedBall 0 1 ⊆ Γ) (he : ‖e‖ = 1) (hJ : ∀ y, ⟪J y, e⟫ = 0)
    (hout : Γ ⊆ closedBall 0 R) {A : Set (EuclideanSpace ℝ (Fin m))} {s : ℝ} (hs : 0 < s)
    (hA : ∀ x ∈ A, ball x s ⊆ ball 0 1) :
    LipschitzOnWith (R / s).toNNReal (fun y => -height Γ e J y) A :=
  lipschitzOnWith_of_ball_subset (convexOn_neg_height hΓc hΓ hin he hJ hout) hs
    (neg_height_sub_le hΓc hin he hJ hout) hA

end LemmaJ

/-! ### Step 1 of Corollary 3 -/

/-- If `f - φ` has a local minimum at `x₀`, `φ` is differentiable at `x₀`, and
`f x - f x₀ ≤ K ‖x - x₀‖` near `x₀` with `0 ≤ K`, then `‖∇φ(x₀)‖ ≤ K`. -/
theorem norm_gradient_le_of_isLocalMin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f φ : E → ℝ} {x₀ : E} {K : ℝ} (hK : 0 ≤ K)
    (hφ : DifferentiableAt ℝ φ x₀) (hmin : IsLocalMin (f - φ) x₀)
    (hlip : ∀ᶠ x in 𝓝 x₀, f x - f x₀ ≤ K * ‖x - x₀‖) : ‖gradient φ x₀‖ ≤ K := by
  set g := gradient φ x₀ with hg
  have hline : HasDerivAt (fun s : ℝ => x₀ + s • g) g 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const g).const_add x₀
  have hφ' : HasFDerivAt φ (InnerProductSpace.toDual ℝ E g) (x₀ + (0 : ℝ) • g) := by
    rw [zero_smul, add_zero]
    exact hφ.hasGradientAt.hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ => φ (x₀ + s • g)) ⟪g, g⟫ 0 := by
    have := hφ'.comp_hasDerivAt (0 : ℝ) hline
    simpa [Function.comp_def] using this
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.1 hcomp).mono_left
    (nhdsGT_le_nhdsNE (0 : ℝ))
  have hcont : Tendsto (fun s : ℝ => x₀ + s • g) (𝓝[>] (0 : ℝ)) (𝓝 x₀) := by
    have : Tendsto (fun s : ℝ => x₀ + s • g) (𝓝 (0 : ℝ)) (𝓝 (x₀ + (0 : ℝ) • g)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      s⁻¹ • (φ (x₀ + (0 + s) • g) - φ (x₀ + (0 : ℝ) • g)) ≤ K * ‖g‖ := by
    filter_upwards [hcont.eventually hmin, hcont.eventually hlip, self_mem_nhdsWithin]
      with s h1 h2 hs
    simp only [Pi.sub_apply] at h1
    rw [zero_add, zero_smul, add_zero, smul_eq_mul]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hs)] at h2
    have hs' : (0 : ℝ) < s := hs
    rw [inv_mul_le_iff₀ hs']
    nlinarith
  have key := le_of_tendsto hslope hev
  rw [real_inner_self_eq_norm_sq] at key
  nlinarith [norm_nonneg g]

/-- The Gauss-curvature weight `g(ξ) = (1 + |ξ|²)^((n+1)/2)` is at least `1`. -/
theorem one_le_gaussWeight {E : Type*} [NormedAddCommGroup E] (k : ℕ) (ξ : E) :
    1 ≤ (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) + 1) / 2) :=
  Real.one_le_rpow (by nlinarith [norm_nonneg ξ]) (by positivity)

/-- The Gauss-curvature weight is monotone in `|ξ|`. -/
theorem gaussWeight_le {E : Type*} [NormedAddCommGroup E] (k : ℕ) {ξ : E} {M : ℝ}
    (h : ‖ξ‖ ≤ M) : (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) + 1) / 2) ≤ (1 + M ^ 2) ^ (((k : ℝ) + 1) / 2) := by
  have h0 := norm_nonneg ξ
  exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)

section Step1

variable {Γ : Set (EuclideanSpace ℝ (Fin n))} {e : EuclideanSpace ℝ (Fin n)}
  {J : EuclideanSpace ℝ (Fin (n - 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)} {lam₁ lam₂ R : ℝ}

theorem mem_ball_one_of_mem_ball_half {x : EuclideanSpace ℝ (Fin (n - 1))}
    (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (1 / 2)) :
    x ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 :=
  ball_subset_ball (by norm_num) hx

/-- **Step 1** (`cor3:step1`), lower bound: `v_e` satisfies `det D²v ≥ lam₁` on the ball of
radius `1/2` in the viscosity sense. -/
theorem detHessianGE_of_hasGaussCurvatureBetween (hlam₁ : 0 < lam₁)
    (hG : HasGaussCurvatureBetween Γ lam₁ lam₂) (he : ‖e‖ = 1) (hJ : ∀ y, ⟪J y, e⟫ = 0) :
    DetHessianGE (ball 0 (1 / 2)) (fun y => -height Γ e J y) lam₁ := by
  intro x₀ hx₀ φ hφ hmax
  have hmax' := (hmax.isLocalMax (isOpen_ball.mem_nhds hx₀)).isLocalMaxOn
    (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)
  have key := (hG e he J hJ x₀ (mem_ball_one_of_mem_ball_half hx₀) φ hφ).1 hmax'
  have h1 := one_le_gaussWeight n (gradient φ x₀)
  nlinarith

/-- **Step 1** (`cor3:step1`), upper bound: `v_e` satisfies
`det D²v ≤ lam₂ (1 + (2R)²)^((n+1)/2)` on the ball of radius `1/2` in the viscosity sense; the
gradient of a test function touching from below is at most `2R` (`lem:J` (b)). -/
theorem detHessianLE_of_hasGaussCurvatureBetween (hΓc : IsClosed Γ) (hΓ : Convex ℝ Γ)
    (hin : closedBall 0 1 ⊆ Γ) (hout : Γ ⊆ closedBall 0 R) (hR : 0 ≤ R) (hlam₂ : 0 ≤ lam₂)
    (hG : HasGaussCurvatureBetween Γ lam₁ lam₂) (he : ‖e‖ = 1) (hJ : ∀ y, ⟪J y, e⟫ = 0) :
    DetHessianLE (ball 0 (1 / 2)) (fun y => -height Γ e J y)
      (lam₂ * (1 + (2 * R) ^ 2) ^ (((n : ℝ) + 1) / 2)) := by
  intro x₀ hx₀ φ hφ hconv hmin
  have hloc := hmin.isLocalMin (isOpen_ball.mem_nhds hx₀)
  have hmin' := hloc.isLocalMinOn (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)
  have key := (hG e he J hJ x₀ (mem_ball_one_of_mem_ball_half hx₀) φ hφ).2 hconv hmin'
  have hlip := lipschitzOnWith_neg_height (A := ball 0 (1 / 2)) hΓc hΓ hin he hJ hout
    (by norm_num : (0 : ℝ) < 1 / 2) (fun x hx => by
      intro z hz
      rw [mem_ball_zero_iff] at hx ⊢
      rw [mem_ball] at hz
      have := norm_le_norm_add_norm_sub' z x
      rw [dist_eq_norm] at hz
      linarith)
  have hK : ((R / (1 / 2)).toNNReal : ℝ) = 2 * R := by
    rw [Real.coe_toNNReal _ (by positivity)]
    ring
  have hgrad : ‖gradient φ x₀‖ ≤ 2 * R := by
    refine norm_gradient_le_of_isLocalMin (f := fun y => -height Γ e J y) (by linarith)
      (hφ.differentiableAt (by simp)) hloc ?_
    filter_upwards [isOpen_ball.mem_nhds hx₀] with x hx
    have h := hlip.dist_le_mul x hx x₀ hx₀
    rw [hK, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have hw := gaussWeight_le n hgrad
  calc (fderiv ℝ (gradient φ) x₀).det
      ≤ lam₂ * (1 + ‖gradient φ x₀‖ ^ 2) ^ (((n : ℝ) + 1) / 2) := key
    _ ≤ lam₂ * (1 + (2 * R) ^ 2) ^ (((n : ℝ) + 1) / 2) :=
        mul_le_mul_of_nonneg_left hw hlam₂

end Step1

end MongeAmpere

end
