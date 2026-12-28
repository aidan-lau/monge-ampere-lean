/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.EvansKrylov.WeakHarnack
public import MongeAmpere.Elliptic.EvansKrylov.Supergradient
import MongeAmpere.Elliptic.EvansKrylov.GaussianBarrier
import MongeAmpere.Elliptic.EvansKrylov.Directions
import MongeAmpere.Elliptic.EvansKrylov.MeasureEstimate
import MongeAmpere.Viscosity.ClassicalSolution
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.InteriorEvansKrylov
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Krylov boundary lemma, basic tools

Step B1 of the global `C^{2,α}` estimate along the continuity path.

* `traceComp_eq_sum_eigen`, `traceComp_nonneg_of_inner_nonneg`, `abs_traceComp_le`: the trace
  `tr (a H)` against a self-adjoint `H` in an eigenbasis of `H`; nonnegativity for `H ≥ 0` and
  the bound `|tr (a H)| ≤ n Lam ‖H‖` for an elliptic (not necessarily symmetric) `a`.
* `nonneg_of_traceComp_neg`: the classical strict minimum principle.
* `annulus_lower_bound`: Hopf-type barrier on the annulus `B_r(y) \ B̄_{r/18}(y)`: a supersolution
  `tr (a D²v) ≤ F` with `v ≥ 0` on `∂B_r(y)` and `v ≥ μ ≥ 0` on `B̄_{r/18}(y)` satisfies
  `v(x) ≥ κ μ (r - |x - y|) / r - F r (r - |x - y|) / (n lam)` in the annulus.
* `weak_harnack_lower`: the weak Harnack inequality (`lintegral_rpow_le_of_super_scaled`) for
  `tr (a D²v) ≤ F`, in the form "large `L^ε` mean on `B_{r/9}(y)` ⟹ large infimum on `B̄_{r/9}(y)`".
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace ENNReal

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- `tr (a H) = Σᵢ μᵢ ⟪a bᵢ, bᵢ⟫` in an orthonormal eigenbasis `(bᵢ, μᵢ)` of a self-adjoint `H`. -/
theorem traceComp_eq_sum_eigen {H : E →L[ℝ] E} (hH : IsSelfAdjoint H) (a : E →L[ℝ] E) :
    ∃ (b : OrthonormalBasis (Fin n) ℝ E) (μ : Fin n → ℝ), (∀ i, ⟪H (b i), b i⟫ = μ i) ∧
      traceComp a H = ∑ i, μ i * ⟪a (b i), b i⟫ := by
  have hT : (H : E →ₗ[ℝ] E).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hH
  have hn : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  set b := hT.eigenvectorBasis hn with hb
  set μ := hT.eigenvalues hn with hμ
  have hHb : ∀ i, H (b i) = μ i • b i := fun i => by
    have := hT.apply_eigenvectorBasis hn i
    convert this using 2
  refine ⟨b, μ, fun i => ?_, ?_⟩
  · rw [hHb i, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i]; ring
  · rw [traceComp_eq_sum_inner a H b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hHb i, map_smul, real_inner_smul_right, real_inner_comm]

/-- `tr (a H) ≥ 0` for `H ≥ 0` and `a` elliptic with `lam ≥ 0`. -/
theorem traceComp_nonneg_of_inner_nonneg {lam Lam : ℝ} (hlam : 0 ≤ lam) {a H : E →L[ℝ] E}
    (ha : EllipticCoeff lam Lam a) (hH : IsSelfAdjoint H) (hpos : ∀ v, 0 ≤ ⟪H v, v⟫) :
    0 ≤ traceComp a H := by
  obtain ⟨b, μ, hμ, heq⟩ := traceComp_eq_sum_eigen hH a
  rw [heq]
  refine Finset.sum_nonneg fun i _ => mul_nonneg ((hμ i) ▸ hpos (b i)) ?_
  exact le_trans (mul_nonneg hlam (sq_nonneg _)) (ha (b i)).1

/-- `|tr (a H)| ≤ n Lam ‖H‖` for self-adjoint `H` and elliptic `a` (`lam ≥ 0`). -/
theorem abs_traceComp_le {lam Lam : ℝ} (hlam : 0 ≤ lam) {a H : E →L[ℝ] E}
    (ha : EllipticCoeff lam Lam a) (hH : IsSelfAdjoint H) :
    |traceComp a H| ≤ n * Lam * ‖H‖ := by
  obtain ⟨b, μ, hμ, heq⟩ := traceComp_eq_sum_eigen hH a
  rw [heq]
  have hb : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
  have h1 : ∀ i, |μ i * ⟪a (b i), b i⟫| ≤ ‖H‖ * Lam := fun i => by
    have hq := ha (b i)
    rw [hb i, one_pow, mul_one, mul_one] at hq
    have hμi : |μ i| ≤ ‖H‖ := by rw [← hμ i]; exact abs_inner_apply_le_norm H (hb i) (hb i)
    rw [abs_mul, abs_of_nonneg (hlam.trans hq.1)]
    exact mul_le_mul hμi hq.2 (hlam.trans hq.1) (norm_nonneg _)
  calc |∑ i, μ i * ⟪a (b i), b i⟫| ≤ ∑ i, |μ i * ⟪a (b i), b i⟫| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ‖H‖ * Lam := Finset.sum_le_sum fun i _ => h1 i
    _ = n * Lam * ‖H‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Strict minimum principle.** On a bounded open `V`, if `w` is continuous on `closure V`,
`C²` in `V` with `tr (a D²w) < 0` for some elliptic `a` at each point, and `w ≥ 0` on `∂V`, then
`w ≥ 0` on `closure V`. -/
theorem nonneg_of_traceComp_neg {lam Lam : ℝ} (hlam : 0 ≤ lam) {V : Set E} (hVo : IsOpen V)
    (hVb : Bornology.IsBounded V) {w : E → ℝ} (hwc : ContinuousOn w (closure V))
    (hw2 : ∀ x ∈ V, ContDiffAt ℝ 2 w x)
    (hL : ∀ x ∈ V, ∃ a, EllipticCoeff lam Lam a ∧ traceComp a (hessian w x) < 0)
    (hbd : ∀ x ∈ frontier V, 0 ≤ w x) : ∀ x ∈ closure V, 0 ≤ w x := by
  intro x hx
  obtain ⟨x₀, hx₀, hmin⟩ := hVb.isCompact_closure.exists_isMinOn ⟨x, hx⟩ hwc
  have hx₀f : x₀ ∈ frontier V := by
    by_contra hnf
    have hx₀V : x₀ ∈ V := by
      rw [closure_eq_self_union_frontier] at hx₀
      exact hx₀.resolve_right hnf
    have hloc : IsLocalMin w x₀ :=
      hmin.isLocalMin (mem_of_superset (hVo.mem_nhds hx₀V) subset_closure)
    obtain ⟨a, ha, hneg⟩ := hL x₀ hx₀V
    have := traceComp_nonneg_of_inner_nonneg hlam ha (isSelfAdjoint_hessian (hw2 x₀ hx₀V))
      (fun v => hessian_inner_nonneg_of_isLocalMin (hw2 x₀ hx₀V) hloc v)
    linarith
  exact (hbd x₀ hx₀f).trans (isMinOn_iff.mp hmin x hx)

/-- Hessian of a translate. -/
theorem hessian_comp_sub_const {f : E → ℝ} (y x : E) (hf : ContDiffAt ℝ 2 f (x - y)) :
    hessian (fun z => f (z - y)) x = hessian f (x - y) := by
  have hc : ContinuousAt (fun z : E => z - y) x := (continuous_sub_right y).continuousAt
  have hev : gradient (fun z => f (z - y)) =ᶠ[𝓝 x] fun z => gradient f (z - y) := by
    filter_upwards [hc.eventually (eventually_differentiableAt hf)] with z hz
    have h1 : fderiv ℝ (fun z => f (z - y)) z = fderiv ℝ f (z - y) := by
      have := hz.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const y)
      simpa [Function.comp_def] using this.fderiv
    simp only [gradient, h1]
  rw [hessian_def, hev.fderiv_eq, hessian_def]
  have := (differentiableAt_gradient hf).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
  simpa [Function.comp_def] using this.fderiv

/-- The quadratic `k / 2 |x - y|² + b` has Hessian `k • id`. -/
theorem hessian_quad (k b : ℝ) (y x : E) :
    hessian (fun z : E => k / 2 * ‖z - y‖ ^ 2 + b) x = k • ContinuousLinearMap.id ℝ E := by
  have h := hessian_quadratic k b (0 : E) y x
  simpa using h

theorem contDiff_quad (k b : ℝ) (y : E) : ContDiff ℝ 2 (fun z : E => k / 2 * ‖z - y‖ ^ 2 + b) :=
  (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).add contDiff_const

/-- `tr (a D²(k/2 |x - y|² + b)) ≤ k n lam` for `k ≤ 0`. -/
theorem traceComp_hessian_quad_le {lam Lam : ℝ} {a : E →L[ℝ] E} (ha : EllipticCoeff lam Lam a)
    {k : ℝ} (hk : k ≤ 0) (b : ℝ) (y x : E) :
    traceComp a (hessian (fun z : E => k / 2 * ‖z - y‖ ^ 2 + b) x) ≤ k * (n * lam) := by
  rw [hessian_quad, traceComp_smul_right]
  exact mul_le_mul_of_nonpos_left (le_traceComp_id ha) hk

/-- The annulus barrier `ψ(x) = A (e^{-γ |x - y|² / r²} - e^{-γ})`. -/
noncomputable def annulusBarrier (A γ r : ℝ) (y x : E) : ℝ :=
  gaussianBarrier (-A) (Real.exp (-γ)) (γ / r ^ 2) (x - y)

theorem annulusBarrier_eq (A γ r : ℝ) (y x : E) :
    annulusBarrier A γ r y x = A * (Real.exp (-(γ / r ^ 2) * ‖x - y‖ ^ 2) - Real.exp (-γ)) := by
  simp only [annulusBarrier, gaussianBarrier]; ring

theorem contDiff_annulusBarrier (A γ r : ℝ) (y : E) : ContDiff ℝ 2 (annulusBarrier A γ r y) := by
  have : annulusBarrier A γ r y = fun x =>
      A * (Real.exp (-(γ / r ^ 2) * ‖x - y‖ ^ 2) - Real.exp (-γ)) := by
    funext x; exact annulusBarrier_eq A γ r y x
  rw [this]
  exact contDiff_const.mul ((Real.contDiff_exp.comp (contDiff_const.mul
    ((contDiff_id.sub contDiff_const).norm_sq ℝ))).sub contDiff_const)

theorem traceComp_hessian_annulusBarrier (A γ r : ℝ) (y x : E) (a : E →L[ℝ] E) :
    traceComp a (hessian (annulusBarrier A γ r y) x) =
      2 * A * (γ / r ^ 2) * Real.exp (-(γ / r ^ 2) * ‖x - y‖ ^ 2) *
        (2 * (γ / r ^ 2) * ⟪a (x - y), x - y⟫ - traceComp a (ContinuousLinearMap.id ℝ E)) := by
  have hg : ContDiff ℝ 2 (gaussianBarrier (n := n) (-A) (Real.exp (-γ)) (γ / r ^ 2)) := by
    unfold gaussianBarrier
    exact contDiff_const.sub (contDiff_const.mul
      (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ))))
  have h := hessian_comp_sub_const (f := gaussianBarrier (n := n) (-A) (Real.exp (-γ))
    (γ / r ^ 2)) y x hg.contDiffAt
  rw [show annulusBarrier A γ r y = fun z => gaussianBarrier (n := n) (-A) (Real.exp (-γ))
    (γ / r ^ 2) (z - y) from rfl, h, traceComp_hessian_gaussianBarrier]
  ring

/-- Lower bound for the annulus barrier: `A (e^{-γ t²/r²} - e^{-γ}) ≥ γ e^{-γ} (r - t) / r`. -/
theorem annulus_exp_lower {γ A r t : ℝ} (hγ : 0 ≤ γ) (hA : 1 ≤ A) (hr : 0 < r) (ht0 : 0 ≤ t)
    (htr : t ≤ r) :
    γ * Real.exp (-γ) * ((r - t) / r) ≤
      A * (Real.exp (-(γ / r ^ 2) * t ^ 2) - Real.exp (-γ)) := by
  set s : ℝ := 1 - t ^ 2 / r ^ 2 with hs
  have h1 : -(γ / r ^ 2) * t ^ 2 = -γ + γ * s := by rw [hs]; field_simp; ring
  have h3 : (r - t) / r ≤ s := by
    rw [hs, div_le_iff₀ hr]
    have : t ^ 2 / r ^ 2 * r = t ^ 2 / r := by field_simp
    rw [sub_mul, this, one_mul]
    have : t ^ 2 / r ≤ t := by rw [div_le_iff₀ hr]; nlinarith
    linarith
  have h4 : 0 ≤ (r - t) / r := div_nonneg (by linarith) hr.le
  have he0 := Real.exp_pos (-γ)
  have h2 : 1 + γ * s ≤ Real.exp (γ * s) := by
    have := Real.add_one_le_exp (γ * s); linarith
  have hγs : 0 ≤ γ * s := mul_nonneg hγ (h4.trans h3)
  rw [h1, Real.exp_add]
  have h5 : Real.exp (-γ) * Real.exp (γ * s) - Real.exp (-γ) =
      Real.exp (-γ) * (Real.exp (γ * s) - 1) := by ring
  rw [h5]
  have h6 : 0 ≤ Real.exp (-γ) * (Real.exp (γ * s) - 1) :=
    mul_nonneg he0.le (by linarith)
  calc γ * Real.exp (-γ) * ((r - t) / r) = Real.exp (-γ) * (γ * ((r - t) / r)) := by ring
    _ ≤ Real.exp (-γ) * (γ * s) := by gcongr
    _ ≤ Real.exp (-γ) * (Real.exp (γ * s) - 1) := by gcongr; linarith
    _ ≤ A * (Real.exp (-γ) * (Real.exp (γ * s) - 1)) := le_mul_of_one_le_left h6 hA

/-- The annulus barrier is a strict subsolution off `B_{r/18}(y)` when `γ lam / 162 > n Lam`. -/
theorem traceComp_hessian_annulusBarrier_nonneg {lam Lam : ℝ} (hlam : 0 ≤ lam) {a : E →L[ℝ] E}
    (ha : EllipticCoeff lam Lam a) {A γ r : ℝ} (hA : 0 ≤ A) (hγ : 0 ≤ γ) (hr : 0 < r)
    (hγlam : n * Lam ≤ γ * lam / 162) {y z : E} (hz : r / 18 ≤ ‖z - y‖) :
    0 ≤ traceComp a (hessian (annulusBarrier A γ r y) z) := by
  rw [traceComp_hessian_annulusBarrier]
  have hq : lam * ‖z - y‖ ^ 2 ≤ ⟪a (z - y), z - y⟫ := (ha (z - y)).1
  have htr := traceComp_id_le ha
  have hr2 : r ^ 2 / 324 ≤ ‖z - y‖ ^ 2 := by
    have h0 : 0 ≤ r / 18 := by positivity
    have := pow_le_pow_left₀ h0 hz 2
    calc r ^ 2 / 324 = (r / 18) ^ 2 := by ring
      _ ≤ _ := this
  have h3 : 2 * (γ / r ^ 2) * (lam * (r ^ 2 / 324)) = γ * lam / 162 := by
    field_simp; ring
  have hγr : 0 ≤ 2 * (γ / r ^ 2) := by positivity
  have h4 : 2 * (γ / r ^ 2) * (lam * (r ^ 2 / 324)) ≤ 2 * (γ / r ^ 2) * ⟪a (z - y), z - y⟫ :=
    mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left hr2 hlam) hq) hγr
  have h5 : 0 ≤ 2 * (γ / r ^ 2) * ⟪a (z - y), z - y⟫ -
      traceComp a (ContinuousLinearMap.id ℝ E) := by linarith
  have h6 : 0 ≤ 2 * A * (γ / r ^ 2) * Real.exp (-(γ / r ^ 2) * ‖z - y‖ ^ 2) := by positivity
  exact mul_nonneg h6 h5

/-- The frontier of the annulus `B_r(y) \ B̄_{r/18}(y)` lies on the two spheres. -/
theorem frontier_annulus_cases {y z : E} {r : ℝ}
    (hz : z ∈ frontier (ball y r \ closedBall y (r / 18))) :
    ‖z - y‖ = r ∨ (z ∈ closedBall y (r / 18) ∧ r / 18 ≤ ‖z - y‖) := by
  set V : Set E := ball y r \ closedBall y (r / 18) with hV
  have hVo : IsOpen V := isOpen_ball.sdiff isClosed_closedBall
  have hzc : z ∈ closure V := frontier_subset_closure hz
  have hzr : ‖z - y‖ ≤ r := by
    have := ((closure_mono sdiff_subset).trans closure_ball_subset_closedBall) hzc
    rwa [mem_closedBall, dist_eq_norm] at this
  have hz18 : r / 18 ≤ ‖z - y‖ := by
    have hcl : closure V ⊆ {w | r / 18 ≤ dist w y} := by
      refine closure_minimal (fun w hw => ?_) (isClosed_le continuous_const
        (continuous_id.dist continuous_const))
      have := hw.2
      rw [mem_closedBall, not_le] at this
      exact this.le
    have := hcl hzc
    rwa [mem_ofPred_eq, dist_eq_norm] at this
  have hzV : z ∉ V := by
    intro hzV
    have := hz.2; rw [hVo.interior_eq] at this; exact this hzV
  by_cases hzb : z ∈ ball y r
  · exact Or.inr ⟨by by_contra hc; exact hzV ⟨hzb, hc⟩, hz18⟩
  · left
    rw [mem_ball, dist_eq_norm, not_lt] at hzb; linarith

/-- **Annulus barrier** (Hopf). -/
theorem annulus_lower_bound [NeZero n] {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (y : E) (r F μ : ℝ) (v : E → ℝ) (a : E → E →L[ℝ] E), 0 < r → 0 ≤ F →
      0 ≤ μ → ContinuousOn v (closedBall y r) → (∀ x ∈ ball y r, ContDiffAt ℝ 2 v x) →
      (∀ x ∈ sphere y r, 0 ≤ v x) → (∀ x ∈ closedBall y (r / 18), μ ≤ v x) →
      (∀ x ∈ ball y r, EllipticCoeff lam Lam (a x) ∧ traceComp (a x) (hessian v x) ≤ F) →
      ∀ x ∈ ball y r, r / 18 < ‖x - y‖ →
        κ * μ * (r - ‖x - y‖) / r - F * r * (r - ‖x - y‖) / (n * lam) ≤ v x := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hLam0 : 0 < Lam := hlam.trans_le hLam
  set γ : ℝ := 162 * n * Lam / lam + 1 with hγ
  have hγ0 : 0 < γ := by positivity
  have hγlam : n * Lam ≤ γ * lam / 162 := by
    rw [hγ, add_mul, div_mul_cancel₀ _ hlam.ne']; linarith
  have he1 : Real.exp (-γ) < Real.exp (-(γ / 324)) := Real.exp_lt_exp.2 (by linarith)
  have he2 : Real.exp (-(γ / 324)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have he0 := Real.exp_pos (-γ)
  set D : ℝ := Real.exp (-(γ / 324)) - Real.exp (-γ) with hD
  have hD0 : 0 < D := by linarith
  have hD1 : D ≤ 1 := by linarith
  set A : ℝ := 1 / D with hA
  have hA1 : 1 ≤ A := by rw [hA, le_div_iff₀ hD0]; linarith
  have hA0 : 0 < A := by linarith
  refine ⟨γ * Real.exp (-γ), by positivity, ?_⟩
  intro y r F μ v a hr hF hμ hvc hv2 hv0 hvμ hLv x hx hxr
  set ψ : E → ℝ := annulusBarrier A γ r y with hψ
  have hψeq : ∀ z, ψ z = A * (Real.exp (-(γ / r ^ 2) * ‖z - y‖ ^ 2) - Real.exp (-γ)) :=
    fun z => annulusBarrier_eq A γ r y z
  set k : ℝ := -(1 / (n * lam)) with hk
  have hk0 : k ≤ 0 := by
    rw [hk, neg_nonpos]; positivity
  have hknl : k * (n * lam) = -1 := by rw [hk]; field_simp
  set χ : E → ℝ := fun z => k / 2 * ‖z - y‖ ^ 2 + r ^ 2 / (2 * n * lam) with hχ
  have hχeq : ∀ z, χ z = (r ^ 2 - ‖z - y‖ ^ 2) / (2 * n * lam) := fun z => by
    simp only [hχ, hk]; field_simp; ring
  have hχc : ContDiff ℝ 2 χ := contDiff_quad k _ y
  have hψc : ContDiff ℝ 2 ψ := contDiff_annulusBarrier A γ r y
  set V : Set E := ball y r \ closedBall y (r / 18) with hV
  have hVo : IsOpen V := isOpen_ball.sdiff isClosed_closedBall
  have hVb : Bornology.IsBounded V := isBounded_ball.subset sdiff_subset
  have hclV : closure V ⊆ closedBall y r :=
    (closure_mono sdiff_subset).trans closure_ball_subset_closedBall
  have hxV : x ∈ V := ⟨hx, by rw [mem_closedBall, dist_eq_norm, not_le]; exact hxr⟩
  have hmain : ∀ η : ℝ, 0 < η → μ * ψ x - (F + η) * χ x ≤ v x := by
    intro η hη
    set w : E → ℝ := fun z => v z + ((F + η) * χ z + (-μ) * ψ z) with hw
    have hrest : ContDiff ℝ 2 (fun z => (F + η) * χ z + (-μ) * ψ z) :=
      (contDiff_const.mul hχc).add (contDiff_const.mul hψc)
    have hwV : ∀ z ∈ V, ContDiffAt ℝ 2 w z := fun z hz =>
      (hv2 z hz.1).add hrest.contDiffAt
    have hcmp := nonneg_of_traceComp_neg (lam := lam) (Lam := Lam) hlam.le hVo hVb (w := w)
      ((hvc.mono hclV).add hrest.continuous.continuousOn) hwV ?_ ?_ x (subset_closure hxV)
    · simp only [hw] at hcmp; linarith
    · intro z hz
      obtain ⟨haz, hLz⟩ := hLv z hz.1
      refine ⟨a z, haz, ?_⟩
      have hzy : r / 18 ≤ ‖z - y‖ := by
        have := hz.2; rw [mem_closedBall, dist_eq_norm, not_le] at this; exact this.le
      rw [hw, hessian_add (hv2 z hz.1) hrest.contDiffAt,
        hessian_add (contDiff_const.mul hχc).contDiffAt (contDiff_const.mul hψc).contDiffAt,
        hessian_const_mul hχc.contDiffAt, hessian_const_mul hψc.contDiffAt,
        traceComp_add_right, traceComp_add_right, traceComp_smul_right, traceComp_smul_right]
      have hχt : traceComp (a z) (hessian χ z) ≤ -1 := by
        have := traceComp_hessian_quad_le haz hk0 (r ^ 2 / (2 * n * lam)) y z
        rwa [hknl] at this
      have hψt : 0 ≤ traceComp (a z) (hessian ψ z) :=
        traceComp_hessian_annulusBarrier_nonneg hlam.le haz hA0.le hγ0.le hr hγlam hzy
      have hFη : 0 ≤ F + η := by linarith
      have h7 : (F + η) * traceComp (a z) (hessian χ z) ≤ (F + η) * (-1) :=
        mul_le_mul_of_nonneg_left hχt hFη
      have h8 : 0 ≤ μ * traceComp (a z) (hessian ψ z) := mul_nonneg hμ hψt
      linarith
    · intro z hz
      have hFη : 0 ≤ F + η := by linarith
      simp only [hw]
      rcases frontier_annulus_cases hz with hzs | ⟨hzin, hz18⟩
      · have hψz : ψ z = 0 := by
          rw [hψeq, hzs]
          have : -(γ / r ^ 2) * r ^ 2 = -γ := by field_simp
          rw [this, sub_self, mul_zero]
        have hχz0 : χ z = 0 := by rw [hχeq, hzs, sub_self, zero_div]
        have := hv0 z (by rw [mem_sphere, dist_eq_norm, hzs])
        rw [hψz, hχz0]; linarith
      · have hzr : ‖z - y‖ ≤ r := by
          have := mem_closedBall.1 hzin; rw [dist_eq_norm] at this
          linarith [show r / 18 ≤ r by linarith]
        have hχz : 0 ≤ χ z := by
          rw [hχeq]
          have : ‖z - y‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzr 2
          exact div_nonneg (by linarith) (by positivity)
        have hψz : ψ z ≤ 1 := by
          rw [hψeq]
          have h1 : Real.exp (-(γ / r ^ 2) * ‖z - y‖ ^ 2) ≤ Real.exp (-(γ / 324)) := by
            refine Real.exp_le_exp.2 ?_
            have h0 : 0 ≤ r / 18 := by positivity
            have h2 : (r / 18) ^ 2 ≤ ‖z - y‖ ^ 2 := pow_le_pow_left₀ h0 hz18 2
            have h3 : γ / r ^ 2 * (r / 18) ^ 2 = γ / 324 := by field_simp; ring
            have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ γ / r ^ 2 by positivity)
            linarith
          have : A * (Real.exp (-(γ / r ^ 2) * ‖z - y‖ ^ 2) - Real.exp (-γ)) ≤ A * D :=
            mul_le_mul_of_nonneg_left (by rw [hD]; linarith) hA0.le
          rwa [hA, one_div_mul_cancel hD0.ne'] at this
        have h1 := hvμ z hzin
        have h9 : 0 ≤ (F + η) * χ z := mul_nonneg hFη hχz
        have h10 : μ * ψ z ≤ μ := mul_le_of_le_one_right hμ hψz
        linarith
  -- evaluate the barriers at `x`
  set t : ℝ := ‖x - y‖ with ht
  have htr : t < r := by rw [ht, ← dist_eq_norm]; exact hx
  have ht0 : 0 ≤ t := norm_nonneg _
  have hψx : γ * Real.exp (-γ) * ((r - t) / r) ≤ ψ x := by
    rw [hψeq]; exact annulus_exp_lower hγ0.le hA1 hr ht0 htr.le
  have hχx : χ x ≤ r * (r - t) / (n * lam) := by
    rw [hχeq, ← ht, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : r ^ 2 - t ^ 2 ≤ 2 * r * (r - t) := by nlinarith
    have h2 : 0 ≤ n * lam := by positivity
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    have h4 : 2 * r * (r - t) * (n * lam) = r * (r - t) * (2 * n * lam) := by ring
    linarith
  set K : ℝ := r * (r - t) / (n * lam) with hK
  have hK0 : 0 ≤ K := div_nonneg (mul_nonneg hr.le (by linarith)) (by positivity)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hη : 0 < ε / (K + 1) := div_pos hε (by linarith)
  have h1 := hmain (ε / (K + 1)) hη
  have h2 : μ * (γ * Real.exp (-γ) * ((r - t) / r)) ≤ μ * ψ x := mul_le_mul_of_nonneg_left hψx hμ
  have h3 : (F + ε / (K + 1)) * χ x ≤ (F + ε / (K + 1)) * K :=
    mul_le_mul_of_nonneg_left hχx (by positivity)
  have h4 : ε / (K + 1) * K ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  have h5 : γ * Real.exp (-γ) * μ * (r - t) / r = μ * (γ * Real.exp (-γ) * ((r - t) / r)) := by
    ring
  have h6 : F * r * (r - t) / (n * lam) = F * K := by rw [hK]; ring
  have h7 : (F + ε / (K + 1)) * K = F * K + ε / (K + 1) * K := by ring
  rw [h5, h6]
  linarith

/-- The `L^ε` mean against a lower bound for the infimum. -/
private theorem real_of_ennreal_bound {X ε P ω C' c : ℝ} (hX : 0 < X) (_hε : 0 < ε) (hP : 0 < P)
    (hω : 0 < ω) (hC' : 0 ≤ C') (hc : 0 < c) (hcε : c ^ ε = ω / (4 * (C' + 1)))
    (h : X ^ ε * (P * ω) ≤ 2 * C' * (P * (c * X) ^ ε)) : False := by
  rw [Real.mul_rpow hc.le hX.le, hcε] at h
  have hXε : 0 < X ^ ε := Real.rpow_pos_of_pos hX ε
  have h1 : X ^ ε * P * ω ≤ X ^ ε * P * ω * (C' / (2 * (C' + 1))) := by
    have : 2 * C' * (P * (ω / (4 * (C' + 1)) * X ^ ε)) =
        X ^ ε * P * ω * (C' / (2 * (C' + 1))) := by field_simp; ring
    linarith
  have h2 : C' / (2 * (C' + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have h3 : 0 < X ^ ε * P * ω := by positivity
  nlinarith

/-- **Weak Harnack, lower form.** A nonnegative supersolution `tr (a D²v) ≤ F` in `B_r(y)` whose
`L^ε` mean over `B_{r/9}(y)` is at least `X^ε / 2` satisfies `v ≥ c X - F r² / (2 n lam)` on
`B̄_{r/9}(y)`. -/
theorem weak_harnack_lower [NeZero n] {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ (y : E) (r F X : ℝ) (v : E → ℝ) (a : E → E →L[ℝ] E),
      0 < r → 0 ≤ F → 0 < X → ContinuousOn v (closedBall y r) →
      (∀ x ∈ ball y r, ContDiffAt ℝ 2 v x) → (∀ x ∈ closedBall y r, 0 ≤ v x) →
      (∀ x ∈ ball y r, EllipticCoeff lam Lam (a x) ∧ traceComp (a x) (hessian v x) ≤ F) →
      ENNReal.ofReal (X ^ ε) * volume (ball y (r / 9)) ≤
        2 * ∫⁻ x in ball y (r / 9), ENNReal.ofReal (v x ^ ε) →
      ∀ x ∈ closedBall y (r / 9), c * X - F * r ^ 2 / (2 * n * lam) ≤ v x := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  obtain ⟨ε, C, hε, hC, hWH⟩ := lintegral_rpow_le_of_super_scaled (n := n) (Lam := Lam) hlam
  set ω : ℝ := (volume (ball (0 : E) 1)).toReal with hω
  have hω0 : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  set C' : ℝ := C.toReal with hC'
  have hC'0 : 0 ≤ C' := ENNReal.toReal_nonneg
  set c : ℝ := (ω / (4 * (C' + 1))) ^ (1 / ε) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hcε : c ^ ε = ω / (4 * (C' + 1)) := by
    rw [hc, ← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one]
  refine ⟨ε, c, hε, hc0, ?_⟩
  intro y r F X v a hr hF hX hvc hv2 hv0 hLv hint x hx
  by_contra hlt
  push Not at hlt
  set k : ℝ := -(F / (n * lam)) with hk
  have hk0 : k ≤ 0 := by rw [hk, neg_nonpos]; positivity
  have hknl : k * (n * lam) = -F := by rw [hk]; field_simp
  set q : E → ℝ := fun z => k / 2 * ‖z - y‖ ^ 2 + F * r ^ 2 / (2 * n * lam) with hq
  have hqeq : ∀ z, q z = F * (r ^ 2 - ‖z - y‖ ^ 2) / (2 * n * lam) := fun z => by
    simp only [hq, hk]; field_simp; ring
  have hqc : ContDiff ℝ 2 q := contDiff_quad k _ y
  set u : E → ℝ := fun z => v z + q z with hu
  set m : ℝ := c * X with hm
  have hm0 : 0 < m := mul_pos hc0 hX
  have h9 : 9 * (r / 9) = r := by ring
  have hρ : 0 < r / 9 := by positivity
  have hqx : q x ≤ F * r ^ 2 / (2 * n * lam) := by
    rw [hqeq]
    have : F * (r ^ 2 - ‖x - y‖ ^ 2) ≤ F * r ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖x - y‖]) hF
    exact div_le_div_of_nonneg_right this (by positivity)
  have hxr : x ∈ closedBall y (9 * (r / 9)) :=
    closedBall_subset_closedBall (by linarith) hx
  have key := hWH y (r / 9) hρ u ?_ ?_ ?_ ?_ m hm0 ⟨x, hx, ?_⟩
  · -- contradiction
    have hmono : ∫⁻ z in ball y (r / 9), ENNReal.ofReal (v z ^ ε) ≤
        ∫⁻ z in ball y (r / 9), ENNReal.ofReal (u z ^ ε) := by
      refine setLIntegral_mono' measurableSet_ball fun z hz => ENNReal.ofReal_le_ofReal ?_
      have hzr : z ∈ closedBall y r :=
        closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hz)
      have hqz : 0 ≤ q z := by
        rw [hqeq]
        have : ‖z - y‖ ^ 2 ≤ r ^ 2 := by
          have := mem_closedBall.1 hzr; rw [dist_eq_norm] at this
          exact pow_le_pow_left₀ (norm_nonneg _) this 2
        exact div_nonneg (mul_nonneg hF (by linarith)) (by positivity)
      exact Real.rpow_le_rpow (hv0 z hzr) (by simp only [hu]; linarith) hε.le
    have hvol : volume (ball y (r / 9)) = ENNReal.ofReal ((r / 9) ^ n * ω) := by
      rw [Measure.addHaar_ball_of_pos volume y hρ, finrank_euclideanSpace_fin,
        ENNReal.ofReal_mul (by positivity), hω, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    have hCeq : C = ENNReal.ofReal C' := (ENNReal.ofReal_toReal hC).symm
    have h1 := hint.trans ((mul_le_mul_right hmono 2).trans (mul_le_mul_right key 2))
    have hL : ENNReal.ofReal (X ^ ε) * volume (ball y (r / 9)) =
        ENNReal.ofReal (X ^ ε * ((r / 9) ^ n * ω)) := by
      rw [hvol, ← ENNReal.ofReal_mul (Real.rpow_nonneg hX.le ε)]
    have hR : 2 * (C * ENNReal.ofReal ((r / 9) ^ n * m ^ ε)) =
        ENNReal.ofReal (2 * C' * ((r / 9) ^ n * (c * X) ^ ε)) := by
      rw [hCeq, ← ENNReal.ofReal_mul hC'0, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul (by norm_num), hm, mul_assoc]
    rw [hL, hR, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    exact real_of_ennreal_bound hX hε (by positivity) hω0 hC'0 hc0 hcε h1
  · rw [h9]; exact fun z hz => ((hv2 z hz).add hqc.contDiffAt).contDiffWithinAt
  · rw [h9]; exact hvc.add hqc.continuous.continuousOn
  · rw [h9]
    intro z hz
    have hqz : 0 ≤ q z := by
      rw [hqeq]
      have : ‖z - y‖ ^ 2 ≤ r ^ 2 := by
        have := mem_closedBall.1 hz; rw [dist_eq_norm] at this
        exact pow_le_pow_left₀ (norm_nonneg _) this 2
      exact div_nonneg (mul_nonneg hF (by linarith)) (by positivity)
    simp only [hu]; linarith [hv0 z hz]
  · rw [h9]
    intro z hz
    obtain ⟨haz, hLz⟩ := hLv z hz
    refine ⟨a z, haz, ?_⟩
    rw [hu, hessian_add (hv2 z hz) hqc.contDiffAt, traceComp_add_right]
    have := traceComp_hessian_quad_le haz hk0 (F * r ^ 2 / (2 * n * lam)) y z
    rw [hknl] at this
    linarith
  · simp only [hu]; linarith

end MongeAmpere

end
