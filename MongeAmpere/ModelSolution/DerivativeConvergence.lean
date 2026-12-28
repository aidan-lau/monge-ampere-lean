/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.ModelSolution.ThirdDerivativeBound
public import MongeAmpere.Basic.DerivativeLimit
public import MongeAmpere.ModelSolution.LinearizedEquation
import MongeAmpere.Convex.ConvexGeometry
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Lemma M, Step 6 (first part): convergence of `D^k w_j` on `Ω_ρ`

The convergence part of Step 6 of the proof of Lemma M (`w2p:lemM:step6`). For a sequence of
approximating domains `Ω^j = Ω^{τ_j}` (`τ_j > 0`, `τ_j → 0`) and solutions `w_j` of (F7) on them,
the bounds of Steps 3 and 5 make `D w_j`, `D² w_j` and `D³ w_j` equicontinuous on each `Ω_ρ`; with
`w_j → w` uniformly (display (wj)) this gives uniform convergence of the derivatives of order `≤ 3`
and `w ∈ C³(Ω)`.

The source's compactness argument (Arzelà–Ascoli, then identification of the limits along
subsequences) is replaced by the interpolation argument of `Basic/DerivativeLimit.lean`, which gives
the convergence of the whole sequence directly; the conclusions are the same.

Second and third derivatives are handled through the gradient and the Hessian
`D²w = fderiv (gradient w)`, `D³w ≅ fderiv (hessian w)` (`inner_fderiv_hessian_apply`), which
avoids operator norms on triply nested spaces of linear maps.

## Main results

* `lemMSeq_tendstoUniformlyOn`: `w_j → w` uniformly on `Ω_ρ`.
* `tendstoUniformlyOn_fderiv_approximatingSeq`, `tendstoUniformlyOn_hessian_approximatingSeq`,
  `tendstoUniformlyOn_fderiv_hessian_approximatingSeq`: uniform convergence of `D w_j`, `D² w_j`,
  `D³ w_j` on `Ω_ρ`.
* `lemMSeq_contDiffOn`: `w ∈ C³(Ω_ρ)`.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology InnerProductSpace
open scoped InnerProductSpace ContDiff

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-! ### Elementary facts -/

/-- `Ω_ρ` is open. -/
theorem isOpen_lemMInner {Ω : Set E} (hΩo : IsOpen Ω) (ρ : ℝ) :
    IsOpen {x ∈ Ω | ρ < infDist x (frontier Ω)} :=
  hΩo.inter (isOpen_lt continuous_const (continuous_infDist_pt _))

/-- `B_δ(x) ⊆ Ω_{ρ'}` for `x ∈ Ω_ρ`, `0 ≤ ρ'` and `ρ' + δ ≤ ρ`. -/
theorem ball_subset_lemMInner {Ω : Set E} (hΩo : IsOpen Ω) (hne : Ω ≠ univ) {ρ ρ' δ : ℝ}
    (hρ' : 0 ≤ ρ') (hδ : ρ' + δ ≤ ρ) {x : E} (hx : x ∈ {x ∈ Ω | ρ < infDist x (frontier Ω)}) :
    ball x δ ⊆ {x ∈ Ω | ρ' < infDist x (frontier Ω)} := by
  intro y hy
  have hd : dist y x < δ := hy
  refine ⟨MongeAmpere.ball_infDist_frontier_subset hΩo hne hx.1
    (show dist y x < infDist x (frontier Ω) by linarith [hx.2]), ?_⟩
  have := infDist_le_infDist_add_dist (x := x) (y := y) (s := frontier Ω)
  rw [dist_comm] at this
  linarith [hx.2]

/-- `Ω_ρ ⊆ Ω_{ρ'}` for `ρ' ≤ ρ`. -/
theorem lemMInner_mono {Ω : Set E} {ρ ρ' : ℝ} (h : ρ' ≤ ρ) :
    {x ∈ Ω | ρ < infDist x (frontier Ω)} ⊆ {x ∈ Ω | ρ' < infDist x (frontier Ω)} :=
  fun _ hx => ⟨hx.1, lt_of_le_of_lt h hx.2⟩

/-- The Hessian is the second derivative composed with the Riesz isometry. -/
theorem hessian_eq_comp (φ : E → ℝ) (x : E) :
    hessian φ x = ((toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap).comp
      (fderiv ℝ (fderiv ℝ φ) x) := by
  ext1 v
  rw [hessian_apply]
  rfl

/-- `‖D²φ(x)‖` computed with the second derivative or with the Hessian agree. -/
theorem norm_fderiv_fderiv_eq_norm_hessian (φ : E → ℝ) (x : E) :
    ‖fderiv ℝ (fderiv ℝ φ) x‖ = ‖hessian φ x‖ := by
  rw [hessian_eq_comp, LinearIsometry.norm_toContinuousLinearMap_comp]

/-- A vector whose inner products with unit vectors are at most `C ≥ 0` has norm at most `C`. -/
theorem norm_le_of_forall_unit_inner_le {z : E} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : E, ‖v‖ = 1 → ⟪z, v⟫_ℝ ≤ C) : ‖z‖ ≤ C := by
  rcases eq_or_ne z 0 with rfl | hz
  · simpa using hC
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 := h (‖z‖⁻¹ • z) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz'.ne'])
  rw [inner_smul_right, real_inner_self_eq_norm_sq] at h1
  have : ‖z‖⁻¹ * ‖z‖ ^ 2 = ‖z‖ := by field_simp
  linarith

/-- A unit vector of `ℝⁿ`, `n ≥ 1`. -/
theorem exists_unit_vector (hn : 1 ≤ n) : ∃ e : E, ‖e‖ = 1 :=
  ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩

/-- `‖D_e D²φ(x)‖ ≤ C` from `|D³φ(x)[e, u, v]| ≤ C` for unit `e`, `u`, `v`. -/
theorem norm_fderiv_hessian_le {φ : E → ℝ} {x : E} (hφ : ContDiffAt ℝ 3 φ x) {C : ℝ}
    (hC : 0 ≤ C)
    (h : ∀ e u v : E, ‖e‖ = 1 → ‖u‖ = 1 → ‖v‖ = 1 →
      |fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x e u v| ≤ C) :
    ‖fderiv ℝ (hessian φ) x‖ ≤ C :=
  opNorm_le_of_unit_norm₂ hC fun e u he hu => norm_le_of_forall_unit_inner_le hC fun v hv => by
    rw [inner_fderiv_hessian_apply hφ]
    exact (le_abs_self _).trans (h e u v he hu hv)

/-- `‖D_e D²φ(y) - D_e D²φ(x)‖ ≤ K` from `‖D²(D_e φ)(y) - D²(D_e φ)(x)‖ ≤ K` for unit `e`. -/
theorem norm_fderiv_hessian_sub_le {φ : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hφ : ContDiffOn ℝ 3 φ U) {x y : E} (hx : x ∈ U) (hy : y ∈ U) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ e : E, ‖e‖ = 1 → ‖fderiv ℝ (fderiv ℝ fun z => fderiv ℝ φ z e) y -
      fderiv ℝ (fderiv ℝ fun z => fderiv ℝ φ z e) x‖ ≤ K) :
    ‖fderiv ℝ (hessian φ) y - fderiv ℝ (hessian φ) x‖ ≤ K :=
  opNorm_le_of_unit_norm₂ hK fun e u he hu => norm_le_of_forall_unit_inner_le hK fun v hv => by
    have hxa := hφ.contDiffAt (hU.mem_nhds hx)
    have hya := hφ.contDiffAt (hU.mem_nhds hy)
    have heq : ⟪(fderiv ℝ (hessian φ) y - fderiv ℝ (hessian φ) x) e u, v⟫_ℝ =
        (fderiv ℝ (fderiv ℝ fun z => fderiv ℝ φ z e) y -
          fderiv ℝ (fderiv ℝ fun z => fderiv ℝ φ z e) x) u v := by
      simp only [sub_apply, inner_sub_left]
      rw [inner_fderiv_hessian_apply hya, inner_fderiv_hessian_apply hxa,
        fderiv_fderiv_dir_apply hU hφ hy, fderiv_fderiv_dir_apply hU hφ hx]
    rw [heq]
    refine (le_abs_self _).trans ?_
    have := ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (fderiv ℝ fun z => fderiv ℝ φ z e) y -
      fderiv ℝ (fderiv ℝ fun z => fderiv ℝ φ z e) x) u v
    rw [hu, hv, mul_one, mul_one, Real.norm_eq_abs] at this
    exact this.trans (h e he)

/-! ### The sequence -/

/-- The hypotheses on the approximating sequence of Lemma M, Step 6 (`w2p:lemM:step6`):
`τ_j > 0`, `τ_j → 0`, `Ω^j` a domain as in Step 1 at scale `τ_j` (`IsApproximatingDomain`) and `w_j`
the
solution of (F7) on `Ω^j` (`IsApproximatingSolution`). The source takes `τ_j = 1/(4j)`. -/
@[expose] def IsApproximatingSeq (Ω : Set E) (τ : ℕ → ℝ) (Ωs : ℕ → Set E) (ws : ℕ → E → ℝ) : Prop :=
  (∀ j, 0 < τ j) ∧ Tendsto τ atTop (𝓝 0) ∧ (∀ j, IsApproximatingDomain Ω (τ j) (Ωs j)) ∧
    ∀ j, IsApproximatingSolution (Ωs j) (ws j)

section Seq

variable {Ω : Set (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n) → ℝ} {τ : ℕ → ℝ}
  {Ωs : ℕ → Set (EuclideanSpace ℝ (Fin n))} {ws : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}

/-- Eventually in `j`, `τ_j < σ/(4n)` and `|w| ≤ σ/(8n)` on `∂Ω^j` (`j ≥ j₀(σ)`). -/
theorem IsApproximatingSeq.eventually (hBn : Ω ⊆ ball 0 n) (hw : IsWeakModelSolution Ω w)
    (hs : IsApproximatingSeq Ω τ Ωs ws) (hn : 1 ≤ n) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ j in atTop, τ j < σ / (4 * n) ∧ ∀ x ∈ frontier (Ωs j), |w x| ≤ σ / (8 * n) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨δ, hδ, hη⟩ := lemM_eq_wj_eta hBn hw (ε := σ / (8 * n)) (by positivity)
  have hm : 0 < min δ (σ / (4 * n)) := lt_min hδ (by positivity)
  filter_upwards [hs.2.1.eventually (Iio_mem_nhds hm)] with j hj
  exact ⟨lt_of_lt_of_le hj (min_le_right _ _),
    hη (τ j) (hs.1 j) (lt_of_lt_of_le hj (min_le_left _ _)).le (Ωs j) (hs.2.2.1 j)⟩

/-- Eventually in `j`, `Ω_ρ ⊆ Ω^j`. -/
theorem IsApproximatingSeq.eventually_subset (hs : IsApproximatingSeq Ω τ Ωs ws) (hn : 1 ≤ n)
    {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ᶠ j in atTop, {x ∈ Ω | ρ < infDist x (frontier Ω)} ⊆ Ωs j := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  filter_upwards [hs.2.1.eventually (Iio_mem_nhds (show (0 : ℝ) < ρ / (4 * n) by positivity))]
    with j hj
  exact (hs.2.2.1 j).2.2.2.2 ρ hρ0 hρ1 hj

/-- `w_j` is `C^∞` on the open set `Ω^j`. -/
theorem IsApproximatingSeq.contDiffOn (hs : IsApproximatingSeq Ω τ Ωs ws) (j : ℕ) :
    IsOpen (Ωs j) ∧ ContDiffOn ℝ ∞ (ws j) (Ωs j) :=
  ⟨(hs.2.2.1 j).1.1, (hs.2.2.2 j).1.mono subset_closure⟩

/-- Eventually in `j`, `w_j` is `C³` near every point of `Ω_ρ`. -/
theorem IsApproximatingSeq.eventually_contDiffAt (hs : IsApproximatingSeq Ω τ Ωs ws) (hn : 1 ≤ n)
    {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ᶠ j in atTop, ∀ x ∈ {x ∈ Ω | ρ < infDist x (frontier Ω)}, ContDiffAt ℝ 3 (ws j) x := by
  filter_upwards [hs.eventually_subset hn hρ0 hρ1] with j hj x hx
  obtain ⟨ho, hc⟩ := hs.contDiffOn j
  exact (hc.contDiffAt (ho.mem_nhds (hj hx))).of_le (by simp)

/-- **Display (wj) on `Ω_ρ`** (`w2p:lemM:step6`, L1071): `w_j → w` uniformly on `Ω_ρ`. -/
theorem lemMSeq_tendstoUniformlyOn (hn : 2 ≤ n) (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hB1 : ball 0 1 ⊆ Ω) (hBn : Ω ⊆ ball 0 n) (hw : IsWeakModelSolution Ω w)
    (hs : IsApproximatingSeq Ω τ Ωs ws) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    TendstoUniformlyOn ws w atTop {x ∈ Ω | ρ < infDist x (frontier Ω)} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hη⟩ := lemM_eq_wj_eta hBn hw (ε := ε / 2) (by positivity)
  filter_upwards [hs.2.1.eventually (Iio_mem_nhds hδ), hs.eventually_subset (by omega) hρ0 hρ1]
    with j hj hsub x hx
  have h := lemM_eq_wj hn hΩo hΩc hB1 hBn hw (hs.2.2.1 j) (hs.2.2.2 j) (η := ε / 2)
    (hη (τ j) (hs.1 j) hj.le (Ωs j) (hs.2.2.1 j)) x (hsub hx)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h.1, h.2.1]

/-! ### The three stages -/

/-- **Stage 1** (`w2p:lemM:step6`): `w` is differentiable on `Ω_ρ` and `D w_j → D w` uniformly
there. Equicontinuity of `D w_j` comes from `‖D² w_j‖ ≤ θ_{ρ/2}⁻¹` on `Ω_{ρ/2}` (Step 3). -/
theorem tendstoUniformlyOn_fderiv_approximatingSeq
    (hF8a : ∀ {n : ℕ} [NeZero n] {M : ℝ}, 1 ≤ M →
      ∃ C : ℝ, ∀ (U : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n) → ℝ),
        MongeAmpere.IsSmoothUniformlyConvexDomain U → ContDiffOn ℝ 4 v (closure U) →
        ConvexOn ℝ (closure U) v → (∀ x ∈ U, (fderiv ℝ (gradient v) x).det = 1) →
        (∀ x ∈ frontier U, v x = 0) → (∀ x ∈ U, |v x| + ‖gradient v x‖ ≤ M) →
        ∀ x ∈ U, |v x| * ‖fderiv ℝ (gradient v) x‖ ≤ C)
    (hn : 2 ≤ n) (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hB1 : ball 0 1 ⊆ Ω) (hBn : Ω ⊆ ball 0 n) (hw : IsWeakModelSolution Ω w)
    (hs : IsApproximatingSeq Ω τ Ωs ws) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (∀ x ∈ {x ∈ Ω | ρ < infDist x (frontier Ω)}, DifferentiableAt ℝ w x) ∧
      TendstoUniformlyOn (fun j => fderiv ℝ (ws j)) (fderiv ℝ w) atTop
        {x ∈ Ω | ρ < infDist x (frontier Ω)} := by
  have : NeZero n := ⟨by omega⟩
  have hne : Ω ≠ univ := MongeAmpere.ne_univ_of_isBounded (isBounded_ball.subset hBn)
  have hσ0 : 0 < ρ / 2 := by positivity
  have hσ1 : ρ / 2 < 1 := by linarith
  have hUV : ∀ x ∈ {x ∈ Ω | ρ < infDist x (frontier Ω)},
      ball x (ρ / 2) ⊆ {x ∈ Ω | ρ / 2 < infDist x (frontier Ω)} :=
    fun x hx => ball_subset_lemMInner hΩo hne hσ0.le (by linarith) hx
  obtain ⟨θ, hθ0, -, hstep3⟩ := exists_approximant_hessian_elliptic hF8a hn hσ0 hσ1
  refine tendstoUniformlyOn_fderiv_of_equicontinuous (isOpen_lemMInner hΩo ρ) hσ0 hUV
    (lemMSeq_tendstoUniformlyOn hn hΩo hΩc hB1 hBn hw hs hσ0 hσ1) ?_ ?_
  · filter_upwards [hs.eventually_contDiffAt (by omega) hσ0 hσ1] with j hj y hy
    exact (hj y hy).differentiableAt (by simp)
  · refine equicontinuous_of_norm_fderiv_le hσ0 hUV (K := θ⁻¹) ?_
    filter_upwards [hs.eventually_contDiffAt (by omega) hσ0 hσ1,
      hs.eventually hBn hw (by omega) hσ0] with j hj hj' y hy
    refine ⟨MongeAmpere.differentiableAt_fderiv ((hj y hy).of_le (by norm_num)), ?_⟩
    rw [norm_fderiv_fderiv_eq_norm_hessian]
    exact (hstep3 Ω hΩo hΩc hB1 hBn w hw (τ j) hj'.1 (Ωs j) (hs.2.2.1 j) (ws j) (hs.2.2.2 j)
      hj'.2 y hy).2.1

/-- The gradients converge uniformly where the derivatives do. -/
theorem tendstoUniformlyOn_gradient_of_fderiv {f : ℕ → E → ℝ} {g : E → ℝ} {s : Set E}
    (h : TendstoUniformlyOn (fun j => fderiv ℝ (f j)) (fderiv ℝ g) atTop s) :
    TendstoUniformlyOn (fun j => gradient (f j)) (gradient g) atTop s :=
  (toDual ℝ E).symm.isometry.uniformContinuous.comp_tendstoUniformlyOn h

/-- **Stage 2** (`w2p:lemM:step6`): `∇w` is differentiable on `Ω_ρ` and `D² w_j → D² w`
uniformly there. Equicontinuity of `D² w_j` comes from the bound on `D³ w_j` on `Ω_{ρ/2}`
(Step 5 at `ρ/2`). -/
theorem tendstoUniformlyOn_hessian_approximatingSeq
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
    (hn : 2 ≤ n) (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hB1 : ball 0 1 ⊆ Ω) (hBn : Ω ⊆ ball 0 n) (hw : IsWeakModelSolution Ω w)
    (hs : IsApproximatingSeq Ω τ Ωs ws) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (∀ x ∈ {x ∈ Ω | ρ < infDist x (frontier Ω)}, DifferentiableAt ℝ (gradient w) x) ∧
      TendstoUniformlyOn (fun j => hessian (ws j)) (hessian w) atTop
        {x ∈ Ω | ρ < infDist x (frontier Ω)} := by
  have : NeZero n := ⟨by omega⟩
  have hne : Ω ≠ univ := MongeAmpere.ne_univ_of_isBounded (isBounded_ball.subset hBn)
  have hσ0 : 0 < ρ / 2 := by positivity
  have hσ1 : ρ / 2 < 1 := by linarith
  have hUV : ∀ x ∈ {x ∈ Ω | ρ < infDist x (frontier Ω)},
      ball x (ρ / 2) ⊆ {x ∈ Ω | ρ / 2 < infDist x (frontier Ω)} :=
    fun x hx => ball_subset_lemMInner hΩo hne hσ0.le (by linarith) hx
  obtain ⟨_, C, -, -, hstep5⟩ := exists_approximant_third_deriv_bound hF8a hF8b hF9 hn hσ0 hσ1
  have hg := tendstoUniformlyOn_gradient_of_fderiv
    (tendstoUniformlyOn_fderiv_approximatingSeq hF8a hn hΩo hΩc hB1 hBn hw hs hσ0 hσ1).2
  refine tendstoUniformlyOn_fderiv_of_equicontinuous (isOpen_lemMInner hΩo ρ) hσ0 hUV hg ?_ ?_
  · filter_upwards [hs.eventually_contDiffAt (by omega) hσ0 hσ1] with j hj y hy
    exact MongeAmpere.differentiableAt_gradient ((hj y hy).of_le (by norm_num))
  · refine equicontinuous_of_norm_fderiv_le hσ0 hUV (f := fun j => hessian (ws j))
      (K := max C 0) ?_
    filter_upwards [hs.eventually_contDiffAt (by omega) hσ0 hσ1,
      hs.eventually hBn hw (by omega) (show 0 < ρ / 2 / 2 by positivity)] with j hj hj' y hy
    refine ⟨differentiableAt_hessian (hj y hy), ?_⟩
    refine norm_fderiv_hessian_le (hj y hy) (le_max_right _ _) fun e u v he hu hv => ?_
    exact ((hstep5 Ω hΩo hΩc hB1 hBn w hw (τ j) hj'.1 (Ωs j) (hs.2.2.1 j) (ws j)
      (hs.2.2.2 j) hj'.2 y hy e he).1 u v hu hv).trans (le_max_left _ _)

/-- **Stage 3** (`w2p:lemM:step6`): `D²w` is differentiable on `Ω_ρ` and `D³ w_j → D³ w`
uniformly there (in the form `fderiv (hessian ·)`). Equicontinuity of `D³ w_j` comes from the
Hölder bound of Step 5 on the balls `B_{ρ/6}(x₀)`, `x₀ ∈ Ω_ρ`. -/
theorem tendstoUniformlyOn_fderiv_hessian_approximatingSeq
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
    (hn : 2 ≤ n) (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hB1 : ball 0 1 ⊆ Ω) (hBn : Ω ⊆ ball 0 n) (hw : IsWeakModelSolution Ω w)
    (hs : IsApproximatingSeq Ω τ Ωs ws) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (∀ x ∈ {x ∈ Ω | ρ < infDist x (frontier Ω)}, DifferentiableAt ℝ (hessian w) x) ∧
      TendstoUniformlyOn (fun j => fderiv ℝ (hessian (ws j))) (fderiv ℝ (hessian w)) atTop
        {x ∈ Ω | ρ < infDist x (frontier Ω)} := by
  have : NeZero n := ⟨by omega⟩
  have hne : Ω ≠ univ := MongeAmpere.ne_univ_of_isBounded (isBounded_ball.subset hBn)
  have hσ0 : 0 < ρ / 2 := by positivity
  have hσ1 : ρ / 2 < 1 := by linarith
  have hUV : ∀ x ∈ {x ∈ Ω | ρ < infDist x (frontier Ω)},
      ball x (ρ / 2) ⊆ {x ∈ Ω | ρ / 2 < infDist x (frontier Ω)} :=
    fun x hx => ball_subset_lemMInner hΩo hne hσ0.le (by linarith) hx
  obtain ⟨α, C, hα0, -, hstep5⟩ := exists_approximant_third_deriv_bound hF8a hF8b hF9 hn hρ0 hρ1
  obtain ⟨e₀, he₀⟩ := exists_unit_vector (n := n) (by omega)
  refine tendstoUniformlyOn_fderiv_of_equicontinuous (isOpen_lemMInner hΩo ρ) hσ0 hUV
    (tendstoUniformlyOn_hessian_approximatingSeq hF8a hF8b hF9 hn hΩo hΩc hB1 hBn hw hs hσ0 hσ1).2 ?_ ?_
  · filter_upwards [hs.eventually_contDiffAt (by omega) hσ0 hσ1] with j hj y hy
    exact differentiableAt_hessian (hj y hy)
  · refine equicontinuous_of_holder (U := {x ∈ Ω | ρ < infDist x (frontier Ω)})
      (r := ρ / 6) (by positivity) hα0 (K := C) (f := fun j => fderiv ℝ (hessian (ws j))) ?_
    filter_upwards [hs.eventually_subset (by omega) hσ0 hσ1,
      hs.eventually hBn hw (by omega) hσ0] with j hsub hj' x hx y hy
    obtain ⟨ho, hc⟩ := hs.contDiffOn j
    have hc3 : ContDiffOn ℝ 3 (ws j) (Ωs j) := hc.of_le (by simp)
    have hy2 : y ∈ Ωs j := hsub (ball_subset_lemMInner hΩo hne hσ0.le
      (show ρ / 2 + ρ / 2 ≤ ρ by linarith) hx
      (ball_subset_ball (show ρ / 6 ≤ ρ / 2 by linarith) hy))
    have hx2 : x ∈ Ωs j := hsub (lemMInner_mono (show ρ / 2 ≤ ρ by linarith) hx)
    have hH := hstep5 Ω hΩo hΩc hB1 hBn w hw (τ j) hj'.1 (Ωs j) (hs.2.2.1 j) (ws j)
      (hs.2.2.2 j) hj'.2 x hx
    have hxx : x ∈ ball x (ρ / 6) := mem_ball_self (by positivity)
    have hK0 : 0 ≤ C * dist y x ^ α :=
      le_trans (ContinuousLinearMap.opNorm_nonneg _) ((hH e₀ he₀).2 y hy x hxx)
    exact norm_fderiv_hessian_sub_le ho hc3 hx2 hy2 hK0 fun e he => (hH e he).2 y hy x hxx

/-- The derivative is the Riesz transform of the gradient. -/
theorem fderiv_eq_toDual_gradient (f : E → ℝ) :
    fderiv ℝ f = fun x => toDual ℝ E (gradient f x) := by
  funext x
  exact ((toDual ℝ E).apply_symm_apply (fderiv ℝ f x)).symm

/-- **`w ∈ C³(Ω_ρ)`** (`w2p:lemM:step6`, L1075): from the three stages. -/
theorem lemMSeq_contDiffOn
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
    (hn : 2 ≤ n) (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hB1 : ball 0 1 ⊆ Ω) (hBn : Ω ⊆ ball 0 n) (hw : IsWeakModelSolution Ω w)
    (hs : IsApproximatingSeq Ω τ Ωs ws) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ContDiffOn ℝ 3 w {x ∈ Ω | ρ < infDist x (frontier Ω)} := by
  set U := {x ∈ Ω | ρ < infDist x (frontier Ω)}
  have hU : IsOpen U := isOpen_lemMInner hΩo ρ
  have h1 := tendstoUniformlyOn_fderiv_approximatingSeq hF8a hn hΩo hΩc hB1 hBn hw hs hρ0 hρ1
  have h2 := tendstoUniformlyOn_hessian_approximatingSeq hF8a hF8b hF9 hn hΩo hΩc hB1 hBn hw hs hρ0 hρ1
  have h3 := tendstoUniformlyOn_fderiv_hessian_approximatingSeq hF8a hF8b hF9 hn hΩo hΩc hB1 hBn hw hs hρ0 hρ1
  have hcont : ContinuousOn (fderiv ℝ (hessian w)) U := by
    refine h3.2.continuousOn (Eventually.frequently ?_)
    filter_upwards [hs.eventually_subset (by omega) hρ0 hρ1] with j hsub x hx
    obtain ⟨ho, hc⟩ := hs.contDiffOn j
    have h4 : ContDiffAt ℝ 4 (ws j) x := (hc.contDiffAt (ho.mem_nhds (hsub hx))).of_le (by simp)
    have hg : ContDiffAt ℝ 3 (gradient (ws j)) x :=
      (toDual ℝ E).symm.contDiff.contDiffAt.comp x (h4.fderiv_right (m := 3) (by norm_num))
    have hh : ContDiffAt ℝ 2 (hessian (ws j)) x := hg.fderiv_right (m := 2) (by norm_num)
    exact (hh.fderiv_right (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  have hH : ContDiffOn ℝ (0 + 1) (hessian w) U :=
    (contDiffOn_succ_iff_fderiv_of_isOpen hU).2
      ⟨fun x hx => (h3.1 x hx).differentiableWithinAt, by simp, contDiffOn_zero.2 hcont⟩
  have hG : ContDiffOn ℝ (1 + 1) (gradient w) U :=
    (contDiffOn_succ_iff_fderiv_of_isOpen hU).2
      ⟨fun x hx => (h2.1 x hx).differentiableWithinAt, by simp, by simpa using hH⟩
  have hD : ContDiffOn ℝ 2 (fderiv ℝ w) U := by
    rw [fderiv_eq_toDual_gradient]
    exact (toDual ℝ E).contDiff.comp_contDiffOn (by simpa [one_add_one_eq_two] using hG)
  have h : ContDiffOn ℝ (2 + 1) w U :=
    (contDiffOn_succ_iff_fderiv_of_isOpen hU).2
      ⟨fun x hx => (h1.1 x hx).differentiableWithinAt, by simp, hD⟩
  exact h

/-- **`w ∈ C³(Ω)`** (`w2p:lemM:step6`, L1080). -/
theorem lemMSeq_contDiffOn_domain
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
    (hn : 2 ≤ n) (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hB1 : ball 0 1 ⊆ Ω) (hBn : Ω ⊆ ball 0 n) (hw : IsWeakModelSolution Ω w)
    (hs : IsApproximatingSeq Ω τ Ωs ws) : ContDiffOn ℝ 3 w Ω := by
  have : NeZero n := ⟨by omega⟩
  have hne : Ω ≠ univ := MongeAmpere.ne_univ_of_isBounded (isBounded_ball.subset hBn)
  refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
  have hd := MongeAmpere.infDist_frontier_pos hΩo hne hx
  set ρ : ℝ := min (infDist x (frontier Ω) / 2) (1 / 2)
  have hρ0 : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ1 : ρ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨{x ∈ Ω | ρ < infDist x (frontier Ω)}, isOpen_lemMInner hΩo ρ,
    ⟨hx, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩, ?_⟩
  exact (lemMSeq_contDiffOn hF8a hF8b hF9 hn hΩo hΩc hB1 hBn hw hs hρ0 hρ1).mono
    inter_subset_right

end Seq

end MongeAmpere

end
