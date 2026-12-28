/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Smooth.BoundaryRegularity.DifferentiatedLogDet
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# All derivatives of a Monge–Ampère solution in a flat chart

Step S5 of the outline in `MongeAmpere/Dirichlet/Smooth/BoundaryRegularity/HolderClassAt.lean`. With
`Q = qOpBreg u G P` uniformly elliptic, `det Q = F`, `log F = L` and `u → 0` at the flat boundary
`{y p = 0}`:
* tangential derivatives: S4 (`tangential_deriv_holAt_two_of_det_eq`) for the first one; for higher
  orders the differentiated equation `linOp a b (∂_τ u) = h` (`linOp_dir_eq_ma_breg`, with
  `a = Q⁻¹`, `bₖ = -∑ aᵢⱼ Γₖᵢⱼ`) and the linear bootstrap S3 (`holAt_of_linear_bdry`);
* the normal–normal derivative from `det M = det M' + M_pp adj(M)_pp` (`det_expand_breg`).

## Main results

* `linOp_dir_eq_ma_breg`, `holAt_of_ma_bdry` (`u ∈ HolAt m` for every `m`).
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology InnerProductSpace
open scoped ContDiff RealInnerProductSpace

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- The differentiated chart equation at an interior point. -/
theorem linOp_dir_eq_ma_breg {u L : (E n) → ℝ} {G : Fin n → (E n) → (E n) →L[ℝ] (E n)}
    {P : (E n) → (E n) →L[ℝ] (E n)} {y : E n} (τ : E n) {μ : ℝ} (hμ : 0 < μ)
    (h3 : ContDiffAt ℝ 3 u y)
    (hΓ : ∀ k i j, DifferentiableAt ℝ (fun z => ⟪G k z (stdE i), stdE j⟫) y)
    (hPd : ∀ i j, DifferentiableAt ℝ (fun z => ⟪P z (stdE i), stdE j⟫) y)
    (hLd : DifferentiableAt ℝ L y)
    (hell : ∀ᶠ z in 𝓝 y, IsEllipticOp μ (qOpBreg u G P z))
    (hlog : ∀ᶠ z in 𝓝 y, Real.log (qOpBreg u G P z).det = L z) :
    linOp (fun z => Matrix.of fun i j => ⟪Ring.inverse (qOpBreg u G P z) (stdE i), stdE j⟫)
      (fun z => WithLp.toLp 2 (fun k => -∑ i, ∑ j,
        ⟪Ring.inverse (qOpBreg u G P z) (stdE i), stdE j⟫ * ⟪G k z (stdE i), stdE j⟫))
      (fun z => fderiv ℝ u z τ) y =
    fderiv ℝ L y τ + ∑ i, ∑ j, ⟪Ring.inverse (qOpBreg u G P y) (stdE i), stdE j⟫ *
      (∑ k, fderiv ℝ u y (stdE k) * fderiv ℝ (fun z => ⟪G k z (stdE i), stdE j⟫) y τ -
        fderiv ℝ (fun z => ⟪P z (stdE i), stdE j⟫) y τ) := by
  have hu2 : ContDiffAt ℝ 2 u y := h3.of_le (by norm_num)
  have hD2 : ∀ i j, DifferentiableAt ℝ (fun z => fderiv ℝ (fderiv ℝ u) z (stdE i) (stdE j)) y :=
    fun i j => by
      have h3' : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ u)) y :=
        (h3.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
      exact ((h3'.differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)).clm_apply
        (differentiableAt_const _)
  have hD1 : ∀ k, DifferentiableAt ℝ (fun z => fderiv ℝ u z (stdE k)) y := fun k =>
    (contDiffAt_dir_breg (k := 2) h3 _).differentiableAt (by norm_num)
  have hQf : ∀ i j, (fun z => ⟪qOpBreg u G P z (stdE i), stdE j⟫) = fun z =>
      fderiv ℝ (fderiv ℝ u) z (stdE i) (stdE j) -
        ∑ k, fderiv ℝ u z (stdE k) * ⟪G k z (stdE i), stdE j⟫ + ⟪P z (stdE i), stdE j⟫ :=
    fun i j => funext fun z => inner_qOpBreg u G P z _ _
  have hQder : ∀ i j, HasFDerivAt (fun z => ⟪qOpBreg u G P z (stdE i), stdE j⟫)
      (fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ u) z (stdE i) (stdE j)) y -
        ∑ k, (fderiv ℝ u y (stdE k) • fderiv ℝ (fun z => ⟪G k z (stdE i), stdE j⟫) y +
          ⟪G k y (stdE i), stdE j⟫ • fderiv ℝ (fun z => fderiv ℝ u z (stdE k)) y) +
        fderiv ℝ (fun z => ⟪P z (stdE i), stdE j⟫) y) y := fun i j => by
    rw [hQf i j]
    exact ((hD2 i j).hasFDerivAt.sub (HasFDerivAt.fun_sum fun k _ =>
      (hD1 k).hasFDerivAt.mul (hΓ k i j).hasFDerivAt)).add (hPd i j).hasFDerivAt
  have hJ := sum_inverse_mul_fderiv_breg τ hμ hell hlog (fun i j => (hQder i j).differentiableAt)
    hLd
  have hJ' : ∑ i, ∑ j, ⟪Ring.inverse (qOpBreg u G P y) (stdE i), stdE j⟫ *
      (fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ u) z (stdE i) (stdE j)) y τ -
        ∑ k, (fderiv ℝ (fun z => fderiv ℝ u z (stdE k)) y τ * ⟪G k y (stdE i), stdE j⟫ +
          fderiv ℝ u y (stdE k) * fderiv ℝ (fun z => ⟪G k z (stdE i), stdE j⟫) y τ) +
        fderiv ℝ (fun z => ⟪P z (stdE i), stdE j⟫) y τ) = fderiv ℝ L y τ := by
    rw [← hJ]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [(hQder i j).fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    congr 2
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have e3 : ∀ i j, fderiv ℝ (fderiv ℝ (fun z => fderiv ℝ u z τ)) y (stdE i) (stdE j) =
      fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ u) z (stdE i) (stdE j)) y τ := fun i j =>
    fderiv_fderiv_dir_breg h3 τ _ _
  have e4 : ∀ k, fderiv ℝ (fun z => fderiv ℝ u z τ) y (stdE k) =
      fderiv ℝ (fun z => fderiv ℝ u z (stdE k)) y τ := fun k =>
    fderiv_dir_comm_breg hu2 (stdE k) τ
  have := lin_alg_breg (fun i j => ⟪Ring.inverse (qOpBreg u G P y) (stdE i), stdE j⟫)
    (fun i j => fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ u) z (stdE i) (stdE j)) y τ)
    (fun i j => fderiv ℝ (fun z => ⟪P z (stdE i), stdE j⟫) y τ)
    (fun k i j => ⟪G k y (stdE i), stdE j⟫)
    (fun k i j => fderiv ℝ (fun z => ⟪G k z (stdE i), stdE j⟫) y τ)
    (fun k => fderiv ℝ u y (stdE k)) (fun k => fderiv ℝ (fun z => fderiv ℝ u z (stdE k)) y τ)
    (fderiv ℝ L y τ) hJ'
  simp only [stdE] at e3 e4 this ⊢
  simp only [linOp, Matrix.of_apply, e3, e4]
  exact this

/-- **Boundary regularity in a flat chart (S5).** -/
theorem holAt_of_ma_bdry [NeZero n] {p : Fin n} {x₀ : E n}
    (hx₀ : inner ℝ x₀ (stdE p) = (0 : ℝ)) {α μ c : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hμ : 0 < μ)
    (hc : 0 < c) {u L F : (E n) → ℝ} {G : Fin n → (E n) → (E n) →L[ℝ] (E n)}
    {P : (E n) → (E n) →L[ℝ] (E n)} (hu : HolAt (stdE p) α 2 u x₀)
    (hu0 : ∀ᶠ y in 𝓝 x₀, inner ℝ y (stdE p) = (0 : ℝ) →
      Tendsto u (𝓝[upperH (stdE p)] y) (𝓝 0))
    (hG : ∀ m k i j, HolAt (stdE p) α m (fun y => ⟪G k y (stdE i), stdE j⟫) x₀)
    (hP : ∀ m i j, HolAt (stdE p) α m (fun y => ⟪P y (stdE i), stdE j⟫) x₀)
    (hL : ∀ m, HolAt (stdE p) α m L x₀) (hF : ∀ m, HolAt (stdE p) α m F x₀)
    (hell : ∀ᶠ y in 𝓝[upperH (stdE p)] x₀, IsEllipticOp μ (qOpBreg u G P y))
    (hdet : ∀ᶠ y in 𝓝[upperH (stdE p)] x₀,
      (qOpBreg u G P y).det = F y ∧ Real.log (F y) = L y ∧ c ≤ F y) (m : ℕ) :
    HolAt (stdE p) α m u x₀ := by
  have hα₁' : α ≤ 1 := hα₁.le
  have he : ‖(stdE p : E n)‖ = 1 := norm_stdE_reg p
  set H : Set (E n) := upperH (stdE p) with hH
  set Q : (E n) → (E n) →L[ℝ] (E n) := qOpBreg u G P with hQ
  have hlog : ∀ᶠ y in 𝓝[H] x₀, Real.log (Q y).det = L y :=
    hdet.mono fun y hy => by rw [hy.1, hy.2.1]
  have hFc : ∀ᶠ y in 𝓝[H] x₀, c ≤ F y := hdet.mono fun y hy => hy.2.2
  have hQhol : ∀ k, HolAt (stdE p) α (k + 2) u x₀ → ∀ i j,
      HolAt (stdE p) α k (fun y => ⟪Q y (stdE i), stdE j⟫) x₀ := fun k hk i j =>
    (((hk.fderiv_fderiv hα₀ _ _).sub hα₀ hα₁' (HolAt.sum _ fun k' _ =>
      ((hk.2 _).mono_succ hα₀ hα₁').mul hα₀ hα₁' (hG k k' i j))).add (hP k i j)).congr'
      fun y => (inner_qOpBreg u G P y _ _).symm
  have hinv : ∀ᶠ y in 𝓝[H] x₀, ∀ i j, ⟪Ring.inverse (Q y) (stdE i), stdE j⟫ =
      (F y)⁻¹ * (opMat (Q y)).adjugate j i := by
    filter_upwards [hdet] with y hy i j
    have hne : (Q y).det ≠ 0 := by rw [hy.1]; exact (hc.trans_le hy.2.2).ne'
    rw [inner_ringInverse_eq_adjugate hne, hy.1]
  have hainv : ∀ k, (∀ i j, HolAt (stdE p) α k (fun y => ⟪Q y (stdE i), stdE j⟫) x₀) →
      ∀ i j, HolAt (stdE p) α k (fun y => ⟪Ring.inverse (Q y) (stdE i), stdE j⟫) x₀ := by
    intro k hk i j
    refine (((hF k).inv hα₀ hα₁' hc hFc).mul hα₀ hα₁'
      (HolAt.adjugate hα₀ hα₁' (M := fun y => opMat (Q y))
        (fun a b => (hk b a).congr' fun y => by simp [opMat]) j i)).congr ?_
    filter_upwards [hinv] with y hy
    exact (hy i j).symm
  suffices hk : ∀ k, HolAt (stdE p) α (k + 2) u x₀ from (hk m).mono hα₀ hα₁' (by omega)
  intro k
  induction k with
  | zero => exact hu
  | succ k ih =>
    have hQk := hQhol k ih
    -- tangential derivatives
    have htan : ∀ i, i ≠ p → HolAt (stdE p) α (k + 2) (fun y => fderiv ℝ u y (stdE i)) x₀ := by
      intro i hi
      obtain ⟨h2, h0⟩ := tangential_deriv_holAt_two_of_det_eq he hx₀
          (inner_stdE_breg hi) hα₀ hα₁ hμ hu hu0
        (fun k' a b => hG 1 k' a b) (fun a b => hP 1 a b) (hL 1) hell hlog (τ := stdE i)
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · subst hk0; exact h2
      have hc3 : ∀ᶠ y in 𝓝[H] x₀, ContDiffAt ℝ 3 u y :=
        (ih.eventually_contDiffAt hα₀).mono fun y hy => hy.of_le (by exact_mod_cast (by omega))
      have hΓd : ∀ᶠ y in 𝓝[H] x₀, ∀ kij : Fin n × Fin n × Fin n,
          DifferentiableAt ℝ (fun z => ⟪G kij.1 z (stdE kij.2.1), stdE kij.2.2⟫) y :=
        eventually_all.2 fun kij => (hG 1 kij.1 kij.2.1 kij.2.2).1
      have hPd : ∀ᶠ y in 𝓝[H] x₀, ∀ ij : Fin n × Fin n,
          DifferentiableAt ℝ (fun z => ⟪P z (stdE ij.1), stdE ij.2⟫) y :=
        eventually_all.2 fun ij => (hP 1 ij.1 ij.2).1
      have heq : ∀ᶠ y in 𝓝[H] x₀, linOp
          (fun z => Matrix.of fun i j => ⟪Ring.inverse (Q z) (stdE i), stdE j⟫)
          (fun z => WithLp.toLp 2 (fun k => -∑ i, ∑ j,
            ⟪Ring.inverse (Q z) (stdE i), stdE j⟫ * ⟪G k z (stdE i), stdE j⟫))
          (fun z => fderiv ℝ u z (stdE i)) y =
          fderiv ℝ L y (stdE i) + ∑ i', ∑ j, ⟪Ring.inverse (Q y) (stdE i'), stdE j⟫ *
            (∑ k, fderiv ℝ u y (stdE k) *
              fderiv ℝ (fun z => ⟪G k z (stdE i'), stdE j⟫) y (stdE i) -
              fderiv ℝ (fun z => ⟪P z (stdE i'), stdE j⟫) y (stdE i)) := by
        filter_upwards [hc3, hΓd, hPd, (hL 1).1,
          eventually_nhds_of_nhdsWithin_breg (isOpen_upperH _) hell,
          eventually_nhds_of_nhdsWithin_breg (isOpen_upperH _) hlog] with y h3 h4 h5 h6 h7 h8
        exact linOp_dir_eq_ma_breg (stdE i) hμ h3 (fun k a b => h4 (k, a, b))
          (fun a b => h5 (a, b)) h6 h7 h8
      have hella : ∀ᶠ y in 𝓝[H] x₀,
          (Matrix.of fun i j => ⟪Ring.inverse (Q y) (stdE i), stdE j⟫).IsSymm ∧
          ∀ ξ : E n, μ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j,
            (Matrix.of fun i j => ⟪Ring.inverse (Q y) (stdE i), stdE j⟫) i j * ξ i * ξ j := by
        filter_upwards [hell] with y hy
        have hm : (Matrix.of fun i j => ⟪Ring.inverse (Q y) (stdE i), stdE j⟫) =
            regCoeff (Q y) (Q y) := by
          ext a b; rw [regCoeff_self]; rfl
        rw [hm]
        exact ⟨regCoeff_isSymm hy hy hμ, fun ξ => (regCoeff_elliptic hy hy hμ ξ).1⟩
      have ha := hainv k hQk
      refine holAt_of_linear_bdry hx₀ hα₀ hα₁ hμ hella k (fun a b => (ha a b).congr' fun y => rfl)
        (fun k' => ((HolAt.sum Finset.univ fun a _ => HolAt.sum Finset.univ fun b _ =>
          (ha a b).mul hα₀ hα₁' (hG k k' a b)).neg hα₀ hα₁').congr' fun y => by simp)
        ?_ h2 h0 heq
      exact ((hL (k + 1)).2 _).add (HolAt.sum _ fun a _ => HolAt.sum _ fun b _ =>
        (ha a b).mul hα₀ hα₁' ((HolAt.sum _ fun k' _ => ((ih.2 _).mono_succ hα₀ hα₁').mul hα₀
          hα₁' ((hG (k + 1) k' a b).2 _)).sub hα₀ hα₁' ((hP (k + 1) a b).2 _)))
    -- the normal–normal derivative
    have hc2 : ∀ᶠ y in 𝓝[H] x₀, ContDiffAt ℝ 2 u y :=
      (ih.eventually_contDiffAt hα₀).mono fun y hy => hy.of_le (by exact_mod_cast (by omega))
    have hD2 : ∀ i j, ¬(i = p ∧ j = p) →
        HolAt (stdE p) α (k + 1) (fun y => fderiv ℝ (fderiv ℝ u) y (stdE i) (stdE j)) x₀ := by
      intro i j hij
      by_cases hj : j = p
      · have hi : i ≠ p := fun hi => hij ⟨hi, hj⟩
        refine ((htan i hi).2 (stdE j)).congr ?_
        filter_upwards [hc2] with y hyc
        rw [fderiv_fderiv_apply_breg hyc, (hyc.isSymmSndFDerivAt (by simp)).eq]
      · refine ((htan j hj).2 (stdE i)).congr ?_
        filter_upwards [hc2] with y hyc
        rw [fderiv_fderiv_apply_breg hyc]
    have hQk1 : ∀ i j, ¬(i = p ∧ j = p) →
        HolAt (stdE p) α (k + 1) (fun y => ⟪Q y (stdE i), stdE j⟫) x₀ := fun i j hij =>
      (((hD2 i j hij).sub hα₀ hα₁' (HolAt.sum _ fun k' _ =>
        (ih.2 _).mul hα₀ hα₁' (hG (k + 1) k' i j))).add (hP (k + 1) i j)).congr'
        fun y => (inner_qOpBreg u G P y _ _).symm
    set M : (E n) → Matrix (Fin n) (Fin n) ℝ := fun y => opMat (Q y) with hM
    have hMe : ∀ y a b, M y a b = ⟪Q y (stdE b), stdE a⟫ := fun y a b => by simp [hM, opMat]
    have hM' : ∀ a b, HolAt (stdE p) α (k + 1)
        (fun y => ((M y).updateRow p (Function.update (M y p) p 0)) a b) x₀ := by
      intro a b
      by_cases ha : a = p
      · subst ha
        by_cases hb : b = a
        · subst hb; exact (HolAt.const 0).congr' fun y => by simp
        · exact (hQk1 b a fun h => hb h.1).congr' fun y => by
            simp [Matrix.updateRow_apply, hb, hMe]
      · exact (hQk1 b a fun h => ha h.2).congr' fun y => by
          simp [Matrix.updateRow_apply, ha, hMe]
    have hadj : HolAt (stdE p) α (k + 1) (fun y => (M y).adjugate p p) x₀ := by
      have h := HolAt.det hα₀ hα₁' (M := fun y => (M y).updateRow p (Pi.single p 1))
        fun a b => by
          by_cases ha : a = p
          · subst ha
            exact (HolAt.const ((Pi.single a (1 : ℝ) : Fin n → ℝ) b)).congr' fun y => by simp
          · exact (hQk1 b a fun h => ha h.2).congr' fun y => by
              simp [Matrix.updateRow_apply, ha, hMe]
      exact h.congr' fun y => (Matrix.adjugate_apply _ _ _).symm
    have hadjlow : ∀ᶠ y in 𝓝[H] x₀, c * μ ≤ (M y).adjugate p p := by
      filter_upwards [hell, hdet, hinv] with y hy hyd hyi
      have h1 := (regCoeff_elliptic hy hy hμ (stdE p)).1
      rw [quad_stdE_breg, he, one_pow, mul_one, regCoeff_self] at h1
      have h2 := hyi p p
      simp only [stdE] at h2 h1
      rw [h2] at h1
      have hF0 : 0 < F y := hc.trans_le hyd.2.2
      have h3 : μ * F y ≤ (opMat (Q y)).adjugate p p := by
        have := mul_le_mul_of_nonneg_right h1 hF0.le
        rwa [mul_comm (F y)⁻¹, mul_assoc, inv_mul_cancel₀ hF0.ne', mul_one] at this
      have h4 : c * μ ≤ μ * F y := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hyd.2.2 hμ.le
      exact h4.trans h3
    set R : (E n) → ℝ := fun y =>
      (F y - ((M y).updateRow p (Function.update (M y p) p 0)).det) * ((M y).adjugate p p)⁻¹ +
        ∑ k', fderiv ℝ u y (stdE k') * ⟪G k' y (stdE p), stdE p⟫ - ⟪P y (stdE p), stdE p⟫
      with hRdef
    have hR : HolAt (stdE p) α (k + 1) R x₀ :=
      ((((hF (k + 1)).sub hα₀ hα₁' (HolAt.det hα₀ hα₁' hM')).mul hα₀ hα₁'
        (hadj.inv hα₀ hα₁' (mul_pos hc hμ) hadjlow)).add (HolAt.sum _ fun k' _ =>
          (ih.2 _).mul hα₀ hα₁' (hG (k + 1) k' p p))).sub hα₀ hα₁' (hP (k + 1) p p)
    refine holAt_succ_of_tangential_breg hα₀ hα₁' ih htan hR ?_
    filter_upwards [hdet, hadjlow] with y hyd hyl
    have hpos : (M y).adjugate p p ≠ 0 := (mul_pos hc hμ).trans_le hyl |>.ne'
    have hexp := det_expand_breg (M y) p
    rw [hM, det_opMat, hyd.1] at hexp
    have hpp : M y p p = fderiv ℝ (fderiv ℝ u) y (stdE p) (stdE p) -
        ∑ k', fderiv ℝ u y (stdE k') * ⟪G k' y (stdE p), stdE p⟫ + ⟪P y (stdE p), stdE p⟫ := by
      rw [hMe, hQ, inner_qOpBreg]
    simp only [hRdef]
    rw [← hM] at hexp
    rw [hexp, hpp]
    field_simp
    ring

end MongeAmpere

end
