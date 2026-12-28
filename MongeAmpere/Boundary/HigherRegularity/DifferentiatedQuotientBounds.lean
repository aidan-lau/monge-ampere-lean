/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.HigherRegularity.ThirdDerivativeHolder
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Uniform estimates for quotients of the differentiated chart equation -/

public section

open Set Filter Finset Matrix Metric
open scoped NNReal Topology

namespace MongeAmpere

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

set_option hygiene false in
local notation "e" => (fun k : Fin d => (EuclideanSpace.single k (1 : ℝ) : E))

/-- A bounded directional Hölder derivative of each coefficient and forcing term controls the
forcing of the quotient equation uniformly as the tangent step tends to zero. The coefficient
translation preserves both the common ellipticity and the Hölder estimates. -/
theorem exists_differentiated_chart_quotient_bounds {U W : Set E} (hW : IsOpen W) (hUW : U ⊆ W)
    {α K : ℝ≥0} (hα : 0 < α) (v : E) {q F : E → ℝ} (a : E → Mat) (b : E → Fin d → ℝ)
    (hq : HolderNormLE 2 α W q K) {lam : ℝ}
    (hell : ∀ x ∈ W, (a x - lam • (1 : Mat)).PosSemidef)
    (hEq : ∀ x ∈ W, (∑ i, ∑ j, a x i j * hessianMatrix q x i j) +
      (∑ k, b x k * fderiv ℝ q x (e k)) = F x)
    (hA : ∀ i j, HolderNormLE 0 α W (fun x => a x i j) K)
    (hB : ∀ k, HolderNormLE 0 α W (fun x => b x k) K)
    (hQv : HolderNormLE 0 α W (fun x => fderiv ℝ q x v) K)
    (hQg : ∀ k, HolderNormLE 0 α W (fun x => fderiv ℝ q x (e k)) K)
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) W)
    (hb : ∀ k, ContDiffOn ℝ 1 (fun x => b x k) W)
    (hF : ContDiffOn ℝ 1 F W)
    (hDa : ∀ i j, HolderNormLE 0 α W (fun x => fderiv ℝ (fun y => a y i j) x v) K)
    (hDb : ∀ k, HolderNormLE 0 α W (fun x => fderiv ℝ (fun y => b y k) x v) K)
    (hDF : HolderNormLE 0 α W (fun x => fderiv ℝ F x v) K) :
    ∃ Kf : ℝ≥0, ∀ {t : ℝ}, t ≠ 0 →
      (∀ x ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, x + s • (t • v) ∈ W) →
      let Q (x : E) := t⁻¹ • (q (x + t • v) - q x)
      (∀ x ∈ U, |Q x| ≤ K) ∧
      ∃ (at' : E → Mat) (bt' : E → E) (rhs : E → ℝ),
        (∀ x ∈ U, (at' x - lam • (1 : Mat)).PosSemidef) ∧
        (∀ i j, HolderNormLE 0 α U (fun x => at' x i j) K) ∧
        (∀ k, HolderNormLE 0 α U (fun x => bt' x k) K) ∧
        HolderNormLE 0 α U rhs Kf ∧
        ∀ x ∈ U, (∑ i, ∑ j, at' x i j * hessianMatrix Q x i j) +
          (∑ k, bt' x k * fderiv ℝ Q x (e k)) = rhs x := by
  let Kf : ℝ≥0 := (K + ∑ _i : Fin d, ∑ _j : Fin d, 2 * K * K) + ∑ _k : Fin d, 2 * K * K
  refine ⟨Kf, fun {t} ht hseg => ?_⟩
  intro Q
  let z (x : E) := x + t • v
  let at' (x : E) := a (z x)
  let bt' (x : E) : E := WithLp.toLp 2 (b (z x))
  let Δ (p : E → ℝ) (x : E) := t⁻¹ * (p (z x) - p x)
  let rhs (x : E) := Δ F x -
    (∑ i, ∑ j, Δ (fun y => a y i j) x * hessianMatrix q x i j) -
    (∑ k, Δ (fun y => b y k) x * fderiv ℝ q x (e k))
  have hz : MapsTo z U W := fun x hx => by
    simpa only [z, one_smul] using hseg x hx 1 ⟨zero_le_one, le_rfl⟩
  have hΔ (p : E → ℝ) (hp : ContDiffOn ℝ 1 p W)
      (hDp : HolderNormLE 0 α W (fun x => fderiv ℝ p x v) K) :
      HolderNormLE 0 α U (Δ p) K :=
    holderZero_directional_quotient hα hW hp ht hseg hDp
  have hQ : HolderNormLE 0 α U Q K := hΔ q (hq.1.of_le (by norm_num)) hQv
  have hR₁ := holderZero_sum hα univ fun i _ => holderZero_sum hα univ fun j _ =>
    holderZero_mul hα (hΔ _ (ha i j) (hDa i j))
      (holderZero_mono (holderZero_hessian_entry hα hq i j) hUW)
  have hR₂ := holderZero_sum hα univ fun k _ =>
    holderZero_mul hα (hΔ _ (hb k) (hDb k)) (holderZero_mono (hQg k) hUW)
  have hR : HolderNormLE 0 α U rhs Kf := by
    simpa only [rhs, sub_eq_add_neg] using
      holderZero_add hα (holderZero_add hα (hΔ _ hF hDF) (holderZero_neg hα hR₁))
        (holderZero_neg hα hR₂)
  refine ⟨holderZero_abs_le hQ, at', bt', rhs, fun x hx => hell _ (hz hx),
    fun i j => holderZero_translate hα (hA i j) (t • v) hz,
    fun k => holderZero_translate hα (hB k) (t • v) hz, hR, fun x hx => ?_⟩
  have hqx := (hq.1 x (hUW hx)).contDiffAt (hW.mem_nhds (hUW hx))
  have hqz := (hq.1 (z x) (hz hx)).contDiffAt (hW.mem_nhds (hz hx))
  exact differentiated_chart_quotient_equation a b hqx hqz fun y hy => by
    rcases Set.mem_insert_iff.1 hy with rfl | hy
    · exact hEq _ (hUW hx)
    · rw [Set.mem_singleton_iff] at hy
      subst y
      exact hEq _ (hz hx)

set_option hygiene false in
local notation "halfBall" => (fun n : Fin d => fun r : ℝ => ball (0 : E) r ∩ {x | 0 < x n})

/-- The within-closure first derivative along a tangent vector has zero trace on a flat face
where the underlying solution vanishes. -/
theorem directionalWithin_eq_zero_on_flat_face (n : Fin d) (r : ℝ) {v : E} (hv : v n = 0)
    {f : E → ℝ} (hf : ContDiffOn ℝ 1 f (closure (halfBall n r)))
    (hflat : ∀ x ∈ ball 0 r, x n = 0 → f x = 0) {x : E} (hx : x ∈ ball 0 r)
    (hn : x n = 0) : fderivWithin ℝ f (closure (halfBall n r)) x v = 0 := by
  let w (s : ℝ) := x + s • v
  have hw : HasDerivAt w v 0 := by
    simpa only [w, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hw₀ : w 0 = x := by simp [w]
  have hnormal (s : ℝ) : w s n = 0 := by simp [w, PiLp.add_apply, PiLp.smul_apply, hv, hn]
  have hwB : ∀ᶠ s in 𝓝 (0 : ℝ), w s ∈ ball 0 r :=
    hw.continuousAt.tendsto.eventually (by rw [hw₀]; exact isOpen_ball.mem_nhds hx)
  have hwS : ∀ᶠ s in 𝓝 (0 : ℝ), w s ∈ closure (halfBall n r) := hwB.mono fun s hs =>
    halfBall_closed_face_subset_closure n r ⟨hs, (hnormal s).symm.le⟩
  have hxS := halfBall_closed_face_subset_closure n r ⟨hx, hn.symm.le⟩
  have hd := ((hf x hxS).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
    |>.comp_hasDerivAt_of_eq 0 hw hwS hw₀.symm
  have he : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 (0 : ℝ)] f ∘ w :=
    hwB.mono fun s hs => (hflat (w s) hs (hnormal s)).symm
  exact (hd.congr_of_eventuallyEq he).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))

set_option linter.unusedVariables false in
/-- The second boundary Schauder step applies to quotients of the equation for a first
tangential derivative. The regularity of the coefficients and forcing is measured by their
bounded Hölder directional derivatives in the larger half-ball. -/
theorem second_chart_tangential_regular
    (hGT : ∀ (d : ℕ) (α : ℝ≥0) (hα : α ∈ Ioo (0 : ℝ≥0) 1) (lam : ℝ)
      (Λ : ℝ≥0) (r : ℝ) (hlam : 0 < lam) (hr : 0 < r),
      ∃ C : ℝ≥0, ∀ (n : Fin d) (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (c u f : EuclideanSpace ℝ (Fin d) → ℝ) (Mu Kf : ℝ≥0),
        ContDiffOn ℝ 2 u (ball 0 r ∩ {x | 0 ≤ x n}) →
        IsLocallyHolderOn α (ball 0 r ∩ {x | 0 ≤ x n})
          (iteratedFDerivWithin ℝ 2 u (ball 0 r ∩ {x | 0 ≤ x n})) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r, x n = 0 → u x = 0) →
        (∀ x ∈ ball 0 r ∩ {x | 0 < x n}, ∀ ξ : Fin d → ℝ,
          lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (a x *ᵥ ξ)) →
        (∀ x ∈ ball 0 r ∩ {x | 0 < x n},
          (∀ i j, |a x i j| ≤ Λ) ∧ (∀ i, |b x i| ≤ Λ) ∧ |c x| ≤ Λ) →
        (∀ i j, HolderOnWith Λ α (fun x => a x i j) (ball 0 r ∩ {x | 0 < x n})) →
        (∀ i, HolderOnWith Λ α (fun x => b x i) (ball 0 r ∩ {x | 0 < x n})) →
        HolderOnWith Λ α c (ball 0 r ∩ {x | 0 < x n}) →
        (∀ x ∈ ball 0 r ∩ {x | 0 < x n}, |u x| ≤ Mu) →
        (∀ x ∈ ball 0 r ∩ {x | 0 < x n}, |f x| ≤ Kf) →
        HolderOnWith Kf α f (ball 0 r ∩ {x | 0 < x n}) →
        (∀ x ∈ ball 0 r ∩ {x | 0 < x n}, ∑ i, ∑ j, a x i j * hessianMatrix u x i j +
          ∑ i, b x i * fderiv ℝ u x (EuclideanSpace.single i 1) + c x * u x = f x) →
        HolderNormLE 2 α (ball 0 (r / 2) ∩ {x | 0 < x n}) u (C * (Mu + Kf)))
    (n : Fin d) {r R : ℝ} (hr : 0 < r) (hrR : r < R) {α K : ℝ≥0}
    (hα : α ∈ Ioo (0 : ℝ≥0) 1) {v : E} (hv : v n = 0) {q F : E → ℝ}
    (a : E → Mat) (b : E → Fin d → ℝ)
    (hq : HolderNormLE 2 α (halfBall n R) q K)
    (hsmooth : ContDiffOn ℝ 3 q (halfBall n R))
    (hqc : ContinuousOn q (closure (halfBall n R)))
    (hflat : ∀ x ∈ ball 0 R, x n = 0 → q x = 0)
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ halfBall n R, (a x - lam • (1 : Mat)).PosSemidef)
    (hEq : ∀ x ∈ halfBall n R, (∑ i, ∑ j, a x i j * hessianMatrix q x i j) +
      (∑ k, b x k * fderiv ℝ q x (e k)) = F x)
    (hA : ∀ i j, HolderNormLE 0 α (halfBall n R) (fun x => a x i j) K)
    (hB : ∀ k, HolderNormLE 0 α (halfBall n R) (fun x => b x k) K)
    (hQv : HolderNormLE 0 α (halfBall n R) (fun x => fderiv ℝ q x v) K)
    (hQg : ∀ k, HolderNormLE 0 α (halfBall n R) (fun x => fderiv ℝ q x (e k)) K)
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) (halfBall n R))
    (hb : ∀ k, ContDiffOn ℝ 1 (fun x => b x k) (halfBall n R))
    (hF : ContDiffOn ℝ 1 F (halfBall n R))
    (hDa : ∀ i j, HolderNormLE 0 α (halfBall n R) (fun x => fderiv ℝ (fun y => a y i j) x v) K)
    (hDb : ∀ k, HolderNormLE 0 α (halfBall n R) (fun x => fderiv ℝ (fun y => b y k) x v) K)
    (hDF : HolderNormLE 0 α (halfBall n R) (fun x => fderiv ℝ F x v) K) :
    ∃ C : ℝ≥0,
      let S := closure (halfBall n (r / 2))
      let D := fun x => fderivWithin ℝ q S x v
      ContDiffOn ℝ 2 D S ∧
        (∀ j ≤ 2, ∀ x ∈ S, ‖iteratedFDerivWithin ℝ j D S x‖ ≤ C) ∧
        HolderOnWith C α (iteratedFDerivWithin ℝ 2 D S) S := by
  have hW : IsOpen (halfBall n R) :=
    isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj n).continuous)
  have hUW : halfBall n r ⊆ halfBall n R :=
    fun _ hx => ⟨ball_subset_ball hrR.le hx.1, hx.2⟩
  obtain ⟨Kf, hcoeff⟩ := exists_differentiated_chart_quotient_bounds hW hUW hα.1 v a b
    hq hell hEq hA hB hQv hQg ha hb hF hDa hDb hDF
  exact holderNormLE_tangentialWithin_of_quotient_bounds hGT n hr hrR hα hv hq hsmooth hqc
    hflat hlam (Λ := K) (Kf := Kf) hcoeff

end MongeAmpere

end
