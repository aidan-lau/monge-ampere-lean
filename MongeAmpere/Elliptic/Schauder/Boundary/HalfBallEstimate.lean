/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import MongeAmpere.Defs.HolderNormLE
public import MongeAmpere.Defs.IsLocallyHolderOn
public import MongeAmpere.Defs.HessianMatrix
public import MongeAmpere.Elliptic.Schauder.Interior.SubdomainEstimate
public import MongeAmpere.Elliptic.Schauder.Boundary.WeightedAbsorption

/-!
# Boundary Schauder estimate (Gilbarg–Trudinger, Section 6.2) from the `MongeAmpere` library

Adapter for `exists_holderNormLE_two_halfBall_of_elliptic`.

* `exists_apriori`: the qualitative `C^{2,α}` bound on `B_{r₁}⁺`, `r₁ < r`, from `C²` up to the
  flat part and local Hölder continuity of the within-derivative on `B_r ∩ {x_n ≥ 0}` (on the
  open half ball the within-derivative is the derivative; bounds by Hölder continuity from a
  base point and the mean value inequality on the convex half ball).
* `boundary_schauder`: the statement of `exists_holderNormLE_two_halfBall_of_elliptic`: symmetric
  part of `a`, `θ = min λ (Λ + 1)⁻¹`, `e = e_n`, `r₁ = 3r/4`, then `exists_weighted` (whose output
  lives on `B_{2r₁/3}⁺ = B_{r/2}⁺`); the constant is the sum over the `d` directions `e_n`.
-/

public section

open Set Metric Matrix
open scoped NNReal ContDiff
open MongeAmpere

namespace MongeAmpere.BoundarySchauder

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- The qualitative `C^{2,α}` bound on the open half ball `B_{r₁}⁺`, `r₁ < r`. -/
theorem exists_apriori {e : E d} (he : ‖e‖ = 1) {u : (E d) → ℝ} {α : ℝ≥0} {r r₁ Mu : ℝ}
    (hr₁ : 0 < r₁) (hr₁r : r₁ < r)
    (hu : ContDiffOn ℝ 2 u (ball 0 r ∩ {x | 0 ≤ inner ℝ x e}))
    (huα : IsLocallyHolderOn α (ball 0 r ∩ {x | 0 ≤ inner ℝ x e})
      (iteratedFDerivWithin ℝ 2 u (ball 0 r ∩ {x | 0 ≤ inner ℝ x e})))
    (hMu : ∀ x ∈ ball 0 r ∩ upperH e, |u x| ≤ Mu) :
    ∃ A : ℝ, MongeAmpere.HasC2AlphaBound (ball (0 : E d) r₁ ∩ upperH e) u α A := by
  set S := ball (0 : E d) r ∩ {x | 0 ≤ inner ℝ x e} with hS
  set V := ball (0 : E d) r₁ ∩ upperH e with hV
  set O := ball (0 : E d) r ∩ upperH e with hO
  set Kc := closedBall (0 : E d) r₁ ∩ {x | 0 ≤ inner ℝ x e} with hKc
  have hcont : Continuous fun x : E d => inner ℝ x e := continuous_id.inner continuous_const
  have hKcc : IsCompact Kc :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const hcont)
  have hKcS : Kc ⊆ S := inter_subset_inter_left _ (closedBall_subset_ball hr₁r)
  have hVK : V ⊆ Kc := fun x hx => ⟨ball_subset_closedBall hx.1,
    show 0 ≤ inner ℝ x e from le_of_lt (hx.2 : 0 < inner ℝ x e)⟩
  have hOo : IsOpen O := isOpen_ball.inter (isOpen_upperH e)
  have hVo : IsOpen V := isOpen_ball.inter (isOpen_upperH e)
  have hOS : O ⊆ S := fun x hx =>
    ⟨hx.1, show 0 ≤ inner ℝ x e from le_of_lt (hx.2 : 0 < inner ℝ x e)⟩
  have hVO : V ⊆ O := inter_subset_inter_left _ (ball_subset_ball hr₁r.le)
  have hVS : V ⊆ S := hVO.trans hOS
  have hVc : Convex ℝ V := convex_ball_inter_upperH 0 r₁ e
  obtain ⟨H, hH⟩ := huα Kc hKcS hKcc
  have heqd : ∀ x ∈ V, iteratedFDerivWithin ℝ 2 u S x = iteratedFDeriv ℝ 2 u x := by
    intro x hx
    rw [← iteratedFDerivWithin_inter_open hOo (hVO hx), inter_eq_right.2 hOS]
    exact iteratedFDerivWithin_of_isOpen 2 hOo (hVO hx)
  have hHV : HolderOnWith H α (iteratedFDeriv ℝ 2 u) V := by
    intro x hx y hy
    rw [← heqd x hx, ← heqd y hy]
    exact hH x (hVK hx) y (hVK hy)
  rw [Compat.holderOnWith_iteratedFDeriv_two_iff] at hHV
  have huV : ContDiffOn ℝ 2 u V := hu.mono hVS
  -- a base point
  set p : E d := (r₁ / 2) • e with hp
  have hpV : p ∈ V := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, hp, norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
      linarith
    · change 0 < inner ℝ ((r₁ / 2) • e) e
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he]; positivity
  have hdV : ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ 2 * r₁ := fun x hx y hy => by
    have h1 := mem_ball.1 hx.1; have h2 := mem_ball.1 hy.1
    calc dist x y ≤ dist x 0 + dist y 0 := dist_triangle_right _ _ _
      _ ≤ 2 * r₁ := by linarith
  have hH0 : (0 : ℝ) ≤ H := H.coe_nonneg
  set N2 := ‖fderiv ℝ (fderiv ℝ u) p‖ + H * (2 * r₁) ^ (α : ℝ) with hN2
  have hN2b : ∀ x ∈ V, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ N2 := by
    intro x hx
    have h1 := hHV.dist_le hx hpV
    have h2 : dist x p ^ (α : ℝ) ≤ (2 * r₁) ^ (α : ℝ) :=
      Real.rpow_le_rpow dist_nonneg (hdV x hx p hpV) α.coe_nonneg
    rw [dist_eq_norm (fderiv ℝ (fderiv ℝ u) x)] at h1
    have h3 := norm_le_insert' (fderiv ℝ (fderiv ℝ u) x) (fderiv ℝ (fderiv ℝ u) p)
    have h4 := mul_le_mul_of_nonneg_left h2 hH0
    linarith
  have hN20 : 0 ≤ N2 := (norm_nonneg _).trans (hN2b p hpV)
  set N1 := ‖fderiv ℝ u p‖ + N2 * (2 * r₁) with hN1
  have hN1b : ∀ x ∈ V, ‖fderiv ℝ u x‖ ≤ N1 := by
    intro x hx
    have h1 := norm_fderiv_sub_le_of_hess hVo hVc huV hN2b hx hpV
    rw [← dist_eq_norm, ← dist_eq_norm x p] at h1
    have h2 := mul_le_mul_of_nonneg_left (hdV x hx p hpV) hN20
    have h3 := norm_le_insert' (fderiv ℝ u x) (fderiv ℝ u p)
    rw [← dist_eq_norm] at h3
    linarith
  have hN10 : 0 ≤ N1 := (norm_nonneg _).trans (hN1b p hpV)
  have hMu0 : 0 ≤ Mu := (abs_nonneg _).trans (hMu p (hVO hpV))
  refine ⟨Mu + N1 + N2 + H, hVo, huV, fun x hx y hy => ⟨?_, ?_, ?_, ?_⟩⟩
  · have := hMu x (hVO hx); linarith
  · have := hN1b x hx; linarith
  · have := hN2b x hx; linarith
  · have h1 := hHV.dist_le hx hy
    rw [dist_eq_norm] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
    linarith

theorem inner_single_one (x : E d) (n : Fin d) :
    inner ℝ x (EuclideanSpace.single n (1 : ℝ)) = x n := by
  simp [EuclideanSpace.inner_single_right]

theorem upperH_single (n : Fin d) :
    upperH (EuclideanSpace.single n (1 : ℝ)) = {x : E d | 0 < x n} := by
  ext x
  change 0 < inner ℝ x _ ↔ _
  rw [inner_single_one]
  rfl

theorem setOf_inner_single_nonneg (n : Fin d) :
    {x : E d | 0 ≤ inner ℝ x (EuclideanSpace.single n (1 : ℝ))} = {x : E d | 0 ≤ x n} := by
  ext x
  change 0 ≤ inner ℝ x _ ↔ 0 ≤ x n
  rw [inner_single_one]

/-- Gilbarg–Trudinger, Section 6.2 (boundary Schauder estimate on half balls): the statement of
`exists_holderNormLE_two_halfBall_of_elliptic`. -/
theorem boundary_schauder (d : ℕ) (α : ℝ≥0) (hα : α ∈ Ioo (0 : ℝ≥0) 1) (lam : ℝ)
    (Λ : ℝ≥0) (r : ℝ) (hlam : 0 < lam) (hr : 0 < r) :
    ∃ C : ℝ≥0, ∀ (n : Fin d) (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
      (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (c u f : EuclideanSpace ℝ (Fin d) → ℝ) (Mu Kf : ℝ≥0),
      ContDiffOn ℝ 2 u (ball 0 r ∩ {x | 0 ≤ x n}) →
      IsLocallyHolderOn α (ball 0 r ∩ {x | 0 ≤ x n})
        (iteratedFDerivWithin ℝ 2 u (ball 0 r ∩ {x | 0 ≤ x n})) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r, x n = 0 → u x = 0) →
      (∀ x ∈ ball 0 r ∩ {x | 0 < x n}, ∀ ξ : Fin d → ℝ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (a x *ᵥ ξ)) →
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
      HolderNormLE 2 α (ball 0 (r / 2) ∩ {x | 0 < x n}) u (C * (Mu + Kf)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, fun n => n.elim0⟩
  have : NeZero d := ⟨hd.ne'⟩
  have hα0 : (0 : ℝ) < α := by exact_mod_cast hα.1
  have hα1 : (α : ℝ) < 1 := by exact_mod_cast hα.2
  set θ : ℝ := min lam ((Λ : ℝ) + 1)⁻¹ with hθdef
  have hθ : 0 < θ := lt_min hlam (inv_pos.2 (by positivity))
  have hθinv : (Λ : ℝ) + 1 ≤ θ⁻¹ := by
    simpa using inv_anti₀ hθ (min_le_right lam ((Λ : ℝ) + 1)⁻¹)
  have hΛθ : (Λ : ℝ) ≤ θ⁻¹ := by linarith
  set r₁ : ℝ := 3 * r / 4 with hr₁
  have hr₁0 : 0 < r₁ := by positivity
  have hr₁r : r₁ < r := by linarith
  have hnorm : ∀ n : Fin d, ‖(EuclideanSpace.single n (1 : ℝ) : E d)‖ = 1 := fun n =>
    norm_stdE n
  have hex := fun n : Fin d => exists_weighted (d := d) (e := EuclideanSpace.single n (1 : ℝ))
    (hnorm n) hα0 hα1 hθ hr₁0
  choose D hD0 hD using hex
  have hsum0 : 0 ≤ ∑ n, D n := Finset.sum_nonneg fun n _ => hD0 n
  have hDC : ∀ n, D n ≤ ∑ n, D n := fun n =>
    Finset.single_le_sum (fun n _ => hD0 n) (Finset.mem_univ n)
  refine ⟨(∑ n, D n).toNNReal, ?_⟩
  intro n a b c u f Mu Kf hu huα hu0 hell hbd hah hbh hch hMu hKf hfh heq
  set e : E d := EuclideanSpace.single n (1 : ℝ) with he_def
  have he : ‖e‖ = 1 := hnorm n
  rw [← upperH_single n] at hell hbd hah hbh hch hMu hKf hfh heq ⊢
  rw [← setOf_inner_single_nonneg n] at hu huα
  set V := ball (0 : E d) r₁ ∩ upperH e with hV
  set O := ball (0 : E d) r ∩ upperH e with hO
  have hVO : V ⊆ O := inter_subset_inter_left _ (ball_subset_ball hr₁r.le)
  have hOo : IsOpen O := isOpen_ball.inter (isOpen_upperH e)
  have hOS : O ⊆ ball 0 r ∩ {x | 0 ≤ inner ℝ x e} := fun x hx =>
    ⟨hx.1, show 0 ≤ inner ℝ x e from le_of_lt (hx.2 : 0 < inner ℝ x e)⟩
  have hdα : ∀ x y : E d, 0 ≤ dist x y ^ (α : ℝ) := fun x y => Real.rpow_nonneg dist_nonneg _
  -- the coefficients in the library's form
  have hsymm : ∀ x ∈ V, (Matrix.of fun i j => (a x i j + a x j i) / 2).IsSymm := fun x _ =>
    IsSymm.ext fun i j => by simp only [Matrix.of_apply]; ring
  have hell' : ∀ x ∈ V, ∀ ξ : E d,
      θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, (Matrix.of fun i j => (a x i j + a x j i) / 2) i j * ξ i * ξ j := by
    intro x hx ξ
    have hsym := InteriorSchauder.sum_symmPart_mul (a x) (fun i => ξ i)
    have hdot : (fun i => ξ i) ⬝ᵥ (fun i => ξ i) = ∑ i, ξ i ^ 2 := by
      simp [dotProduct, sq]
    have h1 := hell x (hVO hx) (fun i => ξ i)
    rw [hdot] at h1
    beta_reduce at hsym
    simp only [Matrix.of_apply]
    rw [hsym, EuclideanSpace.real_norm_sq_eq]
    have hS : 0 ≤ ∑ i, ξ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hS).trans h1
  have haC : ∀ i j, CAlphaBound V
      (fun x => (Matrix.of fun i j => (a x i j + a x j i) / 2) i j) (α : ℝ) θ⁻¹ := by
    intro i j x hx y hy
    have hx' := hVO hx
    have hy' := hVO hy
    simp only [Matrix.of_apply]
    refine ⟨?_, ?_⟩
    · rw [abs_div, abs_two]
      have := abs_add_le (a x i j) (a x j i)
      have h1 := (hbd x hx').1 i j
      have h2 := (hbd x hx').1 j i
      linarith
    · have h1 := (hah i j).dist_le hx' hy'
      have h2 := (hah j i).dist_le hx' hy'
      rw [Real.dist_eq] at h1 h2
      have e1 : (a x i j + a x j i) / 2 - (a y i j + a y j i) / 2 =
          ((a x i j - a y i j) + (a x j i - a y j i)) / 2 := by ring
      rw [e1, abs_div, abs_two]
      have := abs_add_le (a x i j - a y i j) (a x j i - a y j i)
      have h3 := mul_le_mul_of_nonneg_right hΛθ (hdα x y)
      linarith
  have hbC : ∀ i, CAlphaBound V (fun x => b x i) (α : ℝ) θ⁻¹ := by
    intro i x hx y hy
    have hx' := hVO hx
    refine ⟨((hbd x hx').2.1 i).trans hΛθ, ?_⟩
    have h1 := (hbh i).dist_le hx' (hVO hy)
    rw [Real.dist_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hΛθ (hdα x y))
  have hcC : CAlphaBound V c (α : ℝ) θ⁻¹ := by
    intro x hx y hy
    have hx' := hVO hx
    refine ⟨(hbd x hx').2.2.trans hΛθ, ?_⟩
    have h1 := hch.dist_le hx' (hVO hy)
    rw [Real.dist_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hΛθ (hdα x y))
  have hfC : CAlphaBound V f (α : ℝ) Kf := by
    intro x hx y hy
    refine ⟨hKf x (hVO hx), ?_⟩
    have h1 := hfh.dist_le (hVO hx) (hVO hy)
    rwa [Real.dist_eq] at h1
  have hA := exists_apriori he hr₁0 hr₁r hu huα (Mu := Mu) fun x hx => hMu x hx
  have heq' : ∀ y ∈ V, linOp (fun x => Matrix.of fun i j => (a x i j + a x j i) / 2) b u y +
      c y * u y = f y := by
    intro y hy
    have hca : ContDiffAt ℝ 2 u y :=
      hu.contDiffAt (Filter.mem_of_superset (hOo.mem_nhds (hVO hy)) hOS)
    have h1 := InteriorSchauder.sum_symmPart_mul_symm (a y) (hessianMatrix u y)
      (hessianMatrix_apply_comm hca)
    rw [← heq y (hVO hy), ← h1]
    rfl
  have hW := hD n (fun x => Matrix.of fun i j => (a x i j + a x j i) / 2) b c u f Mu Kf
    hsymm hell' haC hbC hcC hA
    (hu.continuousOn.mono (inter_subset_inter_left _ (ball_subset_ball hr₁r.le)))
    (fun y hy hye => hu0 y (ball_subset_ball hr₁r.le hy) (by rwa [inner_single_one] at hye))
    heq' hfC (fun x hx => hMu x (hVO hx))
  have hr2 : 2 * r₁ / 3 = r / 2 := by rw [hr₁]; ring
  rw [hr2] at hW
  have hle : D n * ((Mu : ℝ) + Kf) ≤ (((∑ n, D n).toNNReal * (Mu + Kf) : ℝ≥0) : ℝ) := by
    push_cast
    rw [Real.coe_toNNReal _ hsum0]
    exact mul_le_mul_of_nonneg_right (hDC n) (by positivity)
  exact (Compat.holderNormLE_two_iff_hasC2AlphaBound (isOpen_ball.inter (isOpen_upperH e))).2
    (hasC2AlphaBound_mono_const hW hle)

end MongeAmpere.BoundarySchauder

end
