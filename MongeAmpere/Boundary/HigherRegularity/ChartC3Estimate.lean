/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.HigherRegularity.DifferenceQuotientEquation
public import MongeAmpere.Boundary.HigherRegularity.DifferenceQuotientLimits
public import MongeAmpere.Boundary.HigherRegularity.NormalDerivativeRecovery
import MongeAmpere.Basic.HessianEntries
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Uniform coefficient and forcing estimates for the first boundary Schauder step -/

public section

open Set Filter Matrix Metric Finset
open scoped Topology NNReal ENNReal ContDiff

namespace MongeAmpere

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

set_option hygiene false in
local notation "e" => (fun k : Fin d => (EuclideanSpace.single k (1 : ℝ) : E))

theorem holderZero_of_abs_le {U : Set E} {f : E → ℝ} {α K : ℝ≥0} (hα : 0 < α)
    (hM : ∀ x ∈ U, |f x| ≤ K) (hH : HolderOnWith K α f U) : HolderNormLE 0 α U f K := by
  refine ⟨contDiffOn_zero.2 (hH.continuousOn hα), fun j hj x hx => ?_, fun x hx y hy => ?_⟩
  · obtain rfl := Nat.le_zero.mp hj
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    exact hM x hx
  · simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.edist_map]
      using hH.edist_le hx hy

theorem holderZero_abs_le {U : Set E} {f : E → ℝ} {α K : ℝ≥0}
    (h : HolderNormLE 0 α U f K) (x : E) (hx : x ∈ U) : |f x| ≤ K := by
  simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h.2.1 0 le_rfl x hx

theorem holderZero_holderOnWith {U : Set E} {f : E → ℝ} {α K : ℝ≥0}
    (h : HolderNormLE 0 α U f K) : HolderOnWith K α f U := by
  intro x hx y hy
  simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.edist_map]
    using h.2.2.edist_le hx hy

theorem holderZero_translate {U W : Set E} {f : E → ℝ} {α K : ℝ≥0} (hα : 0 < α)
    (h : HolderNormLE 0 α W f K) (v : E) (hmap : MapsTo (fun x => x + v) U W) :
    HolderNormLE 0 α U (fun x => f (x + v)) K := by
  refine holderZero_of_abs_le hα (fun x hx => holderZero_abs_le h _ (hmap hx))
    (holderOnWith_of_forall_dist_le fun x hx y hy => ?_)
  simpa only [dist_add_right] using (holderZero_holderOnWith h).dist_le (hmap hx) (hmap hy)

theorem holderZero_weaken {U : Set E} {f : E → ℝ} {α K L : ℝ≥0}
    (h : HolderNormLE 0 α U f K) (hKL : K ≤ L) : HolderNormLE 0 α U f L :=
  ⟨h.1, fun j hj x hx => (h.2.1 j hj x hx).trans (by exact_mod_cast hKL), h.2.2.mono_const hKL⟩

theorem holderZero_mono {U W : Set E} {f : E → ℝ} {α K : ℝ≥0}
    (h : HolderNormLE 0 α W f K) (hUW : U ⊆ W) : HolderNormLE 0 α U f K :=
  ⟨h.1.mono hUW, fun j hj x hx => h.2.1 j hj x (hUW hx), h.2.2.mono hUW⟩

theorem holderZero_neg {U : Set E} {f : E → ℝ} {α K : ℝ≥0} (hα : 0 < α)
    (h : HolderNormLE 0 α U f K) : HolderNormLE 0 α U (fun x => -f x) K := by
  refine holderZero_of_abs_le hα (fun x hx => by simpa using holderZero_abs_le h x hx)
    (holderOnWith_of_forall_dist_le fun x hx y hy => ?_)
  simpa only [dist_neg_neg] using (holderZero_holderOnWith h).dist_le hx hy

theorem holderZero_mul {U : Set E} {f g : E → ℝ} {α K L : ℝ≥0} (hα : 0 < α)
    (hf : HolderNormLE 0 α U f K) (hg : HolderNormLE 0 α U g L) :
    HolderNormLE 0 α U (fun x => f x * g x) (2 * K * L) := by
  refine holderZero_of_abs_le hα (fun x hx => ?_)
    (holderOnWith_of_forall_dist_le fun x hx y hy => ?_)
  · rw [abs_mul]
    exact (mul_le_mul (holderZero_abs_le hf x hx) (holderZero_abs_le hg x hx) (abs_nonneg _)
      K.coe_nonneg).trans (by push_cast; nlinarith [mul_nonneg K.coe_nonneg L.coe_nonneg])
  · have hfd := (holderZero_holderOnWith hf).dist_le hx hy
    have hgd := (holderZero_holderOnWith hg).dist_le hx hy
    rw [Real.dist_eq] at hfd hgd ⊢
    calc
      _ = |f x * (g x - g y) + (f x - f y) * g y| := by congr 1; ring
      _ ≤ |f x| * |g x - g y| + |f x - f y| * |g y| := by
        simpa only [abs_mul] using abs_add_le (f x * (g x - g y)) ((f x - f y) * g y)
      _ ≤ (K : ℝ) * ((L : ℝ) * dist x y ^ (α : ℝ)) +
          ((K : ℝ) * dist x y ^ (α : ℝ)) * L :=
        add_le_add (mul_le_mul (holderZero_abs_le hf x hx) hgd (abs_nonneg _) K.coe_nonneg)
          (mul_le_mul hfd (holderZero_abs_le hg y hy) (abs_nonneg _)
            (by exact mul_nonneg K.coe_nonneg (Real.rpow_nonneg dist_nonneg _)))
      _ = _ := by push_cast; ring

theorem holderZero_sum {ι : Type*} {U : Set E} {α : ℝ≥0} (hα : 0 < α)
    (s : Finset ι) {f : ι → E → ℝ} {K : ι → ℝ≥0}
    (hf : ∀ i ∈ s, HolderNormLE 0 α U (f i) (K i)) :
    HolderNormLE 0 α U (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, K i) := by
  refine holderZero_of_abs_le hα (fun x hx => ?_)
    (holderOnWith_of_forall_dist_le fun x hx y hy => ?_)
  · rw [NNReal.coe_sum]
    exact (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi =>
      holderZero_abs_le (hf i hi) x hx)
  · rw [Real.dist_eq, ← Finset.sum_sub_distrib, NNReal.coe_sum, Finset.sum_mul]
    exact (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => by
      simpa only [Real.dist_eq] using (holderZero_holderOnWith (hf i hi)).dist_le hx hy)

theorem holderZero_add {U : Set E} {f g : E → ℝ} {α K L : ℝ≥0} (hα : 0 < α)
    (hf : HolderNormLE 0 α U f K) (hg : HolderNormLE 0 α U g L) :
    HolderNormLE 0 α U (fun x => f x + g x) (K + L) := by
  refine holderZero_of_abs_le hα (fun x hx => ?_)
    (holderOnWith_of_forall_dist_le fun x hx y hy => ?_)
  · refine (abs_add_le _ _).trans ?_
    push_cast
    exact add_le_add (holderZero_abs_le hf x hx) (holderZero_abs_le hg x hx)
  · calc
      _ ≤ dist (f x) (f y) + dist (g x) (g y) := dist_add_add_le _ _ _ _
      _ ≤ (K : ℝ) * dist x y ^ (α : ℝ) + (L : ℝ) * dist x y ^ (α : ℝ) :=
        add_le_add ((holderZero_holderOnWith hf).dist_le hx hy)
          ((holderZero_holderOnWith hg).dist_le hx hy)
      _ = _ := by push_cast; ring

theorem holderZero_directional_quotient {U W : Set E} {α K : ℝ≥0} (hα : 0 < α)
    (hW : IsOpen W) {f : E → ℝ} (hf : ContDiffOn ℝ 1 f W) {v : E} {t : ℝ} (ht : t ≠ 0)
    (hseg : ∀ x ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, x + s • (t • v) ∈ W)
    (h : HolderNormLE 0 α W (fun x => fderiv ℝ f x v) K) :
    HolderNormLE 0 α U (fun x => t⁻¹ * (f (x + t • v) - f x)) K := by
  have hq := directional_quotient_uniform_bounds hW hf ht hseg (holderZero_abs_le h)
    (holderZero_holderOnWith h)
  exact holderZero_of_abs_le hα hq.1 hq.2

/-- On any compact convex chart subset, a `C¹` coefficient has a bounded Hölder norm
for every positive exponent at most one. -/
theorem exists_holderZero_of_contDiffOn_compact_convex {S : Set E} (hc : Convex ℝ S)
    (hS : IsCompact S) {α : ℝ≥0} (hα : α ∈ Ioo (0 : ℝ≥0) 1)
    {f : E → ℝ} (hf : ContDiffOn ℝ 1 f S) : ∃ C : ℝ≥0, HolderNormLE 0 α S f C := by
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨L, hL⟩ := (hf.locallyLipschitzOn hc).exists_lipschitzOnWith_of_compact hS
  let D := (ediam S).toNNReal
  have hd (x : E) (hx : x ∈ S) (y : E) (hy : y ∈ S) : edist x y ≤ D := by
    rw [show (D : ℝ≥0∞) = ediam S from ENNReal.coe_toNNReal hS.isBounded.ediam_ne_top]
    exact edist_le_ediam_of_mem hx hy
  let A := L * D ^ (1 - (α : ℝ))
  refine ⟨max (Real.toNNReal (max 0 M)) A, holderZero_of_abs_le hα.1 (fun x hx => ?_) ?_⟩
  · rw [← Real.norm_eq_abs, NNReal.coe_max, Real.coe_toNNReal _ (le_max_left _ _)]
    exact (hM x hx).trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact (hL.holderOnWith.of_le hd hα.2.le).mono_const (le_max_right _ _)

theorem exists_holderZero_directional_of_holderNormLE_two {W : Set E} (hW : IsOpen W)
    (hc : Convex ℝ W) (hb : Bornology.IsBounded W) {α K : ℝ≥0} (hα : α ∈ Ioo (0 : ℝ≥0) 1)
    {f : E → ℝ} (hf : HolderNormLE 2 α W f K) (v : E) :
    ∃ C : ℝ≥0, HolderNormLE 0 α W (fun x => fderiv ℝ f x v) C := by
  have hD : ContDiffOn ℝ 1 (fderiv ℝ f) W := hf.1.fderiv_of_isOpen hW (by norm_num)
  have hL : LipschitzOnWith K (fderiv ℝ f) W := by
    apply hc.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx => ((hD x hx).contDiffAt (hW.mem_nhds hx)).differentiableAt one_ne_zero)
    intro x hx
    rw [← NNReal.coe_le_coe, coe_nnNorm, ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hf.2.1 2 le_rfl x hx
  let ev := ContinuousLinearMap.apply ℝ ℝ v
  have hLf := ev.lipschitzWith.comp_lipschitzOnWith hL
  let D := (ediam W).toNNReal
  have hd (x : E) (hx : x ∈ W) (y : E) (hy : y ∈ W) : edist x y ≤ D := by
    rw [show (D : ℝ≥0∞) = ediam W from ENNReal.coe_toNNReal hb.ediam_ne_top]
    exact edist_le_ediam_of_mem hx hy
  let A := (‖ev‖₊ * K) * D ^ (1 - (α : ℝ))
  refine ⟨max (K * ‖v‖₊) A, holderZero_of_abs_le hα.1 (fun x hx => ?_) ?_⟩
  · have hnorm : ‖fderiv ℝ f x‖ ≤ K := by
      simpa only [norm_iteratedFDeriv_one] using hf.2.1 1 (by norm_num) x hx
    rw [← Real.norm_eq_abs, NNReal.coe_max, NNReal.coe_mul, coe_nnNorm]
    exact ((fderiv ℝ f x).le_opNorm v).trans
      ((mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)).trans (le_max_left _ _))
  · exact (hLf.holderOnWith.of_le hd hα.2.le).mono_const (le_max_right _ _)

theorem exists_holderZero_family {ι : Type*} [Finite ι] {S : Set E} {α : ℝ≥0}
    {f : ι → E → ℝ} (hf : ∀ i, ∃ K : ℝ≥0, HolderNormLE 0 α S (f i) K) :
    ∃ K : ℝ≥0, ∀ i, HolderNormLE 0 α S (f i) K := by
  classical
  let := Fintype.ofFinite ι
  choose K hK using hf
  exact ⟨∑ i, K i, fun i => holderZero_weaken (hK i)
    (Finset.single_le_sum (fun _ _ => zero_le) (mem_univ i))⟩

/-- Bounds for the full first tangential quotient equation. The finite sums and products
in the first-order coefficient and forcing preserve the bounded Hölder estimates. -/
theorem exists_first_chart_quotient_bounds {U W : Set E} {α K : ℝ≥0} (hα : 0 < α)
    (hW : IsOpen W) (hUW : U ⊆ W) {v : E} {f g : E → ℝ} (P : E → Fin d → Mat)
    (hf : ContDiffOn ℝ 2 f W) (hg : ContDiffOn ℝ 1 g W)
    (hP : ∀ i j k, ContDiffOn ℝ 1 (fun x => P x k i j) W)
    (hdet : ∀ x ∈ W, (chartCorrectedHessian P f x).det = g x)
    {μ R : ℝ} (hμ : 0 < μ) (hR : 1 ≤ R)
    (hell : ∀ x ∈ W, (chartCorrectedHessian P f x - μ • (1 : Mat)).PosSemidef)
    (hsize : ∀ x ∈ W, ∀ i j, |chartCorrectedHessian P f x i j| ≤ R)
    (hX : ∀ i j, HolderOnWith K α (fun x => chartCorrectedHessian P f x i j) W)
    (hGrad : ∀ k, HolderNormLE 0 α W (fun x => fderiv ℝ f x (e k)) K)
    (hDf : HolderNormLE 0 α W (fun x => fderiv ℝ f x v) K)
    (hDg : HolderNormLE 0 α W (fun x => fderiv ℝ g x v) K)
    (hPC : ∀ i j k, HolderNormLE 0 α W (fun x => P x k i j) K)
    (hDP : ∀ i j k, HolderNormLE 0 α W (fun x => fderiv ℝ (fun y => P y k i j) x v) K) :
    ∃ Λ Kf : ℝ≥0, ∀ {t : ℝ}, t ≠ 0 →
      (∀ x ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, x + s • (t • v) ∈ W) →
      let q (x : E) := t⁻¹ • (f (x + t • v) - f x)
      (∀ x ∈ U, |q x| ≤ K) ∧
      ∃ (a : E → Mat) (b : E → E) (rhs : E → ℝ),
        (∀ x ∈ U, (a x - μ ^ (d - 1) • (1 : Mat)).PosSemidef) ∧
        (∀ i j, HolderNormLE 0 α U (fun x => a x i j) Λ) ∧
        (∀ i, HolderNormLE 0 α U (fun x => b x i) Λ) ∧ HolderNormLE 0 α U rhs Kf ∧
        ∀ x ∈ U, ∑ i, ∑ j, a x i j * hessianMatrix q x i j +
          ∑ i, b x i * fderiv ℝ q x (e i) = rhs x := by
  let X := chartCorrectedHessian P f
  obtain ⟨D, hD⟩ := exists_chart_quotient_principal_bounds d hR K
  let B : ℝ≥0 := ∑ _ : Fin d, ∑ _ : Fin d, 2 * D * K
  let J : ℝ≥0 := ∑ _ : Fin d, 2 * K * K
  let F : ℝ≥0 := K + ∑ _ : Fin d, ∑ _ : Fin d, 2 * D * J
  refine ⟨max D B, F, fun {t} ht hseg => ?_⟩
  let z (x : E) := x + t • v
  let a (x : E) := chartCofactorAverage (X x) (X (z x))
  let b (x : E) : E := WithLp.toLp 2 fun k => -∑ i, ∑ j, a x i j * P (z x) k i j
  let rhs (x : E) := t⁻¹ * (g (z x) - g x) +
    ∑ i, ∑ j, a x i j * ∑ k, fderiv ℝ f x (e k) * (t⁻¹ * (P (z x) k i j - P x k i j))
  have hz : MapsTo z U W := fun x hx => by
    simpa only [z, one_smul] using hseg x hx 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨haell, haM, haα⟩ := hD X hμ.le hUW hz hsize hX hell
  have ha (i j : Fin d) : HolderNormLE 0 α U (fun x => a x i j) D :=
    holderZero_of_abs_le hα (fun x hx => haM x hx i j) (haα i j)
  have hb (k : Fin d) : HolderNormLE 0 α U (fun x => b x k) B :=
    holderZero_neg hα (holderZero_sum hα univ fun i _ => holderZero_sum hα univ fun j _ =>
      holderZero_mul hα (ha i j) (holderZero_translate hα (hPC i j k) (t • v) hz))
  have hinner (i j : Fin d) : HolderNormLE 0 α U
      (fun x => ∑ k, fderiv ℝ f x (e k) * (t⁻¹ * (P (z x) k i j - P x k i j))) J :=
    holderZero_sum hα univ fun k _ => holderZero_mul hα
      (holderZero_mono (hGrad k) hUW)
      (holderZero_directional_quotient hα hW (hP i j k) ht hseg (hDP i j k))
  have hrhs : HolderNormLE 0 α U rhs F :=
    holderZero_add hα (holderZero_directional_quotient hα hW hg ht hseg hDg)
      (holderZero_sum hα univ fun i _ => holderZero_sum hα univ fun j _ =>
        holderZero_mul hα (ha i j) (hinner i j))
  refine ⟨fun x hx => ?_, a, b, rhs, haell, fun i j => holderZero_weaken (ha i j) (le_max_left _ _),
    fun i => holderZero_weaken (hb i) (le_max_right _ _), hrhs, fun x hx => ?_⟩
  · simpa only [smul_eq_mul] using holderZero_abs_le
      (holderZero_directional_quotient hα hW (hf.of_le (by norm_num)) ht hseg hDf) x hx
  · have hfx := (hf x (hUW hx)).contDiffAt (hW.mem_nhds (hUW hx))
    have hfz := (hf (z x) (hz hx)).contDiffAt (hW.mem_nhds (hz hx))
    exact chart_directional_quotient_schauder_form P hfx hfz (hdet x (hUW hx)) (hdet (z x) (hz hx))

private theorem holderNormLE_two_of_quotient {U W : Set E} (hW : IsOpen W)
    {f : E → ℝ} {α K : ℝ≥0} (hf : HolderNormLE 2 α W f K) {v : E} {t : ℝ}
    (hUW : U ⊆ W) (hshift : MapsTo (fun x => x + t • v) U W) :
    HolderNormLE 2 α U (fun x => t⁻¹ • (f (x + t • v) - f x)) ((K + K) * ‖t⁻¹‖₊) := by
  let q (x : E) := t⁻¹ • (f (x + t • v) - f x)
  have hfx (x : E) (hx : x ∈ W) : ContDiffAt ℝ 2 f x := (hf.1 x hx).contDiffAt (hW.mem_nhds hx)
  have hq (x : E) (hx : x ∈ U) (j : ℕ) (hj : j ≤ 2) :
      iteratedFDeriv ℝ j q x =
        t⁻¹ • (iteratedFDeriv ℝ j f (x + t • v) - iteratedFDeriv ℝ j f x) :=
    iteratedFDeriv_chart_quotient ((hfx x (hUW hx)).of_le (by exact_mod_cast hj))
      ((hfx _ (hshift hx)).of_le (by exact_mod_cast hj))
  refine ⟨fun x hx => ?_, fun j hj x hx => ?_, holderOnWith_of_forall_dist_le fun x hx y hy => ?_⟩
  · exact (((hfx _ (hshift hx)).comp x (contDiffAt_id.add contDiffAt_const)).sub
      (hfx x (hUW hx))).const_smul t⁻¹ |>.contDiffWithinAt
  · rw [hq x hx j hj, norm_smul]
    have hb := (norm_sub_le (iteratedFDeriv ℝ j f (x + t • v)) (iteratedFDeriv ℝ j f x)).trans
      (add_le_add (hf.2.1 j hj _ (hshift hx)) (hf.2.1 j hj _ (hUW hx)))
    exact (mul_le_mul_of_nonneg_left hb (norm_nonneg (t⁻¹ : ℝ))).trans_eq (by push_cast; ring)
  · rw [hq x hx 2 le_rfl, hq y hy 2 le_rfl, dist_smul₀]
    have hh := hf.2.2.dist_le (hshift hx) (hshift hy)
    rw [dist_add_right] at hh
    have hbase := hf.2.2.dist_le (hUW hx) (hUW hy)
    have hdist : dist (iteratedFDeriv ℝ 2 f (x + t • v) - iteratedFDeriv ℝ 2 f x)
        (iteratedFDeriv ℝ 2 f (y + t • v) - iteratedFDeriv ℝ 2 f y) ≤
        (K : ℝ) * dist x y ^ (α : ℝ) + (K : ℝ) * dist x y ^ (α : ℝ) := by
      refine (show dist _ _ ≤ _ by
        simpa only [sub_eq_add_neg, dist_neg_neg] using dist_add_add_le
          (iteratedFDeriv ℝ 2 f (x + t • v)) (-iteratedFDeriv ℝ 2 f x)
          (iteratedFDeriv ℝ 2 f (y + t • v)) (-iteratedFDeriv ℝ 2 f y)).trans (add_le_add hh hbase)
    exact (mul_le_mul_of_nonneg_left hdist (norm_nonneg (t⁻¹ : ℝ))).trans_eq (by push_cast; ring)

theorem halfBall_closed_face_subset_closure (n : Fin d) (r : ℝ) :
    ball (0 : E) r ∩ {x | 0 ≤ x n} ⊆ closure (ball 0 r ∩ {x | 0 < x n}) := by
  intro x hx
  let z (s : ℝ) := x + s • e n
  have hlim : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have hcont : Continuous z := by dsimp [z]; fun_prop
    simpa only [z, zero_smul, add_zero] using hcont.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [hlim.eventually (isOpen_ball.mem_nhds hx.1), self_mem_nhdsWithin] with s hs hpos
  refine ⟨hs, ?_⟩
  have hspos : 0 < s := hpos
  have hxnonneg : 0 ≤ x n := hx.2
  simpa [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
    add_pos_of_nonneg_of_pos hxnonneg hspos


set_option hygiene false in
local notation "halfBall" => (fun n : Fin d => fun r : ℝ => ball (0 : E) r ∩ {x | 0 < x n})

private theorem isOpen_halfBall (n : Fin d) (r : ℝ) : IsOpen (halfBall n r) :=
  isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj n).continuous)

private theorem convex_halfBall (n : Fin d) (r : ℝ) : Convex ℝ (halfBall n r) :=
  (convex_ball _ _).inter ((convex_Ioi (0 : ℝ)).linear_preimage
    (EuclideanSpace.proj n : E →L[ℝ] ℝ).toLinearMap)

private theorem halfBall_nonempty (n : Fin d) {r : ℝ} (hr : 0 < r) : (halfBall n r).Nonempty := by
  refine ⟨(r / 2) • e n, ?_, ?_⟩
  · rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    simpa using (show r / 2 < r by linarith)
  · simpa [PiLp.smul_apply, smul_eq_mul] using (half_pos hr)

/-- Bounds for the first-step data on a compact half-ball inside a `C⁴` chart. The chart
curvature and determinant right-hand side are `C²` on a larger open set. The starting
`C²,α` estimate on the transformed solution gives the remaining bounds. -/
theorem exists_first_chart_compact_bounds (n : Fin d) {R : ℝ} {α K₀ : ℝ≥0}
    (hα : α ∈ Ioo (0 : ℝ≥0) 1) {f g : E → ℝ} (P : E → Fin d → Mat) (v : E)
    (hf : HolderNormLE 2 α (halfBall n R) f K₀) {O : Set E} (hO : IsOpen O)
    (hRO : closedBall 0 R ⊆ O) (hg : ContDiffOn ℝ 2 g O)
    (hP : ∀ i j k, ContDiffOn ℝ 2 (fun x => P x k i j) O) :
    ∃ K : ℝ≥0, K₀ ≤ K ∧ 1 ≤ K ∧
      (∀ i j, HolderNormLE 0 α (halfBall n R) (fun x => chartCorrectedHessian P f x i j) K) ∧
      (∀ k, HolderNormLE 0 α (halfBall n R) (fun x => fderiv ℝ f x (e k)) K) ∧
      HolderNormLE 0 α (halfBall n R) (fun x => fderiv ℝ f x v) K ∧
      HolderNormLE 0 α (halfBall n R) (fun x => fderiv ℝ g x v) K ∧
      (∀ i j k, HolderNormLE 0 α (halfBall n R) (fun x => P x k i j) K) ∧
      ∀ i j k, HolderNormLE 0 α (halfBall n R) (fun x => fderiv ℝ (fun y => P y k i j) x v) K := by
  let W := halfBall n R
  let S := closedBall (0 : E) R
  have hWS : W ⊆ S := fun _ hx => ball_subset_closedBall hx.1
  have hS := isCompact_closedBall (0 : E) R
  have hconv := convex_closedBall (0 : E) R
  have hD (w : E) := exists_holderZero_directional_of_holderNormLE_two
    (isOpen_halfBall n R) (convex_halfBall n R) (hS.isBounded.subset hWS) hα hf w
  obtain ⟨Bgrad, hGrad⟩ := exists_holderZero_family (fun k : Fin d => hD (e k))
  obtain ⟨Bf, hDf⟩ := hD v
  have hder (p : E → ℝ) (hp : ContDiffOn ℝ 2 p O) :
      ContDiffOn ℝ 1 (fun x => fderiv ℝ p x v) S :=
    ((hp.fderiv_of_isOpen hO (by norm_num)).clm_apply contDiffOn_const).mono hRO
  obtain ⟨Bg, hDg⟩ := exists_holderZero_of_contDiffOn_compact_convex hconv hS hα (hder g hg)
  obtain ⟨Bp, hBp⟩ := exists_holderZero_family (ι := Fin d × Fin d × Fin d) fun q =>
    exists_holderZero_of_contDiffOn_compact_convex hconv hS hα
      (((hP q.1 q.2.1 q.2.2).of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).mono hRO)
  obtain ⟨Bdp, hBdp⟩ := exists_holderZero_family (ι := Fin d × Fin d × Fin d) fun q =>
    exists_holderZero_of_contDiffOn_compact_convex hconv hS hα
      (hder (fun y => P y q.2.2 q.1 q.2.1) (hP q.1 q.2.1 q.2.2))
  have hH (i j : Fin d) : HolderNormLE 0 α W (fun x => hessianMatrix f x i j) K₀ := by
    refine holderZero_of_abs_le hα.1 (fun x hx => (abs_hessianMatrix_le f x i j).trans
      (hf.2.1 2 le_rfl x hx)) (holderOnWith_of_forall_dist_le fun x hx y hy => ?_)
    rw [Real.dist_eq]
    exact (abs_hessianMatrix_sub_le f x y i j).trans (by
      rw [← dist_eq_norm]
      exact hf.2.2.dist_le hx hy)
  let BX := K₀ + ∑ _ : Fin d, 2 * Bgrad * Bp
  have hX (i j : Fin d) :
      HolderNormLE 0 α W (fun x => chartCorrectedHessian P f x i j) BX := by
    have hp := holderZero_sum hα.1 (univ : Finset (Fin d)) fun k _ =>
      holderZero_mul hα.1 (hGrad k) (holderZero_mono (hBp (i, j, k)) hWS)
    have h := holderZero_add hα.1 (hH i j) (holderZero_neg hα.1 hp)
    simpa only [chartCorrectedHessian, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, sub_eq_add_neg] using h
  let K := max 1 (max K₀ (max BX (max Bgrad (max Bf (max Bg (max Bp Bdp))))))
  refine ⟨K, by simp [K, le_max_iff], by simp [K], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i j => holderZero_weaken (hX i j) (by simp [K, le_max_iff])
  · exact fun k => holderZero_weaken (hGrad k) (by simp [K, le_max_iff])
  · exact holderZero_weaken hDf (by simp [K, le_max_iff])
  · exact holderZero_weaken (holderZero_mono hDg hWS) (by simp [K, le_max_iff])
  · exact fun i j k => holderZero_weaken (holderZero_mono (hBp (i, j, k)) hWS)
      (by simp [K, le_max_iff])
  · exact fun i j k => holderZero_weaken (holderZero_mono (hBdp (i, j, k)) hWS)
      (by simp [K, le_max_iff])

set_option linter.unusedVariables false in
/-- Apply the exact boundary Schauder input to a family of equations with uniform
coefficients and forcing, then pass to a tangential derivative on the closed half-ball. -/
theorem holderNormLE_tangentialWithin_of_quotient_bounds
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
    (hα : α ∈ Ioo (0 : ℝ≥0) 1) {v : E} (hv : v n = 0)
    {f : E → ℝ}
    (hf : HolderNormLE 2 α (halfBall n R) f K) (hsmooth : ContDiffOn ℝ 3 f (halfBall n R))
    (hfc : ContinuousOn f (closure (halfBall n R)))
    (hflat : ∀ x ∈ ball 0 R, x n = 0 → f x = 0)
    {lam : ℝ} (hlam : 0 < lam) {Λ Kf : ℝ≥0}
    (hcoeff : ∀ {t : ℝ}, t ≠ 0 →
      (∀ x ∈ halfBall n r, ∀ s ∈ Icc (0 : ℝ) 1, x + s • (t • v) ∈ halfBall n R) →
      let Q (x : E) := t⁻¹ • (f (x + t • v) - f x)
      (∀ x ∈ halfBall n r, |Q x| ≤ K) ∧
      ∃ (a : E → Mat) (b : E → E) (rhs : E → ℝ),
        (∀ x ∈ halfBall n r, (a x - lam • (1 : Mat)).PosSemidef) ∧
        (∀ i j, HolderNormLE 0 α (halfBall n r) (fun x => a x i j) Λ) ∧
        (∀ k, HolderNormLE 0 α (halfBall n r) (fun x => b x k) Λ) ∧
        HolderNormLE 0 α (halfBall n r) rhs Kf ∧
        ∀ x ∈ halfBall n r, (∑ i, ∑ j, a x i j * hessianMatrix Q x i j) +
          (∑ k, b x k * fderiv ℝ Q x (e k)) = rhs x) :
    ∃ C : ℝ≥0,
      let S := closure (halfBall n (r / 2))
      let D := fun x => fderivWithin ℝ f S x v
      ContDiffOn ℝ 2 D S ∧
        (∀ j ≤ 2, ∀ x ∈ S, ‖iteratedFDerivWithin ℝ j D S x‖ ≤ C) ∧
        HolderOnWith C α (iteratedFDerivWithin ℝ 2 D S) S := by
  let U := halfBall n r
  let V : Set E := ball 0 r ∩ {x | 0 ≤ x n}
  let W := halfBall n R
  let S := halfBall n (r / 2)
  have hU := isOpen_halfBall n r
  have hW := isOpen_halfBall n R
  have hUW : U ⊆ W := fun _ hx => ⟨ball_subset_ball hrR.le hx.1, hx.2⟩
  have hSW : S ⊆ W := fun _ hx => ⟨ball_subset_ball (by linarith only [hr, hrR]) hx.1, hx.2⟩
  have hcU := convex_halfBall n r
  have hnU := halfBall_nonempty n hr
  have hcV : Convex ℝ V := (convex_ball _ _).inter
    ((convex_Ici (0 : ℝ)).linear_preimage (EuclideanSpace.proj n : E →L[ℝ] ℝ).toLinearMap)
  have hUV : U ⊆ V := fun x hx => ⟨hx.1, (show 0 < x n from hx.2).le⟩
  have huniqV := uniqueDiffOn_convex hcV (hnU.mono (interior_maximal hUV hU))
  have hVcl : V ⊆ closure U := halfBall_closed_face_subset_closure n r
  have huniqUcl := uniqueDiffOn_convex hcU.closure
    (hnU.mono (interior_maximal subset_closure hU))
  have hsmall : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖t • v‖ < R - r := by
    have hcont : Continuous (fun t : ℝ => ‖t • v‖) := by fun_prop
    have hlim : Tendsto (fun t : ℝ => ‖t • v‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [zero_smul, norm_zero] using hcont.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
    exact hlim.eventually (Iio_mem_nhds (sub_pos.2 hrR))
  have hresult := holderNormLE_directional_of_boundary_schauder_quotients hGT n hα
    hlam hr (Λ := Λ) (Mu := K) (Kf := Kf) v (hsmooth.mono hSW)
  obtain ⟨C, hC⟩ := hresult (by
    filter_upwards [hsmall, self_mem_nhdsWithin] with t ht htn
    let q (x : E) := t⁻¹ • (f (x + t • v) - f x)
    have hseg (x : E) (hx : x ∈ U) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        x + s • (t • v) ∈ W := by
      have hnorm : ‖s • (t • v)‖ ≤ R - r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans ht.le
      rw [smul_smul] at hnorm ⊢
      obtain ⟨hz, hzc⟩ := tangential_shift_mem_ball hv hx.1 hnorm
      exact ⟨hz, show 0 < (x + (s * t) • v) n from hzc.symm ▸ (show 0 < x n from hx.2)⟩
    have hmove : MapsTo (fun x => x + t • v) U W := fun x hx => by
      simpa only [one_smul] using hseg x hx 1 ⟨zero_le_one, le_rfl⟩
    obtain ⟨hMu, a, b, rhs, haell, ha, hb, hfrhs, heq⟩ :=
      hcoeff (show t ≠ 0 from htn) hseg
    have hqcont : ContinuousOn q (closure U) :=
      ((hfc.comp (continuous_id.add continuous_const).continuousOn
        (hmove.closure (continuous_id.add continuous_const))).sub
          (hfc.mono (closure_mono hUW))).const_smul t⁻¹
    have hq := holderNormLE_two_of_quotient hW hf hUW hmove
    have hq₂ := hq.contDiffOn_closure_two hU hcU hnU hqcont hα.1
    have hqH := (hq.iteratedFDerivWithin_closure_two hU hcU hnU hqcont hα.1).2
    dsimp only
    refine ⟨hq₂.mono hVcl, fun T hTV _ => ⟨(K + K) * ‖t⁻¹‖₊, fun x hx y hy => ?_⟩, ?_, hMu,
      a, b, rhs, ?_, ?_, fun i j => holderZero_holderOnWith (ha i j),
      fun i => holderZero_holderOnWith (hb i), holderZero_abs_le hfrhs,
      holderZero_holderOnWith hfrhs, heq⟩
    · rw [iteratedFDerivWithin_subset hVcl huniqV huniqUcl hq₂ (hTV hx),
        iteratedFDerivWithin_subset hVcl huniqV huniqUcl hq₂ (hTV hy)]
      exact hqH.edist_le (hVcl (hTV hx)) (hVcl (hTV hy))
    · exact directional_quotient_eq_zero_on_flat_face hv hrR.le ht.le hflat
    · intro x hx ξ
      have h := (haell x hx).dotProduct_mulVec_nonneg ξ
      simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul] at h
      exact sub_nonneg.mp h
    · exact fun x hx => ⟨fun i j => holderZero_abs_le (ha i j) x hx,
        fun i => holderZero_abs_le (hb i) x hx⟩)
  have hf₂ := hf.contDiffOn_closure_two hW (convex_halfBall n R)
    (halfBall_nonempty n (hr.trans hrR)) hfc hα.1
  exact ⟨C, holderNormLE_directionalWithin_closure (isOpen_halfBall n (r / 2))
    (convex_halfBall n (r / 2)) (halfBall_nonempty n (half_pos hr))
    (hf₂.mono (closure_mono hSW)) v hα.1 hC⟩

set_option linter.unusedVariables false in
/-- The first boundary Schauder step on a flattened chart. This applies the exact GT §6.2
input to the quotient equation with its actual coefficients, including the flat boundary
condition and within-domain derivatives on the closed face. -/
theorem first_chart_tangential_regular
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
    (hα : α ∈ Ioo (0 : ℝ≥0) 1) {v : E} (hv : v n = 0)
    {f g : E → ℝ} (P : E → Fin d → Mat)
    (hf : HolderNormLE 2 α (halfBall n R) f K) (hsmooth : ContDiffOn ℝ 3 f (halfBall n R))
    (hfc : ContinuousOn f (closure (halfBall n R)))
    (hflat : ∀ x ∈ ball 0 R, x n = 0 → f x = 0)
    (hg : ContDiffOn ℝ 1 g (halfBall n R))
    (hP : ∀ i j k, ContDiffOn ℝ 1 (fun x => P x k i j) (halfBall n R))
    (hdet : ∀ x ∈ halfBall n R, (chartCorrectedHessian P f x).det = g x)
    {μ B : ℝ} (hμ : 0 < μ) (hB : 1 ≤ B)
    (hell : ∀ x ∈ halfBall n R, (chartCorrectedHessian P f x - μ • (1 : Mat)).PosSemidef)
    (hsize : ∀ x ∈ halfBall n R, ∀ i j, |chartCorrectedHessian P f x i j| ≤ B)
    (hX : ∀ i j, HolderOnWith K α (fun x => chartCorrectedHessian P f x i j) (halfBall n R))
    (hGrad : ∀ k, HolderNormLE 0 α (halfBall n R) (fun x => fderiv ℝ f x (e k)) K)
    (hDf : HolderNormLE 0 α (halfBall n R) (fun x => fderiv ℝ f x v) K)
    (hDg : HolderNormLE 0 α (halfBall n R) (fun x => fderiv ℝ g x v) K)
    (hPC : ∀ i j k, HolderNormLE 0 α (halfBall n R) (fun x => P x k i j) K)
    (hDP : ∀ i j k, HolderNormLE 0 α (halfBall n R)
      (fun x => fderiv ℝ (fun y => P y k i j) x v) K) :
    ∃ C : ℝ≥0,
      let S := closure (halfBall n (r / 2))
      let D := fun x => fderivWithin ℝ f S x v
      ContDiffOn ℝ 2 D S ∧
        (∀ j ≤ 2, ∀ x ∈ S, ‖iteratedFDerivWithin ℝ j D S x‖ ≤ C) ∧
        HolderOnWith C α (iteratedFDerivWithin ℝ 2 D S) S := by
  have hW := isOpen_halfBall n R
  have hUW : halfBall n r ⊆ halfBall n R :=
    fun _ hx => ⟨ball_subset_ball hrR.le hx.1, hx.2⟩
  obtain ⟨Λ, Kf, hcoeff⟩ := exists_first_chart_quotient_bounds hα.1 hW hUW P hf.1 hg hP hdet
    hμ hB hell hsize hX hGrad hDf hDg hPC hDP
  exact holderNormLE_tangentialWithin_of_quotient_bounds hGT n hr hrR hα hv hf hsmooth hfc
    hflat (pow_pos hμ (d - 1)) (Λ := Λ) (Kf := Kf) hcoeff


set_option linter.unusedVariables false in
/-- The first boundary bootstrap for the flattened determinant equation. Compact chart
estimates feed the tangential Schauder step, and the determinant recovers the normal entry
on the closed half-ball. -/
theorem first_chart_bootstrap_c3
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
    (n : Fin d) {r R : ℝ} (hr : 0 < r) (hrR : r < R) {α K₀ : ℝ≥0}
    (hα : α ∈ Ioo (0 : ℝ≥0) 1) {f g : E → ℝ} (P : E → Fin d → Mat)
    (hf : HolderNormLE 2 α (halfBall n R) f K₀)
    (hsmooth : ContDiffOn ℝ 3 f (halfBall n R))
    (hfc : ContinuousOn f (closure (halfBall n R)))
    (hflat : ∀ x ∈ ball 0 R, x n = 0 → f x = 0)
    {O : Set E} (hO : IsOpen O) (hRO : closedBall 0 R ⊆ O)
    (hg : ContDiffOn ℝ 2 g O) (hP : ∀ i j k, ContDiffOn ℝ 2 (fun x => P x k i j) O)
    (hdet : ∀ x ∈ halfBall n R, (chartCorrectedHessian P f x).det = g x)
    {μ : ℝ} (hμ : 0 < μ)
    (hell : ∀ x ∈ halfBall n R, (chartCorrectedHessian P f x - μ • (1 : Mat)).PosSemidef) :
    ContDiffOn ℝ 3 f (closure (halfBall n (r / 2))) := by
  let U := halfBall n (r / 2)
  let W := halfBall n R
  have hr₂ : 0 < r / 2 := half_pos hr
  have hUW : U ⊆ W := fun _ hx => ⟨ball_subset_ball (by linarith only [hr, hrR]) hx.1, hx.2⟩
  have hWO : W ⊆ O := fun _ hx => hRO (ball_subset_closedBall hx.1)
  have hclO : closure U ⊆ O := fun _ hx => hRO <|
    closure_minimal (fun _ hx' => ball_subset_closedBall (hUW hx').1)
      isClosed_closedBall hx
  have hf₂ := hf.contDiffOn_closure_two (isOpen_halfBall n R) (convex_halfBall n R)
    (halfBall_nonempty n (hr.trans hrR)) hfc hα.1
  refine contDiffOn_three_of_tangential_and_interior_chart_equation (isOpen_halfBall n (r / 2))
    (convex_halfBall n (r / 2)) (halfBall_nonempty n hr₂) n P (hf₂.mono (closure_mono hUW))
    ((hg.of_le (by norm_num)).mono hclO) (fun i j k => ((hP i j k).of_le (by norm_num)).mono hclO)
    (fun j hj => ?_) hμ (fun x hx => hell x (hUW hx)) (fun x hx => hdet x (hUW hx))
  obtain ⟨K, hK₀, hK, hX, hGrad, hDf, hDg, hPC, hDP⟩ :=
    exists_first_chart_compact_bounds n hα P (e j) hf hO hRO hg hP
  have hfv : HolderNormLE 2 α W f K :=
    ⟨hf.1, fun j hj x hx => (hf.2.1 j hj x hx).trans (by exact_mod_cast hK₀),
      hf.2.2.mono_const hK₀⟩
  have hv : (e j) n = 0 := by simp [hj]
  obtain ⟨C, hC, -, -⟩ := first_chart_tangential_regular hGT n hr hrR hα hv P
    hfv hsmooth hfc hflat ((hg.of_le (by norm_num)).mono hWO)
    (fun i j k => ((hP i j k).of_le (by norm_num)).mono hWO) hdet hμ (by exact_mod_cast hK)
    hell (fun x hx i j => holderZero_abs_le (hX i j) x hx)
    (fun i j => holderZero_holderOnWith (hX i j)) hGrad hDf hDg hPC hDP
  exact hC

end MongeAmpere

end
