/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.HigherRegularity.ChartedHessian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MongeAmpere.Basic.Determinant.CofactorSegment
import MongeAmpere.Basic.Determinant.CofactorBounds
import MongeAmpere.Basic.HessianEntries
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Equation for difference quotients of the flattened solution -/

@[expose] public section

open Set Matrix Finset Filter MeasureTheory Metric
open scoped Topology NNReal

namespace MongeAmpere

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

set_option hygiene false in
local notation "e" => (fun k : Fin d => (EuclideanSpace.single k (1 : ℝ) : E))

/-- A tangential translation preserves the normal coordinate, and stays in the larger ball
when the step is no longer than the difference of the radii. -/
theorem tangential_shift_mem_ball {n : Fin d} {x v : E} (hv : v n = 0) {t r R : ℝ}
    (hx : x ∈ ball 0 r) (ht : ‖t • v‖ ≤ R - r) :
    x + t • v ∈ ball 0 R ∧ (x + t • v) n = x n := by
  have hx' : ‖x‖ < r := by simpa only [mem_ball, dist_zero_right] using hx
  refine ⟨?_, by simp [PiLp.add_apply, PiLp.smul_apply, hv]⟩
  rw [mem_ball, dist_zero_right]
  exact (norm_add_le _ _).trans_lt (by linarith only [hx', ht])

/-- If the transformed solution vanishes on the flat face, so do the tangential
difference quotients on the smaller half-ball. -/
theorem directional_quotient_eq_zero_on_flat_face {n : Fin d} {v : E} (hv : v n = 0)
    {f : E → ℝ} {t r R : ℝ} (hr : r ≤ R) (ht : ‖t • v‖ ≤ R - r)
    (hf : ∀ y ∈ ball (0 : E) R, y n = 0 → f y = 0)
    (x : E) (hx : x ∈ ball 0 r) (hx₀ : x n = 0) :
    t⁻¹ • (f (x + t • v) - f x) = 0 := by
  obtain ⟨hball, hnormal⟩ := tangential_shift_mem_ball hv hx ht
  rw [hf _ hball (hnormal.trans hx₀), hf x (ball_subset_ball hr hx) hx₀, sub_self, smul_zero]

/-- The Hessian in the determinant equation after moving the chart-curvature terms to the
left. `P x k` is the coefficient of the `k`-th spatial gradient component. -/
noncomputable def chartCorrectedHessian (P : E → Fin d → Mat) (f : E → ℝ) (x : E) : Mat :=
  hessianMatrix f x - ∑ k, fderiv ℝ f x (e k) • P x k

/-- The curvature coefficients after expressing the original gradient in chart coordinates. -/
noncomputable def chartCurvatureCoeff (φ : E → E) (T : E → E ≃L[ℝ] E)
    (x : E) (k : Fin d) : Mat :=
  fun i j => ((T x).symm (fderiv ℝ (fderiv ℝ φ) x (e i) (e j))) k

/-- The curvature coefficients are `C²` in a `C⁴` chart. The inverse Jacobian is the
derivative of the forward chart evaluated at the inverse image. -/
theorem contDiffOn_chartCurvatureCoeff {U W : Set E} (hU : IsOpen U) (hW : IsOpen W)
    {χ φ : E → E} (hχ : ContDiffOn ℝ 4 χ W) (hφ : ContDiffOn ℝ 4 φ U)
    (hmaps : MapsTo φ U W) (hinverse : ∀ x ∈ U, χ (φ x) = x)
    (T : E → E ≃L[ℝ] E) (hT : ∀ x ∈ U, fderiv ℝ φ x = (T x).toContinuousLinearMap)
    (i j k : Fin d) : ContDiffOn ℝ 2 (fun x => chartCurvatureCoeff φ T x k i j) U := by
  have hinv (x : E) (hx : x ∈ U) : fderiv ℝ χ (φ x) = (T x).symm.toContinuousLinearMap := by
    have hχx := ((hχ (φ x) (hmaps hx)).contDiffAt (hW.mem_nhds (hmaps hx))).differentiableAt
      (by norm_num)
    have hφx := ((hφ x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
    have heq : χ ∘ φ =ᶠ[𝓝 x] id := eventuallyEq_of_mem (hU.mem_nhds hx) hinverse
    have hc : fderiv ℝ (χ ∘ φ) x = fderiv ℝ (id : E → E) x := heq.fderiv_eq
    rw [fderiv_comp x hχx hφx, hT x hx, fderiv_id] at hc
    ext1 a
    have h := congrArg (fun (L : E →L[ℝ] E) => L ((T x).symm a)) hc
    simpa using h
  have hDχ : ContDiffOn ℝ 2 (fun x => fderiv ℝ χ (φ x)) U :=
    (hχ.fderiv_of_isOpen hW (by norm_num)).comp (hφ.of_le (by norm_num)) hmaps
  have hDφ : ContDiffOn ℝ 2 (fderiv ℝ (fderiv ℝ φ)) U :=
    (hφ.fderiv_of_isOpen hU (m := 3) (by norm_num)).fderiv_of_isOpen hU (by norm_num)
  have hterm := hDχ.clm_apply ((hDφ.clm_apply (g := fun _ => e i) contDiffOn_const).clm_apply
    (g := fun _ => e j) contDiffOn_const)
  exact ((EuclideanSpace.proj k : E →L[ℝ] ℝ).contDiff.comp_contDiffOn hterm).congr
    (fun x hx => by simp only [chartCurvatureCoeff, Function.comp_apply, hinv x hx]; rfl)

/-- The determinant of the chart Jacobian, squared, is a `C³` function for a `C⁴` chart. -/
theorem contDiffOn_chartJacobian_det_sq {U : Set E} (hU : IsOpen U) {φ : E → E}
    (hφ : ContDiffOn ℝ 4 φ U) : ContDiffOn ℝ 3
      (fun x => (Matrix.of fun a i => fderiv ℝ φ x (e i) a).det ^ 2) U := by
  have hDφ : ContDiffOn ℝ 3 (fderiv ℝ φ) U := hφ.fderiv_of_isOpen hU (by norm_num)
  have hcoord (a i : Fin d) : ContDiffOn ℝ 3 (fun x => fderiv ℝ φ x (e i) a) U :=
    (EuclideanSpace.proj a : E →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (hDφ.clm_apply contDiffOn_const)
  apply ContDiffOn.pow
  simp only [Matrix.det_apply', Matrix.of_apply]
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => hcoord (σ i) i)

/-- The corrected Hessian of the flattened solution is the pullback of the original Hessian. -/
theorem chartCorrectedHessian_eq_of_comp {u : E → ℝ} {φ : E → E} {x : E}
    (hu : ContDiffAt ℝ 2 u (φ x)) (hφ : ContDiffAt ℝ 2 φ x)
    (T : E → E ≃L[ℝ] E) (hT : fderiv ℝ φ x = (T x).toContinuousLinearMap) :
    let J : Mat := fun a i => fderiv ℝ φ x (e i) a
    chartCorrectedHessian (chartCurvatureCoeff φ T) (u ∘ φ) x =
      Jᵀ * hessianMatrix u (φ x) * J := by
  intro J
  have heq : (∑ k, fderiv ℝ (u ∘ φ) x (e k) • chartCurvatureCoeff φ T x k : Mat) =
      fun i j => fderiv ℝ u (φ x) (fderiv ℝ (fderiv ℝ φ) x (e i) (e j)) := by
    ext i j
    rw [fderiv_eq_chart_grad_inverse (hu.differentiableAt two_ne_zero)
      (hφ.differentiableAt two_ne_zero) (T x) hT]
    let a := (T x).symm (fderiv ℝ (fderiv ℝ φ) x (e i) (e j))
    have hsum : a = ∑ k, a k • e k := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    change _ = fderiv ℝ (u ∘ φ) x a
    conv_rhs => rw [hsum]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, chartCurvatureCoeff,
      map_sum, map_smul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [chartCorrectedHessian, heq]
  exact hessian_sub_chart_curvature hu hφ

/-- The corrected Hessian of the flattened solution has determinant `det(Dφ)²`. -/
theorem chartCorrectedHessian_det_of_comp {u : E → ℝ} {φ : E → E} {x : E}
    (hu : ContDiffAt ℝ 2 u (φ x)) (hφ : ContDiffAt ℝ 2 φ x)
    (T : E → E ≃L[ℝ] E) (hT : fderiv ℝ φ x = (T x).toContinuousLinearMap)
    (hdet : (hessianMatrix u (φ x)).det = 1) :
    let J : Mat := fun a i => fderiv ℝ φ x (e i) a
    (chartCorrectedHessian (chartCurvatureCoeff φ T) (u ∘ φ) x).det = J.det ^ 2 := by
  intro J
  have heq : chartCorrectedHessian (chartCurvatureCoeff φ T) (u ∘ φ) x =
      Jᵀ * hessianMatrix u (φ x) * J := chartCorrectedHessian_eq_of_comp hu hφ T hT
  rw [heq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet, mul_one, pow_two]

/-- The matrix of principal coefficients for the tangential difference quotient is a segment
average of the cofactor, at the two corrected Hessians. -/
noncomputable def chartCofactorAverage (A B : Mat) : Mat :=
  fun i j => ∫ s in (0 : ℝ)..1, ((1 - s) • A + s • B).adjugateᵀ i j

/-- A common positive lower bound for the endpoint Hessians gives a lower bound for
the averaged principal coefficient, uniform in the size of the tangential step. -/
theorem posSemidef_chartCofactorAverage_sub_smul_one {A B : Mat} {μ : ℝ} (hμ : 0 ≤ μ)
    (hA : (A - μ • (1 : Mat)).PosSemidef) (hB : (B - μ • (1 : Mat)).PosSemidef) :
    (chartCofactorAverage A B - μ ^ (d - 1) • (1 : Mat)).PosSemidef := by
  let L : Mat := μ • (1 : Mat)
  let C : Mat := μ ^ (d - 1) • (1 : Mat)
  let H (s : ℝ) : Mat := (1 - s) • A + s • B
  have hL : L.PosSemidef := PosSemidef.one.smul hμ
  have hcont : Continuous H := by dsimp [H]; fun_prop
  have hint (i j : Fin d) : IntervalIntegrable (fun s => (H s).adjugateᵀ i j) volume 0 1 :=
    (continuous_cof_apply hcont i j).intervalIntegrable 0 1
  have hpos (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ((H s).adjugateᵀ - C).PosSemidef := by
    have hcomb : (H s - L).PosSemidef := by
      have heq : H s - L = (1 - s) • (A - L) + s • (B - L) := calc
        _ = H s - ((1 - s) • L + s • L) := by rw [← add_smul, sub_add_cancel, one_smul]
        _ = _ := by dsimp [H]; rw [smul_sub, smul_sub]; abel
      rw [heq]
      exact (hA.smul (sub_nonneg.2 hs.2)).add (hB.smul hs.1)
    have h := posSemidef_cof_sub_cof hL hcomb
    simpa only [L, C, cof_smul, Fintype.card_fin, Matrix.adjugate_one, Matrix.transpose_one] using h
  have havg := posSemidef_intervalIntegral (M := fun s => (H s).adjugateᵀ - C)
    (fun i j => (hint i j).sub intervalIntegrable_const) hpos
  convert havg using 1
  ext i j
  simp only [chartCofactorAverage, Matrix.sub_apply, Matrix.of_apply]
  rw [intervalIntegral.integral_sub (hint i j) intervalIntegrable_const]
  simp [H, C]

private theorem abs_segment_value_le {a b c s : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ c)
    (hs : s ∈ Icc (0 : ℝ) 1) : |(1 - s) * a + s * b| ≤ c := by
  have hs₀ := hs.1
  have hs₁ := sub_nonneg.2 hs.2
  calc
    _ ≤ |(1 - s) * a| + |s * b| := abs_add_le _ _
    _ = (1 - s) * |a| + s * |b| := by rw [abs_mul, abs_mul, abs_of_nonneg hs₀, abs_of_nonneg hs₁]
    _ ≤ (1 - s) * c + s * c := add_le_add
      (mul_le_mul_of_nonneg_left ha hs₁) (mul_le_mul_of_nonneg_left hb hs₀)
    _ = c := by ring

/-- The principal coefficient inherits the common Hölder modulus of its endpoint fields.
The constant depends on the dimension, the entry bound and the common Hölder constant. -/
theorem exists_holderOnWith_chartCofactorAverage (d : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (K : ℝ≥0) : ∃ D : ℝ≥0, ∀ {α : ℝ≥0} {U : Set (EuclideanSpace ℝ (Fin d))}
    (X Y : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
    (∀ x ∈ U, ∀ i j, |X x i j| ≤ R ∧ |Y x i j| ≤ R) →
    (∀ i j, HolderOnWith K α (fun x => X x i j) U ∧ HolderOnWith K α (fun x => Y x i j) U) →
    ∀ i j, HolderOnWith D α (fun x => chartCofactorAverage (X x) (Y x) i j) U := by
  let C : ℝ := (d : ℝ) ^ 2 * ((d : ℝ) ^ (2 * d) * R ^ (d - 2))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨Real.toNNReal (C * K), fun {α U} X Y hsize hholder i j => ?_⟩
  refine holderOnWith_of_forall_dist_le fun x hx y hy => ?_
  let H (p : EuclideanSpace ℝ (Fin d)) (s : ℝ) := (1 - s) • X p + s • Y p
  let Q (p : EuclideanSpace ℝ (Fin d)) (s : ℝ) := (H p s).adjugateᵀ i j
  have hQ (p : EuclideanSpace ℝ (Fin d)) : Continuous (Q p) :=
    continuous_cof_apply (by dsimp [H]; fun_prop) i j
  have hb (p : EuclideanSpace ℝ (Fin d)) (hp : p ∈ U) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
      (a b : Fin d) : |H p s a b| ≤ R :=
    abs_segment_value_le (hsize p hp a b).1 (hsize p hp a b).2 hs
  have hD (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (a b : Fin d) :
      |H x s a b - H y s a b| ≤ K * dist x y ^ (α : ℝ) := by
    have hX := (hholder a b).1.dist_le hx hy
    have hY := (hholder a b).2.dist_le hx hy
    rw [Real.dist_eq] at hX hY
    have heq : H x s a b - H y s a b =
        (1 - s) * (X x a b - X y a b) + s * (Y x a b - Y y a b) := by
      simp only [H, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact abs_segment_value_le hX hY hs
  rw [Real.dist_eq]
  change |(∫ s in (0 : ℝ)..1, Q x s) - ∫ s in (0 : ℝ)..1, Q y s| ≤ _
  rw [← intervalIntegral.integral_sub ((hQ x).intervalIntegrable 0 1)
      ((hQ y).intervalIntegrable 0 1), ← Real.norm_eq_abs, Real.coe_toNNReal _ (by positivity),
    mul_assoc]
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s => Q x s - Q y s) (a := 0) (b := 1) (C := C * (K * dist x y ^ (α : ℝ)))
    fun s hs => by
      have hss : s ∈ Icc (0 : ℝ) 1 := by
        simpa only [Set.uIcc_of_le zero_le_one] using Set.uIoc_subset_uIcc hs
      rw [Real.norm_eq_abs]
      exact abs_adjugate_transpose_sub_le (hb x hx s hss) (hb y hy s hss) (hD s hss) i j
  simpa only [sub_zero, abs_one, mul_one] using hI

/-- Uniform ellipticity, size and Hölder bounds of the principal coefficient in the
first tangential difference-quotient equation. The bounds are independent of the step. -/
theorem exists_chart_quotient_principal_bounds (d : ℕ) {R : ℝ} (hR : 1 ≤ R) (K : ℝ≥0) :
    ∃ D : ℝ≥0, ∀ {α : ℝ≥0} {U W : Set (EuclideanSpace ℝ (Fin d))}
      (X : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) {v : EuclideanSpace ℝ (Fin d)}
      {t μ : ℝ}, 0 ≤ μ → U ⊆ W → MapsTo (fun x => x + t • v) U W →
      (∀ x ∈ W, ∀ i j, |X x i j| ≤ R) →
      (∀ i j, HolderOnWith K α (fun x => X x i j) W) →
      (∀ x ∈ W, (X x - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) →
      let A := fun x => chartCofactorAverage (X x) (X (x + t • v))
      (∀ x ∈ U, (A x - μ ^ (d - 1) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) ∧
      (∀ x ∈ U, ∀ i j, |A x i j| ≤ (D : ℝ)) ∧
      (∀ i j, HolderOnWith D α (fun x => A x i j) U) := by
  let C : ℝ := (d : ℝ) ^ 2 * ((d : ℝ) ^ (2 * d) * R ^ (d - 2))
  let B := 1 + C * (R + 1)
  have hB : 0 ≤ B := by dsimp [B, C]; positivity
  obtain ⟨D, hD⟩ := exists_holderOnWith_chartCofactorAverage d (zero_le_one.trans hR) K
  refine ⟨max D (Real.toNNReal B), fun {α U W} X {v t μ} hμ hUW hshift hsize hα hell => ?_⟩
  intro A
  have hholder (i j : Fin d) : HolderOnWith D α (fun x => A x i j) U := by
    refine hD X (fun x => X (x + t • v)) (fun x hx i j => ⟨hsize x (hUW hx) i j,
      hsize _ (hshift hx) i j⟩) (fun i j => ⟨(hα i j).mono hUW, ?_⟩) i j
    refine holderOnWith_of_forall_dist_le fun x hx y hy => ?_
    simpa only [dist_add_right] using (hα i j).dist_le (hshift hx) (hshift hy)
  refine ⟨fun x hx => posSemidef_chartCofactorAverage_sub_smul_one hμ (hell x (hUW hx))
    (hell _ (hshift hx)), fun x hx i j => ?_, fun i j x hx y hy => ?_⟩
  · let H (s : ℝ) := (1 - s) • X x + s • X (x + t • v)
    have hId (i j : Fin d) : |(1 : Matrix (Fin d) (Fin d) ℝ) i j| ≤ 1 := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    have hb (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (a b : Fin d) : |H s a b| ≤ R :=
      abs_segment_value_le (hsize _ (hUW hx) a b) (hsize _ (hshift hx) a b) hs
    have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (a b : Fin d) :
        |H s a b - (1 : Matrix (Fin d) (Fin d) ℝ) a b| ≤ R + 1 :=
      (abs_sub _ _).trans (add_le_add (hb s hs a b) (hId a b))
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun s => (H s).adjugateᵀ i j) (C := B) fun s hs => by
        have hss : s ∈ Icc (0 : ℝ) 1 := by
          simpa only [Set.uIcc_of_le zero_le_one] using Set.uIoc_subset_uIcc hs
        have h := abs_adjugate_transpose_sub_le (hb s hss) (fun a b => (hId a b).trans hR)
          (hd s hss) i j
        rw [Matrix.adjugate_one, Matrix.transpose_one] at h
        rw [Real.norm_eq_abs, ← sub_add_cancel ((H s).adjugateᵀ i j) ((1 : Mat) i j)]
        exact (abs_add_le _ _).trans ((add_le_add h (hId i j)).trans_eq (add_comm _ _))
    have hbound : |A x i j| ≤ B := by
      simpa only [A, chartCofactorAverage, H, Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hI
    exact hbound.trans (by rw [NNReal.coe_max, Real.coe_toNNReal _ hB]; exact le_max_right _ _)
  · exact (hholder i j x hx y hy).trans (by gcongr; exact le_max_left _ _)

/-- The difference quotient is the line average of the directional derivative. This is
used to obtain bounds for the forcing that are uniform in the tangential step. -/
theorem directional_quotient_eq_intervalIntegral {W : Set E} (hW : IsOpen W)
    {f : E → ℝ} (hf : ContDiffOn ℝ 1 f W) {x v : E} {t : ℝ} (ht : t ≠ 0)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, x + s • (t • v) ∈ W) :
    t⁻¹ * (f (x + t • v) - f x) = ∫ s in (0 : ℝ)..1, fderiv ℝ f (x + s • (t • v)) v := by
  let w (s : ℝ) := x + s • (t • v)
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hcont : ContinuousOn (fun s => fderiv ℝ f (w s) v) (Icc (0 : ℝ) 1) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn
      (hf.continuousOn_fderiv_of_isOpen hW le_rfl)).comp hw.continuousOn hseg
  have hderiv (s : ℝ) (hs : s ∈ Set.uIcc 0 1) :
      HasDerivAt (fun θ => f (w θ)) (t * fderiv ℝ f (w s) v) s := by
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hd := ((hf (w s) (hseg s hs)).contDiffAt (hW.mem_nhds (hseg s hs))).differentiableAt
      one_ne_zero
    have hline : HasDerivAt w (t • v) s := by
      simpa only [w, id_eq, one_smul] using ((hasDerivAt_id s).smul_const (t • v)).const_add x
    simpa only [Function.comp_def, map_smul, smul_eq_mul] using
      hd.hasFDerivAt.comp_hasDerivAt s hline
  have hint : IntervalIntegrable (fun s : ℝ => t * fderiv ℝ f (w s) v) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.mul hcont
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [intervalIntegral.integral_const_mul, w, zero_smul, one_smul, add_zero] at hFTC
  rw [← hFTC, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]

/-- Boundedness and Hölder bounds of a directional derivative give the same constants for
all its difference quotients whose line segments remain in the chart. -/
theorem directional_quotient_uniform_bounds {U W : Set E} (hW : IsOpen W)
    {f : E → ℝ} (hf : ContDiffOn ℝ 1 f W) {v : E} {t : ℝ} (ht : t ≠ 0)
    (hseg : ∀ x ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, x + s • (t • v) ∈ W)
    {M : ℝ} {K α : ℝ≥0} (hM : ∀ x ∈ W, |fderiv ℝ f x v| ≤ M)
    (hα : HolderOnWith K α (fun x => fderiv ℝ f x v) W) :
    let q (x : E) := t⁻¹ * (f (x + t • v) - f x)
    (∀ x ∈ U, |q x| ≤ M) ∧ HolderOnWith K α q U := by
  intro q
  let F (x : E) (s : ℝ) := fderiv ℝ f (x + s • (t • v)) v
  have hEq (x : E) (hx : x ∈ U) : q x = ∫ s in (0 : ℝ)..1, F x s :=
    directional_quotient_eq_intervalIntegral hW hf ht (hseg x hx)
  have hcont (x : E) (hx : x ∈ U) : IntervalIntegrable (F x) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    have hline : Continuous (fun s : ℝ => x + s • (t • v)) := by fun_prop
    exact ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn
      (hf.continuousOn_fderiv_of_isOpen hW le_rfl)).comp hline.continuousOn (hseg x hx)
  refine ⟨fun x hx => ?_, holderOnWith_of_forall_dist_le fun x hx y hy => ?_⟩
  · rw [hEq x hx, ← Real.norm_eq_abs]
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := F x) (C := M) fun s hs => by
        rw [Real.norm_eq_abs]
        have hs' : s ∈ Icc (0 : ℝ) 1 := by
          simpa only [Set.uIcc_of_le zero_le_one] using Set.uIoc_subset_uIcc hs
        exact hM _ (hseg x hx s hs')
    simpa only [sub_zero, abs_one, mul_one] using hI
  · rw [Real.dist_eq, hEq x hx, hEq y hy, ← intervalIntegral.integral_sub (hcont x hx) (hcont y hy),
      ← Real.norm_eq_abs]
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun s => F x s - F y s) (C := (K : ℝ) * dist x y ^ (α : ℝ)) fun s hs => by
        have hs' : s ∈ Icc (0 : ℝ) 1 := by
          simpa only [Set.uIcc_of_le zero_le_one] using Set.uIoc_subset_uIcc hs
        have h := hα.dist_le (hseg x hx s hs') (hseg y hy s hs')
        rw [dist_add_right, Real.dist_eq] at h
        simpa only [F, Real.norm_eq_abs] using h
    simpa only [sub_zero, abs_one, mul_one] using hI

/-- On the open chart, differentiation of a quotient commutes with its translation. -/
theorem iteratedFDeriv_chart_quotient {f : E → ℝ} {x v : E} {t : ℝ} {j : ℕ}
    (hf : ContDiffAt ℝ j f x) (hf' : ContDiffAt ℝ j f (x + t • v)) :
    iteratedFDeriv ℝ j (fun y => t⁻¹ • (f (y + t • v) - f y)) x =
      t⁻¹ • (iteratedFDeriv ℝ j f (x + t • v) - iteratedFDeriv ℝ j f x) := by
  have htrans : ContDiffAt ℝ j (fun y => f (y + t • v)) x :=
    hf'.comp x (contDiffAt_id.add contDiffAt_const)
  rw [iteratedFDeriv_const_smul_apply' (htrans.sub hf), fun_iteratedFDeriv_sub_apply htrans hf,
    iteratedFDeriv_comp_add_right]

/-- The actual tangential quotient equation at a chart point. The curvature at the translated
point contributes the first-order term. The forcing consists of the determinant right-hand
side quotient and the quotient of the chart curvature coefficients. -/
theorem chart_directional_quotient_equation {f g : E → ℝ} (P : E → Fin d → Mat)
    {x v : E} {t : ℝ} (hf : ContDiffAt ℝ 2 f x) (hf' : ContDiffAt ℝ 2 f (x + t • v))
    (hd : (chartCorrectedHessian P f x).det = g x)
    (hd' : (chartCorrectedHessian P f (x + t • v)).det = g (x + t • v)) :
    let z := x + t • v
    let q (y : E) := t⁻¹ • (f (y + t • v) - f y)
    let A := chartCofactorAverage (chartCorrectedHessian P f x) (chartCorrectedHessian P f z)
    (∑ i, ∑ j, A i j * (hessianMatrix q x i j - ∑ k, fderiv ℝ q x (e k) * P z k i j)) =
      t⁻¹ * (g z - g x) +
        ∑ i, ∑ j, A i j * ∑ k, fderiv ℝ f x (e k) * (t⁻¹ * (P z k i j - P x k i j)) := by
  intro z q A
  have hgrad (k : Fin d) : fderiv ℝ q x (e k) =
      t⁻¹ * (fderiv ℝ f z (e k) - fderiv ℝ f x (e k)) := by
    have heq := congrArg (fun m => m (fun _ => e k)) <|
      iteratedFDeriv_chart_quotient (x := x) (v := v) (t := t) (j := 1)
        (hf.of_le (by norm_num)) (hf'.of_le (by norm_num))
    simpa only [q, z, iteratedFDeriv_one_apply, smul_apply, sub_apply, smul_eq_mul] using heq
  have hhess (i j : Fin d) : hessianMatrix q x i j =
      t⁻¹ * (hessianMatrix f z i j - hessianMatrix f x i j) := by
    have heq := congrArg (fun m => m ![e i, e j]) <|
      iteratedFDeriv_chart_quotient (x := x) (v := v) (t := t) (j := 2) hf hf'
    simpa only [q, z, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_apply, sub_apply, smul_eq_mul, hessianMatrix] using heq
  have hdiff (i j : Fin d) : t⁻¹ * (chartCorrectedHessian P f z - chartCorrectedHessian P f x) i j =
      (hessianMatrix q x i j - ∑ k, fderiv ℝ q x (e k) * P z k i j) -
        ∑ k, fderiv ℝ f x (e k) * (t⁻¹ * (P z k i j - P x k i j)) := by
    have hsum : t⁻¹ * ((∑ k, fderiv ℝ f z (e k) * P z k i j) -
        ∑ k, fderiv ℝ f x (e k) * P x k i j) =
        (∑ k, fderiv ℝ q x (e k) * P z k i j) +
          ∑ k, fderiv ℝ f x (e k) * (t⁻¹ * (P z k i j - P x k i j)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hgrad]
      ring
    calc
      _ = t⁻¹ * (hessianMatrix f z i j - hessianMatrix f x i j) -
          t⁻¹ * ((∑ k, fderiv ℝ f z (e k) * P z k i j) -
            ∑ k, fderiv ℝ f x (e k) * P x k i j) := by
        simp only [chartCorrectedHessian, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul]
        ring
      _ = _ := by rw [← hhess, hsum]; ring
  have hseg := sum_integral_cof_segment_mul_sub (chartCorrectedHessian P f x)
    (chartCorrectedHessian P f z)
  change (∑ i, ∑ j, A i j * (chartCorrectedHessian P f z - chartCorrectedHessian P f x) i j) =
    (chartCorrectedHessian P f z).det - (chartCorrectedHessian P f x).det at hseg
  have hdz : (chartCorrectedHessian P f z).det = g z := hd'
  rw [hdz, hd] at hseg
  have hscaled :
      (∑ i, ∑ j, A i j * (t⁻¹ * (chartCorrectedHessian P f z - chartCorrectedHessian P f x) i j)) =
        t⁻¹ * (g z - g x) := by
    rw [← hseg]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  simp only [hdiff, mul_sub, Finset.sum_sub_distrib] at hscaled ⊢
  linarith only [hscaled]

/-- Coordinate form of the quotient equation, with principal coefficient `A`, first-order
coefficient `b` and zero zeroth-order coefficient as in the boundary Schauder estimate. -/
theorem chart_directional_quotient_schauder_form {f g : E → ℝ} (P : E → Fin d → Mat)
    {x v : E} {t : ℝ} (hf : ContDiffAt ℝ 2 f x) (hf' : ContDiffAt ℝ 2 f (x + t • v))
    (hd : (chartCorrectedHessian P f x).det = g x)
    (hd' : (chartCorrectedHessian P f (x + t • v)).det = g (x + t • v)) :
    let z := x + t • v
    let q (y : E) := t⁻¹ • (f (y + t • v) - f y)
    let A := chartCofactorAverage (chartCorrectedHessian P f x) (chartCorrectedHessian P f z)
    let b (k : Fin d) := -∑ i, ∑ j, A i j * P z k i j
    (∑ i, ∑ j, A i j * hessianMatrix q x i j) + ∑ k, b k * fderiv ℝ q x (e k) =
      t⁻¹ * (g z - g x) +
        ∑ i, ∑ j, A i j * ∑ k, fderiv ℝ f x (e k) * (t⁻¹ * (P z k i j - P x k i j)) := by
  intro z q A b
  have hswap : (∑ i, ∑ j, A i j * ∑ k, fderiv ℝ q x (e k) * P z k i j) =
      ∑ k, (∑ i, ∑ j, A i j * P z k i j) * fderiv ℝ q x (e k) := calc
    _ = ∑ i, ∑ k, ∑ j, A i j * (fderiv ℝ q x (e k) * P z k i j) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, A i j * (fderiv ℝ q x (e k) * P z k i j) := Finset.sum_comm
    _ = _ := by
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring
  have h := chart_directional_quotient_equation P hf hf' hd hd'
  change (∑ i, ∑ j, A i j * (hessianMatrix q x i j - ∑ k, fderiv ℝ q x (e k) * P z k i j)) = _ at h
  simp only [mul_sub, Finset.sum_sub_distrib, hswap] at h
  simpa only [b, A, z, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg, mul_sub,
    Finset.sum_sub_distrib] using h

end MongeAmpere

end
