/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Smooth.BoundaryRegularity.ChartEquation
public import MongeAmpere.Statements.InteriorW2p.IsSmoothUniformlyConvexDomain
import MongeAmpere.Elliptic.LinearDirichlet.C2AlphaComposition
import MongeAmpere.Viscosity.Stability
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# All derivatives of the solution in a boundary chart

Part of the boundary regularity theory for (F7); see the outline in
`Dirichlet/Smooth/BoundaryRegularity/HolderClassAt.lean`. In the chart `X = chartX Ψ e R`
(`Dirichlet/Smooth/BoundaryRegularity/ChartEquation.lean`) at a boundary point `Ψ e` of `U`,
`u = v ∘ X - g ∘ X` satisfies the hypotheses of `holAt_of_ma_bdry`
(`Dirichlet/Smooth/BoundaryRegularity/MongeAmpereBootstrap.lean`) at `0`:
* `u ∈ HolAt 2` from `HasC2AlphaBound U v` (`hasC2AlphaBound_comp`) and smoothness of `g ∘ X`;
* `u → 0` at the flat boundary from `v = g` on `∂U` and continuity of `v` on `closure U`;
* `Gₖ = chartG X Y k`, `P = chartP X Y (g ∘ X)`, `F = det (DX)² f ∘ X`, `L = log F` are smooth;
* `qOpBreg u G P = DXᵀ D²v(X) DX` is uniformly elliptic (convexity, `‖D²v‖ ≤ K`,
  `det = F ≥ c > 0`, `inner_ge_of_det_ge`).

## Main results

* `holAt_chart`: `u ∈ HolAt m` at `0` for every `m`.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology InnerProductSpace
open scoped ContDiff RealInnerProductSpace

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-! ### Auxiliary facts -/

theorem det_ne_zero_of_comp_eq_id_breg {A B : (E n) →L[ℝ] (E n)}
    (h : B.comp A = ContinuousLinearMap.id ℝ (E n)) : A.det ≠ 0 := by
  intro h0
  have h1 : (B.comp A).det = B.det * A.det := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  rw [h, h0, mul_zero] at h1
  have h2 : (ContinuousLinearMap.id ℝ (E n)).det = 1 := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]
  rw [h2] at h1
  exact one_ne_zero h1

theorem contDiffOn_det_breg {N : WithTop ℕ∞} {s : Set (E n)}
    {M : (E n) → Matrix (Fin n) (Fin n) ℝ} (h : ∀ i j, ContDiffOn ℝ N (fun y => M y i j) s) :
    ContDiffOn ℝ N (fun y => (M y).det) s := by
  have h' : ContDiffOn ℝ N (fun y => ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M y (σ i) i) s :=
    ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => h (σ i) i)
  refine h'.congr fun y _ => ?_
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]

theorem contDiffOn_fderiv_top_breg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set (E n)} (hs : IsOpen s) {f : (E n) → F} (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (fderiv ℝ f) s :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen hs).1 hf).2

theorem holAt_of_contDiffOn_top {e : E n} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {O : Set (E n)}
    (hO : IsOpen O) {x : E n} (hx : x ∈ O) {f : (E n) → ℝ} (hf : ContDiffOn ℝ ∞ f O) (m : ℕ) :
    HolAt e α m f x :=
  HolAt.of_contDiffOn hα₀ hα₁ hO hx (hf.of_le (by exact_mod_cast le_top))

/-- Uniform `C³` bounds of a chart on `closedBall 0 (1/8)`. -/
theorem exists_iteratedFDeriv_bound_breg {X : (E n) → E n}
    (hX : ContDiffOn ℝ ∞ X (ball (0 : E n) (1 / 3))) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ y ∈ closedBall (0 : E n) (1 / 8),
      ‖iteratedFDeriv ℝ 1 X y‖ ≤ L ∧ ‖iteratedFDeriv ℝ 2 X y‖ ≤ L ∧
        ‖iteratedFDeriv ℝ 3 X y‖ ≤ L := by
  have hsub : closedBall (0 : E n) (1 / 8) ⊆ ball 0 (1 / 3) :=
    closedBall_subset_ball (by norm_num)
  have hb : ∀ k : ℕ, ∃ M, ∀ y ∈ closedBall (0 : E n) (1 / 8),
      ‖iteratedFDeriv ℝ k X y‖ ≤ M := fun k =>
    (isCompact_closedBall _ _).exists_bound_of_continuousOn
      ((ContinuousOn.continuousOn_iteratedFDeriv hX isOpen_ball
        (by exact_mod_cast le_top)).mono hsub)
  obtain ⟨M1, hM1⟩ := hb 1
  obtain ⟨M2, hM2⟩ := hb 2
  obtain ⟨M3, hM3⟩ := hb 3
  refine ⟨max 1 (max M1 (max M2 M3)), le_max_left _ _, fun y hy =>
    ⟨(hM1 y hy).trans ?_, (hM2 y hy).trans ?_, (hM3 y hy).trans ?_⟩⟩ <;>
    simp only [le_max_iff, le_refl, true_or, or_true]

/-- `C^{2,α}` bounds of `v ∘ X` on the half ball `B_{1/8}⁺`. -/
theorem exists_hasC2AlphaBound_chart {U : Set (E n)} {v : (E n) → ℝ} {α K : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) (hv : MongeAmpere.HasC2AlphaBound U v α K) {X : (E n) → E n}
    (hX : ContDiffOn ℝ ∞ X (ball (0 : E n) (1 / 3))) {e : E n}
    (hXU : MapsTo X (ball (0 : E n) (1 / 8) ∩ upperH e) U) :
    ∃ C, MongeAmpere.HasC2AlphaBound (ball (0 : E n) (1 / 8) ∩ upperH e)
      (fun y => v (X y)) α C := by
  obtain ⟨L, -, hL⟩ := exists_iteratedFDeriv_bound_breg hX
  set V := ball (0 : E n) (1 / 8) ∩ upperH e with hV
  have hVb : ∀ y ∈ V, y ∈ closedBall (0 : E n) (1 / 8) := fun y hy =>
    ball_subset_closedBall hy.1
  have hVc : Convex ℝ V := convex_ball_zero_inter_upperH e _
  have hVD : ∀ y ∈ V, ∀ z ∈ V, dist y z ≤ 1 := fun y hy z hz => by
    have := dist_le_of_mem_ball_breg hy.1 hz.1; linarith
  have hVsub : V ⊆ ball (0 : E n) (1 / 3) := fun y hy => ball_subset_ball (by norm_num) hy.1
  have hca : ∀ y ∈ V, ContDiffAt ℝ 3 X y := fun y hy =>
    (hX.contDiffAt (isOpen_ball.mem_nhds (hVsub hy))).of_le (by norm_cast)
  have hX2 : ContDiffOn ℝ 2 X V := (hX.mono hVsub).of_le (by norm_cast)
  refine ⟨_, hasC2AlphaBound_comp (D := 1) hα₀ hα₁
    ((isOpen_ball).inter (isOpen_upperH e)) hVc hVD hv
    hX2 hXU (L := L)
    (fun y hy => by rw [norm_fderiv_eq_iter]; exact (hL y (hVb y hy)).1)
    (fun y hy => by rw [norm_fderiv2_eq_iter]; exact (hL y (hVb y hy)).2.1)
    (fun y hy z hz => ?_)⟩
  have h1 := norm_fderiv2_sub_le_of_iter hVc hca (fun x hx => (hL x (hVb x hx)).2.2) hy hz
  have h1' : ‖fderiv ℝ (fderiv ℝ X) y - fderiv ℝ (fderiv ℝ X) z‖ ≤ L * dist y z := by
    rw [dist_eq_norm]; exact h1
  refine h1'.trans (mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans (hL y (hVb y hy)).1))
  exact Real.self_le_rpow_of_le_one dist_nonneg (hVD y hy z hz) hα₁

/-! ### Smoothness of the chart fields -/

theorem contDiffOn_chartG_inner {X Y : (E n) → E n} {O : Set (E n)} (hO : IsOpen O)
    (hX : ContDiffOn ℝ ∞ X O) (hY : ContDiff ℝ ∞ Y) (k i j : Fin n) :
    ContDiffOn ℝ ∞ (fun y => ⟪chartG X Y k y (stdE i), stdE j⟫) O := by
  have hDY : ContDiffOn ℝ ∞ (fun y => fderiv ℝ Y (X y)) O :=
    (contDiff_infty_iff_fderiv.1 hY).2.comp_contDiffOn hX
  have hD2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ X)) O :=
    contDiffOn_fderiv_top_breg hO (contDiffOn_fderiv_top_breg hO hX)
  have h := (contDiffOn_const (c := (stdE k : E n))).inner ℝ
    (hDY.clm_apply ((hD2.clm_apply (contDiffOn_const (c := (stdE i : E n)))).clm_apply
      (contDiffOn_const (c := (stdE j : E n)))))
  exact h.congr fun y _ => inner_chartG X Y k y _ _

theorem contDiffOn_chartP_inner {X Y : (E n) → E n} {φ : (E n) → ℝ} {O : Set (E n)}
    (hO : IsOpen O) (hX : ContDiffOn ℝ ∞ X O) (hY : ContDiff ℝ ∞ Y) (hφ : ContDiffOn ℝ ∞ φ O)
    (i j : Fin n) : ContDiffOn ℝ ∞ (fun y => ⟪chartP X Y φ y (stdE i), stdE j⟫) O := by
  have h1 := contDiffOn_fderiv_top_breg hO hφ
  have h2 := contDiffOn_fderiv_top_breg hO h1
  have h := ((h2.clm_apply (contDiffOn_const (c := (stdE i : E n)))).clm_apply
    (contDiffOn_const (c := (stdE j : E n)))).sub
    (ContDiffOn.sum (s := Finset.univ) fun k _ =>
      (h1.clm_apply (contDiffOn_const (c := (stdE k : E n)))).mul
      (contDiffOn_chartG_inner hO hX hY k i j))
  exact h.congr fun y _ => inner_chartP X Y φ y _ _

theorem contDiffOn_det_fderiv_breg {X : (E n) → E n} {O : Set (E n)} (hO : IsOpen O)
    (hX : ContDiffOn ℝ ∞ X O) : ContDiffOn ℝ ∞ (fun y => (fderiv ℝ X y).det) O := by
  have h1 := contDiffOn_fderiv_top_breg hO hX
  have h := contDiffOn_det_breg (M := fun y => opMat (fderiv ℝ X y)) fun i j =>
    (((h1.clm_apply (contDiffOn_const (c := (EuclideanSpace.single j (1 : ℝ) : E n)))).inner ℝ
      (contDiffOn_const (c := (EuclideanSpace.single i (1 : ℝ) : E n)))).congr fun y _ => by
      simp [opMat])
  exact h.congr fun y _ => (det_opMat _).symm

/-! ### Ellipticity of the chart operator -/

theorem isEllipticOp_adjoint_comp_breg [NeZero n] {H A : (E n) →L[ℝ] (E n)}
    (hHs : ∀ a b, ⟪H a, b⟫ = ⟪a, H b⟫) (hHpsd : ∀ a, 0 ≤ ⟪H a, a⟫) {K L c : ℝ} (hc : 0 < c)
    (hH : ∀ a, ⟪H a, a⟫ ≤ K * ‖a‖ ^ 2) (hA : ‖A‖ ≤ L)
    (hdet : c ≤ ((ContinuousLinearMap.adjoint A).comp (H.comp A)).det) :
    IsEllipticOp (min (c / (2 ^ n * (|K| * L ^ 2 + 1) ^ (n - 1))) (|K| * L ^ 2 + 1)⁻¹)
      ((ContinuousLinearMap.adjoint A).comp (H.comp A)) := by
  have hQ : ∀ a b, ⟪(ContinuousLinearMap.adjoint A).comp (H.comp A) a, b⟫ = ⟪H (A a), A b⟫ :=
    fun a b => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_left]
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hA
  refine isEllipticOp_of_det_ge_breg (fun a b => ?_) (fun a => ?_) (by positivity) hc
    (fun a => ?_) hdet
  · rw [hQ, ← real_inner_comm a, hQ, hHs]
    exact real_inner_comm _ _
  · rw [hQ]; exact hHpsd _
  · rw [hQ]
    have h1 : ‖A a‖ ≤ L * ‖a‖ := norm_apply_le_of_le hA a
    have h2 : ‖A a‖ ^ 2 ≤ L ^ 2 * ‖a‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc ⟪H (A a), A a⟫ ≤ K * ‖A a‖ ^ 2 := hH _
      _ ≤ |K| * ‖A a‖ ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self K) (sq_nonneg _)
      _ ≤ |K| * (L ^ 2 * ‖a‖ ^ 2) := mul_le_mul_of_nonneg_left h2 (abs_nonneg K)
      _ ≤ (|K| * L ^ 2 + 1) * ‖a‖ ^ 2 := by nlinarith [sq_nonneg ‖a‖]

/-- Ellipticity and determinant of the chart operator at a point of the half ball. -/
theorem chart_elliptic_det [NeZero n] {U V : Set (E n)} (hUo : IsOpen U) (hVo : IsOpen V)
    {v f : (E n) → ℝ} {K : ℝ} (hv2 : ContDiffOn ℝ 2 v U)
    (hvK : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ K) (hconv : ConvexOn ℝ (closure U) v)
    (hdet : ∀ x ∈ U, (fderiv ℝ (gradient v) x).det = f x) {X Y : (E n) → E n}
    {φ : (E n) → ℝ} (hX : ContDiffOn ℝ 2 X V) (hXV : MapsTo X V U) {y : E n} (hy : y ∈ V)
    (hφ : ContDiffAt ℝ 2 φ y)
    (hinv : (fderiv ℝ X y).comp (fderiv ℝ Y (X y)) = ContinuousLinearMap.id ℝ (E n))
    {Lx c : ℝ} (hc : 0 < c) (hLx : ‖fderiv ℝ X y‖ ≤ Lx)
    (hFc : c ≤ (fderiv ℝ X y).det ^ 2 * f (X y)) :
    IsEllipticOp (min (c / (2 ^ n * (|K| * Lx ^ 2 + 1) ^ (n - 1))) (|K| * Lx ^ 2 + 1)⁻¹)
        (qOpBreg (fun z => v (X z) - φ z) (chartG X Y) (chartP X Y φ) y) ∧
      (qOpBreg (fun z => v (X z) - φ z) (chartG X Y) (chartP X Y φ) y).det =
        (fderiv ℝ X y).det ^ 2 * f (X y) := by
  have hQ := qOpBreg_chart_eq hUo hVo hv2 hX hXV hy hφ hinv
  have hXU : X y ∈ U := hXV hy
  have hvc : ContDiffAt ℝ 2 v (X y) := hv2.contDiffAt (hUo.mem_nhds hXU)
  have hD : ((ContinuousLinearMap.adjoint (fderiv ℝ X y)).comp
      ((hessian v (X y)).comp (fderiv ℝ X y))).det = (fderiv ℝ X y).det ^ 2 * f (X y) := by
    rw [det_adjoint_comp_breg, det_hessian_def, hdet _ hXU]
  rw [hQ]
  refine ⟨isEllipticOp_adjoint_comp_breg (hessian_inner_symm hvc)
    (hessian_inner_nonneg_of_convexOn hvc
      ⟨closure U, mem_of_superset (hUo.mem_nhds hXU) subset_closure, hconv⟩) hc
    (fun a => ?_) hLx (hD ▸ hFc), hD⟩
  rw [hessian_inner]
  have := abs_apply_apply_le_opNorm_mul (fderiv ℝ (fderiv ℝ v) (X y)) a a
  have hK := hvK _ hXU
  calc fderiv ℝ (fderiv ℝ v) (X y) a a ≤ |fderiv ℝ (fderiv ℝ v) (X y) a a| := le_abs_self _
    _ ≤ ‖fderiv ℝ (fderiv ℝ v) (X y)‖ * ‖a‖ * ‖a‖ := this
    _ ≤ K * ‖a‖ * ‖a‖ := by gcongr
    _ = K * ‖a‖ ^ 2 := by ring

/-! ### The boundary chart satisfies the hypotheses of `holAt_of_ma_bdry` -/

/-- `u = v ∘ X - g ∘ X → 0` at the flat boundary near `0`. -/
theorem tendsto_chart_flat {U : Set (E n)} {g v : (E n) → ℝ} (hg : ContDiff ℝ ∞ g)
    (hvc : ContinuousOn v (closure U)) (hbd : ∀ x ∈ frontier U, v x = g x)
    {Ψ : (E n) → E n} (hΨ : ContDiff ℝ ∞ Ψ) (hcl : ∀ y, Ψ y ∈ closure U ↔ ‖y‖ ≤ 1)
    (hfr : ∀ y, Ψ y ∈ frontier U ↔ ‖y‖ = 1) {e : E n} (he : ‖e‖ = 1)
    {R : (E n) ≃ₗᵢ[ℝ] (E n)} {p : Fin n} (hR : R (stdE p) = e) :
    ∀ᶠ y in 𝓝 (0 : E n), inner ℝ y (stdE p) = (0 : ℝ) →
      Tendsto (fun y => v (chartX Ψ e R y) - g (chartX Ψ e R y))
        (𝓝[upperH (stdE p)] y) (𝓝 0) := by
  have hXs : ContDiffOn ℝ ∞ (chartX Ψ e R) (ball 0 (1 / 3)) := contDiffOn_chartX hΨ he
  filter_upwards [ball_mem_nhds (0 : E n) (show (0 : ℝ) < 1 / 3 by norm_num)] with y hyB hy0
  have hy3 : ‖y‖ < 1 / 3 := mem_ball_zero_iff.1 hyB
  have hfrX : chartX Ψ e R y ∈ frontier U := (chartX_mem_frontier_iff hfr hR he hy3).2 hy0
  have hclX : chartX Ψ e R y ∈ closure U := frontier_subset_closure hfrX
  have hmaps : MapsTo (chartX Ψ e R) (upperH (stdE p) ∩ ball 0 (1 / 3)) (closure U) :=
    fun z hz => (chartX_mem_closure_iff hcl hR he (mem_ball_zero_iff.1 hz.2)).2 (le_of_lt hz.1)
  have hXc : ContinuousAt (chartX Ψ e R) y :=
    hXs.continuousOn.continuousAt (isOpen_ball.mem_nhds hyB)
  have h1 : ContinuousWithinAt (fun z => v (chartX Ψ e R z))
      (upperH (stdE p) ∩ ball 0 (1 / 3)) y :=
    (hvc _ hclX).comp hXc.continuousWithinAt hmaps
  have h1' : ContinuousWithinAt (fun z => v (chartX Ψ e R z)) (upperH (stdE p)) y :=
    (continuousWithinAt_inter (isOpen_ball.mem_nhds hyB)).1 h1
  have h2 : ContinuousAt (fun z => g (chartX Ψ e R z)) y :=
    hg.continuous.continuousAt.comp hXc
  have h3 : Tendsto (fun z => v (chartX Ψ e R z) - g (chartX Ψ e R z)) (𝓝[upperH (stdE p)] y)
      (𝓝 (v (chartX Ψ e R y) - g (chartX Ψ e R y))) := (h1'.sub h2.continuousWithinAt).tendsto
  rwa [hbd _ hfrX, sub_self] at h3

/-- **All derivatives of the solution in a boundary chart.** -/
theorem holAt_chart [NeZero n] {U S : Set (E n)} (hUo : IsOpen U) (hS : IsOpen S)
    (hUS : closure U ⊆ S) {f : (E n) → ℝ} (hf : ContDiffOn ℝ ∞ f S)
    (hfpos : ∀ x ∈ closure U, 0 < f x) {g : (E n) → ℝ} (hg : ContDiff ℝ ∞ g) {v : (E n) → ℝ}
    {α K : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hvc : ContinuousOn v (closure U))
    (hv : MongeAmpere.HasC2AlphaBound U v α K) (hconv : ConvexOn ℝ (closure U) v)
    (hdet : ∀ x ∈ U, (fderiv ℝ (gradient v) x).det = f x)
    (hbd : ∀ x ∈ frontier U, v x = g x) {Ψ Φ : (E n) → E n} (hΨ : ContDiff ℝ ∞ Ψ)
    (hΦ : ContDiff ℝ ∞ Φ) (hΦΨ : ∀ y, Φ (Ψ y) = y) (hmem : ∀ y, Ψ y ∈ U ↔ ‖y‖ < 1)
    (hcl : ∀ y, Ψ y ∈ closure U ↔ ‖y‖ ≤ 1) (hfr : ∀ y, Ψ y ∈ frontier U ↔ ‖y‖ = 1)
    {e : E n} (he : ‖e‖ = 1) {R : (E n) ≃ₗᵢ[ℝ] (E n)} {p : Fin n} (hR : R (stdE p) = e)
    (m : ℕ) : HolAt (stdE p) α m (fun y => v (chartX Ψ e R y) - g (chartX Ψ e R y)) 0 := by
  set X := chartX Ψ e R with hXdef
  set Y := chartY Φ e R with hYdef
  have hα₁' : α ≤ 1 := hα₁.le
  have B3o : IsOpen (ball (0 : E n) (1 / 3)) := isOpen_ball
  have h0B3 : (0 : E n) ∈ ball (0 : E n) (1 / 3) := mem_ball_self (by norm_num)
  have hXs : ContDiffOn ℝ ∞ X (ball 0 (1 / 3)) := contDiffOn_chartX hΨ he
  have hYs : ContDiff ℝ ∞ Y := contDiff_chartY hΦ
  have hlt : ∀ y ∈ ball (0 : E n) (1 / 8), ‖y‖ < 1 / 3 := fun y hy => by
    rw [mem_ball, dist_zero_right] at hy; linarith
  have hsub : ball (0 : E n) (1 / 8) ⊆ ball 0 (1 / 3) := ball_subset_ball (by norm_num)
  have hleft : ∀ y : E n, ‖y‖ < 1 / 3 → (fderiv ℝ Y (X y)).comp (fderiv ℝ X y) =
      ContinuousLinearMap.id ℝ (E n) := fun y hy =>
    fderiv_chartY_comp_fderiv_chartX hΨ hΦ hΦΨ he hy
  set V := ball (0 : E n) (1 / 8) ∩ upperH (stdE p) with hV
  have hVo : IsOpen V := isOpen_ball.inter (isOpen_upperH _)
  have hXV : MapsTo X V U := fun y hy => (chartX_mem_iff hmem hR he (hlt y hy.1)).2 hy.2
  have hX2V : ContDiffOn ℝ 2 X V :=
    (hXs.mono fun y (hy : y ∈ V) => hsub hy.1).of_le (by norm_cast)
  set φ : (E n) → ℝ := fun y => g (X y) with hφdef
  have hφs : ContDiffOn ℝ ∞ φ (ball 0 (1 / 3)) := hg.comp_contDiffOn hXs
  -- the right-hand side `F = det (DX)² f ∘ X` and `L = log F`
  set F : (E n) → ℝ := fun y => (fderiv ℝ X y).det ^ 2 * f (X y) with hFdef
  set O₁ := ball (0 : E n) (1 / 8) ∩ X ⁻¹' S with hO₁def
  have hO₁ : IsOpen O₁ := (hXs.continuousOn.mono hsub).isOpen_inter_preimage isOpen_ball hS
  have hFs : ContDiffOn ℝ ∞ F O₁ :=
    (((contDiffOn_det_fderiv_breg B3o hXs).mono
      fun y (hy : y ∈ O₁) => hsub hy.1).pow 2).mul
      (hf.comp (hXs.mono fun y (hy : y ∈ O₁) => hsub hy.1) fun y (hy : y ∈ O₁) => hy.2)
  have hX0U : X 0 ∈ closure U := by
    rw [hXdef, chartX_zero, hcl, he]
  have hdet0 : (fderiv ℝ X 0).det ≠ 0 :=
    det_ne_zero_of_comp_eq_id_breg (hleft 0 (by norm_num))
  have hF0 : 0 < F 0 :=
    mul_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hdet0))) (hfpos _ hX0U)
  have h0O₁ : (0 : E n) ∈ O₁ := ⟨mem_ball_self (by norm_num), hUS hX0U⟩
  set c := F 0 / 2 with hcdef
  have hc : 0 < c := by positivity
  set O := O₁ ∩ F ⁻¹' Ioi c with hOdef
  have hO : IsOpen O := hFs.continuousOn.isOpen_inter_preimage hO₁ isOpen_Ioi
  have h0O : (0 : E n) ∈ O := ⟨h0O₁, show c < F 0 by rw [hcdef]; linarith⟩
  have hLs : ContDiffOn ℝ ∞ (fun y => Real.log (F y)) O :=
    (hFs.mono inter_subset_left).log fun y hy => (hc.trans hy.2).ne'
  -- ellipticity constants
  obtain ⟨Lx, -, hLx⟩ := exists_iteratedFDeriv_bound_breg hXs
  have hvK : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ K := fun x hx =>
    (hv.2.2 x hx x hx).2.2.1
  have hpt : ∀ y ∈ O, y ∈ upperH (stdE p) →
      IsEllipticOp (min (c / (2 ^ n * (|K| * Lx ^ 2 + 1) ^ (n - 1))) (|K| * Lx ^ 2 + 1)⁻¹)
          (qOpBreg (fun z => v (X z) - φ z) (chartG X Y) (chartP X Y φ) y) ∧
        (qOpBreg (fun z => v (X z) - φ z) (chartG X Y) (chartP X Y φ) y).det = F y := by
    intro y hyO hyH
    have hyV : y ∈ V := ⟨hyO.1.1, hyH⟩
    have hy3 : ‖y‖ < 1 / 3 := hlt y hyO.1.1
    exact chart_elliptic_det hUo hVo hv.2.1 hvK hconv hdet hX2V hXV hyV
      ((hφs.contDiffAt (B3o.mem_nhds (hsub hyO.1.1))).of_le (by norm_cast))
      (comp_eq_id_of_comp_eq_id_breg (hleft y hy3)) hc
      (by rw [norm_fderiv_eq_iter]; exact (hLx y (ball_subset_closedBall hyO.1.1)).1)
      (le_of_lt hyO.2)
  -- `HolAt 2` of `u`
  obtain ⟨C, hC⟩ := exists_hasC2AlphaBound_chart hα₀ hα₁' hv hXs hXV
  have hu : HolAt (stdE p) α 2 (fun y => v (X y) - φ y) 0 :=
    (holAt_two_of_hasC2AlphaBound (by norm_num) hC).sub hα₀ hα₁'
      (holAt_of_contDiffOn_top hα₀ hα₁' B3o h0B3 hφs 2)
  have hev : ∀ᶠ y in 𝓝[upperH (stdE p)] (0 : E n), y ∈ O ∧ y ∈ upperH (stdE p) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds h0O), self_mem_nhdsWithin] with
      y h1 h2
    exact ⟨h1, h2⟩
  exact holAt_of_ma_bdry (inner_zero_left _) hα₀ hα₁ (lt_min (by positivity) (by positivity))
    hc hu (tendsto_chart_flat hg hvc hbd hΨ hcl hfr he hR)
    (fun m k i j => holAt_of_contDiffOn_top hα₀ hα₁' B3o h0B3
      (contDiffOn_chartG_inner B3o hXs hYs k i j) m)
    (fun m i j => holAt_of_contDiffOn_top hα₀ hα₁' B3o h0B3
      (contDiffOn_chartP_inner B3o hXs hYs hφs i j) m)
    (fun m => holAt_of_contDiffOn_top hα₀ hα₁' hO h0O hLs m)
    (fun m => holAt_of_contDiffOn_top hα₀ hα₁' hO h0O (hFs.mono inter_subset_left) m)
    (hev.mono fun y hy => (hpt y hy.1 hy.2).1)
    (hev.mono fun y hy => ⟨(hpt y hy.1 hy.2).2, rfl, le_of_lt hy.1.2⟩) m

end MongeAmpere

end
