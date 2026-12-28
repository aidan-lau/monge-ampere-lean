/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pogorelov.HessianBoundNearFace
public import MongeAmpere.Elliptic.EvansKrylov.Defs
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.BoundaryAuxiliary
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.FirstOrderExpression
import MongeAmpere.Dirichlet.Smooth.Domain.ConvexDefiningFunction
import MongeAmpere.Viscosity.ClassicalSolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# [S] Prop. 6.1, Step 4: Krylov data of the tangential functions

Source: O. Savin, JAMS 2013 (arXiv 1101.5436), §6, Step 4 and Rem. 6.3 ("in step 2 we work (as
in [CNS]) with the tangential derivative `T_i`"). The boundary half of Step 4 is Krylov's
boundary estimate for the tangential functions `φ_τ = T_τ u - T_τ g` (`tangentPhi`), which vanish on
the face. This file proves the hypotheses of that estimate (in the form of MA's `krylov_core`) on
`Ω̄ ∩ B̄_{r₃}`, with constants depending only on `n, k`, for `τ ⊥ e`, `|τ| ≤ 1`:

* `φ_τ = 0` on the face (`tangentPhi_eq_zero`);
* `|φ_τ(x) - φ_τ(y)| ≤ C_T |x - y|` (`abs_tangentPhi_sub_le`, from `|Dφ_τ| ≤ C_T`);
* the coefficient `a(x) = (D²u(x))⁻¹` is elliptic with constants `C₃⁻¹, λ⁻¹` and
  `|tr(a(x) D²φ_τ(x))| ≤ 2n + n/λ` (`ellipticCoeff_inverse_hessian`,
  `abs_traceComp_hessian_tangentPhi_le`): differentiating `log det D²u = 0` along the affine field
  `T_τ` (MA's `abs_sum_inv_mul_hessian_field_le`, `|DT_τ| ≤ 2δ`, `D²T_τ = 0`) and
  `D²(T_τ g) = -2δ τ ⊙ e`.

Conversely `abs_inner_hessian_sub_tangentField_le` bounds the tangential entries
`(D²u(x) - D²u(x̄))[v, T_τ(x̄)]` by `‖Dφ_τ(x) - Dφ_τ(x̄)‖ + (2C₃ + 1)|x - x̄|`, the step from the
boundary `C^{1,α}` expansion of `φ_τ` to the pointwise Hölder bound of `D²u` at face points.
-/

public section

open Set Metric Filter Topology
open scoped InnerProductSpace

namespace MongeAmpere.HalfDomainPogorelov

open MongeAmpere

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The Lipschitz constant `C_T = 2 C₃ + C_L + 2` of the tangential functions. -/
@[expose] noncomputable def tanLip (n : ℕ) (k : ℝ) : ℝ := 2 * hessBound n k + lipConst n k + 2

/-- The bound `2n + n/λ` on `tr((D²u)⁻¹ D²φ_τ)`. -/
@[expose] noncomputable def tanTrace (n : ℕ) (k : ℝ) : ℝ := 2 * n + n / ellipConst n k

theorem opNorm_tangentFieldDeriv_le {δ : ℝ} (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {e τ : E}
    (he : ‖e‖ = 1) (hτ : ‖τ‖ ≤ 1) : ‖tangentFieldDeriv δ e τ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  have := norm_tangentFieldDeriv_le hδ he (τ := τ) v
  have h2 : 2 * δ * ‖τ‖ ≤ 1 := by
    have : 2 * δ ≤ 1 := by linarith
    calc 2 * δ * ‖τ‖ ≤ 1 * 1 := mul_le_mul this hτ (norm_nonneg _) zero_le_one
      _ = 1 := by norm_num
  calc ‖tangentFieldDeriv δ e τ v‖ ≤ 2 * δ * ‖τ‖ * ‖v‖ := this
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

theorem fderiv_fderiv_tangentField (δ : ℝ) (e τ x : E) :
    fderiv ℝ (fderiv ℝ (tangentField δ e τ)) x = 0 := by
  rw [fderiv_tangentField]; exact fderiv_const_apply _

namespace HalfDomainSetting

variable {δ k : ℝ} {e : EuclideanSpace ℝ (Fin n)} {Ω V : Set (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → ℝ}

/-- `|Dφ_τ| ≤ C_T` on `Ω̄ ∩ B̄_{r₃}`. -/
theorem norm_fderiv_tangentPhi_le (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2)
    (hδs : δ ≤ deltaSmall n k) {τ : E} (hτ : ‖τ‖ ≤ 1) {x : E} (hx : x ∈ closure Ω)
    (hxr : ‖x‖ ≤ pogRadius n k) : ‖fderiv ℝ (tangentPhi δ e τ u) x‖ ≤ tanLip n k := by
  have hk := h.k_pos
  have hδ := h.delta_nonneg
  have hxk : ‖x‖ ≤ k / 2 := hxr.trans (pogRadius_le hk h.k_le_one)
  have hx1 : ‖x‖ ≤ 1 := by linarith [h.k_le_one]
  have hH := h.norm_hessian_le hδ2 hδs hx hxr
  have hT := norm_tangentField_le hδ hδ2 h.norm_e hτ hx1
  have hL : ‖fderiv ℝ u x‖ ≤ lipConst n k := by
    have := h.norm_gradient_le hδ2 hx hxk
    have he : ‖gradient u x‖ = ‖fderiv ℝ u x‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map _
    rwa [← he]
  have hL0 := lipConst_pos n hk
  have := hessBound_pos n hk
  refine ContinuousLinearMap.opNorm_le_bound _ (by unfold tanLip; positivity) fun v => ?_
  rw [h.fderiv_tangentPhi_apply hx, Real.norm_eq_abs]
  have h1 : |⟪hessian u x v, tangentField δ e τ x⟫_ℝ| ≤ 2 * hessBound n k * ‖v‖ := by
    calc |⟪hessian u x v, tangentField δ e τ x⟫_ℝ|
        ≤ ‖hessian u x v‖ * ‖tangentField δ e τ x‖ := abs_real_inner_le_norm _ _
      _ ≤ (hessBound n k * ‖v‖) * 2 := by
          gcongr
          exact (hessian u x).le_of_opNorm_le hH v
      _ = 2 * hessBound n k * ‖v‖ := by ring
  have h2 : |fderiv ℝ u x (tangentFieldDeriv δ e τ v)| ≤ lipConst n k * ‖v‖ := by
    rw [← Real.norm_eq_abs]
    calc ‖fderiv ℝ u x (tangentFieldDeriv δ e τ v)‖
        ≤ ‖fderiv ℝ u x‖ * ‖tangentFieldDeriv δ e τ v‖ := (fderiv ℝ u x).le_opNorm _
      _ ≤ lipConst n k * (1 * ‖v‖) := by
          gcongr
          exact (tangentFieldDeriv δ e τ).le_of_opNorm_le
            (opNorm_tangentFieldDeriv_le hδ hδ2 h.norm_e hτ) v
      _ = lipConst n k * ‖v‖ := by ring
  have h3 : |(1 - δ * ⟪x, e⟫_ℝ) * ⟪τ, v⟫_ℝ - δ * ⟪x, τ⟫_ℝ * ⟪e, v⟫_ℝ| ≤ 2 * ‖v‖ := by
    have a1 := abs_one_sub_le hδ hδ2 h.norm_e hx1
    have a2 : |⟪τ, v⟫_ℝ| ≤ ‖v‖ := (abs_real_inner_le_norm τ v).trans
      (by nlinarith [norm_nonneg v])
    have a3 : |⟪x, τ⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm x τ).trans
      (by nlinarith [norm_nonneg x, norm_nonneg τ])
    have a4 : |⟪e, v⟫_ℝ| ≤ ‖v‖ := (abs_real_inner_le_norm e v).trans (by rw [h.norm_e, one_mul])
    have b1 : |(1 - δ * ⟪x, e⟫_ℝ) * ⟪τ, v⟫_ℝ| ≤ 3 / 2 * ‖v‖ := by
      rw [abs_mul]; exact mul_le_mul a1 a2 (abs_nonneg _) (by norm_num)
    have b2 : |δ * ⟪x, τ⟫_ℝ * ⟪e, v⟫_ℝ| ≤ 1 / 2 * ‖v‖ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hδ]
      have : δ * |⟪x, τ⟫_ℝ| ≤ 1 / 2 := by nlinarith [abs_nonneg ⟪x, τ⟫_ℝ]
      exact mul_le_mul this a4 (abs_nonneg _) (by norm_num)
    calc _ ≤ |(1 - δ * ⟪x, e⟫_ℝ) * ⟪τ, v⟫_ℝ| + |δ * ⟪x, τ⟫_ℝ * ⟪e, v⟫_ℝ| := abs_sub _ _
      _ ≤ 3 / 2 * ‖v‖ + 1 / 2 * ‖v‖ := add_le_add b1 b2
      _ = 2 * ‖v‖ := by ring
  calc _ ≤ |⟪hessian u x v, tangentField δ e τ x⟫_ℝ + fderiv ℝ u x (tangentFieldDeriv δ e τ v)| +
        |(1 - δ * ⟪x, e⟫_ℝ) * ⟪τ, v⟫_ℝ - δ * ⟪x, τ⟫_ℝ * ⟪e, v⟫_ℝ| := abs_sub _ _
    _ ≤ (|⟪hessian u x v, tangentField δ e τ x⟫_ℝ| +
          |fderiv ℝ u x (tangentFieldDeriv δ e τ v)|) +
        |(1 - δ * ⟪x, e⟫_ℝ) * ⟪τ, v⟫_ℝ - δ * ⟪x, τ⟫_ℝ * ⟪e, v⟫_ℝ| := by
        gcongr; exact abs_add_le _ _
    _ ≤ 2 * hessBound n k * ‖v‖ + lipConst n k * ‖v‖ + 2 * ‖v‖ := by linarith
    _ = tanLip n k * ‖v‖ := by unfold tanLip; ring

/-- **Lipschitz bound** `|φ_τ(x) - φ_τ(y)| ≤ C_T |x - y|` on `Ω̄ ∩ B̄_{r₃}`. -/
theorem abs_tangentPhi_sub_le (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2)
    (hδs : δ ≤ deltaSmall n k) {τ : E} (hτ : ‖τ‖ ≤ 1) {x y : E} (hx : x ∈ closure Ω)
    (hxr : ‖x‖ ≤ pogRadius n k) (hy : y ∈ closure Ω) (hyr : ‖y‖ ≤ pogRadius n k) :
    |tangentPhi δ e τ u x - tangentPhi δ e τ u y| ≤ tanLip n k * ‖x - y‖ := by
  set s := closure Ω ∩ closedBall (0 : E) (pogRadius n k) with hs
  have hsc : Convex ℝ s := h.convex.closure.inter (convex_closedBall 0 _)
  have hmem : ∀ w, w ∈ closure Ω → ‖w‖ ≤ pogRadius n k → w ∈ s := fun w hw hwr =>
    ⟨hw, by rwa [mem_closedBall, dist_zero_right]⟩
  have hdiff : ∀ w ∈ s, DifferentiableAt ℝ (tangentPhi δ e τ u) w := fun w hw =>
    (h.contDiffAt_tangentPhi τ hw.1).differentiableAt (by norm_num)
  have hbd : ∀ w ∈ s, ‖fderiv ℝ (tangentPhi δ e τ u) w‖ ≤ tanLip n k := fun w hw =>
    h.norm_fderiv_tangentPhi_le hδ2 hδs hτ hw.1 (by
      have := hw.2; rwa [mem_closedBall, dist_zero_right] at this)
  have := hsc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) hdiff hbd (hmem y hy hyr)
    (hmem x hx hxr)
  rwa [Real.norm_eq_abs] at this

/-- **Ellipticity of `a = (D²u)⁻¹`** on `Ω̄ ∩ B̄_{r₃}`, with the eigen-expansion of
`tr(a X)`. -/
theorem exists_eigen_inverse_hessian (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2)
    (hδs : δ ≤ deltaSmall n k) {x : E} (hx : x ∈ closure Ω) (hxr : ‖x‖ ≤ pogRadius n k) :
    ∃ (b : OrthonormalBasis (Fin n) ℝ E) (lam : Fin n → ℝ),
      (∀ i, hessian u x (b i) = lam i • b i) ∧
      (∀ i, ellipConst n k ≤ lam i ∧ lam i ≤ hessBound n k) ∧
      MongeAmpere.EllipticCoeff (hessBound n k)⁻¹ (ellipConst n k)⁻¹ (Ring.inverse (hessian u x)) ∧
      ∀ X : E →L[ℝ] E,
        MongeAmpere.traceComp (Ring.inverse (hessian u x)) X = ∑ i, (lam i)⁻¹ * ⟪X (b i), b i⟫_ℝ :=
  exists_inverse_elliptic (hessian_inner_symm ((h.contDiffAt hx).of_le (by norm_num)))
    (ellipConst_pos n h.k_pos) (h.inner_hessian_ge hδ2 hδs hx hxr)
    (h.inner_hessian_le_hessBound hδ2 hδs hx hxr)

theorem ellipticCoeff_inverse_hessian (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2)
    (hδs : δ ≤ deltaSmall n k) {x : E} (hx : x ∈ closure Ω) (hxr : ‖x‖ ≤ pogRadius n k) :
    MongeAmpere.EllipticCoeff (hessBound n k)⁻¹ (ellipConst n k)⁻¹
        (Ring.inverse (hessian u x)) := by
  obtain ⟨-, -, -, -, h3, -⟩ := h.exists_eigen_inverse_hessian hδ2 hδs hx hxr
  exact h3

/-- **The linearized equation for `φ_τ`**: `|tr((D²u)⁻¹ D²φ_τ)| ≤ 2n + n/λ` in
`Ω ∩ B̄_{r₃}`, for `|τ| ≤ 1`. -/
theorem abs_traceComp_hessian_tangentPhi_le (h : HalfDomainSetting δ k e Ω V u)
    (hδ2 : δ ≤ 1 / 2) (hδs : δ ≤ deltaSmall n k) {τ : E} (hτ : ‖τ‖ ≤ 1) {x : E} (hx : x ∈ Ω)
    (hxr : ‖x‖ ≤ pogRadius n k) :
    |MongeAmpere.traceComp (Ring.inverse (hessian u x)) (hessian (tangentPhi δ e τ u) x)| ≤
      tanTrace n k := by
  have hk := h.k_pos
  have hδ := h.delta_nonneg
  have hxc : x ∈ closure Ω := subset_closure hx
  obtain ⟨b, lam, hb, hlam, -, htr⟩ := h.exists_eigen_inverse_hessian hδ2 hδs hxc hxr
  have hμ := ellipConst_pos n hk
  have hlpos : ∀ i, 0 < lam i := fun i => hμ.trans_le (hlam i).1
  have hxV : x ∈ V := h.closure_subset hxc
  have hu3 : ContDiffOn ℝ 3 u V := h.contDiffOn.of_le (by norm_num)
  have ha : ContDiffOn ℝ 2 (tangentField δ e τ) V := (contDiff_tangentField δ e τ).contDiffOn
  have hdet : 0 < (hessian u x).det := by rw [h.det_eq x hx]; norm_num
  -- the field part
  have hF := abs_sum_inv_mul_hessian_field_le h.isOpen_V hu3 ha hxV hdet hb hlpos
  have hlog : fderiv ℝ (fun y => Real.log (hessian u y).det) x = 0 := by
    have hev : (fun y => Real.log (hessian u y).det) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [h.isOpen.mem_nhds hx] with y hy
      rw [h.det_eq y hy, Real.log_one]
    rw [hev.fderiv_eq]; exact fderiv_const_apply _
  have hDT : ‖fderiv ℝ (tangentField δ e τ) x‖ ≤ 1 := by
    rw [fderiv_tangentField]; exact opNorm_tangentFieldDeriv_le hδ hδ2 h.norm_e hτ
  simp only [hlog, fderiv_fderiv_tangentField, norm_zero, zero_mul, mul_zero, zero_add,
    add_zero] at hF
  have hF' : |∑ i, (lam i)⁻¹ * ⟪hessian (fun z => fderiv ℝ u z (tangentField δ e τ z)) x (b i),
      b i⟫_ℝ| ≤ 2 * n := by
    have : 2 * (n : ℝ) * ‖fderiv ℝ (tangentField δ e τ) x‖ ≤ 2 * n :=
      mul_le_of_le_one_right (by positivity) hDT
    linarith
  -- the data part
  have hq : ∀ i, |(lam i)⁻¹ * ⟪hessian (tangentData δ e τ) x (b i), b i⟫_ℝ| ≤
      (ellipConst n k)⁻¹ := by
    intro i
    rw [inner_hessian_tangentData, abs_mul, abs_of_pos (inv_pos.2 (hlpos i))]
    have hbi : ‖b i‖ = 1 := b.norm_eq_one i
    have h1 : |⟪τ, b i⟫_ℝ| ≤ 1 :=
      (abs_real_inner_le_norm _ _).trans (by rw [hbi, mul_one]; exact hτ)
    have h2 : |⟪e, b i⟫_ℝ| ≤ 1 :=
      (abs_real_inner_le_norm _ _).trans (by rw [hbi, h.norm_e, mul_one])
    have h3 : |-2 * δ * ⟪τ, b i⟫_ℝ * ⟪e, b i⟫_ℝ| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg hδ]
      have : |⟪τ, b i⟫_ℝ| * |⟪e, b i⟫_ℝ| ≤ 1 := by
        nlinarith [abs_nonneg ⟪τ, b i⟫_ℝ, abs_nonneg ⟪e, b i⟫_ℝ]
      nlinarith [abs_nonneg ⟪τ, b i⟫_ℝ, abs_nonneg ⟪e, b i⟫_ℝ]
    have h4 : (lam i)⁻¹ ≤ (ellipConst n k)⁻¹ := inv_anti₀ hμ (hlam i).1
    calc (lam i)⁻¹ * |-2 * δ * ⟪τ, b i⟫_ℝ * ⟪e, b i⟫_ℝ| ≤ (lam i)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 (hlpos i).le)
      _ ≤ (ellipConst n k)⁻¹ := by rw [mul_one]; exact h4
  have hQ : |∑ i, (lam i)⁻¹ * ⟪hessian (tangentData δ e τ) x (b i), b i⟫_ℝ| ≤
      n / ellipConst n k := by
    calc _ ≤ ∑ i, |(lam i)⁻¹ * ⟪hessian (tangentData δ e τ) x (b i), b i⟫_ℝ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, (ellipConst n k)⁻¹ := Finset.sum_le_sum fun i _ => hq i
      _ = n / ellipConst n k := by simp [div_eq_mul_inv]
  -- the Hessian of `φ_τ`
  have hcF : ContDiffAt ℝ 2 (fun z => fderiv ℝ u z (tangentField δ e τ z)) x :=
    (((h.contDiffAt hxc).fderiv_right (m := 3) (by norm_num)).clm_apply
      (contDiff_tangentField δ e τ).contDiffAt).of_le (by norm_num)
  have hcq : ContDiffAt ℝ 2 (fun z => -1 * tangentData δ e τ z + 0) x :=
    (contDiffAt_const.mul (contDiff_tangentData δ e τ).contDiffAt).add contDiffAt_const
  have hfun : tangentPhi δ e τ u = fun z => fderiv ℝ u z (tangentField δ e τ z) +
      (-1 * tangentData δ e τ z + 0) := by
    funext z; rw [tangentPhi]; ring
  have hH : hessian (tangentPhi δ e τ u) x =
      hessian (fun z => fderiv ℝ u z (tangentField δ e τ z)) x +
        (-1 : ℝ) • hessian (tangentData δ e τ) x := by
    rw [hfun, hessian_add_of_contDiffAt hcF hcq,
      hessian_const_mul_add (contDiff_tangentData δ e τ).contDiffAt]
  rw [htr, hH]
  simp only [add_apply, smul_apply, inner_add_left,
    real_inner_smul_left, mul_add, Finset.sum_add_distrib]
  have hneg : ∑ i, (lam i)⁻¹ * (-1 * ⟪hessian (tangentData δ e τ) x (b i), b i⟫_ℝ) =
      -∑ i, (lam i)⁻¹ * ⟪hessian (tangentData δ e τ) x (b i), b i⟫_ℝ := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hneg]
  calc _ ≤ |∑ i, (lam i)⁻¹ * ⟪hessian (fun z => fderiv ℝ u z (tangentField δ e τ z)) x (b i),
        b i⟫_ℝ| + |-∑ i, (lam i)⁻¹ * ⟪hessian (tangentData δ e τ) x (b i), b i⟫_ℝ| :=
        abs_add_le _ _
    _ ≤ 2 * n + n / ellipConst n k := by rw [abs_neg]; linarith
    _ = tanTrace n k := rfl

/-- **From the tangential functions back to `D²u`**: for `x, x̄ ∈ Ω̄ ∩ B̄_{r₃}`,
`|(D²u(x) - D²u(x̄))[v, T_τ(x̄)]| ≤ (‖Dφ_τ(x) - Dφ_τ(x̄)‖ + (2C₃ + 1)|x - x̄|) |v|`
(MA's `abs_fderiv_fderiv_field_sub_le` and `|D(T_τ g)(x) - D(T_τ g)(x̄)| ≤ 2δ|x - x̄|`). -/
theorem abs_inner_hessian_sub_tangentField_le (h : HalfDomainSetting δ k e Ω V u)
    (hδ2 : δ ≤ 1 / 2) (hδs : δ ≤ deltaSmall n k) {τ : E} (hτ : ‖τ‖ ≤ 1) {x xb : E}
    (hx : x ∈ closure Ω) (hxr : ‖x‖ ≤ pogRadius n k) (hxb : xb ∈ closure Ω)
    (hxbr : ‖xb‖ ≤ pogRadius n k) (v : E) :
    |⟪(hessian u x - hessian u xb) v, tangentField δ e τ xb⟫_ℝ| ≤
      (‖fderiv ℝ (tangentPhi δ e τ u) x - fderiv ℝ (tangentPhi δ e τ u) xb‖ +
        (2 * hessBound n k + 1) * ‖x - xb‖) * ‖v‖ := by
  have hk := h.k_pos
  have hδ := h.delta_nonneg
  set s := closure Ω ∩ closedBall (0 : E) (pogRadius n k) with hs
  have hsc : Convex ℝ s := h.convex.closure.inter (convex_closedBall 0 _)
  have hsV : s ⊆ V := inter_subset_left.trans h.closure_subset
  have hmem : ∀ w, w ∈ closure Ω → ‖w‖ ≤ pogRadius n k → w ∈ s := fun w hw hwr =>
    ⟨hw, by rwa [mem_closedBall, dist_zero_right]⟩
  have hnorm : ∀ w ∈ s, ‖w‖ ≤ pogRadius n k := fun w hw => by
    have := hw.2; rwa [mem_closedBall, dist_zero_right] at this
  have hu2 : ContDiffOn ℝ 2 u V := h.contDiffOn.of_le (by norm_num)
  have ha : ContDiffOn ℝ 2 (tangentField δ e τ) V := (contDiff_tangentField δ e τ).contDiffOn
  have hA1 : ∀ w ∈ s, ‖fderiv ℝ u w‖ ≤ lipConst n k := fun w hw => by
    have := h.norm_gradient_le hδ2 hw.1
      ((hnorm w hw).trans (pogRadius_le hk h.k_le_one))
    have he : ‖gradient u w‖ = ‖fderiv ℝ u w‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map _
    rwa [← he]
  have hA2 : ∀ w ∈ s, ‖fderiv ℝ (fderiv ℝ u) w‖ ≤ hessBound n k := fun w hw => by
    rw [← norm_hessian_eq]; exact h.norm_hessian_le hδ2 hδs hw.1 (hnorm w hw)
  have hT1 : ∀ w ∈ s, ‖fderiv ℝ (tangentField δ e τ) w‖ ≤ 1 := fun w _ => by
    rw [fderiv_tangentField]; exact opNorm_tangentFieldDeriv_le hδ hδ2 h.norm_e hτ
  have hT2 : ∀ w ∈ s, ‖fderiv ℝ (fderiv ℝ (tangentField δ e τ)) w‖ ≤ 0 := fun w _ => by
    rw [fderiv_fderiv_tangentField, norm_zero]
  have key := abs_fderiv_fderiv_field_sub_le h.isOpen_V hsV hsc hu2 ha hA1 hA2 hT1 hT2
    (hmem x hx hxr) (hmem xb hxb hxbr) v
  rw [mul_one, mul_zero, add_zero] at key
  -- `DΦ = Dφ_τ + Dq`
  set Φ : E → ℝ := fun z => fderiv ℝ u z (tangentField δ e τ z) with hΦ
  have hΦd : ∀ w ∈ closure Ω, DifferentiableAt ℝ Φ w := fun w hw =>
    (((h.contDiffAt hw).fderiv_right (m := 3) (by norm_num)).clm_apply
      (contDiff_tangentField δ e τ).contDiffAt).differentiableAt (by norm_num)
  have hDφ : ∀ w ∈ closure Ω, fderiv ℝ (tangentPhi δ e τ u) w =
      fderiv ℝ Φ w - fderiv ℝ (tangentData δ e τ) w := fun w hw => by
    have hφ : tangentPhi δ e τ u = fun z => Φ z - tangentData δ e τ z := rfl
    rw [hφ, fderiv_fun_sub (hΦd w hw) (hasFDerivAt_tangentData δ e τ w).differentiableAt]
  have hq : ‖fderiv ℝ (tangentData δ e τ) x - fderiv ℝ (tangentData δ e τ) xb‖ ≤ ‖x - xb‖ := by
    rw [(hasFDerivAt_tangentData δ e τ x).fderiv, (hasFDerivAt_tangentData δ e τ xb).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
    simp only [sub_apply, add_apply, smul_apply, innerSL_apply_apply,
      smul_eq_mul]
    have he1 : |⟪x - xb, e⟫_ℝ| ≤ ‖x - xb‖ :=
      (abs_real_inner_le_norm _ _).trans (by rw [h.norm_e, mul_one])
    have hτ1 : |⟪x - xb, τ⟫_ℝ| ≤ ‖x - xb‖ :=
      (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg (x - xb)])
    have hw1 : |⟪τ, w⟫_ℝ| ≤ ‖w‖ :=
      (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg w])
    have hw2 : |⟪e, w⟫_ℝ| ≤ ‖w‖ :=
      (abs_real_inner_le_norm _ _).trans (by rw [h.norm_e, one_mul])
    have hid : (1 - δ * ⟪x, e⟫_ℝ) * ⟪τ, w⟫_ℝ + -(δ * ⟪x, τ⟫_ℝ) * ⟪e, w⟫_ℝ -
        ((1 - δ * ⟪xb, e⟫_ℝ) * ⟪τ, w⟫_ℝ + -(δ * ⟪xb, τ⟫_ℝ) * ⟪e, w⟫_ℝ) =
        -δ * (⟪x - xb, e⟫_ℝ * ⟪τ, w⟫_ℝ + ⟪x - xb, τ⟫_ℝ * ⟪e, w⟫_ℝ) := by
      rw [inner_sub_left, inner_sub_left]; ring
    rw [Real.norm_eq_abs, hid, abs_mul, abs_neg, abs_of_nonneg hδ]
    have h1 : |⟪x - xb, e⟫_ℝ * ⟪τ, w⟫_ℝ + ⟪x - xb, τ⟫_ℝ * ⟪e, w⟫_ℝ| ≤ 2 * (‖x - xb‖ * ‖w‖) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have := mul_le_mul he1 hw1 (abs_nonneg _) (norm_nonneg _)
      have := mul_le_mul hτ1 hw2 (abs_nonneg _) (norm_nonneg _)
      linarith
    have h2 : 0 ≤ ‖x - xb‖ * ‖w‖ := by positivity
    nlinarith [abs_nonneg (⟪x - xb, e⟫_ℝ * ⟪τ, w⟫_ℝ + ⟪x - xb, τ⟫_ℝ * ⟪e, w⟫_ℝ)]
  have hΦsub : ‖fderiv ℝ Φ x - fderiv ℝ Φ xb‖ ≤
      ‖fderiv ℝ (tangentPhi δ e τ u) x - fderiv ℝ (tangentPhi δ e τ u) xb‖ + ‖x - xb‖ := by
    rw [hDφ x hx, hDφ xb hxb]
    have : fderiv ℝ Φ x - fderiv ℝ Φ xb = (fderiv ℝ Φ x - fderiv ℝ (tangentData δ e τ) x -
        (fderiv ℝ Φ xb - fderiv ℝ (tangentData δ e τ) xb)) +
        (fderiv ℝ (tangentData δ e τ) x - fderiv ℝ (tangentData δ e τ) xb) := by abel
    rw [this]
    exact (norm_add_le _ _).trans (by linarith)
  have hlhs : ⟪(hessian u x - hessian u xb) v, tangentField δ e τ xb⟫_ℝ =
      fderiv ℝ (fderiv ℝ u) x v (tangentField δ e τ xb) -
        fderiv ℝ (fderiv ℝ u) xb v (tangentField δ e τ xb) := by
    rw [sub_apply, inner_sub_left, hessian_inner, hessian_inner]
  rw [hlhs]
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have : 0 ≤ ‖x - xb‖ := norm_nonneg _
  nlinarith

end HalfDomainSetting

end MongeAmpere.HalfDomainPogorelov

end
