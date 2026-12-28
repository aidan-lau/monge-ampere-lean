/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pogorelov.PolynomialFaceChart
public import MongeAmpere.Boundary.Pogorelov.TangentialKrylovData
public import MongeAmpere.Elliptic.LinearDirichlet.BoundaryFlattening
import MongeAmpere.Dirichlet.Smooth.Estimate.LinearizedOperatorField
import MongeAmpere.Dirichlet.Smooth.Domain.ConvexDefiningFunction
import MongeAmpere.Viscosity.ClassicalSolution
import MongeAmpere.Basic.EllipticInverse
import MongeAmpere.Elliptic.EvansKrylov.Directions
import MongeAmpere.Elliptic.EvansKrylov.Linearization

/-!
# The linear equation of the tangential functions and its coefficients

With the matrix `aᵢⱼ(x) = ⟪(D²u(x))⁻¹ eᵢ, eⱼ⟫` (`invCoef`), the tangential function
`φ_τ = T_τ u - T_τ g` solves, in `Ω ∩ B̄_{r₃}` (`linOp_invCoef_tangentPhi`),

  `L φ_τ = ∑ᵢⱼ aᵢⱼ Dᵢⱼ φ_τ = ∑ᵢⱼ aᵢⱼ tᵢⱼ`,  `tᵢⱼ = δ (eᵢ·e τ·eⱼ + τ·eᵢ e·eⱼ)` (`tanQ`):

`L(Du·T_τ) = D(log det D²u)(T_τ) + 2 tr DT_τ = 0` (MA's `sum_inv_mul_hessian_field_eq`; `DT_τ` is
antisymmetric, `D²T_τ = 0`) and `D²(T_τ g)` is the constant matrix `-t`. Hence the right-hand side
is exactly as regular as the coefficients. The coefficients are `C^α` with the exponent of item 3:
`(D²u)⁻¹(x) - (D²u)⁻¹(y) = (D²u)⁻¹(x) (D²u(y) - D²u(x)) (D²u)⁻¹(y)` (`holder2_invCoef`).
The generic lemmas `holder2_sum_sum_mul3`, `holder2_sum_sum_mul_const` bound the pulled-back
coefficients `chartA`, `chartB` of MA's `linOp_comp`.
-/

public section

open Set Metric Filter Topology
open scoped InnerProductSpace

namespace MongeAmpere.HalfDomainPogorelov

open MongeAmpere

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- `aᵢⱼ(x) = ⟪(D²u(x))⁻¹ eᵢ, eⱼ⟫`. -/
@[expose] noncomputable def invCoef (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ⟪Ring.inverse (hessian u x) (stdE i), stdE j⟫_ℝ

/-- `tᵢⱼ = δ (⟪e, eᵢ⟫⟪τ, eⱼ⟫ + ⟪τ, eᵢ⟫⟪e, eⱼ⟫) = -D²(T_τ g)(eᵢ, eⱼ)`. -/
@[expose] noncomputable def tanQ (δ : ℝ) (e τ : EuclideanSpace ℝ (Fin n)) (i j : Fin n) : ℝ :=
  δ * (⟪e, stdE i⟫_ℝ * ⟪τ, stdE j⟫_ℝ + ⟪τ, stdE i⟫_ℝ * ⟪e, stdE j⟫_ℝ)

theorem invCoef_apply (u : E → ℝ) (x : E) (i j : Fin n) :
    invCoef u x i j = ⟪Ring.inverse (hessian u x) (stdE i), stdE j⟫_ℝ := rfl

/-! ### `linOp` and `traceComp` -/

theorem sum_inner_stdE_mul (a b : E) : ∑ j, ⟪a, stdE j⟫_ℝ * ⟪b, stdE j⟫_ℝ = ⟪a, b⟫_ℝ := by
  rw [inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show ⟪a, stdE j⟫_ℝ = ⟪stdE j, a⟫_ℝ from real_inner_comm _ _,
    show ⟪b, stdE j⟫_ℝ = ⟪stdE j, b⟫_ℝ from real_inner_comm _ _, inner_stdE, inner_stdE]

/-- `∑ᵢⱼ ⟪M eᵢ, eⱼ⟫ D²f(eᵢ, eⱼ) = tr(M D²f)` for `f ∈ C²`. -/
theorem sum_inner_mul_fderiv_fderiv_eq (M : E →L[ℝ] E) {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) :
    ∑ i, ∑ j, ⟪M (stdE i), stdE j⟫_ℝ * fderiv ℝ (fderiv ℝ f) x (stdE i) (stdE j) =
      MongeAmpere.traceComp M (hessian f x) := by
  rw [MongeAmpere.traceComp_comm, MongeAmpere.traceComp_eq_sum_inner _ _
      (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [EuclideanSpace.basisFun_apply]
  simp_rw [← hessian_inner f x]
  rw [sum_inner_stdE_mul, real_inner_comm, ← hessian_inner_symm hf]

theorem linOp_invCoef (u : E → ℝ) {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    linOp (invCoef u) 0 f x = MongeAmpere.traceComp (Ring.inverse (hessian u x)) (hessian f x) := by
  rw [← sum_inner_mul_fderiv_fderiv_eq _ hf]
  simp [linOp, invCoef_apply]

/-- `D²(T_τ g)(v, w) = -δ (⟪e, v⟫⟪τ, w⟫ + ⟪τ, v⟫⟪e, w⟫)`. -/
theorem fderiv_fderiv_tangentData_apply (δ : ℝ) (e τ x v w : E) :
    fderiv ℝ (fderiv ℝ (tangentData δ e τ)) x v w =
      -(δ * (⟪e, v⟫_ℝ * ⟪τ, w⟫_ℝ + ⟪τ, v⟫_ℝ * ⟪e, w⟫_ℝ)) := by
  have hfd : fderiv ℝ (tangentData δ e τ) = fun y : E =>
      (1 - δ * innerSL ℝ e y) • innerSL ℝ τ + (-(δ * innerSL ℝ τ y)) • innerSL ℝ e := by
    funext y
    rw [(hasFDerivAt_tangentData δ e τ y).fderiv]
    simp only [innerSL_apply_apply, real_inner_comm y e, real_inner_comm y τ]
  have h1 : HasFDerivAt (fun y : E => 1 - δ * innerSL ℝ e y) (-(δ • innerSL ℝ e)) x := by
    have := (((innerSL ℝ e).hasFDerivAt (x := x)).const_mul δ).const_sub 1
    convert this using 1
  have h2 : HasFDerivAt (fun y : E => -(δ * innerSL ℝ τ y)) (-(δ • innerSL ℝ τ)) x := by
    have := (((innerSL ℝ τ).hasFDerivAt (x := x)).const_mul δ).neg
    convert this using 1
  have hD : HasFDerivAt (fun y : E => (1 - δ * innerSL ℝ e y) • innerSL ℝ τ +
      (-(δ * innerSL ℝ τ y)) • innerSL ℝ e) _ x :=
    (h1.smul_const (innerSL ℝ τ)).add (h2.smul_const (innerSL ℝ e))
  rw [hfd, hD.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, neg_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul]
  ring

/-! ### The inverse Hessian -/

namespace HalfDomainSetting

variable {δ k : ℝ} {e : EuclideanSpace ℝ (Fin n)} {Ω V : Set (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → ℝ}

/-- `D²u(x) (D²u(x))⁻¹ = 1 = (D²u(x))⁻¹ D²u(x)` on `Ω̄`. -/
theorem mul_inverse_hessian (h : HalfDomainSetting δ k e Ω V u) {x : E} (hx : x ∈ closure Ω) :
    hessian u x * Ring.inverse (hessian u x) = 1 ∧
      Ring.inverse (hessian u x) * hessian u x = 1 := by
  obtain ⟨B, hBA, hAB⟩ := exists_mul_eq_one_of_det_ne_zero
    (A := hessian u x) (by rw [h.det_hessian_eq_one_of_mem_closure hx]; norm_num)
  let w : (E →L[ℝ] E)ˣ := ⟨hessian u x, B, hAB, hBA⟩
  have hinv : Ring.inverse (hessian u x) = B := by
    change Ring.inverse (w : E →L[ℝ] E) = _
    rw [Ring.inverse_unit]
    rfl
  rw [hinv]
  exact ⟨hAB, hBA⟩

theorem inner_inverse_hessian_symm (h : HalfDomainSetting δ k e Ω V u) {x : E}
    (hx : x ∈ closure Ω) (v w : E) :
    ⟪Ring.inverse (hessian u x) v, w⟫_ℝ = ⟪v, Ring.inverse (hessian u x) w⟫_ℝ := by
  obtain ⟨h1, -⟩ := h.mul_inverse_hessian hx
  set B := Ring.inverse (hessian u x)
  have hw : hessian u x (B w) = w := by
    have := congrArg (fun T : E →L[ℝ] E => T w) h1; simpa using this
  have hv : hessian u x (B v) = v := by
    have := congrArg (fun T : E →L[ℝ] E => T v) h1; simpa using this
  conv_lhs => rw [← hw]
  rw [← hessian_inner_symm ((h.contDiffAt hx).of_le (by norm_num)), hv]

theorem norm_inverse_hessian_le (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2)
    (hδs : δ ≤ deltaSmall n k) {x : E} (hx : x ∈ closure Ω) (hxr : ‖x‖ ≤ pogRadius n k) :
    ‖Ring.inverse (hessian u x)‖ ≤ (ellipConst n k)⁻¹ := by
  have hμ := ellipConst_pos n h.k_pos
  obtain ⟨h1, -⟩ := h.mul_inverse_hessian hx
  set B := Ring.inverse (hessian u x)
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hμ.le) fun v => ?_
  have hv : hessian u x (B v) = v := by
    have := congrArg (fun T : E →L[ℝ] E => T v) h1; simpa using this
  have hge := h.inner_hessian_ge hδ2 hδs hx hxr (B v)
  rw [hv] at hge
  have hle : ⟪v, B v⟫_ℝ ≤ ‖v‖ * ‖B v‖ := real_inner_le_norm _ _
  rcases (norm_nonneg (B v)).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · rw [inv_mul_eq_div, le_div_iff₀ hμ]
    have h2 : (ellipConst n k * ‖B v‖) * ‖B v‖ ≤ ‖v‖ * ‖B v‖ := by nlinarith
    have := le_of_mul_le_mul_right h2 hpos
    linarith

/-- `‖(D²u)⁻¹(x) - (D²u)⁻¹(y)‖ ≤ λ⁻² ‖D²u(x) - D²u(y)‖`. -/
theorem norm_inverse_hessian_sub_le (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2)
    (hδs : δ ≤ deltaSmall n k) {x y : E} (hx : x ∈ closure Ω) (hxr : ‖x‖ ≤ pogRadius n k)
    (hy : y ∈ closure Ω) (hyr : ‖y‖ ≤ pogRadius n k) :
    ‖Ring.inverse (hessian u x) - Ring.inverse (hessian u y)‖ ≤
      (ellipConst n k)⁻¹ ^ 2 * ‖hessian u x - hessian u y‖ := by
  obtain ⟨-, hx2⟩ := h.mul_inverse_hessian hx
  obtain ⟨hy1, -⟩ := h.mul_inverse_hessian hy
  set A := Ring.inverse (hessian u x)
  set B := Ring.inverse (hessian u y)
  have hid : A - B = A * (hessian u y - hessian u x) * B := by
    rw [mul_sub, sub_mul, mul_assoc A (hessian u y) B, hy1, mul_one, hx2, one_mul]
  rw [hid, norm_sub_rev (hessian u x)]
  have hA := h.norm_inverse_hessian_le hδ2 hδs hx hxr
  have hB := h.norm_inverse_hessian_le hδ2 hδs hy hyr
  calc ‖A * (hessian u y - hessian u x) * B‖
      ≤ ‖A‖ * ‖hessian u y - hessian u x‖ * ‖B‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (ellipConst n k)⁻¹ * ‖hessian u y - hessian u x‖ * (ellipConst n k)⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) hB (norm_nonneg _)
          (by have := ellipConst_pos n h.k_pos; positivity)
    _ = _ := by ring

/-! ### The equation of `φ_τ` -/

/-- `L(Du·T_τ) = 0` in `Ω ∩ B̄_{r₃}`. -/
theorem traceComp_hessian_field_eq_zero (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2)
    (hδs : δ ≤ deltaSmall n k) (τ : E) {x : E} (hx : x ∈ Ω) (hxr : ‖x‖ ≤ pogRadius n k) :
    MongeAmpere.traceComp (Ring.inverse (hessian u x))
      (hessian (fun z => fderiv ℝ u z (tangentField δ e τ z)) x) = 0 := by
  have hμ := ellipConst_pos n h.k_pos
  have hxc : x ∈ closure Ω := subset_closure hx
  obtain ⟨b, lam, hb, hlam, -, htr⟩ := h.exists_eigen_inverse_hessian hδ2 hδs hxc hxr
  have hlpos : ∀ i, 0 < lam i := fun i => hμ.trans_le (hlam i).1
  have hxV : x ∈ V := h.closure_subset hxc
  have hu3 : ContDiffOn ℝ 3 u V := h.contDiffOn.of_le (by norm_num)
  have ha : ContDiffOn ℝ 2 (tangentField δ e τ) V := (contDiff_tangentField δ e τ).contDiffOn
  have hdet : 0 < (hessian u x).det := by rw [h.det_eq x hx]; norm_num
  have hlog : fderiv ℝ (fun y => Real.log (hessian u y).det) x = 0 := by
    have hev : (fun y => Real.log (hessian u y).det) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [h.isOpen.mem_nhds hx] with y hy
      rw [h.det_eq y hy, Real.log_one]
    rw [hev.fderiv_eq]; exact fderiv_const_apply _
  have hT : ∀ i, ⟪fderiv ℝ (tangentField δ e τ) x (b i), b i⟫_ℝ = 0 := fun i => by
    rw [fderiv_tangentField, tangentFieldDeriv_apply, inner_add_left, real_inner_smul_left,
      real_inner_smul_left]
    ring
  rw [htr, sum_inv_mul_hessian_field_eq h.isOpen_V hu3 ha hxV hdet hb fun i => (hlpos i).ne',
    hlog]
  simp [hT, fderiv_fderiv_tangentField]

/-- **The equation of `φ_τ`**: `∑ aᵢⱼ Dᵢⱼ φ_τ = ∑ aᵢⱼ tᵢⱼ` in `Ω ∩ B̄_{r₃}`. -/
theorem linOp_invCoef_tangentPhi (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2)
    (hδs : δ ≤ deltaSmall n k) (τ : E) {x : E} (hx : x ∈ Ω) (hxr : ‖x‖ ≤ pogRadius n k) :
    linOp (invCoef u) 0 (tangentPhi δ e τ u) x = ∑ i, ∑ j, invCoef u x i j * tanQ δ e τ i j := by
  have hxc : x ∈ closure Ω := subset_closure hx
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
  rw [linOp_invCoef u (h.contDiffAt_tangentPhi τ hxc), hH, MongeAmpere.traceComp_add_right,
    MongeAmpere.traceComp_smul_right, h.traceComp_hessian_field_eq_zero hδ2 hδs τ hx hxr,
    ← sum_inner_mul_fderiv_fderiv_eq _ (contDiff_tangentData δ e τ).contDiffAt]
  simp only [fderiv_fderiv_tangentData_apply, invCoef_apply, tanQ, Finset.mul_sum, zero_add]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end HalfDomainSetting

/-! ### Hölder bounds -/

theorem abs_tanQ_le {δ : ℝ} (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {e τ : E} (he : ‖e‖ = 1)
    (hτ : ‖τ‖ ≤ 1) (i j : Fin n) : |tanQ δ e τ i j| ≤ 1 := by
  have b : ∀ w : E, ‖w‖ ≤ 1 → ∀ l : Fin n, |⟪w, stdE l⟫_ℝ| ≤ 1 := fun w hw l =>
    (abs_real_inner_le_norm _ _).trans (by rw [norm_stdE, mul_one]; exact hw)
  have h1 := b e he.le i
  have h2 := b τ hτ j
  have h3 := b τ hτ i
  have h4 := b e he.le j
  rw [tanQ, abs_mul, abs_of_nonneg hδ]
  have : |⟪e, stdE i⟫_ℝ * ⟪τ, stdE j⟫_ℝ + ⟪τ, stdE i⟫_ℝ * ⟪e, stdE j⟫_ℝ| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [abs_nonneg ⟪e, stdE i⟫_ℝ, abs_nonneg ⟪τ, stdE j⟫_ℝ, abs_nonneg ⟪τ, stdE i⟫_ℝ,
      abs_nonneg ⟪e, stdE j⟫_ℝ]
  nlinarith [abs_nonneg (⟪e, stdE i⟫_ℝ * ⟪τ, stdE j⟫_ℝ + ⟪τ, stdE i⟫_ℝ * ⟪e, stdE j⟫_ℝ)]

/-- Products of three `C^α` families, summed. -/
theorem holder2_sum_sum_mul3 {s : Set E} {α K : ℝ} {a : Fin n → Fin n → E → ℝ}
    {p q : Fin n → E → ℝ} (ha : ∀ i j, Holder2 s (a i j) α K K)
    (hp : ∀ i, Holder2 s (p i) α K K) (hq : ∀ j, Holder2 s (q j) α K K) :
    Holder2 s (fun x => ∑ i, ∑ j, a i j x * p i x * q j x) α (n * n * (K * K * K))
      (n * n * (3 * (K * K * K))) := by
  have h := Holder2.sum (s := s) (α := α) Finset.univ
    (F := fun i x => ∑ j, a i j x * p i x * q j x) (Mi := fun _ => ∑ _j : Fin n, K * K * K)
    (Hi := fun _ => ∑ _j : Fin n, ((K * K + K * K) * K + K * K * K)) fun i _ =>
    Holder2.sum Finset.univ fun j _ => ((ha i j).mul (hp i)).mul (hq j)
  refine h.mono (le_of_eq ?_) (le_of_eq ?_)
  · rw [sum_sum_const]
  · rw [sum_sum_const]; ring

/-- `C^α` coefficients times bounded constants, summed. -/
theorem holder2_sum_sum_mul_const {s : Set E} {α K : ℝ} (hK : 0 ≤ K)
    {a : Fin n → Fin n → E → ℝ} {c : Fin n → Fin n → ℝ} (ha : ∀ i j, Holder2 s (a i j) α K K)
    (hc : ∀ i j, |c i j| ≤ 1) :
    Holder2 s (fun x => ∑ i, ∑ j, a i j x * c i j) α (n * n * K) (n * n * K) := by
  have h := Holder2.sum (s := s) (α := α) Finset.univ
    (F := fun i x => ∑ j, a i j x * c i j) (Mi := fun i => ∑ j, K * |c i j|)
    (Hi := fun i => ∑ j, (K * |c i j| + K * 0)) fun i _ =>
    Holder2.sum Finset.univ fun j _ => (ha i j).mul Holder2.const
  have hb : ∀ i j, K * |c i j| ≤ K := fun i j => mul_le_of_le_one_right hK (hc i j)
  refine h.mono ?_ ?_
  · calc ∑ i, ∑ j, K * |c i j| ≤ ∑ _i : Fin n, ∑ _j : Fin n, K :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb i j
      _ = n * n * K := sum_sum_const K
  · calc ∑ i, ∑ j, (K * |c i j| + K * 0) ≤ ∑ _i : Fin n, ∑ _j : Fin n, K :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            (by rw [mul_zero, add_zero]; exact hb i j)
      _ = n * n * K := sum_sum_const K

namespace HalfDomainSetting

variable {δ k : ℝ} {e : EuclideanSpace ℝ (Fin n)} {Ω V : Set (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → ℝ}

/-- **`C^α` bound of the coefficients** on `Ω̄ ∩ B̄_r`, from a `C^{2,α}` bound of `u` there. -/
theorem holder2_invCoef (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2)
    (hδs : δ ≤ deltaSmall n k) {α C r : ℝ} (hr : r ≤ pogRadius n k)
    (hH : ∀ x ∈ closure Ω, ‖x‖ ≤ r → ∀ y ∈ closure Ω, ‖y‖ ≤ r →
      ‖hessian u x - hessian u y‖ ≤ C * ‖x - y‖ ^ α) (i j : Fin n) :
    Holder2 (closure Ω ∩ closedBall 0 r) (fun x => invCoef u x i j) α (ellipConst n k)⁻¹
      ((ellipConst n k)⁻¹ ^ 2 * C) := by
  intro x hx y hy
  have hxr : ‖x‖ ≤ r := by simpa using hx.2
  have hyr : ‖y‖ ≤ r := by simpa using hy.2
  have hent : ∀ M : E →L[ℝ] E, |⟪M (stdE i), stdE j⟫_ℝ| ≤ ‖M‖ := fun M =>
    (abs_real_inner_le_norm _ _).trans (by
      rw [norm_stdE, mul_one]
      exact (M.le_opNorm _).trans (by rw [norm_stdE, mul_one]))
  refine ⟨(hent _).trans (h.norm_inverse_hessian_le hδ2 hδs hx.1 (hxr.trans hr)), ?_⟩
  change |invCoef u x i j - invCoef u y i j| ≤ _
  rw [invCoef_apply, invCoef_apply, ← inner_sub_left, ← sub_apply, dist_eq_norm]
  refine (hent _).trans ((h.norm_inverse_hessian_sub_le hδ2 hδs hx.1 (hxr.trans hr) hy.1
    (hyr.trans hr)).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hH x hx.1 hxr y hy.1 hyr) (by positivity)

end HalfDomainSetting

end MongeAmpere.HalfDomainPogorelov

end
