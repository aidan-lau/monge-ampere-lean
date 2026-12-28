/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.LinearizedHarnack.MatrixInequalities
public import MongeAmpere.Compat.Hessian
public import MongeAmpere.Compat.Convexity
public import MongeAmpere.Dirichlet.Classical.ComparisonPrinciple
public import MongeAmpere.Basic.HessianAlgebra
public import MongeAmpere.Section.ConvexGradientBound
public import MongeAmpere.Section.JohnMapCovariance
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Sliding paraboloids: the abstract measure estimate

The analytic core of [Le] (N. Q. Le, arXiv:1603.04763) Lemma 3.1 with `b = c = f = 0`, in a form
with no section geometry and no cited result. Templates: `MongeAmpere`
(`Elliptic/EvansKrylov/AleksandrovBakelmanPucci.lean`: contact set, its measurability, minimization
on a compact closure, area formula).

Data: `Ω` open convex, `u` convex and `C²` on `Ω` with `λ ≤ det D²u ≤ Λ`; an open bounded `D` with
`closure D ⊆ U ⊆ Ω`, `U` open, `v ∈ C²(U)` a supersolution `tr(cof D²u · D²v) ≤ 0` in `D`;
an opening `a > 0`, a measurable vertex set `V ⊆ D` and a point `x₁ ∈ D`. For a vertex `y`, the
sliding functional is `P_y(z) = v(z) + a (u(z) - u(y) - Du(y)(z - y))` (`slideFun`); `v` minus
the generalized paraboloid of opening `a` and vertex `y`.

* `exists_contact`: if `P_y(x₁) < P_y` on `∂D` and `P_y(x₁) ≤ m`, then `P_y` attains its minimum
  over `closure D` at some `x ∈ D` (the Claim of [Le] p. 11), and at `x`: `v(x) ≤ m` ((3.14)),
  `D²u(x) + a⁻¹D²v(x) ≥ 0` ((3.17)), and `∇w(x) = ∇u(y)` for `w = u + a⁻¹v` ((3.15));
* `contactSet`, `measurableSet_contactSet`: the measurable contact superset
  `E = {x ∈ D : v(x) ≤ m, D²u(x) + a⁻¹D²v(x) ≥ 0}`;
* `abs_det_hessianMatrix_add_le`: `|det(D²u + a⁻¹D²v)| ≤ Λ` on `E` (`det_add_inv_smul_le_det`, [Le]
  (3.18)–(3.19) with `A = cof D²u`);
* `ofReal_mul_volume_le_of_slide` (the measure estimate, abstract form): under the two
  conditions above for every vertex `y ∈ V`,
  `λ |V| ≤ |∇u(V)| ≤ |∇w(E)| ≤ Λ |E| ≤ Λ |{x ∈ D : v(x) ≤ m}|`.

The supersolution hypothesis is `∑ᵢⱼ (cof D²u)ᵀᵢⱼ (D²v)ᵢⱼ ≤ 0`, the form of the operator
(`exists_harnack_linearized_mongeAmpere` has `= 0`).
-/

public section

open MeasureTheory Set Metric Filter Matrix
open scoped ENNReal Topology InnerProductSpace Gradient

namespace MongeAmpere.LinearizedHarnack

open MongeAmpere.Compat MongeAmpere.SectionGeometry

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- The sliding functional `P_y(z) = v(z) + a (u(z) - u(y) - Du(y)(z - y))` of [Le] p. 11. -/
@[expose] noncomputable def slideFun (u v : E → ℝ) (a : ℝ) (y z : E) : ℝ :=
  v z + a * (u z - (u y + fderiv ℝ u y (z - y)))

/-- The measurable contact superset `{x ∈ D : v(x) ≤ m, D²u(x) + a⁻¹D²v(x) ≥ 0}`. -/
@[expose] def contactSet (D : Set E) (u v : E → ℝ) (a m : ℝ) : Set E :=
  {x | x ∈ D ∧ v x ≤ m ∧ (hessianMatrix u x + a⁻¹ • hessianMatrix v x).PosSemidef}

/-- The Hessian matrix of a `C²(U)` function is continuous on `U`. -/
theorem continuousOn_hessianMatrix_of_contDiffOn {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf : ContDiffOn ℝ 2 f U) : ContinuousOn (hessianMatrix f) U :=
  continuousOn_pi.2 fun k => continuousOn_pi.2 fun l => continuousOn_hessianMatrix_apply hU hf k l

/-- `D²(u + a⁻¹v) = D²u + a⁻¹D²v` at a point where `u, v` are `C²`. -/
theorem hessianMatrix_add_inv_mul {u v : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x)
    (hv : ContDiffAt ℝ 2 v x) (a : ℝ) :
    hessianMatrix (fun z => u z + a⁻¹ * v z) x = hessianMatrix u x + a⁻¹ • hessianMatrix v x := by
  simpa only [one_mul, one_smul] using hessianMatrix_lineComb hu hv 1 a⁻¹

/-- The contact superset is measurable (relatively closed in the open set `D`). -/
theorem measurableSet_contactSet {U D : Set E} {u v : E → ℝ} {a m : ℝ} (hUo : IsOpen U)
    (hu2 : ContDiffOn ℝ 2 u U) (hv2 : ContDiffOn ℝ 2 v U) (hDo : IsOpen D) (hDU : D ⊆ U) :
    MeasurableSet (contactSet D u v a m) := by
  set f : E → ℝ × Mat := fun x => (v x, hessianMatrix u x + a⁻¹ • hessianMatrix v x) with hf
  have hfc : ContinuousOn f D :=
    (hv2.continuousOn.prodMk ((continuousOn_hessianMatrix_of_contDiffOn hUo hu2).add
      ((continuousOn_hessianMatrix_of_contDiffOn hUo hv2).const_smul a⁻¹))).mono hDU
  set C : Set (ℝ × Mat) := {p | p.1 ≤ m ∧ p.2.PosSemidef} with hC
  have hCc : IsClosed C :=
    (isClosed_le continuous_fst continuous_const).inter
      (isClosed_setOfPred_posSemidef.preimage continuous_snd)
  have hO : IsOpen (D ∩ f ⁻¹' Cᶜ) := hfc.isOpen_inter_preimage hDo hCc.isOpen_compl
  have heq : contactSet D u v a m = D \ (D ∩ f ⁻¹' Cᶜ) := by
    ext x
    constructor
    · rintro ⟨hxD, hxm, hxP⟩
      exact ⟨hxD, fun h => h.2 ⟨hxm, hxP⟩⟩
    · rintro ⟨hxD, hx⟩
      by_contra hc
      exact hx ⟨hxD, fun h => hc ⟨hxD, h.1, h.2⟩⟩
  rw [heq]
  exact hDo.measurableSet.diff hO.measurableSet

/-- **Contact points** ([Le] p. 11, the Claim, (3.14)–(3.17)): if `P_y(x₁) < P_y` on `∂D` and
`P_y(x₁) ≤ m`, then some `x ∈ D` lies in the contact superset and `∇(u + a⁻¹v)(x) = ∇u(y)`. -/
theorem exists_contact {Ω U D : Set E} {u v : E → ℝ} {a m : ℝ} {x₁ y : E}
    (hΩo : IsOpen Ω) (hu : ConvexOn ℝ Ω u) (hu2 : ContDiffOn ℝ 2 u Ω)
    (hUo : IsOpen U) (hUΩ : U ⊆ Ω) (hv2 : ContDiffOn ℝ 2 v U)
    (hDo : IsOpen D) (hDb : Bornology.IsBounded D) (hDU : closure D ⊆ U)
    (ha : 0 < a) (hy : y ∈ Ω) (hx₁ : x₁ ∈ D)
    (hsep : ∀ z ∈ frontier D, slideFun u v a y x₁ < slideFun u v a y z)
    (hm : slideFun u v a y x₁ ≤ m) :
    ∃ x ∈ contactSet D u v a m, ∇ (fun z => u z + a⁻¹ * v z) x = ∇ u y := by
  have hK : IsCompact (closure D) := hDb.isCompact_closure
  have hclΩ : closure D ⊆ Ω := hDU.trans hUΩ
  set ℓ : E → ℝ := fun z => u y + fderiv ℝ u y (z - y) with hℓ
  set w : E → ℝ := fun z => u z + a⁻¹ * v z with hw
  have hslide : ∀ z, slideFun u v a y z = a * (w z - ℓ z) := fun z => by
    have h1 := mul_inv_cancel₀ ha.ne'
    simp only [slideFun, hw, hℓ]
    linear_combination (-(v z)) * h1
  have hcont : ContinuousOn (slideFun u v a y) (closure D) :=
    (hv2.continuousOn.mono hDU).add (continuousOn_const.mul
      ((hu2.continuousOn.mono hclΩ).sub (Continuous.continuousOn (by fun_prop))))
  obtain ⟨x, hxK, hmin⟩ := hK.exists_isMinOn ⟨x₁, subset_closure hx₁⟩ hcont
  have hle : slideFun u v a y x ≤ slideFun u v a y x₁ := hmin (subset_closure hx₁)
  have hxD : x ∈ D := by
    by_contra hx
    have hfr : x ∈ frontier D := by
      rw [frontier, hDo.interior_eq]
      exact ⟨hxK, hx⟩
    linarith [hsep x hfr]
  have hxU : x ∈ U := hDU (subset_closure hxD)
  have hxΩ : x ∈ Ω := hUΩ hxU
  have hux : ContDiffAt ℝ 2 u x := hu2.contDiffAt (hΩo.mem_nhds hxΩ)
  have hvx : ContDiffAt ℝ 2 v x := hv2.contDiffAt (hUo.mem_nhds hxU)
  have huy : DifferentiableAt ℝ u y :=
    (hu2.contDiffAt (hΩo.mem_nhds hy)).differentiableAt (by norm_num)
  have hloc : IsLocalMin (slideFun u v a y) x :=
    hmin.isLocalMin (mem_of_superset (hDo.mem_nhds hxD) subset_closure)
  have hlocw : IsLocalMin (fun z => w z - ℓ z) x := by
    filter_upwards [hloc] with z hz
    rw [hslide, hslide] at hz
    exact le_of_mul_le_mul_left hz ha
  -- first-order condition: `Du(x) + a⁻¹Dv(x) = Du(y)`
  have hwd : HasFDerivAt w (fderiv ℝ u x + a⁻¹ • fderiv ℝ v x) x :=
    (hux.differentiableAt (by norm_num)).hasFDerivAt.add
      ((hvx.differentiableAt (by norm_num)).hasFDerivAt.const_mul a⁻¹)
  have hℓd : HasFDerivAt ℓ (fderiv ℝ u y) x := by
    have h := ((fderiv ℝ u y).hasFDerivAt (x := x)).sub_const (fderiv ℝ u y y) |>.const_add (u y)
    convert h using 1
    funext z
    simp only [hℓ, map_sub]
  have h0 := hlocw.hasFDerivAt_eq_zero (hwd.sub hℓd)
  have hgrad : ∇ w x = ∇ u y := by
    simp only [gradient]
    rw [hwd.fderiv, sub_eq_zero.1 h0]
  -- second-order condition: `D²u(x) + a⁻¹D²v(x) ≥ 0`
  have hw2 : ContDiffOn ℝ 2 w U := (hu2.mono hUΩ).add (contDiffOn_const.mul hv2)
  have hℓ2 : ContDiffOn ℝ 2 ℓ U := by
    simp only [hℓ]
    fun_prop
  have hmax : IsLocalMax (fun z => ℓ z + 0 * (‖z‖ ^ 2 - 0) - w z) x := by
    filter_upwards [hlocw] with z hz
    simp only [zero_mul, add_zero]
    linarith
  have hpsd := posSemidef_hessianMatrix_sub_of_isLocalMax hUo hw2 hℓ2 hxU hmax
  have hHℓ : hessianMatrix ℓ x = 0 := by
    simpa [hℓ] using hessianMatrix_sectionAffine u y 0 x
  rw [hHℓ, hw, hessianMatrix_add_inv_mul hux hvx a] at hpsd
  simp only [mul_zero, zero_smul, add_zero, sub_zero] at hpsd
  -- `v(x) ≤ P_y(x) ≤ P_y(x₁) ≤ m`
  have hsupp := add_fderiv_le_of_convexOn hu hy hxΩ huy
  have hvm : v x ≤ m := by
    have : v x ≤ slideFun u v a y x := by
      simp only [slideFun]
      nlinarith
    linarith
  exact ⟨x, ⟨hxD, hvm, hpsd⟩, hgrad⟩

/-- **Determinant bound on the contact set** ([Le] (3.18)–(3.19) with `A = cof D²u`,
`b = c = f = 0`): if `D²u(x) > 0` with `det D²u(x) ≤ Λ`, `D²u(x) + a⁻¹D²v(x) ≥ 0` and
`∑ᵢⱼ (cof D²u)ᵀᵢⱼ (D²v)ᵢⱼ ≤ 0` at `x`, then `|det(D²u(x) + a⁻¹D²v(x))| ≤ Λ`. -/
theorem abs_det_hessianMatrix_add_le {u v : E → ℝ} {a Λ : ℝ} {x : E} (ha : 0 < a)
    (hB : (hessianMatrix u x).PosDef) (hΛ : (hessianMatrix u x).det ≤ Λ)
    (hN : (hessianMatrix u x + a⁻¹ • hessianMatrix v x).PosSemidef)
    (hsuper : ∑ i, ∑ j, (hessianMatrix u x).adjugateᵀ i j * hessianMatrix v x i j ≤ 0) :
    |(hessianMatrix u x + a⁻¹ • hessianMatrix v x).det| ≤ Λ := by
  rw [sum_adjugate_transpose_mul_eq_trace] at hsuper
  rw [abs_of_nonneg hN.det_nonneg]
  exact (det_add_inv_smul_le_det hB ha hN hsuper).trans hΛ

/-- **Measure estimate by sliding paraboloids, abstract form** ([Le] Lemma 3.1, `b = c = f = 0`,
the part after the Claim): let `Ω` be open convex, `u` convex `C²` on `Ω` with
`λ ≤ det D²u ≤ Λ`, `D` open bounded with `closure D ⊆ U ⊆ Ω` (`U` open), `v ∈ C²(U)` with
`tr(cof D²u · D²v) ≤ 0` in `D`, `a > 0`, `V ⊆ D` measurable, `x₁ ∈ D`. If for every vertex
`y ∈ V` the sliding functional satisfies `P_y(x₁) < P_y` on `∂D` and `P_y(x₁) ≤ m`, then
`λ |V| ≤ Λ |{x ∈ D : v(x) ≤ m}|`. -/
theorem ofReal_mul_volume_le_of_slide {Ω U D V : Set E} {u v : E → ℝ} {lam Λ a m : ℝ} {x₁ : E}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hu : ConvexOn ℝ Ω u) (hu2 : ContDiffOn ℝ 2 u Ω)
    (hlam : 0 < lam)
    (hdet : ∀ y ∈ Ω, lam ≤ (hessianMatrix u y).det ∧ (hessianMatrix u y).det ≤ Λ)
    (hUo : IsOpen U) (hUΩ : U ⊆ Ω) (hv2 : ContDiffOn ℝ 2 v U)
    (hDo : IsOpen D) (hDb : Bornology.IsBounded D) (hDU : closure D ⊆ U)
    (hsuper : ∀ x ∈ D, ∑ i, ∑ j, (hessianMatrix u x).adjugateᵀ i j * hessianMatrix v x i j ≤ 0)
    (ha : 0 < a) (hVD : V ⊆ D) (hVm : MeasurableSet V) (hx₁ : x₁ ∈ D)
    (hsep : ∀ y ∈ V, ∀ z ∈ frontier D, slideFun u v a y x₁ < slideFun u v a y z)
    (hm : ∀ y ∈ V, slideFun u v a y x₁ ≤ m) :
    ENNReal.ofReal lam * volume V ≤ ENNReal.ofReal Λ * volume {x | x ∈ D ∧ v x ≤ m} := by
  have hDU' : D ⊆ U := subset_closure.trans hDU
  have hDΩ : D ⊆ Ω := hDU'.trans hUΩ
  set w : E → ℝ := fun z => u z + a⁻¹ * v z with hw
  set Ec := contactSet D u v a m with hEc
  have hEm : MeasurableSet Ec :=
    measurableSet_contactSet hUo (hu2.mono hUΩ) hv2 hDo hDU'
  -- `∇u(V) ⊆ ∇w(E)`
  have hcov : ∇ u '' V ⊆ ∇ w '' Ec := by
    rintro _ ⟨y, hyV, rfl⟩
    obtain ⟨x, hxE, hx⟩ := exists_contact hΩo hu hu2 hUo hUΩ hv2 hDo hDb hDU ha
      (hDΩ (hVD hyV)) hx₁ (hsep y hyV) (hm y hyV)
    exact ⟨x, hxE, hx⟩
  -- lower bound `λ |V| ≤ |∇u(V)|`
  have hlow : ENNReal.ofReal lam * volume V ≤ volume (∇ u '' V) := by
    rw [(nullMeasurableSet_image_gradient_and_volume_eq hΩo hΩc hu hu2 (hVD.trans hDΩ) hVm).2,
      ← setLIntegral_const]
    exact setLIntegral_mono' hVm fun x hx => ENNReal.ofReal_le_ofReal (hdet x (hDΩ (hVD hx))).1
  -- upper bound `|∇w(E)| ≤ Λ |E|` by the area formula
  have hw2 : ContDiffOn ℝ 2 w U := (hu2.mono hUΩ).add (contDiffOn_const.mul hv2)
  have hup : volume (∇ w '' Ec) ≤ ENNReal.ofReal Λ * volume Ec := by
    refine (addHaar_image_le_lintegral_abs_det_fderiv volume hEm (f' := fun x => fderiv ℝ (∇ w) x)
      fun x hx => ?_).trans ?_
    · have hwx : ContDiffAt ℝ 2 w x := hw2.contDiffAt (hUo.mem_nhds (hDU' hx.1))
      exact (hasFDerivAt_gradient_of_contDiffAt hwx).differentiableAt.hasFDerivAt.hasFDerivWithinAt
    · rw [← setLIntegral_const]
      refine setLIntegral_mono' hEm fun x hx => ENNReal.ofReal_le_ofReal ?_
      have hxU : x ∈ U := hDU' hx.1
      have hxΩ : x ∈ Ω := hUΩ hxU
      have hux : ContDiffAt ℝ 2 u x := hu2.contDiffAt (hΩo.mem_nhds hxΩ)
      have hvx : ContDiffAt ℝ 2 v x := hv2.contDiffAt (hUo.mem_nhds hxU)
      rw [det_fderiv_gradient_eq_det_hessianMatrix hUo hw2 hxU, hw,
        hessianMatrix_add_inv_mul hux hvx a]
      exact abs_det_hessianMatrix_add_le ha
        (posDef_hessianMatrix_of_convexOn_of_det_pos hΩo hu hu2 hxΩ
          (hlam.trans_le (hdet x hxΩ).1)) (hdet x hxΩ).2 hx.2.2 (hsuper x hx.1)
  have hEsub : volume Ec ≤ volume {x | x ∈ D ∧ v x ≤ m} :=
    measure_mono fun x hx => ⟨hx.1, hx.2.1⟩
  calc ENNReal.ofReal lam * volume V ≤ volume (∇ u '' V) := hlow
    _ ≤ volume (∇ w '' Ec) := measure_mono hcov
    _ ≤ ENNReal.ofReal Λ * volume Ec := hup
    _ ≤ ENNReal.ofReal Λ * volume {x | x ∈ D ∧ v x ≤ m} := by gcongr

end MongeAmpere.LinearizedHarnack

end
