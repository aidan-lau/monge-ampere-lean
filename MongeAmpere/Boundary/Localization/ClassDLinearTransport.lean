/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.SectionBoundaryData
public import MongeAmpere.Viscosity.Basic

/-!
# Linear changes of variables in the classes `D⁰_μ(a)` (Savin p. 21–23)

Savin rescales `u ∈ D⁰_μ(a)` by linear maps that preserve the `y`-subspace and the direction `x_n`:
the `y`-rescaling `y ↦ (aᵢ yᵢ)` of (5.15), the rotations of the `y`-variables, and the normalization
`w(x) = h⁻¹ ũ(h^{1/2} A x)` of a section (p. 22). This file contains the common tools:

* `hasBdryData_comp`: Definition 2.5 is invariant under `x ↦ L x` and `t ↦ c t`;
* `wtE a wt`: weights with the same infinite coordinates as `a` and finite values `wt`;
* `NormFrame`: the properties of a linear map `L` normalizing the section `S_h` (it fixes the
  `y`-subspace, scales `x_n`, turns `|·|²` on `y`-vectors into `h Σ wtᵢ² yᵢ²`, has
  `|det L| = h^{n/2}`, and `L⁻¹ S_h` lies between two balls).

The class membership of the normalized section is `IsClassD.rescale`
(`Boundary/Localization/ClassDRescaledSection.lean`).
-/

public section

open Set Filter Topology Metric MeasureTheory
open scoped RealInnerProductSpace

namespace MongeAmpere.LocalizationClass

open MongeAmpere.BoundaryViscosity

variable {m : ℕ}

/-! ### Boundary data under linear changes of variables -/

/-- The map `(x, t) ↦ (L x, c⁻¹ t)` of `ℝⁿ × ℝ`. -/
@[expose] noncomputable def graphMap (L : Ep m ≃L[ℝ] Ep m) {c : ℝ} (hc : 0 < c) :
    (Ep m × ℝ) ≃L[ℝ] (Ep m × ℝ) :=
  L.prodCongr (ContinuousLinearEquiv.smulLeft (Units.mk0 c⁻¹ (inv_ne_zero hc.ne')))

theorem graphMap_apply (L : Ep m ≃L[ℝ] Ep m) {c : ℝ} (hc : 0 < c) (p : Ep m × ℝ) :
    graphMap L hc p = (L p.1, c⁻¹ * p.2) := rfl

theorem preimage_closedConvexHull (Φ : (Ep m × ℝ) ≃L[ℝ] (Ep m × ℝ)) (S : Set (Ep m × ℝ)) :
    closedConvexHull ℝ (Φ ⁻¹' S) = Φ ⁻¹' closedConvexHull ℝ S := by
  rw [closedConvexHull_eq_closure_convexHull, closedConvexHull_eq_closure_convexHull,
    ← Φ.image_symm_eq_preimage, ← Φ.image_symm_eq_preimage, Φ.symm.image_closure]
  congr 1
  exact ((Φ.symm : (Ep m × ℝ) →ₗ[ℝ] (Ep m × ℝ)).image_convexHull S).symm

/-- **Definition 2.5 under linear changes of variables**: if `u = ψ` on `∂D`, then
`c u(L ·) = c ψ(L ·)` on `∂(L⁻¹ D)`. -/
theorem hasBdryData_comp {D : Set (Ep m)} {u ψ : Ep m → ℝ} (L : Ep m ≃L[ℝ] Ep m) {c : ℝ}
    (hc : 0 < c) (hu : HasBdryData D u (fun z => (ψ z : EReal))) :
    HasBdryData (L ⁻¹' D) (fun x => c * u (L x)) (fun x => ((c * ψ (L x) : ℝ) : EReal)) := by
  set Φ := graphMap L hc with hΦ
  have hfr : frontier (L ⁻¹' D) = L ⁻¹' frontier D := (L.toHomeomorph.preimage_frontier D).symm
  have hU : upperGraph (L ⁻¹' D) (fun x => c * u (L x)) = Φ ⁻¹' upperGraph D u := by
    ext ⟨x, t⟩
    change (L x ∈ D ∧ c * u (L x) ≤ t) ↔ (L x ∈ D ∧ u (L x) ≤ c⁻¹ * t)
    rw [le_inv_mul_iff₀ hc]
  have hdat : dataGraph (L ⁻¹' D) (fun x => ((c * ψ (L x) : ℝ) : EReal)) =
      Φ ⁻¹' dataGraph D (fun z => (ψ z : EReal)) := by
    ext ⟨x, t⟩
    change (x ∈ frontier (L ⁻¹' D) ∧ ((c * ψ (L x) : ℝ) : EReal) ≤ (t : EReal)) ↔
      (L x ∈ frontier D ∧ ((ψ (L x) : ℝ) : EReal) ≤ ((c⁻¹ * t : ℝ) : EReal))
    rw [hfr, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, le_inv_mul_iff₀ hc]
    rfl
  have hbox : frontier (L ⁻¹' D) ×ˢ (univ : Set ℝ) = Φ ⁻¹' (frontier D ×ˢ univ) := by
    ext ⟨x, t⟩
    change (x ∈ frontier (L ⁻¹' D) ∧ t ∈ univ) ↔ (L x ∈ frontier D ∧ c⁻¹ * t ∈ univ)
    rw [hfr]
    simp
  unfold HasBdryData bdryGraph envelopeGraph at hu ⊢
  rw [hU, hdat, hbox, ← Φ.preimage_closure, preimage_closedConvexHull, ← preimage_inter,
    ← preimage_inter, hu]

/-! ### Weights with prescribed infinite coordinates -/

/-- The weights `wtᵢ` on the coordinates where `aᵢ < ∞`, and `∞` elsewhere. -/
@[expose] noncomputable def wtE (a : Fin m → EReal) (wt : Fin m → ℝ) : Fin m → EReal :=
  fun i => if a i = ⊤ then ⊤ else (wt i : EReal)

theorem wtE_eq_top_iff {a : Fin m → EReal} {wt : Fin m → ℝ} {i : Fin m} :
    wtE a wt i = ⊤ ↔ a i = ⊤ := by
  unfold wtE
  by_cases h : a i = ⊤ <;> simp [h]

theorem flat_wtE {a : Fin m → EReal} {wt : Fin m → ℝ} {x : Ep m} :
    Flat (wtE a wt) x ↔ Flat a x :=
  forall_congr' fun i => by rw [wtE_eq_top_iff]

theorem isY_wtE {a : Fin m → EReal} {wt : Fin m → ℝ} {x : Ep m} :
    IsY (wtE a wt) x ↔ IsY a x :=
  and_congr Iff.rfl flat_wtE

theorem finSq_wtE (a : Fin m → EReal) (wt : Fin m → ℝ) (x : Ep m) :
    finSq (wtE a wt) x = ∑ i, if a i = ⊤ then 0 else wt i ^ 2 * x (Fin.castSucc i) ^ 2 := by
  unfold finSq wtE
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : a i = ⊤ <;> simp [h]

theorem finSq_tanPart (a : Fin m → EReal) (x : Ep m) : finSq a (tanPart x) = finSq a x := by
  unfold finSq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tanPart_castSucc]

theorem isY_smul {a : Fin m → EReal} {v : Ep m} (hv : IsY a v) (c : ℝ) : IsY a (c • v) :=
  ⟨by rw [xn_smul, hv.1, mul_zero], fun i hi => by
    rw [PiLp.smul_apply, hv.2 i hi, smul_zero]⟩

theorem isY_tanPart {a : Fin m → EReal} {x : Ep m} (hx : Flat a x) : IsY a (tanPart x) :=
  ⟨xn_tanPart x, fun i hi => by rw [tanPart_castSucc]; exact hx i hi⟩

/-- `Σ aᵢ² xᵢ² ≤ C² |x|²` when the finite weights are `≤ C`. -/
theorem IsClassD.finSq_le {μ σ lam Lam C : ℝ} {a : Fin m → EReal} {Ω : Set (Ep m)}
    {u : Ep m → ℝ} {φ : Ep m → EReal} {G : Set (Ep m)} (hD : IsClassD μ σ lam Lam a Ω u φ G)
    (hC : ∀ i, a i ≠ ⊤ → a i ≤ (C : EReal)) (x : Ep m) : finSq a x ≤ C ^ 2 * ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, finSq, mul_add, Finset.mul_sum]
  have hlast : 0 ≤ C ^ 2 * ‖x (Fin.last m)‖ ^ 2 := by positivity
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun j _ => ?_) hlast
  by_cases hj : a j = ⊤
  · simp only [hj, ite_true]; positivity
  · simp only [hj, ite_false, Real.norm_eq_abs, sq_abs]
    have hr : μ ≤ (a j).toReal := by
      simpa using EReal.toReal_le_toReal (hD.a_ge j) (EReal.coe_ne_bot μ) hj
    have hr2 : (a j).toReal ≤ C := by
      simpa using EReal.toReal_le_toReal (hC j hj)
        (ne_bot_of_le_ne_bot (EReal.coe_ne_bot μ) (hD.a_ge j)) (EReal.coe_ne_top C)
    have : (a j).toReal ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (hD.μ_pos.le.trans hr) hr2 2
    nlinarith [sq_nonneg (x (Fin.castSucc j))]

/-! ### Normalizing frames -/

/-- **Normalization of a section** (Savin (5.19)–(5.21)): `L` keeps the `y`-subspace, scales
`x_n` by `θ > 0`, satisfies `|L v|² = h Σ wtᵢ² vᵢ²` on `y`-vectors and `|det L| = h^{n/2}`,
and `L⁻¹ S` contains a ball of radius `r` and lies in the ball `B_R`. -/
structure NormFrame (a : Fin m → EReal) (S : Set (Ep m)) (h : ℝ) (L : Ep m ≃L[ℝ] Ep m)
    (wt : Fin m → ℝ) (θ r R : ℝ) : Prop where
  isY_map : ∀ v, IsY a v → IsY a (L v)
  isY_symm : ∀ v, IsY a v → IsY a (L.symm v)
  xn_map : ∀ v, xn (L v) = θ * xn v
  θ_pos : 0 < θ
  wt_nonneg : ∀ i, 0 ≤ wt i
  norm_sq : ∀ v, IsY a v → ‖L v‖ ^ 2 = h * finSq (wtE a wt) v
  det : |(L : Ep m →L[ℝ] Ep m).det| = Real.sqrt h ^ (m + 1)
  ball_sub : ∃ x₀, ball x₀ r ⊆ L ⁻¹' S
  sub_ball : L ⁻¹' S ⊆ ball 0 R

theorem sqrt_pow_eq_rpow {h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    Real.sqrt h ^ n = h ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hh]
  congr 1; ring

/-- Sections of the normalized function are preimages of sections of `u`. -/
theorem sect_rescale {Ω : Set (Ep m)} {u : Ep m → ℝ} (L : Ep m ≃L[ℝ] Ep m) {h t : ℝ}
    (hh : 0 < h) (ht1 : t ≤ 1) :
    sect (L ⁻¹' sect Ω u h) (fun x => h⁻¹ * u (L x)) t = L ⁻¹' sect Ω u (h * t) := by
  ext x
  change ((L x ∈ Ω ∧ u (L x) < h) ∧ h⁻¹ * u (L x) < t) ↔ (L x ∈ Ω ∧ u (L x) < h * t)
  rw [inv_mul_lt_iff₀ hh]
  have : h * t ≤ h := mul_le_of_le_one_right hh.le ht1
  constructor
  · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans_le this⟩, h2⟩

namespace NormFrame

variable {a : Fin m → EReal} {S : Set (Ep m)} {h : ℝ} {L : Ep m ≃L[ℝ] Ep m} {wt : Fin m → ℝ}
  {θ r R : ℝ}

theorem det_sq (hF : NormFrame a S h L wt θ r R) (hh : 0 ≤ h) :
    (L : Ep m →L[ℝ] Ep m).det ^ 2 = h ^ (m + 1) := by
  rw [← sq_abs, hF.det, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hh]

theorem abs_det_symm (hF : NormFrame a S h L wt θ r R) :
    |LinearMap.det (L.symm : Ep m →ₗ[ℝ] Ep m)| = (Real.sqrt h ^ (m + 1))⁻¹ := by
  have := L.det_coe_symm
  change (L.symm : Ep m →L[ℝ] Ep m).det = _ at this
  rw [show LinearMap.det (L.symm : Ep m →ₗ[ℝ] Ep m) = (L.symm : Ep m →L[ℝ] Ep m).det from rfl,
    this, abs_inv, hF.det]

theorem volume_preimage (hF : NormFrame a S h L wt θ r R) (X : Set (Ep m)) :
    volume (L ⁻¹' X) = ENNReal.ofReal ((Real.sqrt h ^ (m + 1))⁻¹) * volume X := by
  rw [Measure.addHaar_preimage_continuousLinearEquiv, hF.abs_det_symm]

theorem isY_iff (hF : NormFrame a S h L wt θ r R) (v : Ep m) : IsY a (L v) ↔ IsY a v :=
  ⟨fun hv => by simpa using hF.isY_symm _ hv, hF.isY_map v⟩

theorem R_pos (hF : NormFrame a S h L wt θ r R) (hr : 0 < r) : 0 < R := by
  obtain ⟨x₀, hx₀⟩ := hF.ball_sub
  have := hF.sub_ball (hx₀ (mem_ball_self hr))
  exact (dist_nonneg).trans_lt (mem_ball.1 this)

end NormFrame

end MongeAmpere.LocalizationClass

end
