/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Convex.SupportingAffineMap
public import MongeAmpere.AlexandrovMeasure.AffineChange
public import MongeAmpere.AlexandrovMeasure.MeasureOfContDiff
public import MongeAmpere.Convex.StraszewiczHilbert
public import MongeAmpere.Defs.HolderNormLE
public import MongeAmpere.Defs.IsLocallyHolderOn
public import MongeAmpere.Defs.SubdifferentialImage
public import Mathlib.Algebra.Order.Star.Real

/-!
# Zero-boundary determinant-one solutions are negative and smooth inside (conditional)

For a bounded open convex `G' ⊆ ℝ^d` and `Z ∈ C(Ḡ')` the convex Aleksandrov solution of
`det D²Z = 1` in `G'` with `Z = 0` on `∂G'`, `Z < 0` in `G'` and `Z ∈ C^∞(G')`.

Reading of the hypotheses (flagged): "convex Aleksandrov solution in `C(Ḡ')`" is
`ConvexOn ℝ (closure G') Z`, `ContinuousOn Z (closure G')` and `IsMongeAmpereMeasure G' Z volume`
(the subdifferential image of every Borel `A ⊆ G'` has volume `|A|`).

The proof follows the source and is conditional on the proved inputs, stated verbatim:
`contactSet_eq_singleton_or_exposedPoints_eq_empty` (Caffarelli's localization,
Figalli, Theorem 4.10), `exists_interior_c2Alpha_bound_of_isMongeAmpereMeasure`
(Caffarelli 1990) and `contDiffOn_infty_of_det_hessianMatrix_eq_one`
(Gilbarg–Trudinger, Lemma 17.16).

* `Z < 0`: `neg_of_isMongeAmpereMeasure` (no input).
* Strict convexity (`strictConvexOn_of_isMongeAmpereMeasure_volume`): otherwise a supporting affine
  `ℓ` at a point of `G'` has a non-singleton contact set `C`; by
  `contactSet_eq_singleton_or_exposedPoints_eq_empty` `C` has no exposed points, so the exposed
  points of the compact convex `C̄` (on which `Z = ℓ`) lie on `∂G'`, where `ℓ = 0`; by Straszewicz
  (`closure_convexHull_exposedPoints`) `ℓ = 0` on `C̄`, contradicting `Z < 0`.
* Normalization: with `B(c, r) ⊆ G'`, `V(y) = r⁻² Z(r y + c)` is a strictly convex zero-boundary
  solution of `det D²V = 1` on `G₀ = (G' - c)/r ⊇ B_1` (`IsMongeAmpereMeasure.comp_affine`,
  `IsMongeAmpereMeasure.dilate`); no John ellipsoid is needed, since the constants of the input
  are not used.
* `exists_interior_c2Alpha_bound_of_isMongeAmpereMeasure` gives `V ∈ C²(G₀)` with `D²V` Hölder on
  every compact subset of `G₀`; the `C²` mass formula gives `det D²V = 1`, hence
  `D²V > 0`, and `contDiffOn_infty_of_det_hessianMatrix_eq_one` gives `V ∈ C^∞(G₀)`, hence
  `Z ∈ C^∞(G')`.
-/

@[expose] public section

open MeasureTheory Set Metric
open scoped NNReal ENNReal ContDiff Pointwise

namespace MongeAmpere

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option linter.unusedVariables false in
/-- Strict convexity of zero-boundary determinant-one Aleksandrov solutions, conditional on the
proved input `contactSet_eq_singleton_or_exposedPoints_eq_empty` (`h410`), stated verbatim with its
binder names.
-/
theorem strictConvexOn_of_isMongeAmpereMeasure_volume
    (h410 : ∀ {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
      (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_convex : Convex ℝ Ω)
      {u : EuclideanSpace ℝ (Fin d) → ℝ} {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ)
      (hu : ConvexOn ℝ Ω u)
      (hMA : ∀ A ⊆ Ω, MeasurableSet A →
        ENNReal.ofReal lam * volume A ≤ volume (subdifferentialImage Ω u A) ∧
          volume (subdifferentialImage Ω u A) ≤ ENNReal.ofReal Λ * volume A)
      {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ Ω) (ℓ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
      (hℓ_le : ∀ y ∈ Ω, ℓ y ≤ u y) (hℓ_eq : ℓ x₀ = u x₀),
      (∃ z, {y | y ∈ Ω ∧ u y = ℓ y} = {z}) ∨
        Set.exposedPoints ℝ {y | y ∈ Ω ∧ u y = ℓ y} = ∅)
    (hd : 1 ≤ d) {G : Set E} (hGo : IsOpen G) (hGb : Bornology.IsBounded G) (hGc : Convex ℝ G)
    {Z : E → ℝ} (hZ : ConvexOn ℝ (closure G) Z) (hZcont : ContinuousOn Z (closure G))
    (hMA : IsMongeAmpereMeasure G Z volume) (hZ0 : ∀ x ∈ frontier G, Z x = 0) :
    StrictConvexOn ℝ G Z := by
  have hneg := neg_of_isMongeAmpereMeasure hd hGo hGb hZ hMA hZ0
  have hZG : ConvexOn ℝ G Z := hZ.subset subset_closure hGc
  refine ⟨hGc, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hm : a • x + b • y ∈ G := hGc hx hy ha.le hb.le hab
  by_contra hlt'
  have hlt := not_lt.1 hlt'
  simp only [smul_eq_mul] at hlt
  obtain ⟨ℓ, hℓle, hℓm⟩ := ConvexOn.exists_affineMap_le_eq hGo hZG (hZcont.mono subset_closure) hm
  have hcomb : ℓ (a • x + b • y) = a * ℓ x + b * ℓ y := by
    rw [Convex.combo_affine_apply hab, smul_eq_mul, smul_eq_mul]
  have h1 := hℓle x hx
  have h2 := hℓle y hy
  have t1 : 0 ≤ a * (Z x - ℓ x) := mul_nonneg ha.le (sub_nonneg.2 h1)
  have t2 : 0 ≤ b * (Z y - ℓ y) := mul_nonneg hb.le (sub_nonneg.2 h2)
  have e1 : a * (Z x - ℓ x) + b * (Z y - ℓ y) = (a * Z x + b * Z y) - ℓ (a • x + b • y) := by
    rw [hcomb]; ring
  have hs : a * (Z x - ℓ x) + b * (Z y - ℓ y) ≤ 0 := by rw [e1, hℓm]; linarith
  have hxC : Z x = ℓ x := by
    have := (mul_eq_zero.1 (show a * (Z x - ℓ x) = 0 by linarith)).resolve_left ha.ne'
    linarith
  have hyC : Z y = ℓ y := by
    have := (mul_eq_zero.1 (show b * (Z y - ℓ y) = 0 by linarith)).resolve_left hb.ne'
    linarith
  have hMA' : ∀ A ⊆ G, MeasurableSet A →
      ENNReal.ofReal 1 * volume A ≤ volume (subdifferentialImage G Z A) ∧
        volume (subdifferentialImage G Z A) ≤ ENNReal.ofReal 1 * volume A := by
    intro A hA hAm
    rw [hMA A hA hAm, ENNReal.ofReal_one, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  rcases h410 hGo hGb hGc one_pos le_rfl hZG hMA' hm ℓ hℓle hℓm with ⟨z, hz⟩ | hexp
  · have hxz : x ∈ {w | w ∈ G ∧ Z w = ℓ w} := ⟨hx, hxC⟩
    have hyz : y ∈ {w | w ∈ G ∧ Z w = ℓ w} := ⟨hy, hyC⟩
    rw [hz, mem_singleton_iff] at hxz hyz
    exact hxy (hxz.trans hyz.symm)
  set C : Set E := {w | w ∈ G ∧ Z w = ℓ w} with hC
  have hCG : C ⊆ G := fun w hw => hw.1
  have hCconv : Convex ℝ C := by
    intro p hp q hq s t hs ht hst
    refine ⟨hGc hp.1 hq.1 hs ht hst, le_antisymm ?_ (hℓle _ (hGc hp.1 hq.1 hs ht hst))⟩
    calc Z (s • p + t • q) ≤ s • Z p + t • Z q := hZG.2 hp.1 hq.1 hs ht hst
      _ = ℓ (s • p + t • q) := by rw [hp.2, hq.2, Convex.combo_affine_apply hst]
  have hKc : IsCompact (closure C) := (hGb.subset hCG).isCompact_closure
  have hKconv : Convex ℝ (closure C) := hCconv.closure
  have hKsub : closure C ⊆ closure G := closure_mono hCG
  have hℓc : Continuous ℓ := ℓ.continuous_of_finiteDimensional
  have hKeq : ∀ w ∈ closure C, Z w = ℓ w := by
    have hclosed : IsClosed (closure G ∩ (fun w => Z w - ℓ w) ⁻¹' {0}) :=
      (hZcont.sub hℓc.continuousOn).preimage_isClosed_of_isClosed isClosed_closure
        isClosed_singleton
    have hsub : closure C ⊆ closure G ∩ (fun w => Z w - ℓ w) ⁻¹' {0} :=
      closure_minimal (fun w hw => ⟨subset_closure hw.1, by simp [hw.2]⟩) hclosed
    intro w hw
    have := (hsub hw).2
    simp only [mem_preimage, mem_singleton_iff, sub_eq_zero] at this
    exact this
  have hexpG : ∀ e ∈ (closure C).exposedPoints ℝ, e ∈ frontier G := by
    intro e he
    have heK : e ∈ closure C := he.1
    rw [hGo.frontier_eq]
    refine ⟨hKsub heK, fun heG => ?_⟩
    have heC : e ∈ C := ⟨heG, hKeq e heK⟩
    have : e ∈ C.exposedPoints ℝ := by
      obtain ⟨-, l, hl⟩ := he
      exact ⟨heC, l, fun w hw => hl w (subset_closure hw)⟩
    rw [hexp] at this
    exact this
  have hℓ0 : ∀ w ∈ closure C, ℓ w = 0 := by
    have hzc : IsClosed {w : E | ℓ w = 0} := isClosed_eq hℓc continuous_const
    have hconv0 : Convex ℝ {w : E | ℓ w = 0} := by
      intro p hp q hq s t hs ht hst
      simp only [mem_ofPred_eq] at hp hq ⊢
      rw [Convex.combo_affine_apply hst, hp, hq]
      simp
    intro w hw
    rw [← closure_convexHull_exposedPoints hKc hKconv] at hw
    refine closure_minimal (convexHull_min (fun e he => ?_) hconv0) hzc hw
    change ℓ e = 0
    rw [← hKeq e he.1, hZ0 e (hexpG e he)]
  exact (hneg _ hm).ne (hℓm.symm.trans (hℓ0 _ (subset_closure ⟨hm, hℓm.symm⟩)))

/-- The constant density `1` is in `C^{0,γ}` with norm `≤ 1`. -/
theorem holderNormLE_zero_one (γ : ℝ≥0) (U : Set E) :
    HolderNormLE 0 γ U (fun _ : E => (1 : ℝ)) 1 := by
  have hc : iteratedFDeriv ℝ 0 (fun _ : E => (1 : ℝ)) =
      fun _ => iteratedFDeriv ℝ 0 (fun _ : E => (1 : ℝ)) 0 := by
    funext x
    ext m
    simp [iteratedFDeriv_zero_apply]
  refine ⟨contDiffOn_const, fun j hj x _ => ?_, ?_⟩
  · obtain rfl : j = 0 := Nat.le_zero.1 hj
    simp [norm_iteratedFDeriv_zero]
  · rw [hc]
    exact (HolderWith.const : HolderWith 1 γ
      fun _ : E => iteratedFDeriv ℝ 0 (fun _ : E => (1 : ℝ)) 0).holderOnWith U

set_option linter.unusedVariables false in
/-- **Interior smoothness of zero-boundary solutions of `det D²Z = 1`**, conditional on the
proved inputs `contactSet_eq_singleton_or_exposedPoints_eq_empty` (`h410`),
`exists_interior_c2Alpha_bound_of_isMongeAmpereMeasure` (`hcaf`) and
`contDiffOn_infty_of_det_hessianMatrix_eq_one` (`h1716`), stated verbatim with their binder names.
For a bounded open convex `G` and `Z` convex and continuous on `Ḡ` whose Monge–Ampère measure in `G`
is Lebesgue measure (`det D²Z = 1` in the Aleksandrov sense) with `Z = 0` on `∂G`: `Z < 0` in `G`
and `Z ∈ C^∞(G)`. -/
theorem neg_and_contDiffOn_infty_of_isMongeAmpereMeasure_volume
    (h410 : ∀ {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
      (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_convex : Convex ℝ Ω)
      {u : EuclideanSpace ℝ (Fin d) → ℝ} {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ)
      (hu : ConvexOn ℝ Ω u)
      (hMA : ∀ A ⊆ Ω, MeasurableSet A →
        ENNReal.ofReal lam * volume A ≤ volume (subdifferentialImage Ω u A) ∧
          volume (subdifferentialImage Ω u A) ≤ ENNReal.ofReal Λ * volume A)
      {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ Ω) (ℓ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
      (hℓ_le : ∀ y ∈ Ω, ℓ y ≤ u y) (hℓ_eq : ℓ x₀ = u x₀),
      (∃ z, {y | y ∈ Ω ∧ u y = ℓ y} = {z}) ∨
        Set.exposedPoints ℝ {y | y ∈ Ω ∧ u y = ℓ y} = ∅)
    (hcaf : ∀ {d : ℕ} {lam Λ D ϱ : ℝ} {γ K : ℝ≥0}
      (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) (hγ : γ ∈ Ioo (0 : ℝ≥0) 1) (hϱ : 0 < ϱ),
      ∃ C : ℝ≥0, ∀ (G : Set (EuclideanSpace ℝ (Fin d))) (V F : EuclideanSpace ℝ (Fin d) → ℝ),
        IsOpen G → Convex ℝ G → Metric.ball 0 1 ⊆ G → G ⊆ Metric.ball 0 D →
        StrictConvexOn ℝ G V → ContinuousOn V (closure G) → (∀ x ∈ frontier G, V x = 0) →
        (∀ x ∈ G, lam ≤ F x ∧ F x ≤ Λ) → HolderNormLE 0 γ G F K →
        IsMongeAmpereMeasure G V (volume.withDensity fun x => ENNReal.ofReal (F x)) →
        ContDiffOn ℝ 2 V G ∧
          (∀ x ∈ G, ϱ < Metric.infDist x (frontier G) → ‖iteratedFDeriv ℝ 2 V x‖ ≤ C) ∧
          HolderOnWith C γ (iteratedFDeriv ℝ 2 V)
            {x | x ∈ G ∧ ϱ < Metric.infDist x (frontier G)})
    (h1716 : ∀ (d : ℕ) (α : ℝ≥0) (hα : α ∈ Ioo (0 : ℝ≥0) 1)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ) (hΩ : IsOpen Ω)
      (hu : ContDiffOn ℝ 2 u Ω) (huα : IsLocallyHolderOn α Ω (iteratedFDeriv ℝ 2 u))
      (hpos : ∀ x ∈ Ω, (hessianMatrix u x).PosDef)
      (hdet : ∀ x ∈ Ω, (hessianMatrix u x).det = 1),
      ContDiffOn ℝ ∞ u Ω)
    (hd : 1 ≤ d) {G : Set E} (hGo : IsOpen G) (hGb : Bornology.IsBounded G) (hGc : Convex ℝ G)
    {Z : E → ℝ} (hZ : ConvexOn ℝ (closure G) Z) (hZcont : ContinuousOn Z (closure G))
    (hMA : IsMongeAmpereMeasure G Z volume) (hZ0 : ∀ x ∈ frontier G, Z x = 0) :
    (∀ x ∈ G, Z x < 0) ∧ ContDiffOn ℝ ∞ Z G := by
  refine ⟨neg_of_isMongeAmpereMeasure hd hGo hGb hZ hMA hZ0, ?_⟩
  rcases G.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · exact contDiffOn_empty
  have hstrict := strictConvexOn_of_isMongeAmpereMeasure_volume h410 hd hGo hGb hGc hZ hZcont hMA hZ0
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hGo c hc
  obtain ⟨R, hR⟩ := hGb.subset_ball c
  -- the normalized domain `G₀ = (G - c)/r` and solution `V(y) = r⁻² Z(r y + c)`
  set G₀ : Set E := (fun y : E => r • y + c) ⁻¹' G with hG₀
  set V : E → ℝ := fun y => r⁻¹ ^ 2 * Z (r • y + c) with hV
  let Th : E ≃ₜ E := (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addRight c)
  have hTh : ⇑Th = fun y : E => r • y + c := rfl
  have hTc : Continuous fun y : E => r • y + c := by fun_prop
  have hTcomb : ∀ (p q : E) (a b : ℝ), a + b = 1 →
      r • (a • p + b • q) + c = a • (r • p + c) + b • (r • q + c) := by
    intro p q a b hab
    obtain rfl : b = 1 - a := by linarith
    module
  have hG₀o : IsOpen G₀ := hGo.preimage hTc
  have hG₀c : Convex ℝ G₀ := fun p hp q hq a b ha hb hab => by
    change r • (a • p + b • q) + c ∈ G
    rw [hTcomb p q a b hab]
    exact hGc hp hq ha hb hab
  have hB1 : ball (0 : E) 1 ⊆ G₀ := fun y hy => hball (by
    rw [mem_ball_zero_iff] at hy
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr hy)
  have hBD : G₀ ⊆ ball 0 (R / r) := fun y hy => by
    have := hR hy
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr] at this
    rw [mem_ball_zero_iff, lt_div_iff₀ hr, mul_comm]
    exact this
  have hcl : closure G₀ = (fun y : E => r • y + c) ⁻¹' closure G := by
    have := Th.preimage_closure G
    rw [hTh] at this
    exact this.symm
  have hfr : frontier G₀ = (fun y : E => r • y + c) ⁻¹' frontier G := by
    have := Th.preimage_frontier G
    rw [hTh] at this
    exact this.symm
  have hVstrict : StrictConvexOn ℝ G₀ V := by
    refine ⟨hG₀c, fun p hp q hq hpq a b ha hb hab => ?_⟩
    have hne : r • p + c ≠ r • q + c := fun h =>
      hpq (smul_right_injective E hr.ne' (add_right_cancel h))
    have h := hstrict.2 hp hq hne ha hb hab
    simp only [smul_eq_mul] at h ⊢
    rw [hV]
    dsimp only
    rw [hTcomb p q a b hab]
    have hr2 : 0 < r⁻¹ ^ 2 := by positivity
    calc r⁻¹ ^ 2 * Z (a • (r • p + c) + b • (r • q + c))
        < r⁻¹ ^ 2 * (a * Z (r • p + c) + b * Z (r • q + c)) := mul_lt_mul_of_pos_left h hr2
      _ = a * (r⁻¹ ^ 2 * Z (r • p + c)) + b * (r⁻¹ ^ 2 * Z (r • q + c)) := by ring
  have hVcont : ContinuousOn V (closure G₀) := by
    rw [hcl]
    exact continuousOn_const.mul (hZcont.comp hTc.continuousOn fun y hy => hy)
  have hV0 : ∀ y ∈ frontier G₀, V y = 0 := by
    rw [hfr]
    intro y hy
    change r⁻¹ ^ 2 * Z (r • y + c) = 0
    rw [hZ0 _ hy, mul_zero]
  have hVMA : IsMongeAmpereMeasure G₀ V volume := by
    have h1 := (hMA.comp_affine (ContinuousLinearEquiv.refl ℝ E) (-c)).dilate (inv_pos.2 hr)
    convert h1 using 1
    · ext y
      rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hr.ne'), inv_inv, mem_image]
      constructor
      · intro h
        exact ⟨_, h, by simp⟩
      · rintro ⟨x, hx, hxe⟩
        have : x = r • y + c := by
          rw [← hxe]
          simp
        change r • y + c ∈ G
        rw [← this]
        exact hx
    · funext y
      simp [hV]
    · have hdet : ∀ L : E →ₗ[ℝ] E, L = LinearMap.id → LinearMap.det L = 1 := by
        rintro L rfl
        exact LinearMap.det_id
      rw [hdet _ (by ext; simp), abs_one, inv_one, ENNReal.ofReal_one, one_smul]
      simp only [ContinuousLinearEquiv.coe_refl', id_eq]
      rw [map_add_right_eq_self, Measure.map_addHaar_smul volume (inv_ne_zero hr.ne'),
        smul_smul, ← ENNReal.ofReal_mul (by positivity), finrank_euclideanSpace_fin,
        abs_of_pos (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one,
        one_smul]
  have hden : (volume.withDensity fun _ : E => ENNReal.ofReal 1) = volume := by
    rw [ENNReal.ofReal_one, withDensity_const, one_smul]
  have hVMA1 : IsMongeAmpereMeasure G₀ V (volume.withDensity fun _ => ENNReal.ofReal 1) := by
    rw [hden]
    exact hVMA
  have hγ : (1 / 2 : ℝ≥0) ∈ Ioo (0 : ℝ≥0) 1 :=
    ⟨by positivity, NNReal.half_lt_self one_ne_zero⟩
  have hcafG : ∀ {ϱ : ℝ}, 0 < ϱ → ∃ C : ℝ≥0, ContDiffOn ℝ 2 V G₀ ∧
      HolderOnWith C (1 / 2) (iteratedFDeriv ℝ 2 V)
        {x | x ∈ G₀ ∧ ϱ < Metric.infDist x (frontier G₀)} := by
    intro ϱ hϱ
    obtain ⟨C, hC⟩ := hcaf (d := d) (D := R / r) (K := 1) one_pos le_rfl hγ hϱ
    have := hC G₀ V (fun _ => 1) hG₀o hG₀c hB1 hBD hVstrict hVcont hV0
      (fun _ _ => ⟨le_rfl, le_rfl⟩) (holderNormLE_zero_one _ _) hVMA1
    exact ⟨C, this.1, this.2.2⟩
  have hV2 : ContDiffOn ℝ 2 V G₀ := (hcafG one_pos).choose_spec.1
  have := nontrivial_euclideanSpace hd
  have hfrne : (frontier G₀).Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    obtain ⟨a, -, hp⟩ := exists_pos_add_smul_mem_frontier hGo hGb hc hv
    refine ⟨r⁻¹ • (c + a • v - c), ?_⟩
    rw [hfr]
    change r • (r⁻¹ • (c + a • v - c)) + c ∈ frontier G
    rw [smul_inv_smul₀ hr.ne', sub_add_cancel]
    exact hp
  have hVhol : IsLocallyHolderOn (1 / 2) G₀ (iteratedFDeriv ℝ 2 V) := by
    intro K hKG hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, fun x hx => by simp at hx⟩
    obtain ⟨x₀, hx₀K, hmin⟩ :=
      hK.exists_isMinOn hKne (continuous_infDist_pt (frontier G₀)).continuousOn
    have hpos : 0 < infDist x₀ (frontier G₀) := by
      refine (isClosed_frontier.notMem_iff_infDist_pos hfrne).1 fun h => ?_
      rw [hG₀o.frontier_eq] at h
      exact h.2 (hKG hx₀K)
    obtain ⟨C, -, hC⟩ := hcafG (half_pos hpos)
    exact ⟨C, hC.mono fun x hx =>
      ⟨hKG hx, lt_of_lt_of_le (half_lt_self hpos) (isMinOn_iff.1 hmin x hx)⟩⟩
  have hVconv : ConvexOn ℝ G₀ V := hVstrict.convexOn
  have hdetV : ∀ x ∈ G₀, (hessianMatrix V x).det = 1 :=
    (isMongeAmpereMeasure_withDensity_iff hG₀o hG₀c hVconv hV2 continuousOn_const
      fun _ _ => zero_le_one).1 hVMA1
  have hposV : ∀ x ∈ G₀, (hessianMatrix V x).PosDef := by
    intro x hx
    have hpsd : (hessianMatrix V x).PosSemidef := by
      rw [← toMatrix_hessianCLM hG₀o hV2 hx]
      exact (LinearMap.posSemidef_toMatrix_iff _).2 (isPositive_hessianCLM hG₀o hVconv hV2 hx)
    exact hpsd.posDef_iff_det_ne_zero.2 (by rw [hdetV x hx]; exact one_ne_zero)
  have hVsmooth : ContDiffOn ℝ ∞ V G₀ := h1716 d (1 / 2) hγ G₀ V hG₀o hV2 hVhol hposV hdetV
  have hZeq : Z = fun x => r ^ 2 * V (r⁻¹ • (x - c)) := by
    funext x
    change Z x = r ^ 2 * (r⁻¹ ^ 2 * Z (r • (r⁻¹ • (x - c)) + c))
    rw [smul_inv_smul₀ hr.ne', sub_add_cancel, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hr.ne', one_pow, one_mul]
  rw [hZeq]
  refine contDiffOn_const.mul (hVsmooth.comp ?_ fun x hx => ?_)
  · exact (by fun_prop : ContDiff ℝ ∞ fun x : E => r⁻¹ • (x - c)).contDiffOn
  · change r • (r⁻¹ • (x - c)) + c ∈ G
    rwa [smul_inv_smul₀ hr.ne', sub_add_cancel]

set_option linter.unusedVariables false in
/-- `det D²Z = 1` pointwise in `G` for the solution of
`neg_and_contDiffOn_infty_of_isMongeAmpereMeasure_volume`, by the
`C²` mass formula (`AlexandrovMeasure/MeasureOfContDiff.lean`); conditional on the same verbatim
proved inputs. -/
theorem det_hessianMatrix_eq_one_of_isMongeAmpereMeasure_volume
    (h410 : ∀ {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
      (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_convex : Convex ℝ Ω)
      {u : EuclideanSpace ℝ (Fin d) → ℝ} {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ)
      (hu : ConvexOn ℝ Ω u)
      (hMA : ∀ A ⊆ Ω, MeasurableSet A →
        ENNReal.ofReal lam * volume A ≤ volume (subdifferentialImage Ω u A) ∧
          volume (subdifferentialImage Ω u A) ≤ ENNReal.ofReal Λ * volume A)
      {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ Ω) (ℓ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
      (hℓ_le : ∀ y ∈ Ω, ℓ y ≤ u y) (hℓ_eq : ℓ x₀ = u x₀),
      (∃ z, {y | y ∈ Ω ∧ u y = ℓ y} = {z}) ∨
        Set.exposedPoints ℝ {y | y ∈ Ω ∧ u y = ℓ y} = ∅)
    (hcaf : ∀ {d : ℕ} {lam Λ D ϱ : ℝ} {γ K : ℝ≥0}
      (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) (hγ : γ ∈ Ioo (0 : ℝ≥0) 1) (hϱ : 0 < ϱ),
      ∃ C : ℝ≥0, ∀ (G : Set (EuclideanSpace ℝ (Fin d))) (V F : EuclideanSpace ℝ (Fin d) → ℝ),
        IsOpen G → Convex ℝ G → Metric.ball 0 1 ⊆ G → G ⊆ Metric.ball 0 D →
        StrictConvexOn ℝ G V → ContinuousOn V (closure G) → (∀ x ∈ frontier G, V x = 0) →
        (∀ x ∈ G, lam ≤ F x ∧ F x ≤ Λ) → HolderNormLE 0 γ G F K →
        IsMongeAmpereMeasure G V (volume.withDensity fun x => ENNReal.ofReal (F x)) →
        ContDiffOn ℝ 2 V G ∧
          (∀ x ∈ G, ϱ < Metric.infDist x (frontier G) → ‖iteratedFDeriv ℝ 2 V x‖ ≤ C) ∧
          HolderOnWith C γ (iteratedFDeriv ℝ 2 V)
            {x | x ∈ G ∧ ϱ < Metric.infDist x (frontier G)})
    (h1716 : ∀ (d : ℕ) (α : ℝ≥0) (hα : α ∈ Ioo (0 : ℝ≥0) 1)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ) (hΩ : IsOpen Ω)
      (hu : ContDiffOn ℝ 2 u Ω) (huα : IsLocallyHolderOn α Ω (iteratedFDeriv ℝ 2 u))
      (hpos : ∀ x ∈ Ω, (hessianMatrix u x).PosDef)
      (hdet : ∀ x ∈ Ω, (hessianMatrix u x).det = 1),
      ContDiffOn ℝ ∞ u Ω)
    (hd : 1 ≤ d) {G : Set E} (hGo : IsOpen G) (hGb : Bornology.IsBounded G) (hGc : Convex ℝ G)
    {Z : E → ℝ} (hZ : ConvexOn ℝ (closure G) Z) (hZcont : ContinuousOn Z (closure G))
    (hMA : IsMongeAmpereMeasure G Z volume) (hZ0 : ∀ x ∈ frontier G, Z x = 0) :
    ∀ x ∈ G, (hessianMatrix Z x).det = 1 := by
  have hsm := (neg_and_contDiffOn_infty_of_isMongeAmpereMeasure_volume h410 hcaf h1716 hd hGo hGb hGc hZ hZcont hMA hZ0).2
  have h2 : ContDiffOn ℝ 2 Z G := by simpa using contDiffOn_infty.1 hsm 2
  have hden : (volume.withDensity fun _ : E => ENNReal.ofReal 1) = volume := by
    rw [ENNReal.ofReal_one, withDensity_const, one_smul]
  exact (isMongeAmpereMeasure_withDensity_iff (f := fun _ => (1 : ℝ)) hGo hGc
    (hZ.subset subset_closure hGc) h2 continuousOn_const fun _ _ => zero_le_one).1
    (by rw [hden]; exact hMA)

end MongeAmpere

end
