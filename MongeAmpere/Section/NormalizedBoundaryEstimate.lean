/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Section.JohnMapCovariance
public import MongeAmpere.Compat.Measure
public import MongeAmpere.Statements.InteriorC1Alpha.ExistsVolumeSubgradientImageBoundsOfCentroidMass
public import MongeAmpere.C1Alpha.CentroidContraction

/-!
# The boundary estimate on a normalized section

The part of the section normalization not covered by `Section/JohnNormalization.lean` and
`Section/JohnMapCovariance.lean`. Let `S = S_t(V, x)` be a section of a convex `C²` function with
`λ ≤ det D²V ≤ Λ` on an open convex `G`, with `S̄ ⊆ G`, and let `(c, A)` be a John normalization of
`S` (`IsJohnNormalization`), `Φ = johnMap c A`, `U = Φ⁻¹(S)` and `Ŵ = normalizedFn V x t c A`. With
`κ = t^{-d} (det A)²`:

* `mass_normalizedFn_bounds`: for Borel `K ⊆ U`, `κλ|K| ≤ |∂Ŵ(K)| ≤ κΛ|K|` (the C² mass
  formula `volume_subdifferentialImage` and `det D²Ŵ = κ det D²V ∘ Φ`);
* `exists_normalized_boundary_estimate`: the hypotheses of the library's
  `exists_volume_subgradientImage_bounds_of_centroid_mass` hold for `Ŵ` on `U` with `M = 1`,
  `D₀ = 2d`, `a = 1/2` and `δ = 2^{-d} λ/Λ`, so `c ≤ |∂Ŵ(U)| ≤ C` and `|Ŵ| ≤ C dist(·, ∂U)^{1/d}` on
  `U`, with `c, C` depending only on `d, λ, Λ`;
* `measureReal_image_johnMap`, `volume_section_eq`: `|S| = det A · |U|`.

No input is a premise here.
-/

public section

open Set Metric MeasureTheory
open scoped ENNReal

namespace MongeAmpere.NormalizedDomain

open MongeAmpere.SectionGeometry MongeAmpere.Compat

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

set_option hygiene false in
local notation "toE" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)

/-- The image of the normalized section under the John map is the section. -/
theorem johnMap_image_preimage (c : E) {A : Mat} (hA : A.det ≠ 0) (S : Set E) :
    johnMap c A '' (johnMap c A ⁻¹' S) = S :=
  image_preimage_eq S fun y => ⟨johnCenter c A y, johnMap_johnCenter c hA y⟩

/-- The volume of the affine image under a positive definite matrix is its determinant times the
volume of the original set. -/
theorem measureReal_image_johnMap (c : E) {A : Mat} (hA : A.PosDef) {U : Set E}
    (hU : MeasurableSet U) : volume.real (johnMap c A '' U) = A.det * volume.real U := by
  have hdet : (toE A).det = A.det := by
    change LinearMap.det (toE A : E →ₗ[ℝ] E) = A.det
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.det_toLin]
  have hfd (z : E) : HasFDerivAt (johnMap c A) (toE A) z := by
    have h : ⇑(johnMap c A) = fun w => c + toE A w := funext (johnMap_apply c A)
    rw [h]
    exact (toE A).hasFDerivAt.const_add c
  have hchange := lintegral_abs_det_fderiv_eq_addHaar_image volume hU
    (fun z _ => (hfd z).hasFDerivWithinAt) (johnMap_injective c hA.det_pos.ne').injOn
  rw [measureReal_def, ← hchange, lintegral_const, Measure.restrict_apply_univ,
    hdet, abs_of_pos hA.det_pos, ENNReal.toReal_mul, ENNReal.toReal_ofReal hA.det_pos.le,
    measureReal_def]

/-- `|S| = det A · |Φ⁻¹(S)|` for a John normalization of a measurable `S`. -/
theorem volume_eq_det_mul {S : Set E} {c : E} {A : Mat} (hJ : IsJohnNormalization S c A)
    (hS : MeasurableSet S) :
    volume.real S = A.det * volume.real (johnMap c A ⁻¹' S) := by
  conv_lhs => rw [← johnMap_image_preimage c hJ.det_ne_zero S]
  exact measureReal_image_johnMap c hJ.1 (hS.preimage (continuous_johnMap c A).measurable)

section Mass

variable {G : Set E} {V : E → ℝ} {x : E} {t lam Λ : ℝ} {c : E} {A : Mat}

/-- The normalized function is convex on the normalized section. -/
theorem convexOn_normalizedFn_section (hV : ConvexOn ℝ G V) (ht : 0 < t) :
    ConvexOn ℝ (johnMap c A ⁻¹' mongeAmpereSection G V x t) (normalizedFn V x t c A) :=
  (convexOn_normalizedFn hV x ht c A).subset
    (preimage_mono (mongeAmpereSection_subset G V x t)) (convex_preimage_section hV x t c A)

/-- The normalized function is `C²` on the normalized section. -/
theorem contDiffOn_normalizedFn_section (hV2 : ContDiffOn ℝ 2 V G) :
    ContDiffOn ℝ 2 (normalizedFn V x t c A) (johnMap c A ⁻¹' mongeAmpereSection G V x t) :=
  (contDiffOn_normalizedFn hV2 x t c A).mono (preimage_mono (mongeAmpereSection_subset G V x t))

/-- **Mass of the normalized function**: for Borel `K ⊆ U = Φ⁻¹(S_t(V, x))`,
`κλ|K| ≤ |∂Ŵ(K)| ≤ κΛ|K|` with `κ = t^{-d} (det A)²`. -/
theorem mass_normalizedFn_bounds (hGo : IsOpen G) (hV : ConvexOn ℝ G V)
    (hV2 : ContDiffOn ℝ 2 V G)
    (hdet : ∀ y ∈ G, lam ≤ (hessianMatrix V y).det ∧ (hessianMatrix V y).det ≤ Λ)
    (ht : 0 < t) (hJ : IsJohnNormalization (mongeAmpereSection G V x t) c A) {K : Set E}
    (hKU : K ⊆ johnMap c A ⁻¹' mongeAmpereSection G V x t) (hK : MeasurableSet K) :
    ENNReal.ofReal (t⁻¹ ^ d * A.det ^ 2 * lam) * volume K ≤
        volume (MongeAmpere.subgradientImage (johnMap c A ⁻¹' mongeAmpereSection G V x t)
          (normalizedFn V x t c A) K) ∧
      volume (MongeAmpere.subgradientImage (johnMap c A ⁻¹' mongeAmpereSection G V x t)
          (normalizedFn V x t c A) K) ≤ ENNReal.ofReal (t⁻¹ ^ d * A.det ^ 2 * Λ) * volume K := by
  set U := johnMap c A ⁻¹' mongeAmpereSection G V x t
  have hUo : IsOpen U := isOpen_preimage_section hGo hV2.continuousOn x t c A
  have hUc : Convex ℝ U := convex_preimage_section hV x t c A
  rw [← subdifferentialImage_eq_subgradientImage _ hKU,
    volume_subdifferentialImage hUo hUc (convexOn_normalizedFn_section hV ht)
      (contDiffOn_normalizedFn_section hV2) hKU hK]
  have hκ : 0 ≤ t⁻¹ ^ d * A.det ^ 2 := by positivity
  have hval : ∀ z ∈ K, (hessianMatrix (normalizedFn V x t c A) z).det =
      t⁻¹ ^ d * A.det ^ 2 * (hessianMatrix V (johnMap c A z)).det := fun z hz =>
    det_hessianMatrix_normalizedFn hGo hV2 x t c hJ.isSymm hJ.det_ne_zero (hKU hz).1
  constructor
  · rw [← setLIntegral_const]
    refine setLIntegral_mono' hK fun z hz => ENNReal.ofReal_le_ofReal ?_
    rw [hval z hz]
    exact mul_le_mul_of_nonneg_left (hdet _ (hKU hz).1).1 hκ
  · rw [← setLIntegral_const]
    refine setLIntegral_mono' hK fun z hz => ENNReal.ofReal_le_ofReal ?_
    rw [hval z hz]
    exact mul_le_mul_of_nonneg_left (hdet _ (hKU hz).1).2 hκ

end Mass

/-- The constant `δ = 2^{-d} λ/Λ` of the centroid hypothesis lies in `(0, 1)`. -/
theorem centroidConst_mem (hd : 0 < d) {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    0 < (1 / 2 : ℝ) ^ d * (lam / Λ) ∧ (1 / 2 : ℝ) ^ d * (lam / Λ) < 1 := by
  have hΛ : 0 < Λ := hlam.trans_le hlamΛ
  refine ⟨by positivity, ?_⟩
  calc (1 / 2 : ℝ) ^ d * (lam / Λ) ≤ (1 / 2 : ℝ) ^ d * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one hΛ).2 hlamΛ) (by positivity)
    _ < 1 := by rw [mul_one]; exact pow_lt_one₀ (by norm_num) (by norm_num) hd.ne'

/-- **N1: the boundary estimate on a normalized section.** There are `c, C > 0` depending only
on `d, λ, Λ` such that, for a compactly contained section `S = S_t(V, x)` of a convex `C²`
function with `λ ≤ det D²V ≤ Λ` on an open convex `G` and a John normalization `(c₀, A)` of `S`,
the normalized function `Ŵ` on `U = Φ⁻¹(S)` has `c ≤ |∂Ŵ(U)| ≤ C` and
`|Ŵ z| ≤ C dist(z, ∂U)^{1/d}` on `U` (library
`exists_volume_subgradientImage_bounds_of_centroid_mass` with `M = 1`). -/
theorem exists_normalized_boundary_estimate (hd : 0 < d) {lam Λ : ℝ} (hlam : 0 < lam)
    (hlamΛ : lam ≤ Λ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (G : Set E) (V : E → ℝ) (x : E) (t : ℝ) (c₀ : E) (A : Mat),
        IsOpen G → Convex ℝ G → ConvexOn ℝ G V → ContDiffOn ℝ 2 V G →
        (∀ y ∈ G, lam ≤ (hessianMatrix V y).det ∧ (hessianMatrix V y).det ≤ Λ) →
        x ∈ G → 0 < t → closure (mongeAmpereSection G V x t) ⊆ G →
        IsJohnNormalization (mongeAmpereSection G V x t) c₀ A →
        ENNReal.ofReal c ≤
            volume (MongeAmpere.subgradientImage (johnMap c₀ A ⁻¹' mongeAmpereSection G V x t)
              (normalizedFn V x t c₀ A) (johnMap c₀ A ⁻¹' mongeAmpereSection G V x t)) ∧
          volume (MongeAmpere.subgradientImage (johnMap c₀ A ⁻¹' mongeAmpereSection G V x t)
              (normalizedFn V x t c₀ A) (johnMap c₀ A ⁻¹' mongeAmpereSection G V x t)) ≤
            ENNReal.ofReal C ∧
          ∀ z ∈ johnMap c₀ A ⁻¹' mongeAmpereSection G V x t,
            |normalizedFn V x t c₀ A z| ≤
              C * infDist z (frontier (johnMap c₀ A ⁻¹' mongeAmpereSection G V x t)) ^
                (1 / (d : ℝ)) := by
  have : NeZero d := ⟨hd.ne'⟩
  have hΛ : 0 < Λ := hlam.trans_le hlamΛ
  obtain ⟨hδ₀, hδ₁⟩ := centroidConst_mem hd hlam hlamΛ
  obtain ⟨c, C, hc, hC, hbe⟩ := MongeAmpere.exists_volume_subgradientImage_bounds_of_centroid_mass
      (n := d) (D₀ := 2 * d)
    (a := 1 / 2) (δ := (1 / 2 : ℝ) ^ d * (lam / Λ)) (by norm_num) (by norm_num) hδ₀ hδ₁
  refine ⟨c, C, hc, hC, fun G V x t c₀ A hGo hGc hV hV2 hdet hx ht hcl hJ => ?_⟩
  set S := mongeAmpereSection G V x t
  set U := johnMap c₀ A ⁻¹' S
  set W := normalizedFn V x t c₀ A
  have hA := hJ.det_ne_zero
  have hVc : ContinuousOn V G := hV2.continuousOn
  have hVx : DifferentiableAt ℝ V x :=
    (hV2.differentiableOn (by norm_num)).differentiableAt (hGo.mem_nhds hx)
  have hUo : IsOpen U := isOpen_preimage_section hGo hVc x t c₀ A
  have hUc : Convex ℝ U := convex_preimage_section hV x t c₀ A
  have hclU : closure U ⊆ johnMap c₀ A ⁻¹' G := closure_preimage_section_subset hcl c₀ hA
  have hcen : johnCenter c₀ A x ∈ U := johnCenter_mem_preimage_section hx ht c₀ hA
  have hUb : Bornology.IsBounded U := isBounded_ball.subset hJ.2.2
  have hK := MongeAmpere.centroidHalf_subset hUo hUc ⟨_, hcen⟩ hUb.isCompact_closure
  have hKm : MeasurableSet (MongeAmpere.centroidContraction U (1 / 2)) :=
    (MongeAmpere.centroidHalf_isOpen hUo).measurableSet
  have hmassU := mass_normalizedFn_bounds hGo hV hV2 hdet ht hJ subset_rfl hUo.measurableSet
  have hmassK := mass_normalizedFn_bounds hGo hV hV2 hdet ht hJ hK hKm
  have hcentroid : ENNReal.ofReal ((1 / 2 : ℝ) ^ d * (lam / Λ)) *
      volume (MongeAmpere.subgradientImage U W U) ≤
      volume (MongeAmpere.subgradientImage U W
        (MongeAmpere.centroidContraction U (1 / 2))) := by
    refine le_trans ?_ hmassK.1
    rw [MongeAmpere.volume_centroidHalf]
    calc ENNReal.ofReal ((1 / 2 : ℝ) ^ d * (lam / Λ)) *
          volume (MongeAmpere.subgradientImage U W U)
        ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ d * (lam / Λ)) *
          (ENNReal.ofReal (t⁻¹ ^ d * A.det ^ 2 * Λ) * volume U) := by gcongr; exact hmassU.2
      _ = ENNReal.ofReal (t⁻¹ ^ d * A.det ^ 2 * lam) *
          (ENNReal.ofReal ((1 / 2 : ℝ) ^ d) * volume U) := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hδ₀.le,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        field_simp
  have hmain := hbe U W 1 hUo hUc ((convexOn_normalizedFn hV x ht c₀ A).subset hclU hUc.closure)
    ((continuousOn_normalizedFn hVc x t c₀ A).mono hclU) ⟨0, hJ.2.1⟩
    (fun a ha b hb => by
      have h1 := mem_ball_zero_iff.1 (hJ.2.2 ha)
      have h2 := mem_ball_zero_iff.1 (hJ.2.2 hb)
      rw [dist_eq_norm]
      linarith [norm_sub_le a b])
    (fun z hz => normalizedFn_eq_zero_of_mem_frontier hGo hVc hcl hA hz) one_pos
    ⟨⟨johnCenter c₀ A x, subset_closure hcen, normalizedFn_johnCenter V x ht c₀ hA⟩,
      by rintro _ ⟨z, hz, rfl⟩; exact neg_one_le_normalizedFn hV hx hVx ht (hclU hz)⟩ hcentroid
  simp only [one_pow, mul_one] at hmain
  exact hmain

end MongeAmpere.NormalizedDomain

end
