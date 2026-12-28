/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Compat.Section
public import MongeAmpere.Convex.JohnEllipsoid.ExistsJohnEllipsoid

/-!
# Section normalization by John's ellipsoid

The first part of the section normalization; no premises. For a section
`S = S_t(u, x) = mongeAmpereSection Ω u x t` of a convex function on an open set `Ω`:

* `isOpen_mongeAmpereSection`, `convex_mongeAmpereSection`: `S` is open and convex;
* `exists_isJohnNormalization_section`: a John map `Φ z = c + A z` (`A` positive definite) with
  `B₁ ⊆ Φ⁻¹(S) ⊆ B_d` (`IsJohnNormalization`), from the project's John theorem
  `exists_john_ellipsoid` (which gives a symmetric `A`, used by the covariance module);
* the normalized function `Ŵ = t⁻¹ (u - ℓ_{x,t}) ∘ Φ` (`normalizedFn`), with
  `ℓ_{x,t}(y) = u x + Du(x)(y - x) + t` (bridge B7 `sectionAffine`): `Ŵ < 0` exactly on
  `Φ⁻¹(S)` (`mem_preimage_section_iff`), `Ŵ ≥ -1` with `Ŵ = -1` at `Φ⁻¹(x)`, `Ŵ` convex and
  continuous, and `Ŵ = 0` on `∂Φ⁻¹(S)` when `S̄ ⊆ Ω`;
* sections correspond: `S_s(Ŵ, z)` in `Φ⁻¹(D)` is `Φ⁻¹(S_{ts}(u, Φ z))` in `D`
  (`mongeAmpereSection_normalizedFn`), from the two elementary rules
  `mongeAmpereSection_mul_sub_affine` (sections are unchanged by subtracting an affine function and
  rescale under multiplication by `k > 0`) and `mongeAmpereSection_comp_johnMap`.

The `MongeAmpere` library's `exists_normalization_of_isOpen` gives the same sandwich
with a non-symmetric linear part; the project's symmetric version is used instead so that the
covariance formulas of `Basic/AffineNormalization.lean` apply verbatim.
-/

public section

open Set Metric
open scoped InnerProductSpace

namespace MongeAmpere.SectionGeometry

open MongeAmpere.Compat

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

set_option hygiene false in
local notation "toE" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)

/-! ### Elementary facts on sections -/

/-- Sections of a function that is continuous on an open set are open. -/
theorem isOpen_mongeAmpereSection {Ω : Set E} {u : E → ℝ} (hΩ : IsOpen Ω)
    (hu : ContinuousOn u Ω) (x : E) (t : ℝ) : IsOpen (mongeAmpereSection Ω u x t) := by
  have hc : ContinuousOn (fun y => u y - (u x + fderiv ℝ u x (y - x) + t)) Ω :=
    hu.sub (Continuous.continuousOn (by fun_prop))
  convert hc.isOpen_inter_preimage hΩ isOpen_Iio (t := Iio (0 : ℝ)) using 1
  ext y
  simp only [mongeAmpereSection, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iio, sub_neg]

/-- The affine function `y ↦ u x + Du(x)(y - x) + t` is concave (it is affine). -/
theorem concaveOn_sectionAffine {Ω : Set E} (hΩ : Convex ℝ Ω) (u : E → ℝ) (x : E) (t : ℝ) :
    ConcaveOn ℝ Ω fun y => u x + fderiv ℝ u x (y - x) + t := by
  refine ⟨hΩ, fun y _ z _ a b _ _ hab => le_of_eq ?_⟩
  simp only [smul_eq_mul, map_sub, map_add, map_smul]
  linear_combination (u x - fderiv ℝ u x x + t) * hab

/-- `y ↦ u y - (u x + Du(x)(y - x) + t)` is convex on `Ω` for `u` convex on `Ω`. -/
theorem convexOn_sub_sectionAffine {Ω : Set E} {u : E → ℝ} (hu : ConvexOn ℝ Ω u) (x : E)
    (t : ℝ) : ConvexOn ℝ Ω fun y => u y - (u x + fderiv ℝ u x (y - x) + t) :=
  hu.sub (concaveOn_sectionAffine hu.1 u x t)

/-- Sections of a convex function are convex. -/
theorem convex_mongeAmpereSection {Ω : Set E} {u : E → ℝ} (hu : ConvexOn ℝ Ω u) (x : E)
    (t : ℝ) : Convex ℝ (mongeAmpereSection Ω u x t) := by
  convert (convexOn_sub_sectionAffine hu x t).convex_lt 0 using 1
  ext y
  simp only [mongeAmpereSection, mem_ofPred_eq, sub_neg]

/-- Restricting the domain of a section. -/
theorem mongeAmpereSection_eq_inter {D D' : Set E} (hDD' : D ⊆ D') (u : E → ℝ) (y : E)
    (s : ℝ) : mongeAmpereSection D u y s = D ∩ mongeAmpereSection D' u y s := by
  ext z
  simp only [mongeAmpereSection, mem_ofPred_eq, mem_inter_iff]
  exact ⟨fun h => ⟨h.1, hDD' h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-- A section of `u` in `D'` that lies in `D ⊆ D'` is also the section of `u` in `D`. -/
theorem mongeAmpereSection_eq_of_subset {D D' : Set E} (hDD' : D ⊆ D') {u : E → ℝ} {y : E}
    {s : ℝ} (h : mongeAmpereSection D' u y s ⊆ D) :
    mongeAmpereSection D u y s = mongeAmpereSection D' u y s := by
  rw [mongeAmpereSection_eq_inter hDD', inter_eq_right.2 h]

/-- **Subtracting an affine function and multiplying by `k > 0`**: for `f` differentiable at `y`,
`g w = k (f w - (β + L (w - x₀)))` has `S_s(g, y) = S_{s/k}(f, y)`, in any domain. -/
theorem mongeAmpereSection_mul_sub_affine (D : Set E) {f : E → ℝ} {y : E}
    (hf : DifferentiableAt ℝ f y) {k : ℝ} (hk : 0 < k) (β : ℝ) (L : E →L[ℝ] ℝ) (x₀ : E)
    (s : ℝ) :
    mongeAmpereSection D (fun w => k * (f w - (β + L (w - x₀)))) y s =
      mongeAmpereSection D f y (s / k) := by
  have hℓ : HasFDerivAt (fun w => β + L (w - x₀)) L y := by
    have h : (fun w => β + L (w - x₀)) = fun w => L w + (β - L x₀) := by
      funext w; rw [map_sub]; ring
    rw [h]
    exact L.hasFDerivAt.add_const _
  have hg : fderiv ℝ (fun w => k * (f w - (β + L (w - x₀)))) y = k • (fderiv ℝ f y - L) :=
    ((hf.hasFDerivAt.sub hℓ).const_mul k).fderiv
  ext w
  simp only [mongeAmpereSection, mem_ofPred_eq, hg, smul_apply, sub_apply, smul_eq_mul]
  refine and_congr_right fun _ => ?_
  have hL : L (w - x₀) = L (y - x₀) + L (w - y) := by
    rw [← map_add]; congr 1; abel
  have key : k * (f y - (β + L (y - x₀))) + k * (fderiv ℝ f y (w - y) - L (w - y)) + s -
      k * (f w - (β + L (w - x₀))) = k * (f y + fderiv ℝ f y (w - y) + s / k - f w) := by
    rw [hL]; field_simp; ring
  rw [← sub_pos, key, mul_pos_iff_of_pos_left hk, sub_pos]

/-! ### The John map -/

/-- The John map `Φ z = c + A z` as an affine map. -/
@[expose] noncomputable def johnMap (c : E) (A : Mat) : E →ᵃ[ℝ] E :=
  ((toE A : E →L[ℝ] E) : E →ₗ[ℝ] E).toAffineMap + AffineMap.const ℝ E c

@[simp] theorem johnMap_apply (c : E) (A : Mat) (z : E) : johnMap c A z = c + toE A z := by
  simp [johnMap, add_comm]

theorem johnMap_sub (c : E) (A : Mat) (z w : E) :
    johnMap c A w - johnMap c A z = toE A (w - z) := by
  simp [map_sub]

theorem continuous_johnMap (c : E) (A : Mat) : Continuous (johnMap c A) := by
  have h : ⇑(johnMap c A) = fun z => c + toE A z := funext (johnMap_apply c A)
  rw [h]
  fun_prop

theorem hasFDerivAt_johnMap (c : E) (A : Mat) (z : E) :
    HasFDerivAt (johnMap c A) (toE A : E →L[ℝ] E) z := by
  have h : ⇑(johnMap c A) = fun z => c + toE A z := funext (johnMap_apply c A)
  rw [h]
  exact (toE A).hasFDerivAt.const_add c

theorem contDiff_johnMap (c : E) (A : Mat) {n : WithTop ℕ∞} : ContDiff ℝ n (johnMap c A) := by
  have h : ⇑(johnMap c A) = fun z => c + toE A z := funext (johnMap_apply c A)
  rw [h]
  exact contDiff_const.add (toE A).contDiff

/-- For `det A ≠ 0`, the John map is the homeomorphism `affineMatrixHomeomorph c hA`. -/
theorem coe_affineMatrixHomeomorph (c : E) {A : Mat} (hA : A.det ≠ 0) :
    ⇑(affineMatrixHomeomorph c hA) = johnMap c A :=
  funext fun z => (johnMap_apply c A z).symm

/-- The preimage of the centre: `Φ⁻¹ x = A⁻¹ (x - c)`. -/
@[expose] noncomputable def johnCenter (c : E) (A : Mat) (x : E) : E := toE A⁻¹ (x - c)

theorem johnMap_johnCenter (c : E) {A : Mat} (hA : A.det ≠ 0) (x : E) :
    johnMap c A (johnCenter c A x) = x := by
  rw [johnMap_apply, johnCenter, toEuclideanCLM_apply_inv_apply hA, add_sub_cancel]

theorem johnMap_injective (c : E) {A : Mat} (hA : A.det ≠ 0) : Function.Injective (johnMap c A) :=
  coe_affineMatrixHomeomorph c hA ▸ (affineMatrixHomeomorph c hA).injective

theorem preimage_closure_johnMap (c : E) {A : Mat} (hA : A.det ≠ 0) (S : Set E) :
    closure (johnMap c A ⁻¹' S) = johnMap c A ⁻¹' closure S := by
  rw [← coe_affineMatrixHomeomorph c hA, Homeomorph.preimage_closure]

theorem preimage_frontier_johnMap (c : E) {A : Mat} (hA : A.det ≠ 0) (S : Set E) :
    frontier (johnMap c A ⁻¹' S) = johnMap c A ⁻¹' frontier S := by
  rw [← coe_affineMatrixHomeomorph c hA, Homeomorph.preimage_frontier]

/-- `(c, A)` John-normalizes `S`: `A` is positive definite and `B₁ ⊆ Φ⁻¹(S) ⊆ B_d` for
`Φ z = c + A z`. -/
@[expose] def IsJohnNormalization (S : Set E) (c : E) (A : Mat) : Prop :=
  A.PosDef ∧ ball 0 1 ⊆ johnMap c A ⁻¹' S ∧ johnMap c A ⁻¹' S ⊆ ball 0 (d : ℝ)

theorem IsJohnNormalization.det_ne_zero {S : Set E} {c : E} {A : Mat}
    (h : IsJohnNormalization S c A) : A.det ≠ 0 :=
  h.1.det_pos.ne'

theorem IsJohnNormalization.isSymm {S : Set E} {c : E} {A : Mat}
    (h : IsJohnNormalization S c A) : A.IsSymm :=
  h.1.isHermitian

/-- The image form of the inner John inclusion: `c + A(B₁) ⊆ S`. -/
theorem IsJohnNormalization.image_ball_subset {S : Set E} {c : E} {A : Mat}
    (h : IsJohnNormalization S c A) : (fun z => c + toE A z) '' ball 0 1 ⊆ S := by
  rintro _ ⟨z, hz, rfl⟩
  have := h.2.1 hz
  rwa [mem_preimage, johnMap_apply] at this

/-- The image form of the outer John inclusion: `S ⊆ c + A(B_d)`. -/
theorem IsJohnNormalization.subset_image_ball {S : Set E} {c : E} {A : Mat}
    (h : IsJohnNormalization S c A) : S ⊆ (fun z => c + toE A z) '' ball 0 (d : ℝ) := by
  intro y hy
  refine ⟨johnCenter c A y, h.2.2 ?_, ?_⟩
  · rw [mem_preimage, johnMap_johnCenter c h.det_ne_zero]; exact hy
  · change c + toE A (johnCenter c A y) = y
    rw [← johnMap_apply, johnMap_johnCenter c h.det_ne_zero]

/-- **John normalization** of a bounded open convex nonempty set (project John theorem). -/
theorem exists_isJohnNormalization (hd : 0 < d) {S : Set E} (hSo : IsOpen S)
    (hSb : Bornology.IsBounded S) (hSc : Convex ℝ S) (hSn : S.Nonempty) :
    ∃ (c : E) (A : Mat), IsJohnNormalization S c A := by
  obtain ⟨c, A, hA, h1, h2⟩ := exists_john_ellipsoid hd hSo hSb hSc hSn
  refine ⟨c, A, hA, fun z hz => ?_, fun z hz => ?_⟩
  · rw [mem_preimage, johnMap_apply]
    exact h1 ⟨z, hz, rfl⟩
  · rw [mem_preimage, johnMap_apply] at hz
    obtain ⟨w, hw, hwz⟩ := h2 hz
    have hwz' : johnMap c A w = johnMap c A z := by
      rw [johnMap_apply, johnMap_apply]; exact hwz
    rw [← johnMap_injective c hA.det_pos.ne' hwz']
    exact hw

/-- **N1: John normalization of a section** `S_t(u, x)` of a convex function continuous on an
open `Ω`, `x ∈ Ω`, `t > 0`, `S_t(u, x)` bounded. -/
theorem exists_isJohnNormalization_section (hd : 0 < d) {Ω : Set E} {u : E → ℝ}
    (hΩ : IsOpen Ω) (hu : ConvexOn ℝ Ω u) (huc : ContinuousOn u Ω) {x : E} (hx : x ∈ Ω) {t : ℝ}
    (ht : 0 < t) (hSb : Bornology.IsBounded (mongeAmpereSection Ω u x t)) :
    ∃ (c : E) (A : Mat), IsJohnNormalization (mongeAmpereSection Ω u x t) c A :=
  exists_isJohnNormalization hd (isOpen_mongeAmpereSection hΩ huc x t) hSb
    (convex_mongeAmpereSection hu x t) ⟨x, mem_mongeAmpereSection_self hx ht⟩

/-! ### The normalized function `Ŵ = t⁻¹ (u - ℓ_{x,t}) ∘ Φ` -/

/-- The normalized function `Ŵ z = t⁻¹ (u(Φ z) - u x - Du(x)(Φ z - x) - t)`, `Φ = johnMap c A`. -/
@[expose] noncomputable def normalizedFn (u : E → ℝ) (x : E) (t : ℝ) (c : E) (A : Mat)
    (z : E) : ℝ :=
  t⁻¹ * (u (johnMap c A z) - (u x + fderiv ℝ u x (johnMap c A z - x) + t))

theorem normalizedFn_eq_sectionAffine (u : E → ℝ) (x : E) (t : ℝ) (c : E) (A : Mat) (z : E) :
    normalizedFn u x t c A z = t⁻¹ * (u (johnMap c A z) - sectionAffine u x t (johnMap c A z)) := by
  rw [normalizedFn, sectionAffine_apply]

/-- `Ŵ` is the composition of `g = t⁻¹ (u - ℓ_{x,t})` with `Φ`. -/
theorem normalizedFn_eq_comp (u : E → ℝ) (x : E) (t : ℝ) (c : E) (A : Mat) :
    normalizedFn u x t c A =
      (fun y => t⁻¹ * (u y - (u x + fderiv ℝ u x (y - x) + t))) ∘ johnMap c A :=
  rfl

/-- `Φ z ∈ S_t(u, x)` iff `Φ z ∈ Ω` and `Ŵ z < 0`. -/
theorem mem_preimage_section_iff {Ω : Set E} {u : E → ℝ} {x : E} {t : ℝ} (ht : 0 < t) (c : E)
    (A : Mat) (z : E) :
    z ∈ johnMap c A ⁻¹' mongeAmpereSection Ω u x t ↔
      johnMap c A z ∈ Ω ∧ normalizedFn u x t c A z < 0 := by
  simp only [mem_preimage, mongeAmpereSection, mem_ofPred_eq, normalizedFn]
  refine and_congr_right fun _ => ?_
  have hti : 0 < t⁻¹ := inv_pos.2 ht
  constructor
  · intro h; exact mul_neg_of_pos_of_neg hti (by linarith)
  · intro h
    by_contra h'
    exact absurd h (not_lt.2 (mul_nonneg hti.le (by linarith [not_lt.1 h'])))

/-- `Ŵ < 0` on `Φ⁻¹(S_t(u, x))`. -/
theorem normalizedFn_neg {Ω : Set E} {u : E → ℝ} {x : E} {t : ℝ} (ht : 0 < t) {c : E}
    {A : Mat} {z : E} (hz : z ∈ johnMap c A ⁻¹' mongeAmpereSection Ω u x t) :
    normalizedFn u x t c A z < 0 :=
  ((mem_preimage_section_iff ht c A z).1 hz).2

/-- On `Φ⁻¹(S_{st}(u, x))`, `Ŵ < s - 1`. -/
theorem normalizedFn_lt_of_mem_section {Ω : Set E} {u : E → ℝ} {x : E} {t : ℝ} (ht : 0 < t)
    {c : E} {A : Mat} {s : ℝ} {z : E}
    (hz : z ∈ johnMap c A ⁻¹' mongeAmpereSection Ω u x (s * t)) :
    normalizedFn u x t c A z < s - 1 := by
  have h := hz.2
  rw [normalizedFn, show s - 1 = t⁻¹ * (s * t - t) by field_simp]
  exact mul_lt_mul_of_pos_left (by linarith) (inv_pos.2 ht)

/-- `Ŵ(Φ⁻¹ x) = -1`. -/
theorem normalizedFn_johnCenter (u : E → ℝ) (x : E) {t : ℝ} (ht : 0 < t) (c : E) {A : Mat}
    (hA : A.det ≠ 0) : normalizedFn u x t c A (johnCenter c A x) = -1 := by
  rw [normalizedFn, johnMap_johnCenter c hA, sub_self, map_zero]
  field_simp
  ring

/-- `Ŵ ≥ -1` wherever `Φ z ∈ Ω` (supporting hyperplane of the convex `u` at `x`). -/
theorem neg_one_le_normalizedFn {Ω : Set E} {u : E → ℝ} (hu : ConvexOn ℝ Ω u) {x : E}
    (hx : x ∈ Ω) (hux : DifferentiableAt ℝ u x) {t : ℝ} (ht : 0 < t) {c : E} {A : Mat} {z : E}
    (hz : johnMap c A z ∈ Ω) : -1 ≤ normalizedFn u x t c A z := by
  have h := add_inner_gradient_le_of_convexOn hu hx hz hux
  rw [← fderiv_apply_eq_inner_gradient] at h
  rw [normalizedFn, show (-1 : ℝ) = t⁻¹ * (-t) by field_simp]
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_pos.2 ht).le

/-- `-1 ≤ Ŵ < 0` on `Φ⁻¹(S_t(u, x))`. -/
theorem abs_normalizedFn_le_one {Ω : Set E} {u : E → ℝ} (hu : ConvexOn ℝ Ω u) {x : E}
    (hx : x ∈ Ω) (hux : DifferentiableAt ℝ u x) {t : ℝ} (ht : 0 < t) {c : E} {A : Mat} {z : E}
    (hz : z ∈ johnMap c A ⁻¹' mongeAmpereSection Ω u x t) : |normalizedFn u x t c A z| ≤ 1 := by
  have h1 := neg_one_le_normalizedFn hu hx hux ht (c := c) (A := A) hz.1
  have h2 := normalizedFn_neg ht hz
  rw [abs_le]
  exact ⟨h1, by linarith⟩

/-- `Ŵ` is continuous on `Φ⁻¹(Ω)` when `u` is continuous on `Ω`. -/
theorem continuousOn_normalizedFn {Ω : Set E} {u : E → ℝ} (hu : ContinuousOn u Ω) (x : E)
    (t : ℝ) (c : E) (A : Mat) : ContinuousOn (normalizedFn u x t c A) (johnMap c A ⁻¹' Ω) := by
  rw [normalizedFn_eq_comp]
  refine ContinuousOn.comp (t := Ω) ?_ (continuous_johnMap c A).continuousOn (fun z hz => hz)
  exact continuousOn_const.mul (hu.sub (Continuous.continuousOn (by fun_prop)))

/-- `Ŵ` is convex on `Φ⁻¹(Ω)` when `u` is convex on `Ω`. -/
theorem convexOn_normalizedFn {Ω : Set E} {u : E → ℝ} (hu : ConvexOn ℝ Ω u) (x : E) {t : ℝ}
    (ht : 0 < t) (c : E) (A : Mat) :
    ConvexOn ℝ (johnMap c A ⁻¹' Ω) (normalizedFn u x t c A) := by
  have h := ((convexOn_sub_sectionAffine hu x t).smul (inv_pos.2 ht).le).comp_affineMap
    (johnMap c A)
  convert h using 1
  funext z
  simp only [normalizedFn, Function.comp_apply, smul_eq_mul]

/-- `Φ⁻¹(S_t(u, x))` is open, convex, and contains `Φ⁻¹(x)`. -/
theorem isOpen_preimage_section {Ω : Set E} {u : E → ℝ} (hΩ : IsOpen Ω) (huc : ContinuousOn u Ω)
    (x : E) (t : ℝ) (c : E) (A : Mat) :
    IsOpen (johnMap c A ⁻¹' mongeAmpereSection Ω u x t) :=
  (isOpen_mongeAmpereSection hΩ huc x t).preimage (continuous_johnMap c A)

theorem convex_preimage_section {Ω : Set E} {u : E → ℝ} (hu : ConvexOn ℝ Ω u) (x : E) (t : ℝ)
    (c : E) (A : Mat) : Convex ℝ (johnMap c A ⁻¹' mongeAmpereSection Ω u x t) :=
  (convex_mongeAmpereSection hu x t).affine_preimage (johnMap c A)

theorem johnCenter_mem_preimage_section {Ω : Set E} {u : E → ℝ} {x : E} (hx : x ∈ Ω) {t : ℝ}
    (ht : 0 < t) (c : E) {A : Mat} (hA : A.det ≠ 0) :
    johnCenter c A x ∈ johnMap c A ⁻¹' mongeAmpereSection Ω u x t := by
  rw [mem_preimage, johnMap_johnCenter c hA]
  exact mem_mongeAmpereSection_self hx ht

/-- On the frontier of a compactly contained section, `u = ℓ_{x,t}`. -/
theorem eq_sectionAffine_of_mem_frontier {Ω : Set E} {u : E → ℝ} (hΩ : IsOpen Ω)
    (huc : ContinuousOn u Ω) {x : E} {t : ℝ} (hcl : closure (mongeAmpereSection Ω u x t) ⊆ Ω)
    {y : E} (hy : y ∈ frontier (mongeAmpereSection Ω u x t)) :
    u y = u x + fderiv ℝ u x (y - x) + t := by
  set S := mongeAmpereSection Ω u x t
  have hyΩ : y ∈ Ω := hcl hy.1
  have hle : u y ≤ u x + fderiv ℝ u x (y - x) + t :=
    le_on_closure (s := S) (fun w hw => hw.2.le) (huc.mono hcl)
      (Continuous.continuousOn (by fun_prop)) hy.1
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have hyS : y ∈ S := ⟨hyΩ, hlt⟩
  have hint : y ∈ interior S := by
    rw [(isOpen_mongeAmpereSection hΩ huc x t).interior_eq]; exact hyS
  exact hy.2 hint

/-- **`Ŵ = 0` on the frontier** of the normalized section, when `S̄_t(u, x) ⊆ Ω`. -/
theorem normalizedFn_eq_zero_of_mem_frontier {Ω : Set E} {u : E → ℝ} (hΩ : IsOpen Ω)
    (huc : ContinuousOn u Ω) {x : E} {t : ℝ} (hcl : closure (mongeAmpereSection Ω u x t) ⊆ Ω)
    {c : E} {A : Mat} (hA : A.det ≠ 0) {z : E}
    (hz : z ∈ frontier (johnMap c A ⁻¹' mongeAmpereSection Ω u x t)) :
    normalizedFn u x t c A z = 0 := by
  rw [preimage_frontier_johnMap c hA] at hz
  rw [normalizedFn, eq_sectionAffine_of_mem_frontier hΩ huc hcl hz, sub_self, mul_zero]

/-- `closure Φ⁻¹(S) ⊆ Φ⁻¹(Ω)` when `S̄ ⊆ Ω`. -/
theorem closure_preimage_section_subset {Ω : Set E} {u : E → ℝ} {x : E} {t : ℝ}
    (hcl : closure (mongeAmpereSection Ω u x t) ⊆ Ω) (c : E) {A : Mat} (hA : A.det ≠ 0) :
    closure (johnMap c A ⁻¹' mongeAmpereSection Ω u x t) ⊆ johnMap c A ⁻¹' Ω := by
  rw [preimage_closure_johnMap c hA]
  exact preimage_mono hcl

/-! ### Correspondence of sections -/

/-- Sections under composition with the John map: for `f` differentiable at `Φ z`,
`S_s(f ∘ Φ, z)` in `Φ⁻¹(D)` is `Φ⁻¹(S_s(f, Φ z))`. -/
theorem mongeAmpereSection_comp_johnMap (D : Set E) {f : E → ℝ} (c : E) (A : Mat) {z : E}
    (hf : DifferentiableAt ℝ f (johnMap c A z)) (s : ℝ) :
    mongeAmpereSection (johnMap c A ⁻¹' D) (f ∘ johnMap c A) z s =
      johnMap c A ⁻¹' mongeAmpereSection D f (johnMap c A z) s := by
  have hfd : fderiv ℝ (f ∘ johnMap c A) z = (fderiv ℝ f (johnMap c A z)).comp (toE A) :=
    (hf.hasFDerivAt.comp z (hasFDerivAt_johnMap c A z)).fderiv
  ext w
  simp only [mongeAmpereSection, mem_ofPred_eq, mem_preimage, hfd, Function.comp_apply,
    ContinuousLinearMap.comp_apply, johnMap_sub]

/-- **Section correspondence**: for `u` differentiable at `x` and at `Φ z`, `t > 0`, the section
of `Ŵ` at `z` of height `s` in `Φ⁻¹(D)` is `Φ⁻¹` of the section of `u` at `Φ z` of height `t s`
in `D`. -/
theorem mongeAmpereSection_normalizedFn (D : Set E) {u : E → ℝ} {x : E} {t : ℝ} (ht : 0 < t)
    (c : E) (A : Mat) {z : E} (huz : DifferentiableAt ℝ u (johnMap c A z)) (s : ℝ) :
    mongeAmpereSection (johnMap c A ⁻¹' D) (normalizedFn u x t c A) z s =
      johnMap c A ⁻¹' mongeAmpereSection D u (johnMap c A z) (t * s) := by
  have hg : DifferentiableAt ℝ (fun y => t⁻¹ * (u y - (u x + fderiv ℝ u x (y - x) + t)))
      (johnMap c A z) :=
    (huz.sub (by fun_prop)).const_mul _
  rw [normalizedFn_eq_comp, mongeAmpereSection_comp_johnMap D c A hg]
  have h := mongeAmpereSection_mul_sub_affine D huz (inv_pos.2 ht) (u x + t) (fderiv ℝ u x) x s
  have hfun : (fun y => t⁻¹ * (u y - (u x + fderiv ℝ u x (y - x) + t))) =
      fun w => t⁻¹ * (u w - (u x + t + fderiv ℝ u x (w - x))) := by
    funext y; ring
  rw [hfun, h, div_inv_eq_mul, mul_comm]

/-- The sections of `Ŵ` in the normalized domain `Φ⁻¹(S_t(u, x))` are the preimages of the
sections of `u` in `Ω`, whenever the latter lie in `S_t(u, x)`. -/
theorem mongeAmpereSection_normalizedFn_of_subset {Ω : Set E} {u : E → ℝ} {x : E} {t : ℝ}
    (ht : 0 < t) (c : E) (A : Mat) {z : E} (huz : DifferentiableAt ℝ u (johnMap c A z)) {s : ℝ}
    (hsub : mongeAmpereSection Ω u (johnMap c A z) (t * s) ⊆ mongeAmpereSection Ω u x t) :
    mongeAmpereSection (johnMap c A ⁻¹' mongeAmpereSection Ω u x t) (normalizedFn u x t c A) z s =
      johnMap c A ⁻¹' mongeAmpereSection Ω u (johnMap c A z) (t * s) := by
  rw [mongeAmpereSection_normalizedFn _ ht c A huz,
    mongeAmpereSection_eq_of_subset (mongeAmpereSection_subset Ω u x t) hsub]

end MongeAmpere.SectionGeometry

end
