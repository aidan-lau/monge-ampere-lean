/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pogorelov.HalfDomainSetting
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# A Möbius chart of the spherical face, uniform in `δ`

To apply MA's Krylov boundary lemma (`exists_boundary_taylor`, whose constants depend on the
domain) with constants uniform in `δ`, we work on the **fixed** domain
`U₀ = B_{1/2}(e/2) = {y : |y|² < ⟪y, e⟫}` and transport it onto the half domain by the Möbius map

  `G_δ(y) = R (t J(t⁻¹ y))`,  `t = 2/(2 - δ)`,  `J = inversion e 1`,  `R` = reflection in `e^⊥`.

`G_δ` maps the sphere `∂U₀` onto the face `∂B^δ` and `U₀` into `B^δ`; precisely, with
`w = t⁻¹ y - e`, `ρ_δ(G_δ y) = |w|⁻² (|y|² - ⟪y, e⟫)` (`rhoDelta_flatMap`), and
`|G_δ y| = |y| / |w|` (`norm_flatMap`). On `B̄_{1/4}` (where `3/4 ≤ |w| ≤ 5/4`) it is a
conformal diffeomorphism, `DG_δ(y) = |w|⁻² O(y)` with `O(y)` a linear isometry
(`fderiv_flatMap`), uniformly bi-Lipschitz (`dist_flatMap`), with a uniform bound on `D²G_δ`
(`exists_norm_fderiv_fderiv_flatMap_le`, by compactness after the scaling
`DG_δ(y) = R ∘ DJ(t⁻¹ y)`). Its inverse is `x ↦ t J(t⁻¹ R x)` (`flatMap_flatInv`).

All constants are uniform for `0 ≤ δ ≤ 1/2` (`1 ≤ t ≤ 4/3`).
-/

public section

open Set Metric Filter Topology EuclideanGeometry
open scoped InnerProductSpace

namespace MongeAmpere.HalfDomainPogorelov

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- `t = 2/(2 - δ)`. -/
@[expose] noncomputable def flatT (δ : ℝ) : ℝ := 2 / (2 - δ)

/-- The reflection `R` in the hyperplane `e^⊥`. -/
@[expose] noncomputable def flatRefl (e : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ℝ ∙ e)ᗮ.reflection

/-- The Möbius chart `G_δ(y) = R (t J(t⁻¹ y))`, `J = inversion e 1`. -/
@[expose] noncomputable def flatMap (δ : ℝ) (e y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  flatRefl e (flatT δ • inversion e 1 ((flatT δ)⁻¹ • y))

/-- Its inverse `x ↦ t J(t⁻¹ R x)`. -/
@[expose] noncomputable def flatInv (δ : ℝ) (e x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  flatT δ • inversion e 1 ((flatT δ)⁻¹ • flatRefl e x)

/-- `DJ(z) = |z - e|⁻² (reflection in (z - e)^⊥)`. -/
@[expose] noncomputable def flatDJ (e z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (1 / dist z e) ^ 2 • ((ℝ ∙ (z - e))ᗮ.reflection : EuclideanSpace ℝ (Fin n) →L[ℝ] _)

/-- `DG_δ(y) = R ∘ DJ(t⁻¹ y)`. -/
@[expose] noncomputable def flatD (δ : ℝ) (e y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (flatRefl e : EuclideanSpace ℝ (Fin n) →L[ℝ] _).comp (flatDJ e ((flatT δ)⁻¹ • y))

/-- The isometric part `O(y) = R ∘ (reflection in w^⊥)` of `DG_δ(y)`. -/
@[expose] noncomputable def flatO (δ : ℝ) (e y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((ℝ ∙ ((flatT δ)⁻¹ • y - e))ᗮ.reflection).trans (flatRefl e)

/-- The conformal factor `σ(y) = |t⁻¹ y - e|⁻²`. -/
@[expose] noncomputable def flatSigma (δ : ℝ) (e y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / ‖(flatT δ)⁻¹ • y - e‖) ^ 2

/-! ### The parameter `t` -/

theorem one_le_flatT {δ : ℝ} (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) : 1 ≤ flatT δ := by
  unfold flatT; rw [le_div_iff₀ (by linarith)]; linarith

theorem flatT_le {δ : ℝ} (hδ2 : δ ≤ 1 / 2) : flatT δ ≤ 4 / 3 := by
  unfold flatT; rw [div_le_iff₀ (by linarith)]; linarith

theorem flatT_pos {δ : ℝ} (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) : 0 < flatT δ :=
  zero_lt_one.trans_le (one_le_flatT hδ hδ2)

/-- `δ/2 + t⁻¹ = 1`. -/
theorem half_add_inv_flatT (δ : ℝ) : δ / 2 + (flatT δ)⁻¹ = 1 := by
  unfold flatT; rw [inv_div]; field_simp; ring

/-! ### The reflection -/

theorem flatRefl_inner_e {e : E} (x : E) : ⟪flatRefl e x, e⟫_ℝ = -⟪x, e⟫_ℝ := by
  have h1 : flatRefl e e = -e := Submodule.reflection_orthogonalComplement_singleton_eq_neg e
  have h2 : ⟪flatRefl e x, flatRefl e (flatRefl e e)⟫_ℝ = ⟪x, flatRefl e e⟫_ℝ :=
    LinearIsometryEquiv.inner_map_map _ _ _
  rw [show flatRefl e (flatRefl e e) = e from Submodule.reflection_reflection _ e, h1,
    inner_neg_right]
    at h2
  exact h2

theorem norm_flatRefl {e : E} (x : E) : ‖flatRefl e x‖ = ‖x‖ := LinearIsometryEquiv.norm_map _ _

theorem flatRefl_flatRefl {e : E} (x : E) : flatRefl e (flatRefl e x) = x :=
  Submodule.reflection_reflection _ x

/-! ### The inversion `J = inversion e 1` -/

theorem inversion_one_eq (e z : E) :
    inversion e 1 z = (‖z - e‖ ^ 2)⁻¹ • (z - e) + e := by
  rw [inversion_def]
  simp only [vsub_eq_sub, vadd_eq_add, dist_eq_norm, one_div, inv_pow]

/-- `|t J(t⁻¹ y)|² ‖w‖² = |y|²` and `⟪t J(t⁻¹ y), e⟫ ‖w‖² = t⁻¹ |y|² - ⟪y, e⟫`, `w = t⁻¹ y - e`. -/
theorem inversion_scaled_identities {e : E} (he : ‖e‖ = 1) {t : ℝ} (ht : 0 < t) (y : E)
    (hw : (t)⁻¹ • y - e ≠ 0) :
    ‖t • inversion e 1 (t⁻¹ • y)‖ ^ 2 * ‖t⁻¹ • y - e‖ ^ 2 = ‖y‖ ^ 2 ∧
      ⟪t • inversion e 1 (t⁻¹ • y), e⟫_ℝ * ‖t⁻¹ • y - e‖ ^ 2 =
        t⁻¹ * ‖y‖ ^ 2 - ⟪y, e⟫_ℝ := by
  set w := t⁻¹ • y - e with hwdef
  set N := ‖w‖ ^ 2 with hN
  have hN0 : N ≠ 0 := by rw [hN]; exact pow_ne_zero _ (norm_ne_zero_iff.2 hw)
  have hwe : ⟪w, e⟫_ℝ = t⁻¹ * ⟪y, e⟫_ℝ - 1 := by
    rw [hwdef, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring
  have hNe : N = t⁻¹ ^ 2 * ‖y‖ ^ 2 - 2 * t⁻¹ * ⟪y, e⟫_ℝ + 1 := by
    rw [hN, hwdef, norm_sub_sq_real, norm_smul, real_inner_smul_left, he, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 ht)]; ring
  rw [inversion_one_eq, ← hwdef]
  have hJ : t • ((N)⁻¹ • w + e) = (t * N⁻¹) • w + t • e := by
    rw [smul_add, smul_smul]
  rw [← hN, hJ]
  have ht0 : t ≠ 0 := ht.ne'
  set we := ⟪w, e⟫_ℝ with hwedef
  constructor
  · rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, he,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < t * N⁻¹),
      abs_of_pos ht, mul_pow, mul_pow, ← hN, ← hwedef]
    calc _ = t ^ 2 * (1 + 2 * we + N) := by field_simp
      _ = _ := by rw [hwe, hNe]; field_simp; ring
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      he, ← hwedef]
    calc _ = t * (we + N) := by field_simp
      _ = _ := by rw [hwe, hNe]; field_simp; ring

/-! ### The chart -/

variable {δ : ℝ} {e : EuclideanSpace ℝ (Fin n)}

theorem flatMap_def (y : E) :
    flatMap δ e y = flatRefl e (flatT δ • inversion e 1 ((flatT δ)⁻¹ • y)) := rfl

/-- `3/4 ≤ |t⁻¹ y - e| ≤ 5/4` for `|y| ≤ 1/4`. -/
theorem norm_w_bounds (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {y : E}
    (hy : ‖y‖ ≤ 1 / 4) :
    3 / 4 ≤ ‖(flatT δ)⁻¹ • y - e‖ ∧ ‖(flatT δ)⁻¹ • y - e‖ ≤ 5 / 4 := by
  have ht := one_le_flatT hδ hδ2
  have hz : ‖(flatT δ)⁻¹ • y‖ ≤ 1 / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by linarith))]
    calc (flatT δ)⁻¹ * ‖y‖ ≤ 1 * ‖y‖ :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ ht) (norm_nonneg _)
      _ ≤ 1 / 4 := by linarith
  constructor
  · have := norm_sub_norm_le e ((flatT δ)⁻¹ • y)
    rw [norm_sub_rev] at this
    linarith [this]
  · calc ‖(flatT δ)⁻¹ • y - e‖ ≤ ‖(flatT δ)⁻¹ • y‖ + ‖e‖ := norm_sub_le _ _
      _ ≤ 5 / 4 := by linarith

theorem w_ne_zero (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {y : E} (hy : ‖y‖ ≤ 1 / 4) :
    (flatT δ)⁻¹ • y - e ≠ 0 := fun h0 => by
  have := (norm_w_bounds he hδ hδ2 hy).1; rw [h0, norm_zero] at this; linarith

/-- **The face identity** `ρ_δ(G_δ y) |w|² = |y|² - ⟪y, e⟫`. -/
theorem rhoDelta_flatMap (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {y : E}
    (hw : (flatT δ)⁻¹ • y - e ≠ 0) :
    rhoDelta δ e (flatMap δ e y) * ‖(flatT δ)⁻¹ • y - e‖ ^ 2 = ‖y‖ ^ 2 - ⟪y, e⟫_ℝ := by
  have ht := flatT_pos hδ hδ2
  obtain ⟨h1, h2⟩ := inversion_scaled_identities he ht y hw
  rw [flatMap_def, rhoDelta_def, norm_flatRefl, flatRefl_inner_e]
  have h3 := half_add_inv_flatT δ
  have : (δ / 2 * ‖flatT δ • inversion e 1 ((flatT δ)⁻¹ • y)‖ ^ 2 -
      -⟪flatT δ • inversion e 1 ((flatT δ)⁻¹ • y), e⟫_ℝ) * ‖(flatT δ)⁻¹ • y - e‖ ^ 2 =
      δ / 2 * (‖flatT δ • inversion e 1 ((flatT δ)⁻¹ • y)‖ ^ 2 * ‖(flatT δ)⁻¹ • y - e‖ ^ 2) +
      ⟪flatT δ • inversion e 1 ((flatT δ)⁻¹ • y), e⟫_ℝ * ‖(flatT δ)⁻¹ • y - e‖ ^ 2 := by ring
  rw [this, h1, h2]
  have : δ / 2 * ‖y‖ ^ 2 + ((flatT δ)⁻¹ * ‖y‖ ^ 2 - ⟪y, e⟫_ℝ) =
      (δ / 2 + (flatT δ)⁻¹) * ‖y‖ ^ 2 - ⟪y, e⟫_ℝ := by ring
  rw [this, h3, one_mul]

/-- `|G_δ y| |w| = |y|`. -/
theorem norm_flatMap_mul (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {y : E}
    (hw : (flatT δ)⁻¹ • y - e ≠ 0) :
    ‖flatMap δ e y‖ * ‖(flatT δ)⁻¹ • y - e‖ = ‖y‖ := by
  have ht := flatT_pos hδ hδ2
  obtain ⟨h1, -⟩ := inversion_scaled_identities he ht y hw
  rw [flatMap_def, norm_flatRefl]
  rw [← mul_pow] at h1
  exact (pow_left_inj₀ (by positivity) (norm_nonneg _) two_ne_zero).1 h1

/-- `|G_δ y| ≤ 4/3 |y|` on `B̄_{1/4}`. -/
theorem norm_flatMap_le (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {y : E}
    (hy : ‖y‖ ≤ 1 / 4) : ‖flatMap δ e y‖ ≤ 4 / 3 * ‖y‖ := by
  have hb := norm_w_bounds he hδ hδ2 hy
  have h := norm_flatMap_mul he hδ hδ2 (w_ne_zero he hδ hδ2 hy)
  have h0 := norm_nonneg (flatMap δ e y)
  nlinarith

theorem flatMap_zero (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) : flatMap δ e 0 = 0 := by
  have h0 : ‖(0 : E)‖ ≤ 1 / 4 := by rw [norm_zero]; norm_num
  have := norm_flatMap_mul he hδ hδ2 (w_ne_zero he hδ hδ2 h0)
  rw [norm_zero, mul_eq_zero] at this
  rcases this with h | h
  · exact norm_eq_zero.1 h
  · exact absurd (norm_eq_zero.1 h) (w_ne_zero he hδ hδ2 h0)

/-- `G_δ ∘ G_δ⁻¹ = id`. -/
theorem flatMap_flatInv (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) (x : E) :
    flatMap δ e (flatInv δ e x) = x := by
  have ht := (flatT_pos hδ hδ2).ne'
  rw [flatMap_def, flatInv, smul_smul, inv_mul_cancel₀ ht, one_smul,
    inversion_inversion _ one_ne_zero, smul_smul, mul_inv_cancel₀ ht, one_smul,
    flatRefl_flatRefl]

/-- `G_δ⁻¹ ∘ G_δ = id`. -/
theorem flatInv_flatMap (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) (y : E) :
    flatInv δ e (flatMap δ e y) = y := by
  have ht := (flatT_pos hδ hδ2).ne'
  rw [flatMap_def, flatInv, flatRefl_flatRefl, smul_smul, inv_mul_cancel₀ ht, one_smul,
    inversion_inversion _ one_ne_zero, smul_smul, mul_inv_cancel₀ ht, one_smul]

/-- `|G_δ⁻¹ x| ≤ 4/3 |x|` on `B̄_{1/4}`. -/
theorem norm_flatInv_le (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {x : E}
    (hx : ‖x‖ ≤ 1 / 4) : ‖flatInv δ e x‖ ≤ 4 / 3 * ‖x‖ := by
  have hx' : ‖flatRefl e x‖ ≤ 1 / 4 := by rw [norm_flatRefl]; exact hx
  have hb := norm_w_bounds he hδ hδ2 hx'
  have ht := flatT_pos hδ hδ2
  obtain ⟨h1, -⟩ := inversion_scaled_identities he ht (flatRefl e x)
    (w_ne_zero he hδ hδ2 hx')
  rw [← mul_pow, norm_flatRefl] at h1
  have h := (pow_left_inj₀ (by positivity) (norm_nonneg _) two_ne_zero).1 h1
  have h0 := norm_nonneg (flatInv δ e x)
  change ‖flatInv δ e x‖ * _ = _ at h
  nlinarith

/-- **Bi-Lipschitz**: `|G_δ y - G_δ y'| = |y - y'| / (|w| |w'|)`. -/
theorem dist_flatMap (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {y y' : E}
    (hw : (flatT δ)⁻¹ • y - e ≠ 0) (hw' : (flatT δ)⁻¹ • y' - e ≠ 0) :
    dist (flatMap δ e y) (flatMap δ e y') * (‖(flatT δ)⁻¹ • y - e‖ * ‖(flatT δ)⁻¹ • y' - e‖) =
      dist y y' := by
  have ht := flatT_pos hδ hδ2
  have hd1 : dist ((flatT δ)⁻¹ • y) e = ‖(flatT δ)⁻¹ • y - e‖ := dist_eq_norm _ _
  have hd2 : dist ((flatT δ)⁻¹ • y') e = ‖(flatT δ)⁻¹ • y' - e‖ := dist_eq_norm _ _
  rw [flatMap_def, flatMap_def, LinearIsometryEquiv.dist_map, dist_smul₀, Real.norm_eq_abs,
    abs_of_pos ht, dist_inversion_inversion (sub_ne_zero.1 hw) (sub_ne_zero.1 hw'), hd1, hd2,
    dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht)]
  have h1 : 0 < ‖(flatT δ)⁻¹ • y - e‖ := norm_pos_iff.2 hw
  have h2 : 0 < ‖(flatT δ)⁻¹ • y' - e‖ := norm_pos_iff.2 hw'
  set A := ‖(flatT δ)⁻¹ • y - e‖
  set B := ‖(flatT δ)⁻¹ • y' - e‖
  set T := flatT δ
  field_simp

/-- Two-sided Lipschitz bounds on `B̄_{1/4}`. -/
theorem dist_flatMap_bounds (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {y y' : E}
    (hy : ‖y‖ ≤ 1 / 4) (hy' : ‖y'‖ ≤ 1 / 4) :
    9 / 16 * dist y y' ≤ dist (flatMap δ e y) (flatMap δ e y') ∧
      dist (flatMap δ e y) (flatMap δ e y') ≤ 16 / 9 * dist y y' := by
  have h := dist_flatMap hδ hδ2 (w_ne_zero he hδ hδ2 hy) (w_ne_zero he hδ hδ2 hy')
  obtain ⟨a1, a2⟩ := norm_w_bounds he hδ hδ2 hy
  obtain ⟨b1, b2⟩ := norm_w_bounds he hδ hδ2 hy'
  have hd := dist_nonneg (x := flatMap δ e y) (y := flatMap δ e y')
  have hp1 : 9 / 16 ≤ ‖(flatT δ)⁻¹ • y - e‖ * ‖(flatT δ)⁻¹ • y' - e‖ := by nlinarith
  have hp2 : ‖(flatT δ)⁻¹ • y - e‖ * ‖(flatT δ)⁻¹ • y' - e‖ ≤ 25 / 16 := by nlinarith
  constructor <;> nlinarith

/-! ### Derivatives -/

theorem hasFDerivAt_inversion_one {z : E} (hz : z - e ≠ 0) :
    HasFDerivAt (inversion e 1) (flatDJ e z) z := by
  have h := hasFDerivAt_inversion (R := 1) (sub_ne_zero.1 hz)
  exact h

theorem hasFDerivAt_flatMap (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {y : E}
    (hw : (flatT δ)⁻¹ • y - e ≠ 0) : HasFDerivAt (flatMap δ e) (flatD δ e y) y := by
  have ht := (flatT_pos hδ hδ2).ne'
  have h1 : HasFDerivAt (fun y : E => (flatT δ)⁻¹ • y)
      ((flatT δ)⁻¹ • ContinuousLinearMap.id ℝ E) y :=
    ((flatT δ)⁻¹ • ContinuousLinearMap.id ℝ E).hasFDerivAt
  have h2 := (hasFDerivAt_inversion_one hw).comp y h1
  have h3 := (h2.const_smul (flatT δ))
  have h4 := (flatRefl e).toContinuousLinearEquiv.hasFDerivAt.comp y h3
  refine HasFDerivAt.congr_fderiv (f := flatMap δ e) h4 ?_
  ext v : 1
  simp [flatD, smul_smul, ht]

theorem fderiv_flatMap (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {y : E}
    (hw : (flatT δ)⁻¹ • y - e ≠ 0) : fderiv ℝ (flatMap δ e) y = flatD δ e y :=
  (hasFDerivAt_flatMap hδ hδ2 hw).fderiv

/-- **Conformality**: `DG_δ(y) v = σ(y) O(y) v`. -/
theorem flatD_apply (δ : ℝ) (e y v : E) :
    flatD δ e y v = flatSigma δ e y • flatO δ e y v := by
  simp only [flatD, flatDJ, flatSigma, flatO, ContinuousLinearMap.comp_apply,
    smul_apply, map_smul, dist_eq_norm, LinearIsometryEquiv.trans_apply]
  rfl

theorem flatSigma_bounds (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {y : E}
    (hy : ‖y‖ ≤ 1 / 4) : 16 / 25 ≤ flatSigma δ e y ∧ flatSigma δ e y ≤ 16 / 9 := by
  obtain ⟨h1, h2⟩ := norm_w_bounds he hδ hδ2 hy
  unfold flatSigma
  rw [div_pow, one_pow]
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith

theorem norm_flatD_apply (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {y : E}
    (hy : ‖y‖ ≤ 1 / 4) (v : E) : ‖flatD δ e y v‖ = flatSigma δ e y * ‖v‖ := by
  rw [flatD_apply, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs,
    abs_of_pos (by linarith [(flatSigma_bounds he hδ hδ2 hy).1])]

theorem norm_flatD_le (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {y : E}
    (hy : ‖y‖ ≤ 1 / 4) : ‖flatD δ e y‖ ≤ 16 / 9 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => by
    rw [norm_flatD_apply he hδ hδ2 hy]
    exact mul_le_mul_of_nonneg_right (flatSigma_bounds he hδ hδ2 hy).2 (norm_nonneg _)

theorem contDiffAt_flatMap {y : E} (hw : (flatT δ)⁻¹ • y - e ≠ 0) {m : ℕ} :
    ContDiffAt ℝ m (flatMap δ e) y := by
  have h1 : ContDiffAt ℝ m (fun y : E => inversion e 1 ((flatT δ)⁻¹ • y)) y :=
    ContDiffAt.inversion (c := fun _ => e) (R := fun _ => (1 : ℝ))
      (x := fun y : E => (flatT δ)⁻¹ • y) contDiffAt_const contDiffAt_const
      ((contDiff_const_smul (flatT δ)⁻¹).contDiffAt) (sub_ne_zero.1 hw)
  exact (flatRefl e).toContinuousLinearEquiv.contDiff.contDiffAt.comp y
    (h1.const_smul (flatT δ))

/-- `J_e = e + J_0(· - e)`. -/
theorem inversion_one_eq_translate (e : E) :
    inversion e 1 = fun z => inversion (0 : E) 1 (z - e) + e := by
  funext z
  rw [inversion_one_eq, inversion_one_eq]
  simp

theorem fderiv_inversion_one_eq (e : E) :
    fderiv ℝ (inversion e 1) = fun z => fderiv ℝ (inversion (0 : E) 1) (z - e) := by
  funext z
  rw [inversion_one_eq_translate e, fderiv_add_const,
    fderiv_comp_sub (f := inversion (0 : E) 1) e]

theorem fderiv_fderiv_inversion_one_eq (e z : E) :
    fderiv ℝ (fderiv ℝ (inversion e 1)) z =
      fderiv ℝ (fderiv ℝ (inversion (0 : E) 1)) (z - e) := by
  rw [fderiv_inversion_one_eq e, fderiv_comp_sub (f := fderiv ℝ (inversion (0 : E) 1)) e]

/-- **Uniform bound on `D²G_δ`** over `B̄_{1/4}`, for `0 ≤ δ ≤ 1/2` and all unit `e`. -/
theorem exists_norm_fderiv_fderiv_flatMap_le :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ e : E, ‖e‖ = 1 → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / 2 → ∀ y : E, ‖y‖ ≤ 1 / 4 →
      ‖fderiv ℝ (fderiv ℝ (flatMap δ e)) y‖ ≤ c := by
  -- compactness on the annulus `3/4 ≤ |w| ≤ 5/4` for `J_0`
  set A : Set E := {w | 3 / 4 ≤ ‖w‖ ∧ ‖w‖ ≤ 5 / 4} with hA
  have hAc : IsCompact A := by
    refine (isCompact_closedBall (0 : E) (5 / 4)).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · intro w hw; rw [mem_closedBall, dist_zero_right]; exact hw.2
  set S0 : Set E := {w | w ≠ 0} with hS0
  have hS0o : IsOpen S0 := isOpen_ne
  have hJ0 : ContDiffOn ℝ 2 (inversion (0 : E) 1) S0 := fun z hz =>
    (ContDiffAt.inversion (n := 2) (c := fun _ => (0 : E)) (R := fun _ => (1 : ℝ))
      (x := fun z : E => z) contDiffAt_const contDiffAt_const contDiffAt_id hz).contDiffWithinAt
  have hJ02 : ContinuousOn (fderiv ℝ (fderiv ℝ (inversion (0 : E) 1))) S0 :=
    ((hJ0.fderiv_of_isOpen hS0o (m := 1) (by norm_num)).fderiv_of_isOpen hS0o (m := 0)
      (by norm_num)).continuousOn
  have hAS : A ⊆ S0 := fun w hw h0 => by
    have := hw.1; rw [h0, norm_zero] at this; linarith
  obtain ⟨c, hc⟩ := hAc.exists_bound_of_continuousOn
    (f := fderiv ℝ (fderiv ℝ (inversion (0 : E) 1))) (hJ02.mono hAS)
  refine ⟨max c 0, le_max_right _ _, fun e he δ hδ hδ2 y hy => ?_⟩
  set S : Set E := {z | z - e ≠ 0} with hS
  have hSo : IsOpen S := isOpen_ne_fun (continuous_id.sub continuous_const) continuous_const
  have hJ : ContDiffOn ℝ 2 (inversion e 1) S := fun z hz =>
    (ContDiffAt.inversion (n := 2) (c := fun _ => e) (R := fun _ => (1 : ℝ)) (x := fun z : E => z)
      contDiffAt_const contDiffAt_const contDiffAt_id (sub_ne_zero.1 hz)).contDiffWithinAt
  have ht := flatT_pos hδ hδ2
  have ht1 := one_le_flatT hδ hδ2
  have hzy : ∀ y' : E, ‖y'‖ ≤ 1 / 4 → (flatT δ)⁻¹ • y' ∈ closedBall (0 : E) (1 / 4) := by
    intro y' hy'
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht)]
    calc (flatT δ)⁻¹ * ‖y'‖ ≤ 1 * ‖y'‖ :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ ht1) (norm_nonneg _)
      _ ≤ 1 / 4 := by linarith
  -- `DG_δ = R ∘ DJ(t⁻¹ ·)` near `y`
  set L : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    ContinuousLinearMap.compL ℝ E E E (flatRefl e : E →L[ℝ] E) with hL
  have hev : fderiv ℝ (flatMap δ e) =ᶠ[𝓝 y]
      fun y' => L (fderiv ℝ (inversion e 1) ((flatT δ)⁻¹ • y')) := by
    have hopen : IsOpen {y' : E | (flatT δ)⁻¹ • y' - e ≠ 0} :=
      isOpen_ne_fun (by fun_prop : Continuous fun y' : E => (flatT δ)⁻¹ • y' - e) continuous_const
    filter_upwards [hopen.mem_nhds (w_ne_zero he hδ hδ2 hy)] with y' hy'
    rw [fderiv_flatMap hδ hδ2 hy', (hasFDerivAt_inversion_one hy').fderiv]
    rfl
  have hz := hzy y hy
  have hK : closedBall (0 : E) (1 / 4) ⊆ S := fun z hz => by
    rw [mem_closedBall, dist_zero_right] at hz
    simp only [hS, mem_ofPred_eq]
    intro h0
    have : ‖z - e‖ ≥ 3 / 4 := by
      have := norm_sub_norm_le e z; rw [norm_sub_rev] at this; linarith
    rw [h0, norm_zero] at this; linarith
  have hzA : (flatT δ)⁻¹ • y - e ∈ A := norm_w_bounds he hδ hδ2 hy
  have hDJ : HasFDerivAt (fderiv ℝ (inversion e 1))
      (fderiv ℝ (fderiv ℝ (inversion e 1)) ((flatT δ)⁻¹ • y)) ((flatT δ)⁻¹ • y) :=
    ((hJ.fderiv_of_isOpen hSo (m := 1) (by norm_num)).differentiableOn (by norm_num)
      |>.differentiableAt (hSo.mem_nhds (hK hz))).hasFDerivAt
  have h1 : HasFDerivAt (fun y : E => (flatT δ)⁻¹ • y)
      ((flatT δ)⁻¹ • ContinuousLinearMap.id ℝ E) y :=
    ((flatT δ)⁻¹ • ContinuousLinearMap.id ℝ E).hasFDerivAt
  have hcomp : HasFDerivAt (fun y' => L (fderiv ℝ (inversion e 1) ((flatT δ)⁻¹ • y')))
      (L.comp ((fderiv ℝ (fderiv ℝ (inversion e 1)) ((flatT δ)⁻¹ • y)).comp
        ((flatT δ)⁻¹ • ContinuousLinearMap.id ℝ E))) y :=
    L.hasFDerivAt.comp y (hDJ.comp y h1)
  rw [hev.fderiv_eq, hcomp.fderiv]
  have hLn : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => ?_
    rw [one_mul, hL, ContinuousLinearMap.compL_apply]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    rw [ContinuousLinearMap.comp_apply]
    exact le_of_eq_of_le (LinearIsometryEquiv.norm_map _ _) (A.le_opNorm v)
  have hsn : ‖(flatT δ)⁻¹ • ContinuousLinearMap.id ℝ E‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht)]
    exact mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ ht1) (norm_nonneg _)
  calc ‖L.comp ((fderiv ℝ (fderiv ℝ (inversion e 1)) ((flatT δ)⁻¹ • y)).comp
        ((flatT δ)⁻¹ • ContinuousLinearMap.id ℝ E))‖
      ≤ ‖L‖ * (‖fderiv ℝ (fderiv ℝ (inversion e 1)) ((flatT δ)⁻¹ • y)‖ *
          ‖(flatT δ)⁻¹ • ContinuousLinearMap.id ℝ E‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (max c 0 * 1) := by
        gcongr
        rw [fderiv_fderiv_inversion_one_eq]
        exact (hc _ hzA).trans (le_max_left _ _)
    _ = max c 0 := by ring

end MongeAmpere.HalfDomainPogorelov

end
