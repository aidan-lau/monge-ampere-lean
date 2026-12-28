/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.StrictConvexity.StrictConvexAt
public import MongeAmpere.Statements.InteriorW2p.DetHessianGEFun
public import MongeAmpere.Statements.InteriorW2p.DetHessianLEFun
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import MongeAmpere.Convex.SupportingPlane
import MongeAmpere.Convex.JohnNormalization
import MongeAmpere.Convex.AffineNormalization
import MongeAmpere.Viscosity.Basic
import MongeAmpere.Viscosity.VariableDensity
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Theorem L, localization

The localization step `w2p:thm:L#localize` of Theorem L (`w2p:thm:L`), for `n ≥ 1`: for `x₀ ∈ U` and
`ε > 0` there is a small section `S = {x ∈ U | u x < ℓ x + h}` of `u` at `x₀` (`ℓ` a supporting
affine function at `x₀`) with compact closure in `U` and `|f / f(x₀) - 1| ≤ ε` on `closure S`, and
an affine map `T x = A x + b` normalizing `S` (F. John, `exists_john_normalization`), such that
`ũ = c₀ (u - ℓ - h) ∘ T⁻¹` vanishes on `∂ T(S)` and is a viscosity solution of
`det D²ũ = f̃ = f ∘ T⁻¹ / f(x₀)` in `T(S)` (Lemma A(b), `detHessianGEFun_affine_image`).

The source takes `ℓ = ℓ_{x₀}` the tangent plane (`u` is differentiable at `x₀` by the 1990
Corollary 1); any supporting affine function works here, so Corollary 1 is not used. The
positivity `m = min_{∂B_δ(x₀)} (u - ℓ) > 0` (left implicit in `w2p:thm:L#localize`) uses the
compactness of the sphere and the pointwise strict convexity `StrictConvexAt` at `x₀`; the convexity
of `u - ℓ` along rays from `x₀` then gives `u - ℓ ≥ m` off `B_δ(x₀)`.

## Main results

* `detHessianGEFun_mono`, `detHessianLEFun_mono`: restriction to open subsets.
* `detHessianGEFun_sub_affine`, `detHessianLEFun_sub_affine`: subtracting an affine function.
* `exists_normalized_section`: the localization.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace

variable {n : ℕ}

/-- Restriction of (S1) to an open subset. -/
theorem detHessianGEFun_mono {U V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    (hVU : V ⊆ U) {u f : EuclideanSpace ℝ (Fin n) → ℝ} (h : MongeAmpere.DetHessianGEFun U u f) :
    MongeAmpere.DetHessianGEFun V u f := fun x hx φ hφ hmax =>
  h x (hVU hx) φ hφ (IsMaxFilter.filter_mono hmax
    (nhdsWithin_le_iff.2 (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hx))))

/-- Restriction of (S2) to an open subset. -/
theorem detHessianLEFun_mono {U V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    (hVU : V ⊆ U) {u f : EuclideanSpace ℝ (Fin n) → ℝ} (h : MongeAmpere.DetHessianLEFun U u f) :
    MongeAmpere.DetHessianLEFun V u f := fun x hx φ hφ hconv hmin =>
  h x (hVU hx) φ hφ hconv (IsMinFilter.filter_mono hmin
    (nhdsWithin_le_iff.2 (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hx))))

private theorem det_refl_eq_one :
    ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))).det = 1 :=
  LinearMap.det_id

private theorem det_id_eq_one' :
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).det = 1 :=
  LinearMap.det_id

/-- Subtracting an affine function preserves (S1) (Lemma A(b) with `T = id`, `c = 1`). -/
theorem detHessianGEFun_sub_affine {U : Set (EuclideanSpace ℝ (Fin n))}
    {u f : EuclideanSpace ℝ (Fin n) → ℝ} (h : MongeAmpere.DetHessianGEFun U u f)
    (p : EuclideanSpace ℝ (Fin n)) (a : ℝ) :
    MongeAmpere.DetHessianGEFun U (fun x => u x - (⟪p, x⟫_ℝ + a)) f := by
  have key := detHessianGEFun_affine_image h (ContinuousLinearEquiv.refl ℝ _) 0 (-p) (-a) one_pos
  have e : (fun X => 1 * u ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))).symm
      (X - 0)) + (⟪-p, X⟫_ℝ + -a)) = fun x => u x - (⟪p, x⟫_ℝ + a) := by
    funext x
    simp only [sub_zero, ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl',
      id_eq, one_mul, inner_neg_left]
    ring
  have e2 : (fun X => (1 : ℝ) ^ n * ((ContinuousLinearEquiv.refl ℝ
      (EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det ^
        2)⁻¹ * f ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))).symm (X - 0))) = f := by
    funext x
    simp [det_id_eq_one']
  have e3 : (fun x => (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) x + 0) '' U =
      U := by
    simp
  convert key using 1
  · exact e3.symm
  · exact e.symm
  · exact e2.symm

/-- Subtracting an affine function preserves (S2) (Lemma A(b) with `T = id`, `c = 1`). -/
theorem detHessianLEFun_sub_affine {U : Set (EuclideanSpace ℝ (Fin n))}
    {u f : EuclideanSpace ℝ (Fin n) → ℝ} (h : MongeAmpere.DetHessianLEFun U u f)
    (p : EuclideanSpace ℝ (Fin n)) (a : ℝ) :
    MongeAmpere.DetHessianLEFun U (fun x => u x - (⟪p, x⟫_ℝ + a)) f := by
  have key := detHessianLEFun_affine_image h (ContinuousLinearEquiv.refl ℝ _) 0 (-p) (-a) one_pos
  have e : (fun X => 1 * u ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))).symm
      (X - 0)) + (⟪-p, X⟫_ℝ + -a)) = fun x => u x - (⟪p, x⟫_ℝ + a) := by
    funext x
    simp only [sub_zero, ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl',
      id_eq, one_mul, inner_neg_left]
    ring
  have e2 : (fun X => (1 : ℝ) ^ n * ((ContinuousLinearEquiv.refl ℝ
      (EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det ^
        2)⁻¹ * f ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))).symm (X - 0))) = f := by
    funext x
    simp [det_id_eq_one']
  have e3 : (fun x => (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) x + 0) '' U =
      U := by
    simp
  convert key using 1
  · exact e3.symm
  · exact e.symm
  · exact e2.symm

/-- A section of a nonnegative convex function `v` vanishing only at `x₀`: for `δ > 0` with
`closedBall x₀ δ ⊆ U`, there is `m > 0` with `m ≤ v` on `U \ B_δ(x₀)`. -/
theorem exists_pos_le_of_dist_le [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_conv : Convex ℝ U) {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ConvexOn ℝ U v)
    (hvc : ContinuousOn v U) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ U) (hv0 : v x₀ = 0)
    (hvpos : ∀ x ∈ U, x ≠ x₀ → 0 < v x) {δ : ℝ} (hδ : 0 < δ) (hδU : closedBall x₀ δ ⊆ U) :
    ∃ m > 0, ∀ x ∈ U, δ ≤ dist x x₀ → m ≤ v x := by
  have hsph : sphere x₀ δ ⊆ U := sphere_subset_closedBall.trans hδU
  obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_sphere x₀ δ).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hδ.le) (hvc.mono hsph)
  have hy₀ne : y₀ ≠ x₀ := by
    intro h
    rw [h, mem_sphere, dist_self] at hy₀
    exact hδ.ne' hy₀.symm
  refine ⟨v y₀, hvpos y₀ (hsph hy₀) hy₀ne, fun x hx hdist => ?_⟩
  have hd0 : 0 < dist x x₀ := hδ.trans_le hdist
  set t : ℝ := δ / dist x x₀
  have ht0 : 0 ≤ t := (div_pos hδ hd0).le
  have ht1 : t ≤ 1 := (div_le_one hd0).2 hdist
  set y := (1 - t) • x₀ + t • x
  have hyU : y ∈ U := hU_conv hx₀ hx (by linarith) ht0 (by ring)
  have hy : y ∈ sphere x₀ δ := by
    rw [mem_sphere, dist_eq_norm]
    have : y - x₀ = t • (x - x₀) := by simp only [y, smul_sub, sub_smul, one_smul]; abel
    rw [this, norm_smul, Real.norm_of_nonneg ht0, ← dist_eq_norm]
    exact div_mul_cancel₀ _ hd0.ne'
  have hconv := hv.2 hx₀ hx (by linarith : 0 ≤ 1 - t) ht0 (by ring)
  rw [smul_eq_mul, smul_eq_mul, hv0, mul_zero, zero_add] at hconv
  have hvx : 0 ≤ v x := by
    rcases eq_or_ne x x₀ with h | h
    · rw [h, hv0]
    · exact (hvpos x hx h).le
  calc v y₀ ≤ v y := hmin hy
    _ ≤ t * v x := hconv
    _ ≤ v x := mul_le_of_le_one_left hvx ht1

/-- **Localization** (`w2p:thm:L#localize`). -/
theorem exists_normalized_section [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hf_cont : ContinuousOn f U) (hf_pos : ∀ x ∈ U, 0 < f x) (hu_conv : ConvexOn ℝ U u)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ U) (hu_strict : StrictConvexAt U u x₀)
    (hu_ge : MongeAmpere.DetHessianGEFun U u f) (hu_le : MongeAmpere.DetHessianLEFun U u f) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (S : Set (EuclideanSpace ℝ (Fin n)))
      (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
      (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) (p : EuclideanSpace ℝ (Fin n)) (a : ℝ)
      (v : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen S ∧ x₀ ∈ S ∧ IsCompact (closure S) ∧ closure S ⊆ U ∧ 0 < c ∧
      (∀ x, u x = c⁻¹ * v (A x + b) + (⟪p, x⟫_ℝ + a)) ∧
      IsOpen ((fun x => A x + b) '' S) ∧ Convex ℝ ((fun x => A x + b) '' S) ∧
      ball 0 1 ⊆ (fun x => A x + b) '' S ∧ (fun x => A x + b) '' S ⊆ ball 0 n ∧
      ContinuousOn v (closure ((fun x => A x + b) '' S)) ∧
      ConvexOn ℝ ((fun x => A x + b) '' S) v ∧
      (∀ X ∈ frontier ((fun x => A x + b) '' S), v X = 0) ∧
      MongeAmpere.DetHessianGEFun ((fun x => A x + b) '' S) v (fun X => f (A.symm (X - b)) / f x₀) ∧
      MongeAmpere.DetHessianLEFun ((fun x => A x + b) '' S) v (fun X => f (A.symm (X - b)) / f x₀) ∧
      ∀ x ∈ closure S, |f x / f x₀ - 1| ≤ ε := by
  -- a supporting affine function `ℓ x = ⟪p₀, x⟫ + a₀` at `x₀`
  obtain ⟨p₀, hp₀⟩ := exists_isSupportingAt hU_open hu_conv hx₀
  set a₀ : ℝ := u x₀ - ⟪p₀, x₀⟫_ℝ
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun x => u x - (⟪p₀, x⟫_ℝ + a₀) with hw
  have hℓ : ∀ x, ⟪p₀, x⟫_ℝ + a₀ = u x₀ + ⟪p₀, x - x₀⟫_ℝ := fun x => by
    simp only [a₀, inner_sub_right]; ring
  have hwc : ConvexOn ℝ U w := convexOn_sub_inner_add_const hu_conv p₀ a₀
  have hucont : ContinuousOn u U := hu_conv.continuousOn hU_open
  have hwcont : ContinuousOn w U :=
    hucont.sub ((continuous_const.inner continuous_id).add continuous_const).continuousOn
  have hw0 : w x₀ = 0 := by simp only [hw, hℓ, sub_self, inner_zero_right, add_zero]
  have hwnn : ∀ x ∈ U, 0 ≤ w x := fun x hx => by
    simp only [hw, hℓ]; linarith [hp₀ x hx]
  have hwpos : ∀ x ∈ U, x ≠ x₀ → 0 < w x := fun x hx hne => by
    refine (hwnn x hx).lt_of_ne fun h => hne ?_
    have hmem : x ∈ {x ∈ U | u x = u x₀ + ⟪p₀, x - x₀⟫_ℝ} := ⟨hx, by
      have : w x = 0 := h.symm
      simp only [hw, hℓ] at this; linarith⟩
    rw [hu_strict p₀ hp₀] at hmem
    exact hmem
  -- radii
  obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.isOpen_iff.1 hU_open x₀ hx₀
  have hfx₀ : 0 < f x₀ := hf_pos x₀ hx₀
  obtain ⟨δ₁, hδ₁, hfδ⟩ := Metric.continuousOn_iff.1 hf_cont x₀ hx₀ (ε * f x₀) (by positivity)
  set δ : ℝ := min (r₀ / 2) (δ₁ / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδU : closedBall x₀ δ ⊆ U := (closedBall_subset_ball (by
    have := min_le_left (r₀ / 2) (δ₁ / 2); linarith)).trans hr₀U
  obtain ⟨m, hm, hmle⟩ := exists_pos_le_of_dist_le hU_conv hwc hwcont hx₀ hw0 hwpos hδ hδU
  -- the section
  set h : ℝ := m / 2
  have hh : 0 < h := by positivity
  set S : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ U | w x < h} with hS
  have hSball : S ⊆ ball x₀ δ := fun x hx => by
    by_contra hnot
    rw [mem_ball, not_lt] at hnot
    have h1 := hmle x hx.1 hnot
    have h2 : w x < m / 2 := hx.2
    linarith
  have hSo : IsOpen S := hwcont.isOpen_inter_preimage hU_open isOpen_Iio
  have hx₀S : x₀ ∈ S := ⟨hx₀, by rw [hw0]; exact hh⟩
  have hScl : closure S ⊆ closedBall x₀ δ :=
    closure_minimal (hSball.trans ball_subset_closedBall) isClosed_closedBall
  have hSU : closure S ⊆ U := hScl.trans hδU
  have hSK : IsCompact (closure S) := (isCompact_closedBall x₀ δ).of_isClosed_subset
    isClosed_closure hScl
  have hSconv : Convex ℝ S := hwc.convex_lt h
  have hwle : ∀ x ∈ closure S, w x ≤ h := by
    have hcl : IsClosed {x ∈ closedBall x₀ δ | w x ≤ h} :=
      (hwcont.mono hδU).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic
    have : closure S ⊆ {x ∈ closedBall x₀ δ | w x ≤ h} :=
      closure_minimal (fun x hx => ⟨hSball.trans ball_subset_closedBall hx, hx.2.le⟩) hcl
    exact fun x hx => (this hx).2
  have hwfr : ∀ x ∈ frontier S, w x = h := fun x hx => by
    refine le_antisymm (hwle x hx.1) ?_
    by_contra hlt
    exact hx.2 (by rw [hSo.interior_eq]; exact ⟨hSU hx.1, not_le.1 hlt⟩)
  have hfS : ∀ x ∈ closure S, |f x / f x₀ - 1| ≤ ε := fun x hx => by
    have hd : dist x x₀ < δ₁ := by
      have := hScl hx
      rw [mem_closedBall] at this
      have := min_le_right (r₀ / 2) (δ₁ / 2)
      linarith
    have := hfδ x (hSU hx) hd
    rw [Real.dist_eq] at this
    rw [show f x / f x₀ - 1 = (f x - f x₀) / f x₀ by field_simp, abs_div,
      abs_of_pos hfx₀, div_le_iff₀ hfx₀]
    exact this.le
  -- the normalization (F. John)
  have hSi : (interior (closure S)).Nonempty := ⟨x₀, interior_mono subset_closure
    (hSo.interior_eq.symm ▸ hx₀S)⟩
  obtain ⟨A, b, hdet, hin, hout⟩ := exists_john_normalization hSK hSconv.closure hSi
  set T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => A x + b with hT
  have hintS : interior (closure S) = S := by
    rw [hSconv.interior_closure_eq_interior_of_nonempty_interior
      (by rw [hSo.interior_eq]; exact ⟨x₀, hx₀S⟩), hSo.interior_eq]
  have hTS : T '' S = interior (T '' closure S) := by
    rw [← affine_image_interior, hintS]
  set d : ℝ := (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det
  set c : ℝ := (d ^ 2 / f x₀) ^ ((n : ℝ)⁻¹)
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hcn : c ^ n = d ^ 2 / f x₀ :=
    Real.rpow_inv_natCast_pow (by positivity) (NeZero.ne n)
  set v : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun X => c * w (A.symm (X - b)) + (⟪(0 : EuclideanSpace ℝ (Fin n)), X⟫_ℝ + -(c * h)) with hv
  have hvT : ∀ x, v (T x) = c * (w x - h) := fun x => by
    simp only [hv, hT, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply,
      inner_zero_left]
    ring
  have hfun : (fun X => c ^ n * (d ^ 2)⁻¹ * f (A.symm (X - b))) =
      fun X => f (A.symm (X - b)) / f x₀ := by
    funext X
    rw [hcn]
    field_simp
  refine ⟨S, A, b, c, p₀, a₀ + h, v, hSo, hx₀S, hSK, hSU, hc, fun x => ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, hfS⟩
  · rw [hvT x, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    simp only [hw]
    ring
  · exact (affineImageHomeomorph A b).isOpenMap S hSo
  · exact convex_image_equiv_add_const A b hSconv
  · rw [hTS]
    exact interior_maximal hin isOpen_ball
  · rw [hTS]
    refine (interior_mono hout).trans ?_
    rw [interior_closedBall _ (by exact_mod_cast NeZero.ne n)]
  · rw [← affine_image_closure]
    have hinv : ContinuousOn (fun X => A.symm (X - b)) (T '' closure S) :=
      (A.symm.continuous.comp (continuous_id.sub continuous_const)).continuousOn
    have hmaps : MapsTo (fun X => A.symm (X - b)) (T '' closure S) (closure S) := by
      rintro _ ⟨x, hx, rfl⟩
      simpa [hT] using hx
    refine ContinuousOn.add (continuousOn_const.mul ((hwcont.mono hSU).comp hinv hmaps)) ?_
    exact ((continuous_const.inner continuous_id).add continuous_const).continuousOn
  · exact convexOn_affine_image (hwc.subset (subset_closure.trans hSU) hSconv) A b 0 (-(c * h)) hc
  · rw [← affine_image_frontier]
    rintro _ ⟨x, hx, rfl⟩
    rw [hvT, hwfr x hx, sub_self, mul_zero]
  · have key := detHessianGEFun_affine_image
      (detHessianGEFun_mono hSo (subset_closure.trans hSU)
        (detHessianGEFun_sub_affine hu_ge p₀ a₀)) A b 0 (-(c * h)) hc
    rw [hfun] at key
    exact key
  · have key := detHessianLEFun_affine_image
      (detHessianLEFun_mono hSo (subset_closure.trans hSU)
        (detHessianLEFun_sub_affine hu_le p₀ a₀)) A b 0 (-(c * h)) hc
    rw [hfun] at key
    exact key

end MongeAmpere

end
