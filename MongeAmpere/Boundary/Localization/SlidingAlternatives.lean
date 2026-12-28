/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.NormalizingFrame
public import MongeAmpere.Boundary.Localization.WidthBoundInfiniteWeights

/-!
# Lemma 5.6: the two alternatives at one height

Savin, proof of Lemma 5.6 (p. 22–23). Fix a height `h` and a normalization `L` of `S_h`
(`NormFrame`), so that `w = h⁻¹ u ∘ L` is in the class (`IsClassD.rescale`), with weights `wt`.

* `slide_of_frame`: if all finite weights of `w` are `≤ C₁`, the sliding
  `ℓ = -P_y + L P_y L⁻¹` (with `P_y` the projection on the `y`-coordinates, `yProj`) satisfies
  `|x + ℓ x| ≤ C₁ R h^{1/2} + |z| + x_n` on `S_h`.
* `bOf_le_of_frame`, `bOf_gt_of_frame`: `b_u(h) ≤ θR h^{-1/2}`, while a point of `S_{h̃}(w)`
  with `x_n > K h̃^{1/2}` gives `b_u(h h̃) > θK h^{-1/2}`. This is Savin's doubling
  `b_u(h h̃) ≥ 2 b_u(h)` (p. 23) when `K = 2R`.
-/

public section

open Set Filter Topology Metric MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace

namespace MongeAmpere.LocalizationClass

open MongeAmpere.BoundaryViscosity

variable {m : ℕ} {μ lam Lam : ℝ} {a : Fin m → EReal} {Ω : Set (Ep m)} {u : Ep m → ℝ}
  {φ : Ep m → EReal} {G : Set (Ep m)}

/-! ### The projection on the `y`-coordinates -/

open Classical in
/-- The projection on the `y`-coordinates (finite weight). -/
@[expose] noncomputable def yProj (a : Fin m → EReal) : Ep m →L[ℝ] Ep m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun i => if IsYIdx a i then x i else 0)
      map_add' := fun x y => by
        ext i; by_cases hi : IsYIdx a i <;> simp [hi]
      map_smul' := fun c x => by
        ext i; by_cases hi : IsYIdx a i <;> simp [hi] }

open Classical in
theorem yProj_apply (a : Fin m → EReal) (x : Ep m) (i : Fin (m + 1)) :
    yProj a x i = if IsYIdx a i then x i else 0 := rfl

theorem not_isYIdx_last (a : Fin m → EReal) : ¬IsYIdx a (Fin.last m) := by
  rintro ⟨j, -, hj⟩
  exact Fin.castSucc_ne_last j hj.symm

theorem isYIdx_castSucc {a : Fin m → EReal} {j : Fin m} : IsYIdx a (Fin.castSucc j) ↔ a j ≠ ⊤ := by
  constructor
  · rintro ⟨j', hj', h⟩
    rwa [Fin.castSucc_inj.1 h]
  · exact fun h => ⟨j, h, rfl⟩

theorem isY_yProj (a : Fin m → EReal) (x : Ep m) : IsY a (yProj a x) := by
  refine ⟨?_, fun j hj => ?_⟩
  · change yProj a x (Fin.last m) = 0
    simp [yProj_apply, not_isYIdx_last]
  · simp [yProj_apply, isYIdx_castSucc, hj]

theorem yProj_of_isY {v : Ep m} (hv : IsY a v) : yProj a v = v := by
  ext i
  rw [yProj_apply]
  split_ifs with hi
  · rfl
  · exact (apply_eq_zero_of_isY hv hi).symm

theorem norm_yProj_le (a : Fin m → EReal) (x : Ep m) : ‖yProj a x‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [yProj_apply]
  split_ifs
  · exact le_rfl
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity

theorem sub_yProj (a : Fin m → EReal) (x : Ep m) : x - yProj a x = zPart a x + xn x • en m := by
  ext i
  induction i using Fin.lastCases with
  | last =>
    have hz : ¬∃ j, a j = ⊤ ∧ Fin.last m = Fin.castSucc j := by
      rintro ⟨j, -, hj⟩
      exact Fin.castSucc_ne_last j hj.symm
    have he : en m (Fin.last m) = 1 := xn_en
    simp [yProj_apply, zPart_apply, not_isYIdx_last, hz, he, xn]
  | cast j =>
    have he : en m (Fin.castSucc j) = 0 := en_castSucc j
    by_cases hj : a j = ⊤
    · simp [yProj_apply, zPart_apply, isYIdx_castSucc, hj, he]
    · simp [yProj_apply, zPart_apply, isYIdx_castSucc, hj, he]

theorem norm_sub_yProj_le (a : Fin m → EReal) (x : Ep m) :
    ‖x - yProj a x‖ ≤ ‖zPart a x‖ + |xn x| := by
  rw [sub_yProj]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_en, mul_one, Real.norm_eq_abs]

theorem isY_add {v w : Ep m} (hv : IsY a v) (hw : IsY a w) : IsY a (v + w) := by
  refine ⟨by rw [xn_add, hv.1, hw.1, add_zero], fun j hj => ?_⟩
  change v (Fin.castSucc j) + w (Fin.castSucc j) = 0
  rw [hv.2 j hj, hw.2 j hj, add_zero]

/-! ### The good alternative: a sliding -/

/-- **Savin p. 23** (the case of bounded weights): if the finite weights of `w = h⁻¹ u ∘ L` are
bounded by `C₁`, the sliding `ℓ = -P_y + L P_y L⁻¹` maps `S_h` into a ball of radius
`C₁ R h^{1/2} + |z| + x_n`. -/
theorem slide_of_frame {h : ℝ} {L : Ep m ≃L[ℝ] Ep m} {wt : Fin m → ℝ} {θ r R : ℝ}
    (hF : NormFrame a (sect Ω u h) h L wt θ r R) (hh : 0 < h) {C₁ : ℝ}
    (hfin : ∀ v, finSq (wtE a wt) v ≤ C₁ ^ 2 * ‖v‖ ^ 2) :
    ∃ ℓ : Ep m →L[ℝ] Ep m, IsSliding a ℓ ∧ ∀ x ∈ sect Ω u h,
      ‖x + ℓ x‖ ≤ |C₁| * |R| * Real.sqrt h + ‖zPart a x‖ + |xn x| := by
  set Lc : Ep m →L[ℝ] Ep m := L.toContinuousLinearMap with hLc
  set Li : Ep m →L[ℝ] Ep m := L.symm.toContinuousLinearMap with hLi
  refine ⟨-yProj a + Lc.comp ((yProj a).comp Li), ⟨fun x => ?_, fun x hx => ?_⟩, fun x hx => ?_⟩
  · change IsY a (-yProj a x + L (yProj a (L.symm x)))
    exact isY_add (by simpa using isY_smul (isY_yProj a x) (-1))
      (hF.isY_map _ (isY_yProj a _))
  · change -yProj a x + L (yProj a (L.symm x)) = 0
    rw [yProj_of_isY hx, yProj_of_isY (hF.isY_symm x hx), L.apply_symm_apply, neg_add_cancel]
  · change ‖x + (-yProj a x + L (yProj a (L.symm x)))‖ ≤ _
    have hξ : L.symm x ∈ L ⁻¹' sect Ω u h := by
      change L (L.symm x) ∈ sect Ω u h
      rwa [L.apply_symm_apply]
    have hR := mem_ball_zero_iff.1 (hF.sub_ball hξ)
    set v := yProj a (L.symm x) with hv
    have hvR : ‖v‖ ≤ |R| := (norm_yProj_le a _).trans (hR.le.trans (le_abs_self R))
    have hsq : ‖L v‖ ^ 2 ≤ (|C₁| * |R| * Real.sqrt h) ^ 2 := by
      rw [hF.norm_sq v (isY_yProj a _), mul_pow, mul_pow, sq_abs, sq_abs, Real.sq_sqrt hh.le]
      have h1 := hfin v
      have h2 : ‖v‖ ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs R]; exact pow_le_pow_left₀ (norm_nonneg _) hvR 2
      have h3 : C₁ ^ 2 * ‖v‖ ^ 2 ≤ C₁ ^ 2 * R ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      nlinarith
    have hLv : ‖L v‖ ≤ |C₁| * |R| * Real.sqrt h :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
    have heq : x + (-yProj a x + L v) = (x - yProj a x) + L v := by abel
    rw [heq]
    have := norm_sub_yProj_le a x
    calc ‖x - yProj a x + L v‖ ≤ ‖x - yProj a x‖ + ‖L v‖ := norm_add_le _ _
      _ ≤ _ := by linarith

/-! ### The bad alternative: doubling of `b_u` -/

/-- `b_u(h) ≤ θR h^{-1/2}`: the section `S_h` is `L(B_R)`-bounded in `x_n`. -/
theorem bOf_le_of_frame {h : ℝ} {L : Ep m ≃L[ℝ] Ep m} {wt : Fin m → ℝ} {θ r R : ℝ}
    (hF : NormFrame a (sect Ω u h) h L wt θ r R) :
    bOf Ω u h ≤ θ * |R| / Real.sqrt h := by
  rw [bOf]
  gcongr
  refine Real.sSup_le ?_ (mul_nonneg hF.θ_pos.le (abs_nonneg R))
  rintro _ ⟨x, hx, rfl⟩
  have hξ : L.symm x ∈ L ⁻¹' sect Ω u h := by
    change L (L.symm x) ∈ sect Ω u h
    rwa [L.apply_symm_apply]
  have hR := mem_ball_zero_iff.1 (hF.sub_ball hξ)
  have hxn : xn x = θ * xn (L.symm x) := by rw [← hF.xn_map, L.apply_symm_apply]
  rw [hxn]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    ((abs_xn_le_norm _).trans (hR.le.trans (le_abs_self R)))) hF.θ_pos.le

/-- A point of `S_{h̃}(w)`, `w = h⁻¹ u ∘ L`, with `x_n > K h̃^{1/2}` gives
`b_u(h h̃) > θK h^{-1/2}`. -/
theorem bOf_gt_of_frame (hD : IsClassD μ 0 lam Lam a Ω u φ G) {h : ℝ}
    {L : Ep m ≃L[ℝ] Ep m} {wt : Fin m → ℝ} {θ r R : ℝ}
    (hF : NormFrame a (sect Ω u h) h L wt θ r R) (hh : 0 < h) {h' K : ℝ} (hh' : 0 < h')
    (hh'1 : h' ≤ 1) {x : Ep m} (hx : x ∈ sect (L ⁻¹' sect Ω u h) (fun x => h⁻¹ * u (L x)) h')
    (hxn : K * Real.sqrt h' < xn x) :
    θ * K / Real.sqrt h < bOf Ω u (h * h') := by
  rw [sect_rescale L hh hh'1] at hx
  have hs := Real.sqrt_pos.2 hh
  have hs' := Real.sqrt_pos.2 hh'
  rw [bOf, Real.sqrt_mul hh.le, lt_div_iff₀ (mul_pos hs hs')]
  have e : θ * K / Real.sqrt h * (Real.sqrt h * Real.sqrt h') = θ * (K * Real.sqrt h') := by
    field_simp
  rw [e]
  calc θ * (K * Real.sqrt h') < θ * xn x := mul_lt_mul_of_pos_left hxn hF.θ_pos
    _ = xn (L x) := (hF.xn_map x).symm
    _ ≤ sSup (xn '' sect Ω u (h * h')) := le_csSup (hD.bddAbove_xn_sect _) ⟨L x, hx, rfl⟩

end MongeAmpere.LocalizationClass

end
