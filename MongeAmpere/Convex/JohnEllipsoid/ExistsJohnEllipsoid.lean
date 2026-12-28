/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Convex.JohnEllipsoid.PerturbedEllipsoid
public import MongeAmpere.Convex.JohnEllipsoid.PolarDecomposition

/-!
# John's theorem with constant `d`

For `K ⊆ ℝ^d` bounded, open, convex and nonempty there are `c ∈ ℝ^d` and a symmetric positive
definite `A` with `c + A(B₁) ⊆ K ⊆ c + d·A(B₁)`.

Route: `(c, S)` maximizing `det S` among `c + S(B̄₁) ⊆ \bar K` (`exists_isMaxOn_det_johnFeasible`)
has `\bar K ⊆ c + S(B̄_d)` by the perturbation step (`norm_le_of_isMaxOn_det`); the polar
decomposition replaces `S` by `A = (S Sᵀ)^{1/2}` (`exists_posDef_image_norm_preimage_eq`); open
balls follow from `K` open and convex.

* `exists_john_ellipsoid_closure`: `c + A(B̄₁) ⊆ \bar K ⊆ c + A(B̄_d)`;
* `exists_john_ellipsoid`: `c + A(B₁) ⊆ K ⊆ c + A(B_d)`.

The hypotheses `0 < d` and `K` nonempty are added to the usual ones (`K` bounded open convex):
without them the statement fails (for `d = 0`, `B_d = ∅`; for `K = ∅` there is no ellipsoid in
`K`).
-/

@[expose] public section

open Set Metric
open scoped RealInnerProductSpace

namespace MongeAmpere

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

set_option hygiene false in
local notation "toE" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)

/-- `M⁻¹ (M z) = z` for `det M ≠ 0`. -/
theorem toEuclideanCLM_inv_apply_apply {M : Mat} (hM : M.det ≠ 0) (z : E) :
    toE M⁻¹ (toE M z) = z := by
  change (toE M⁻¹ * toE M) z = z
  rw [← map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM), map_one]
  rfl

/-- `M (M⁻¹ z) = z` for `det M ≠ 0`. -/
theorem toEuclideanCLM_apply_inv_apply {M : Mat} (hM : M.det ≠ 0) (z : E) :
    toE M (toE M⁻¹ z) = z := by
  change (toE M * toE M⁻¹) z = z
  rw [← map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hM), map_one]
  rfl

/-- The affine map `z ↦ c + M z`, `det M ≠ 0`, as a homeomorphism. -/
noncomputable def affineMatrixHomeomorph (c : E) {M : Mat} (hM : M.det ≠ 0) : E ≃ₜ E where
  toFun z := c + toE M z
  invFun y := toE M⁻¹ (y - c)
  left_inv z := by simp only [add_sub_cancel_left, toEuclideanCLM_inv_apply_apply hM]
  right_inv y := by simp only [toEuclideanCLM_apply_inv_apply hM, add_sub_cancel]
  continuous_toFun := continuous_const.add (toE M).continuous
  continuous_invFun := (toE M⁻¹).continuous.comp (continuous_id.sub continuous_const)

/-- `affineMatrixHomeomorph c hM z = c + M z`. -/
theorem affineMatrixHomeomorph_apply (c : E) {M : Mat} (hM : M.det ≠ 0) (z : E) :
    affineMatrixHomeomorph c hM z = c + toE M z :=
  rfl

/-- Closed balls centred at `0` are preimages under the norm. -/
theorem closedBall_zero_eq_preimage (r : ℝ) : closedBall (0 : E) r = (‖·‖) ⁻¹' Iic r := by
  ext z; simp

/-- Open balls centred at `0` are preimages under the norm. -/
theorem ball_zero_eq_preimage (r : ℝ) : ball (0 : E) r = (‖·‖) ⁻¹' Iio r := by
  ext z; simp

/-- **John's theorem, closed form.** Let `0 < d` and `K ⊆ ℝ^d` bounded, open, convex and
nonempty. There are `c` and `A` symmetric positive definite with
`c + A(B̄₁) ⊆ \bar K ⊆ c + A(B̄_d)`. -/
theorem exists_john_ellipsoid_closure (hd : 0 < d) {K : Set E} (hKo : IsOpen K)
    (hKb : Bornology.IsBounded K) (hKc : Convex ℝ K) (hKn : K.Nonempty) :
    ∃ (c : E) (A : Mat), A.PosDef ∧
      (fun z => c + toE A z) '' closedBall 0 1 ⊆ closure K ∧
      closure K ⊆ (fun z => c + toE A z) '' closedBall 0 (d : ℝ) := by
  set C := closure K
  have hCc : IsCompact C := Metric.isCompact_of_isClosed_isBounded isClosed_closure hKb.closure
  obtain ⟨x₀, hx₀⟩ := hKn
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hKo x₀ hx₀
  have hball' : closedBall x₀ (r / 2) ⊆ C :=
    (closedBall_subset_ball (by linarith)).trans (hball.trans subset_closure)
  have hfeas0 := smul_one_mem_johnFeasible (by linarith) hball'
  obtain ⟨⟨c, S⟩, hp, hmax⟩ := exists_isMaxOn_det_johnFeasible hCc ⟨_, hfeas0⟩
  have hS : 0 < S.det := by
    have h := hmax hfeas0
    change ((r / 2) • (1 : Mat)).det ≤ S.det at h
    rw [det_smul_one] at h
    exact (pow_pos (by linarith) d).trans_le h
  have hout : ∀ y ∈ C, y ∈ (fun z => c + toE S z) '' closedBall 0 (d : ℝ) := by
    intro y hy
    have hy' : c + toE S (toE S⁻¹ (y - c)) ∈ C := by
      rwa [toEuclideanCLM_apply_inv_apply hS.ne', add_sub_cancel]
    refine ⟨toE S⁻¹ (y - c), mem_closedBall_zero_iff.2
      (norm_le_of_isMaxOn_det hd hKc.closure isClosed_closure hp hmax hS hy'), ?_⟩
    simp only [toEuclideanCLM_apply_inv_apply hS.ne', add_sub_cancel]
  obtain ⟨A, hA, hSA⟩ := exists_posDef_image_norm_preimage_eq hS.ne'
  have himg : ∀ R : Set ℝ, (fun z => c + toE S z) '' ((‖·‖) ⁻¹' R) =
      (fun z => c + toE A z) '' ((‖·‖) ⁻¹' R) := fun R => by
    rw [show (fun z => c + toE S z) = (c + ·) ∘ toE S from rfl,
      show (fun z => c + toE A z) = (c + ·) ∘ toE A from rfl, image_comp, image_comp, hSA R]
  refine ⟨c, A, hA, ?_, ?_⟩
  · rw [closedBall_zero_eq_preimage, ← himg, ← closedBall_zero_eq_preimage]
    rintro _ ⟨z, hz, rfl⟩
    exact hp z hz
  · rw [closedBall_zero_eq_preimage, ← himg, ← closedBall_zero_eq_preimage]
    exact hout

/-- **John's theorem** (exact constant `d`). Let `0 < d` and
`K ⊆ ℝ^d` bounded, open, convex and nonempty.
There are `c ∈ ℝ^d` and a symmetric positive definite matrix `A` with
`c + A(B₁) ⊆ K ⊆ c + A(B_d) = c + d·A(B₁)`. -/
theorem exists_john_ellipsoid (hd : 0 < d) {K : Set E} (hKo : IsOpen K)
    (hKb : Bornology.IsBounded K) (hKc : Convex ℝ K) (hKn : K.Nonempty) :
    ∃ (c : E) (A : Mat), A.PosDef ∧
      (fun z => c + toE A z) '' ball 0 1 ⊆ K ∧
      K ⊆ (fun z => c + toE A z) '' ball 0 (d : ℝ) := by
  obtain ⟨c, A, hA, hin, hout⟩ := exists_john_ellipsoid_closure hd hKo hKb hKc hKn
  have hAdet : A.det ≠ 0 := hA.det_pos.ne'
  set h := affineMatrixHomeomorph c hAdet
  have hh : (fun z => c + toE A z) = h := rfl
  have hint : interior (closure K) = K := by
    rw [hKc.interior_closure_eq_interior_of_nonempty_interior (by rwa [hKo.interior_eq]),
      hKo.interior_eq]
  refine ⟨c, A, hA, ?_, ?_⟩
  · rw [← hint]
    refine interior_maximal ((image_mono ball_subset_closedBall).trans hin) ?_
    rw [hh]
    exact h.isOpenMap _ isOpen_ball
  · have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [hh, ← interior_closedBall (0 : E) hd0, h.image_interior]
    exact interior_maximal (subset_closure.trans (hh ▸ hout)) hKo

end MongeAmpere

end
