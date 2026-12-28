/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import MongeAmpere.Viscosity.StrictComparison
public import MongeAmpere.Viscosity.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Ellipsoids in sections and chords

The separation argument replaces Savin's volume bound `|S_h| ≤ C h^{n/2}` ([S] (4.4), used in the
proof of Prop. 3.2) by its pointwise form on an ellipsoid, which needs no measure theory:

* `lam_mul_det_sq_le`: if `det D²w ≥ λ > 0` in `U` (viscosity sense), `w ≤ h` on a closed
  ellipsoid `X₀ + A(B̄₁) ⊆ U` and `w(X₀) ≥ 0`, then `λ (det A)² ≤ (2h)ⁿ` (the library's
  Lemma 2A `le_neg_rpow_div_two_of_detHessianGE_ball` after the affine change of variables
  `DetHessianGE.affine_image`);
* `det_smul_id_add_rankOne`: `det (c I + a ⊗ b) = c^{n-1} (c + ⟪b, a⟫)` (matrix determinant
  lemma), to compute `det A` for the ellipsoids used;
* `exists_frontier_of_mem_of_notMem`, `apply_le_of_chord`: every chord through a point `X` of a
  bounded open convex `Ω` ends on `∂Ω`, so a function convex on `Ω̄` is bounded at `X` by its
  values on `∂Ω` along any line through `X`.
-/

public section

open Set Metric
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundarySeparation

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-! ### Rank-one determinants -/

/-- **Matrix determinant lemma** for `I + a ⊗ b` (`ξ ↦ ξ + ⟪b, ξ⟫ a`). -/
theorem det_id_add_rankOne (a b : E d) :
    LinearMap.det (LinearMap.id + (innerₛₗ ℝ b).smulRight a) = 1 + ⟪b, a⟫ := by
  classical
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis]
  have hM : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (LinearMap.id + (innerₛₗ ℝ b).smulRight a) =
      1 + Matrix.replicateCol Unit (fun i => a i) * Matrix.replicateRow Unit (fun j => b j) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp [Matrix.one_apply, EuclideanSpace.inner_single_right, Matrix.mul_apply, mul_comm]
  rw [hM, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- `det (c I + a ⊗ b) = c^{d-1} (c + ⟪b, a⟫)` for `c ≠ 0`, `1 ≤ d`. -/
theorem det_smul_id_add_rankOne (hd : 1 ≤ d) {c : ℝ} (hc : c ≠ 0) (a b : E d) :
    LinearMap.det (c • LinearMap.id + (innerₛₗ ℝ b).smulRight a) =
      c ^ (d - 1) * (c + ⟪b, a⟫) := by
  have e : c • LinearMap.id + (innerₛₗ ℝ b).smulRight a =
      c • (LinearMap.id + (innerₛₗ ℝ b).smulRight (c⁻¹ • a)) := by
    ext ξ
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply, smul_add]
    rw [smul_comm c, smul_smul c c⁻¹, mul_inv_cancel₀ hc, one_smul]
  rw [e, LinearMap.det_smul, det_id_add_rankOne, finrank_euclideanSpace_fin,
    inner_smul_right]
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  rw [pow_succ, Nat.add_sub_cancel, mul_assoc, mul_add, mul_one, ← mul_assoc c, mul_inv_cancel₀ hc,
    one_mul]

/-! ### The ellipsoid bound -/

/-- **Pointwise volume bound on an ellipsoid.** If `det D²w ≥ λ > 0` in the open set `U` in the
viscosity sense, `w` is continuous on `U`, the closed ellipsoid `X₀ + A(B̄₁)` lies in `U`, `w ≤ h`
on it and `w(X₀) ≥ 0`, then `λ (det A)² ≤ (2h)ⁿ`. -/
theorem lam_mul_det_sq_le_of_equiv [NeZero d] {U : Set (E d)}
    {w : (E d) → ℝ} {lam h : ℝ} (hlam : 0 < lam) (hGE : MongeAmpere.DetHessianGE U w lam)
    (hwc : ContinuousOn w U) (A : (E d) ≃L[ℝ] E d) (X₀ : E d)
    (hsub : ∀ ξ ∈ closedBall (0 : E d) 1, X₀ + A ξ ∈ U)
    (hle : ∀ ξ ∈ closedBall (0 : E d) 1, w (X₀ + A ξ) ≤ h) (h0 : 0 ≤ w X₀) :
    lam * ((A : (E d) →L[ℝ] E d).det) ^ 2 ≤ (2 * h) ^ d := by
  have hdet : (A : (E d) →L[ℝ] E d).det ≠ 0 := by
    have := MongeAmpere.det_continuousLinearEquiv_ne_zero A
    exact this
  set B := A.symm with hB
  have key := hGE.affine_image B (-(B X₀)) 0 (-h) one_pos
  have hfun : (fun X => 1 * w (B.symm (X - -(B X₀))) + (⟪(0 : E d), X⟫ + -h)) =
      fun ξ => w (X₀ + A ξ) - h := by
    funext ξ
    simp only [hB, ContinuousLinearEquiv.symm_symm, sub_neg_eq_add, map_add,
      ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, zero_add, one_mul]
    rw [add_comm (A ξ) X₀]
    ring
  rw [hfun] at key
  have hball : ball (0 : E d) 1 ⊆ (fun x => B x + -(B X₀)) '' U := by
    intro ξ hξ
    refine ⟨X₀ + A ξ, hsub ξ (ball_subset_closedBall hξ), ?_⟩
    simp [hB]
  have key2 := key.mono isOpen_ball hball
  have hconst : lam * 1 ^ d / ((B : (E d) →L[ℝ] E d).det) ^ 2 =
      lam * ((A : (E d) →L[ℝ] E d).det) ^ 2 := by
    rw [hB, ContinuousLinearEquiv.det_coe_symm, one_pow, mul_one, inv_pow, div_inv_eq_mul]
  rw [hconst] at key2
  have hlam' : 0 < lam * ((A : (E d) →L[ℝ] E d).det) ^ 2 := by positivity
  have hcont : ContinuousOn (fun ξ => w (X₀ + A ξ) - h) (closedBall (0 : E d) 1) := by
    refine ContinuousOn.sub ?_ continuousOn_const
    refine hwc.comp (by fun_prop) fun ξ hξ => hsub ξ hξ
  have hc := MongeAmpere.le_neg_rpow_div_two_of_detHessianGE_ball hlam' hcont
    (fun ξ hξ => by
      have := hle ξ (sphere_subset_closedBall hξ)
      linarith) key2
  simp only [map_zero, add_zero] at hc
  set L := lam * ((A : (E d) →L[ℝ] E d).det) ^ 2 with hL
  have hroot : L ^ (1 / (d : ℝ)) ≤ 2 * h := by linarith
  have hpow : (L ^ (1 / (d : ℝ))) ^ d = L := by
    rw [one_div]
    exact Real.rpow_inv_natCast_pow hlam'.le (NeZero.ne d)
  rw [← hpow]
  exact pow_le_pow_left₀ (Real.rpow_nonneg hlam'.le _) hroot d

/-- `lam_mul_det_sq_le_of_equiv` for a linear map `A` with `det A ≠ 0`. -/
theorem lam_mul_det_sq_le [NeZero d] {U : Set (E d)}
    {w : (E d) → ℝ} {lam h : ℝ} (hlam : 0 < lam) (hGE : MongeAmpere.DetHessianGE U w lam)
    (hwc : ContinuousOn w U) (A : (E d) →ₗ[ℝ] E d) (hA : LinearMap.det A ≠ 0) (X₀ : E d)
    (hsub : ∀ ξ ∈ closedBall (0 : E d) 1, X₀ + A ξ ∈ U)
    (hle : ∀ ξ ∈ closedBall (0 : E d) 1, w (X₀ + A ξ) ≤ h) (h0 : 0 ≤ w X₀) :
    lam * (LinearMap.det A) ^ 2 ≤ (2 * h) ^ d := by
  have := lam_mul_det_sq_le_of_equiv hlam hGE hwc
    (LinearMap.equivOfDetNeZero A hA).toContinuousLinearEquiv X₀ hsub hle h0
  exact this

/-! ### Chords -/

/-- A segment from a point of an open set `Ω` to a point outside meets `∂Ω`. -/
theorem exists_frontier_of_mem_of_notMem {Ω : Set (E d)} (hΩo : IsOpen Ω) {X Y : E d}
    (hX : X ∈ Ω) (hY : Y ∉ Ω) : ∃ t ∈ Icc (0 : ℝ) 1, X + t • (Y - X) ∈ frontier Ω := by
  set p : ℝ → E d := fun t => X + t • (Y - X) with hp
  have hpc : Continuous p := by simp only [hp]; fun_prop
  set f : ℝ → ℝ := fun t => infDist (p t) Ωᶜ - infDist (p t) Ω with hf
  have hfc : Continuous f :=
    ((continuous_infDist_pt _).comp hpc).sub ((continuous_infDist_pt _).comp hpc)
  have hΩne : Ω.Nonempty := ⟨X, hX⟩
  have hΩcne : (Ωᶜ).Nonempty := ⟨Y, hY⟩
  have hf0 : 0 < f 0 := by
    simp only [hf, hp, zero_smul, add_zero]
    rw [infDist_zero_of_mem hX]
    have : X ∉ closure Ωᶜ := by
      rw [hΩo.isClosed_compl.closure_eq]; exact fun hm => hm hX
    have := (infDist_pos_iff_notMem_closure hΩcne).1 this
    linarith
  have hf1 : f 1 ≤ 0 := by
    simp only [hf, hp, one_smul, add_sub_cancel]
    rw [infDist_zero_of_mem (show Y ∈ Ωᶜ from hY)]
    linarith [infDist_nonneg (x := Y) (s := Ω)]
  obtain ⟨t, ht, hft⟩ : ∃ t ∈ Icc (0 : ℝ) 1, f t = 0 := by
    have := intermediate_value_Icc' zero_le_one hfc.continuousOn
    exact this ⟨hf1, hf0.le⟩
  refine ⟨t, ht, ?_⟩
  have hnot : p t ∉ Ω := fun hm => by
    have h1 : infDist (p t) Ω = 0 := infDist_zero_of_mem hm
    have : p t ∉ closure Ωᶜ := by
      rw [hΩo.isClosed_compl.closure_eq]; exact fun hc => hc hm
    have h2 := (infDist_pos_iff_notMem_closure hΩcne).1 this
    simp only [hf] at hft
    linarith
  have h1 : infDist (p t) Ωᶜ = 0 := infDist_zero_of_mem hnot
  have h2 : infDist (p t) Ω = 0 := by simp only [hf] at hft; linarith
  have hcl : p t ∈ closure Ω := (mem_closure_iff_infDist_zero hΩne).2 h2
  rw [hΩo.frontier_eq]
  exact ⟨hcl, hnot⟩

/-- Every ray from a point of a bounded open set `Ω` leaves `Ω` through `∂Ω` at a positive
parameter. -/
theorem exists_frontier_on_ray {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {X : E d} (hX : X ∈ Ω) {e : E d} (he : e ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ X + s • e ∈ frontier Ω := by
  obtain ⟨R, hR⟩ := hΩb.subset_closedBall 0
  have hne : 0 < ‖e‖ := norm_pos_iff.2 he
  set S := (|R| + ‖X‖ + 1) / ‖e‖ with hS
  have hS0 : 0 < S := by positivity
  have hY : X + S • e ∉ Ω := fun hm => by
    have h1 := mem_closedBall_zero_iff.1 (hR hm)
    have h2 : ‖S • e‖ ≤ ‖X + S • e‖ + ‖X‖ := by
      have := norm_sub_le (X + S • e) X
      rwa [add_sub_cancel_left] at this
    rw [norm_smul, Real.norm_of_nonneg hS0.le, hS, div_mul_cancel₀ _ hne.ne'] at h2
    linarith [le_abs_self R]
  obtain ⟨t, ht, hfr⟩ := exists_frontier_of_mem_of_notMem hΩo hX hY
  rw [add_sub_cancel_left, smul_smul] at hfr
  have ht0 : t ≠ 0 := fun h0 => by
    rw [h0, zero_mul, zero_smul, add_zero, hΩo.frontier_eq] at hfr
    exact hfr.2 hX
  exact ⟨t * S, mul_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0)) hS0, hfr⟩

/-- **Chord bound.** If `w` is convex on `Ω̄` (`Ω` bounded, open, convex), `X ∈ Ω`, `e ≠ 0` and
`w ≤ h` at the points of `∂Ω` on the line `X + ℝ e`, then `w X ≤ h`. -/
theorem apply_le_of_chord {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {w : (E d) → ℝ} (hw : ConvexOn ℝ (closure Ω) w) {X : E d} (hX : X ∈ Ω) {e : E d}
    (he : e ≠ 0) {h : ℝ} (hb : ∀ s : ℝ, X + s • e ∈ frontier Ω → w (X + s • e) ≤ h) :
    w X ≤ h := by
  obtain ⟨s₂, hs₂, hfr₂⟩ := exists_frontier_on_ray hΩo hΩb hX he
  obtain ⟨s₁, hs₁, hfr₁⟩ := exists_frontier_on_ray hΩo hΩb hX (neg_ne_zero.2 he)
  rw [smul_neg, ← neg_smul] at hfr₁
  have hseg : X ∈ segment ℝ (X + (-s₁) • e) (X + s₂ • e) := by
    refine ⟨s₂ / (s₁ + s₂), s₁ / (s₁ + s₂), by positivity, by positivity, ?_, ?_⟩
    · field_simp
      ring
    · have hpos : s₁ + s₂ ≠ 0 := by positivity
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      ring
  have := hw.le_max_of_mem_segment (frontier_subset_closure hfr₁)
    (frontier_subset_closure hfr₂) hseg
  exact this.trans (max_le (hb _ hfr₁) (hb _ hfr₂))

end MongeAmpere.BoundarySeparation

end
