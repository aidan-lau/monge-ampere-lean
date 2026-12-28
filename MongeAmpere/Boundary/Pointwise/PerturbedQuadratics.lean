/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pointwise.QuadraticCorrection

/-!
# Savin's Lemma 7.5: the perturbed polynomials `P_m`

Source: Savin, arXiv 1101.5436, proof of Lemma 7.5, p. 32: "Let `P_m` be a perturbation of `P_∞`
with `P_m(x') = p̃_m(x')`, `det D²P_m = f_m(0)`." Here:

* `norm_le_of_quad`: a symmetric operator with `|⟪S v, v⟫| ≤ M |v|²` has `‖S‖ ≤ M` (polarization);
* `norm_qOp_le_of_face`: the face bounds `ϱ_p|x'|² ≤ p(x') ≤ ϱ_p⁻¹|x'|²` give `‖qOp e p‖ ≤ 2ϱ_p⁻¹`;
* `exists_det_seq`: if `A` is positive definite, `det A = f`, `A = Q` on the face and `Q_j → Q`,
  `f_j → f`, there are symmetric `A_j → A` with `A_j = Q_j` on the face and, for large `j`,
  `det A_j = f_j` (`exists_det_fix` after normalizing the determinant).
-/

public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryExpansion.Compactness

open MongeAmpere MongeAmpere.BoundaryPointwise

variable {m : ℕ}

local notation "F" => EuclideanSpace ℝ (Fin (m + 1))

/-- **Polarization**: `‖S‖ ≤ M` for a symmetric `S` with `|⟪S v, v⟫| ≤ M |v|²`. -/
theorem norm_le_of_quad {S : F →L[ℝ] F} (hS : IsSymmOp S) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ v, |⟪S v, v⟫| ≤ M * ‖v‖ ^ 2) : ‖S‖ ≤ M := by
  have pol : ∀ a b : F, 4 * ⟪S a, b⟫ = ⟪S (a + b), a + b⟫ - ⟪S (a - b), a - b⟫ := by
    intro a b
    have hba : ⟪S b, a⟫ = ⟪S a, b⟫ := by rw [hS, real_inner_comm]
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, hba]
    ring
  have bd : ∀ a b : F, 2 * ⟪S a, b⟫ ≤ M * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    intro a b
    have h1 := h (a + b)
    have h2 := h (a - b)
    rw [abs_le] at h1 h2
    have hp := pol a b
    have e1 := norm_add_sq_real a b
    have e2 := norm_sub_sq_real a b
    nlinarith
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v => ?_
  by_cases h0 : ‖S v‖ = 0
  · rw [h0]; positivity
  have hSv : 0 < ‖S v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  have hv : 0 < ‖v‖ := by
    rcases (norm_nonneg v).eq_or_lt with h' | h'
    · exfalso; apply h0
      rw [eq_comm, norm_eq_zero] at h'
      rw [h', map_zero, norm_zero]
    · exact h'
  have h1 := bd (‖S v‖ • v) (‖v‖ • S v)
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (norm_nonneg _)] at h1
  have hP : 0 < ‖S v‖ ^ 2 * ‖v‖ := by positivity
  have h2 : ‖S v‖ * (‖S v‖ ^ 2 * ‖v‖) ≤ (M * ‖v‖) * (‖S v‖ ^ 2 * ‖v‖) := by nlinarith
  exact le_of_mul_le_mul_right h2 hP

/-- The face bounds give `‖qOp e p‖ ≤ 2ϱ_p⁻¹`. -/
theorem norm_qOp_le_of_face {e : F} (he : ‖e‖ = 1) {ϱp : ℝ} (hϱp : 0 < ϱp)
    {Bp : F →L[ℝ] F →L[ℝ] ℝ}
    (hlo : ∀ x, ϱp * ‖tanPart e x‖ ^ 2 ≤ Bp (tanPart e x) (tanPart e x))
    (hup : ∀ x, Bp (tanPart e x) (tanPart e x) ≤ ϱp⁻¹ * ‖tanPart e x‖ ^ 2) :
    ‖qOp e Bp‖ ≤ 2 * ϱp⁻¹ := by
  refine norm_le_of_quad (isSymmOp_qOp e Bp) (by positivity) fun v => ?_
  rw [inner_qOp]
  have h1 := hlo v
  have h2 := hup v
  have h3 : ‖tanPart e v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_tanPart_le he v) 2
  have h4 : 0 ≤ ϱp * ‖tanPart e v‖ ^ 2 := by positivity
  have h5 : ϱp⁻¹ * ‖tanPart e v‖ ^ 2 ≤ ϱp⁻¹ * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  rw [abs_le]
  constructor <;> linarith

theorem tanPart_eq_self {e x : F} (hx : ⟪x, e⟫ = 0) : tanPart e x = x := by
  rw [tanPart, hx, zero_smul, sub_zero]

/-- `s^{n} f = 1` for `s = f^{-1/n}`, `n = m + 1`. -/
theorem rpow_norm_det {f : ℝ} (hf : 0 < f) :
    (f ^ (-(1 / ((m : ℝ) + 1)))) ^ (m + 1) * f = 1 := by
  rw [← Real.rpow_mul_natCast hf.le]
  have : -(1 / ((m : ℝ) + 1)) * ((m + 1 : ℕ) : ℝ) = -1 := by
    push_cast; field_simp
  rw [this, Real.rpow_neg_one, inv_mul_cancel₀ hf.ne']

/-- **The perturbed polynomials** `P_m` of [S] p. 32. -/
theorem exists_det_seq {e : F} (he : ‖e‖ = 1) {A Q : F →L[ℝ] F} {f c : ℝ} (hf : 0 < f)
    (hc : 0 < c) (hAs : IsSymmOp A) (hAc : ∀ z, c * ‖z‖ ^ 2 ≤ ⟪A z, z⟫) (hAf : A.det = f)
    (hAQ : ∀ x, ⟪x, e⟫ = 0 → ⟪A x, x⟫ = ⟪Q x, x⟫) (hQs : IsSymmOp Q)
    {Qs : ℕ → F →L[ℝ] F} (hQss : ∀ j, IsSymmOp (Qs j)) (hQt : Tendsto Qs atTop (𝓝 Q))
    {fs : ℕ → ℝ} (hfs : ∀ j, 0 < fs j) (hft : Tendsto fs atTop (𝓝 f)) :
    ∃ As : ℕ → F →L[ℝ] F, (∀ j, IsSymmOp (As j)) ∧
      (∀ j x, ⟪x, e⟫ = 0 → ⟪As j x, x⟫ = ⟪Qs j x, x⟫) ∧
      (∀ᶠ j in atTop, (As j).det = fs j) ∧ Tendsto As atTop (𝓝 A) := by
  set p : ℝ := -(1 / ((m : ℝ) + 1)) with hp
  set c₀ : ℝ := f ^ p with hc₀
  have hc₀0 : 0 < c₀ := Real.rpow_pos_of_pos hf _
  set s₀ : ℕ → ℝ := fun j => fs j ^ p with hs₀
  have hs₀0 : ∀ j, 0 < s₀ j := fun j => Real.rpow_pos_of_pos (hfs j) _
  have hs₀t : Tendsto s₀ atTop (𝓝 c₀) :=
    ((Real.continuousAt_rpow_const _ _ (Or.inl hf.ne')).tendsto).comp hft
  set A₁ : F →L[ℝ] F := c₀ • A with hA₁
  have hQC : QuadClass (c₀ * c) (c₀ * ‖A‖) A₁ := by
    refine ⟨hAs.smul c₀, fun ξ => ?_, fun ξ => ?_, ?_⟩
    · rw [hA₁, ContinuousLinearMap.smul_apply, real_inner_smul_left, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hAc ξ) hc₀0.le
    · rw [hA₁, ContinuousLinearMap.smul_apply, real_inner_smul_left, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hc₀0.le
      refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (A.le_opNorm ξ) (norm_nonneg _)
    · rw [hA₁, det_smul_clm, hAf]; exact rpow_norm_det hf
  obtain ⟨a, η₁, ha, hη₁, Hfix⟩ := exists_det_fix he (lam := c₀ * c) (Lam := c₀ * ‖A‖)
    (by positivity)
  set X : ℕ → F →L[ℝ] F := fun j => s₀ j • Qs j - c₀ • Q with hX
  have hXs : ∀ j, IsSymmOp (X j) := fun j => ((hQss j).smul _).sub (hQs.smul _)
  have hXt : Tendsto X atTop (𝓝 0) := by
    have := (hs₀t.smul hQt).sub (tendsto_const_nhds (x := c₀ • Q))
    rwa [sub_self] at this
  set η : ℕ → ℝ := fun j => ‖X j‖ / (c₀ * c) with hη
  have hηt : Tendsto η atTop (𝓝 0) := by
    have := (hXt.norm).div_const (c₀ * c)
    rwa [norm_zero, zero_div] at this
  have hs : ∀ j, ∃ s : ℝ, η j ≤ η₁ → |s| ≤ a * η j ∧ (A₁ + X j + s • eProj e).det = 1 := by
    intro j
    by_cases hj : η j ≤ η₁
    · obtain ⟨s, hs1, hs2⟩ := Hfix A₁ (X j) hQC (hXs j) (η j) (by positivity) hj (fun ξ => by
        refine (abs_real_inner_le_norm _ _).trans ?_
        have : η j * (c₀ * c) = ‖X j‖ := by
          simp only [hη]; field_simp
        rw [this, sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((X j).le_opNorm ξ) (norm_nonneg _))
      exact ⟨s, fun _ => ⟨hs1, hs2⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose s hs using hs
  have hev : ∀ᶠ j in atTop, η j ≤ η₁ := hηt.eventually (ge_mem_nhds hη₁)
  have hst : Tendsto s atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => a * η j) atTop (𝓝 0) := by
      simpa using hηt.const_mul a
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hev] with j hj
    rw [Real.norm_eq_abs]; exact (hs j hj).1
  refine ⟨fun j => (s₀ j)⁻¹ • (A₁ + X j + s j • eProj e), fun j => ?_, fun j x hx => ?_, ?_, ?_⟩
  · exact (((hQC.symm.add (hXs j)).add ((isSymmOp_eProj e).smul _))).smul _
  · have h1 := hAQ x hx
    have h2 : ⟪e, x⟫ = 0 := by rw [real_inner_comm]; exact hx
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, inner_add_left, inner_sub_left, real_inner_smul_left,
      inner_eProj_left, h2, hA₁, hX, h1]
    field_simp [(hs₀0 j).ne']
    ring
  · filter_upwards [hev] with j hj
    rw [det_smul_clm, (hs j hj).2, mul_one, inv_pow]
    exact inv_eq_of_mul_eq_one_right (rpow_norm_det (m := m) (hfs j))
  · have h1 : Tendsto (fun j => A₁ + X j + s j • eProj e) atTop
        (𝓝 (A₁ + 0 + (0 : ℝ) • eProj e)) :=
      (tendsto_const_nhds.add hXt).add (hst.smul_const _)
    have h2 := (hs₀t.inv₀ hc₀0.ne').smul h1
    convert h2 using 2
    rw [add_zero, zero_smul, add_zero, hA₁, smul_smul, inv_mul_cancel₀ hc₀0.ne', one_smul]

end MongeAmpere.BoundaryExpansion.Compactness

end
