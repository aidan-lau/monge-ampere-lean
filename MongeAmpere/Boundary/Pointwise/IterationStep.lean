/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pointwise.ComparisonFunction
public import MongeAmpere.Boundary.Pointwise.LinearizedStep

/-!
# Savin's Lemma 7.6: one step of the iteration

Source: Savin, arXiv 1101.5436, Lemma 7.6, p. 33–36, at the rescaled level `v(x) =
(ũ - l_m)(r x)/r²`, `ε = ε₀ r^α` (Savin p. 34). Under (7.5)–(7.7) (`StepData`) we produce
`γ, B` with `det(A + B) = 1`, `|γ|, ‖B‖ ≤ C ε` (7.12) and
`|v - (P + q_B) - γ x_n| ≤ ε r₀^{2+α}` on `Ω̄ ∩ B_{r₀}` (the conclusion of Lemma 7.6 before
rescaling back to `ũ`).

**Premise `HalfDomainC2Beta`** (Savin Thm 6.4, as used on p. 35): a convex solution of
`det D²w = 1` in `B⁺_{1/8}` that is `η₀`-close to a quadratic `P` of class `QuadClass lam Lam`
and equals `P` on the flat face is `C^{2,β}` in `B⁺_{c₀}` with bound `c₀⁻¹`.
`exists_halfDomain_c2_lipschitz_bound` proves Thm 6.4 in its normalized form; the adapter to this
shape (section rescaling, p. 35) is in `Pointwise/HalfDomainC2Beta.lean`.

**Deviations.** (i) Continuous data and quadratic barrier, see
`Boundary/Pointwise/ComparisonFunction.lean`, `IterationBarrier`.
(ii) No `σ_m x_n²` correction is needed: the linear step (`exists_linear_step`) already gives
`det(A + B) = 1`. (iii) The error is `ε |x|^{2+β}` from the `C^{2,β}` bound (Savin: `|x|³`).
(iv) The rescaling back to `ũ` and the induction over `m` are in `PolynomialApproximation.lean`.

* `HalfDomainC2Beta`: the premise;
* `det_hessian_eq_one_of_viscosity`: classical `det D²w = 1` from viscosity + `C²`;
* `bdryValue_face_eq`: the face values of `w` are `P`;
* `quadClass_add`: the class of `A + B`;
* `exists_iteration_step_of_halfDomainC2Beta`: **Lemma 7.6** at the rescaled level.
-/

public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryPointwise

open MongeAmpere MongeAmpere.BoundaryViscosity

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Premise (Savin Thm 6.4 in the form used on p. 35).** -/
@[expose] def HalfDomainC2Beta (e : E) (lam Lam η₀ β c₀ : ℝ) : Prop :=
  ∀ (A : E →L[ℝ] E) (w : E → ℝ), QuadClass lam Lam A →
    ConvexOn ℝ (halfBall e (1 / 8)) w → DetHessianGE (halfBall e (1 / 8)) w 1 →
    DetHessianLE (halfBall e (1 / 8)) w 1 →
    (∀ x ∈ halfBall e (1 / 8), |w x - quadP A x| ≤ η₀) →
    (∀ z : E, ⟪z, e⟫ = 0 → ‖z‖ < 1 / 8 →
      bdryValue (halfBall e (1 / 8)) w z = (quadP A z : EReal)) →
    MongeAmpere.HasC2AlphaBound (ball (0 : E) c₀ ∩ {x | 0 < ⟪x, e⟫}) w β c₀⁻¹

/-- A `C²` viscosity solution of `det D²w = 1` (convex) solves it classically. -/
theorem det_hessian_eq_one_of_viscosity {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) {w : E → ℝ} (hw : ContDiffOn ℝ 2 w V) (hwc : ConvexOn ℝ U w)
    (hge : DetHessianGE U w 1) (hle : DetHessianLE U w 1) :
    ∀ x ∈ V, (hessian w x).det = 1 := by
  intro x hx
  have hC : ContDiffAt ℝ 2 w x := hw.contDiffAt (hV.mem_nhds hx)
  have hmax : IsLocalMaxOn (w - w) U x := by
    filter_upwards [self_mem_nhdsWithin] with y _ using by simp
  have hmin : IsLocalMinOn (w - w) U x := by
    filter_upwards [self_mem_nhdsWithin] with y _ using by simp
  have h1 := hge x (hVU hx) w hC hmax
  have h2 := hle x (hVU hx) w hC ⟨U, hU.mem_nhds (hVU hx), hwc⟩ hmin
  rw [hessian_def]
  exact le_antisymm h2 h1

/-- Face points are in the closure of the half ball. -/
theorem mem_closure_halfBall_of_face {e : E} (he : ‖e‖ = 1) {r : ℝ} {z : E} (hz : ⟪z, e⟫ = 0)
    (hzr : ‖z‖ < r) : z ∈ closure (halfBall e r) := by
  have hlim : Tendsto (fun t : ℝ => z + t • e) (𝓝[>] 0) (𝓝 z) := by
    have : Continuous fun t : ℝ => z + t • e := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (r - ‖z‖) :=
    Ioo_mem_nhdsGT (by linarith)
  filter_upwards [hev] with t ht
  refine ⟨mem_ball_zero_iff.2 ?_, ?_⟩
  · calc ‖z + t • e‖ ≤ ‖z‖ + ‖t • e‖ := norm_add_le _ _
      _ = ‖z‖ + t := by rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos ht.1]
      _ < r := by linarith [ht.2]
  · change 0 < ⟪z + t • e, e⟫
    rw [inner_add_left, hz, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
    simpa using ht.1

/-- If `|w - P| ≤ s x_n` in `B⁺_r`, then `w = P` on the face in the sense of `bdryValue`. -/
theorem bdryValue_face_eq {e : E} (he : ‖e‖ = 1) {r : ℝ} {w : E → ℝ} {A : E →L[ℝ] E} {s : ℝ}
    (hw : ∀ x ∈ halfBall e r, |w x - quadP A x| ≤ s * ⟪x, e⟫) {z : E} (hz : ⟪z, e⟫ = 0)
    (hzr : ‖z‖ < r) : bdryValue (halfBall e r) w z = (quadP A z : EReal) := by
  have h := bdryValue_mem_of_abs_le hw (mem_closure_halfBall_of_face he hz hzr)
  rw [hz, mul_zero, sub_zero, add_zero] at h
  exact le_antisymm h.2 h.1

/-- `A + B` stays in a (slightly larger) class. -/
theorem quadClass_add {lam Lam t : ℝ} {A B : E →L[ℝ] E} (hA : QuadClass lam Lam A)
    (hB : IsSymmOp B) (hdet : (A + B).det = 1) (hBt : ‖B‖ ≤ t) :
    QuadClass (lam - t) (Lam + t) (A + B) := by
  have hb : ∀ ξ : E, |⟪B ξ, ξ⟫| ≤ t * ‖ξ‖ ^ 2 := fun ξ => by
    calc |⟪B ξ, ξ⟫| ≤ ‖B ξ‖ * ‖ξ‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖B‖ * ‖ξ‖ * ‖ξ‖ := mul_le_mul_of_nonneg_right (B.le_opNorm ξ) (norm_nonneg _)
      _ ≤ t * ‖ξ‖ ^ 2 := by rw [sq, ← mul_assoc]; gcongr
  refine ⟨hA.symm.add hB, fun ξ => ?_, fun ξ => ?_, hdet⟩
  · have := hb ξ; rw [abs_le] at this
    have := hA.lower ξ
    rw [ContinuousLinearMap.add_apply, inner_add_left]; nlinarith
  · have := hb ξ; rw [abs_le] at this
    have := hA.upper ξ
    rw [ContinuousLinearMap.add_apply, inner_add_left]; nlinarith

/-- **Savin, Lemma 7.6 (p. 33–36), one step at the rescaled level.** Fix `lam > 0`, `Lam`,
`0 < α < β < 1`, `K₁ ≥ 0`, and the `C^{2,β}` premise with constants `η₀ > 0`,
`0 < c₀ ≤ 1/8`. There are `r₀ ∈ (0, 1/8]`, `δ₀ ∈ (0, 1/4]`, `ε₂ > 0`, `C₄ > 0` such that for
`0 < ε ≤ ε₂` and `v` satisfying (7.5)–(7.7) (`StepData`) there are `γ` and a symmetric `B`
vanishing on the face with `det(A + B) = 1`, `|γ|, ‖B‖ ≤ C₄ ε` (7.12) and
`|v - P_{A+B} - γ x_n| ≤ ε r₀^{2+α}` on `Ω̄ ∩ B_{r₀}`. -/
theorem exists_iteration_step_of_halfDomainC2Beta [NeZero n] {e : E} (he : ‖e‖ = 1)
    {lam Lam α β η₀ c₀ K₁ : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hαβ : α < β) (hβ1 : β < 1) (hη₀ : 0 < η₀) (hc₀ : 0 < c₀)
    (hc₀8 : c₀ ≤ 1 / 8) (hK₁ : 0 ≤ K₁) (hP : HalfDomainC2Beta e lam Lam η₀ β c₀) :
    ∃ r₀ δ₀ ε₂ C₄ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 8 ∧ 0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧ 0 < ε₂ ∧ 0 < C₄ ∧
      ∀ (ε : ℝ) (Ω : Set E) (v : E → ℝ) (A : E →L[ℝ] E),
        StepData e lam Lam K₁ δ₀ ε Ω v A → 0 < ε → ε ≤ ε₂ →
        ∃ (γ : ℝ) (B : E →L[ℝ] E), IsSymmOp B ∧ (∀ x, ⟪x, e⟫ = 0 → quadP B x = 0) ∧
          (A + B).det = 1 ∧ |γ| ≤ C₄ * ε ∧ ‖B‖ ≤ C₄ * ε ∧
          ∀ x ∈ closure Ω ∩ ball 0 r₀,
            |v x - quadP (A + B) x - γ * ⟪x, e⟫| ≤ ε * r₀ ^ (2 + α) := by
  have hβ0 : 0 < β := hα.trans hαβ
  obtain ⟨C, εw, hC, hεw, hcomp⟩ := exists_comparison_w he hlam (Lam := Lam)
  obtain ⟨C₃, r₃, hC₃, hr₃, hlin⟩ := exists_linear_step he (Lam := Lam) hlam hβ0 hβ1 hc₀ hC.le
  -- choice of `r₀`
  set ρ := (1 / (2 * C₃)) ^ (β - α)⁻¹ with hρ
  have hρ0 : 0 < ρ := by positivity
  set r₀ := min (min r₃ (1 / 8)) ρ with hr₀
  have hr₀0 : 0 < r₀ := lt_min (lt_min hr₃ (by norm_num)) hρ0
  have hr₀8 : r₀ ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hr₀3 : r₀ ≤ r₃ := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀ρ : r₀ ^ (β - α) ≤ 1 / (2 * C₃) := by
    calc r₀ ^ (β - α) ≤ ρ ^ (β - α) :=
          Real.rpow_le_rpow hr₀0.le (min_le_right _ _) (by linarith)
      _ = 1 / (2 * C₃) := by
          rw [hρ, Real.rpow_inv_rpow (by positivity) (by linarith)]
  set R := r₀ ^ (2 + α) with hR
  have hR0 : 0 < R := by positivity
  -- choice of `δ₀`, `ε₂`
  set δ₀ := min (1 / 4) (R / (2 * (K₁ + C))) with hδ₀
  have hδ₀0 : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have hδ₀4 : δ₀ ≤ 1 / 4 := min_le_left _ _
  have hδ₀R : (K₁ + C) * δ₀ ≤ R / 2 := by
    have := min_le_right (1 / 4 : ℝ) (R / (2 * (K₁ + C)))
    rw [← hδ₀] at this
    calc (K₁ + C) * δ₀ ≤ (K₁ + C) * (R / (2 * (K₁ + C))) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = R / 2 := by field_simp
  refine ⟨r₀, δ₀, min εw (8 * η₀ / C), C₃, hr₀0, hr₀8, hδ₀0, hδ₀4,
    lt_min hεw (by positivity), hC₃, ?_⟩
  intro ε Ω v A h hε hεε
  obtain ⟨w, hwc, hwge, hwle, hwP, hvw⟩ :=
    hcomp K₁ δ₀ ε Ω v A h hK₁ hδ₀0.le hδ₀4 hε (hεε.trans (min_le_left _ _))
  have hεη : ε * C ≤ 8 * η₀ := by
    have := hεε.trans (min_le_right _ _)
    rwa [le_div_iff₀ hC] at this
  -- the premise
  set V := ball (0 : E) c₀ ∩ {x | 0 < ⟪x, e⟫} with hV
  have hVH : V ⊆ halfBall e (1 / 8) := fun x hx =>
    ⟨ball_subset_ball hc₀8 hx.1, hx.2⟩
  have hwη : ∀ x ∈ halfBall e (1 / 8), |w x - quadP A x| ≤ η₀ := by
    intro x hx
    refine (hwP x hx).trans ?_
    have h1 : ⟪x, e⟫ ≤ 1 / 8 := by
      have := real_inner_le_norm x e
      rw [he, mul_one] at this
      linarith [mem_ball_zero_iff.1 hx.1]
    have h2 : 0 ≤ ε * C := by positivity
    nlinarith
  have hwf := fun z hz hzr => bdryValue_face_eq (r := 1 / 8) he hwP (z := z) hz hzr
  have hC2 := hP A w h.quad hwc hwge hwle hwη hwf
  have hdet := det_hessian_eq_one_of_viscosity (halfBall_isOpen e _) hC2.1 hVH hC2.2.1 hwc
    hwge hwle
  have hwK : ∀ x ∈ V, |w x - quadP A x| ≤ C * ε * ⟪x, e⟫ := fun x hx => by
    rw [show C * ε = ε * C by ring]; exact hwP x (hVH hx)
  obtain ⟨γ, B, hB, hBf, hAB, hγ, hBn, hexp⟩ :=
    hlin A w ε h.quad hε hC2 (hwc.subset hVH (convex_halfBall e c₀)) hdet hwK
  refine ⟨γ, B, hB, hBf, hAB, hγ, hBn, ?_⟩
  set Q : E → ℝ := fun x => |v x - quadP (A + B) x - γ * ⟪x, e⟫| with hQ
  have hin : ∀ x ∈ Ω ∩ ball 0 r₀, Q x ≤ ε * R := by
    intro x hx
    have hxn := mem_ball_zero_iff.1 hx.2
    have hxH : x ∈ halfBall e (1 / 8) :=
      ⟨mem_ball_zero_iff.2 (by linarith), h.pos x hx.1⟩
    have hx3 : x ∈ ball (0 : E) r₃ ∩ {x | 0 < ⟪x, e⟫} :=
      ⟨mem_ball_zero_iff.2 (by linarith), h.pos x hx.1⟩
    have h1 := hvw x ⟨hx.1, hxH⟩
    have h2 := hexp x hx3
    have h3 : ‖x‖ ^ (2 + β) ≤ R / (2 * C₃) := by
      calc ‖x‖ ^ (2 + β) ≤ r₀ ^ (2 + β) :=
            Real.rpow_le_rpow (norm_nonneg _) hxn.le (by linarith)
        _ = R * r₀ ^ (β - α) := by
            rw [hR, ← Real.rpow_add hr₀0]; congr 1; ring
        _ ≤ R * (1 / (2 * C₃)) := mul_le_mul_of_nonneg_left hr₀ρ hR0.le
        _ = R / (2 * C₃) := by ring
    have h4 : C₃ * ε * ‖x‖ ^ (2 + β) ≤ ε * R / 2 := by
      calc C₃ * ε * ‖x‖ ^ (2 + β) ≤ C₃ * ε * (R / (2 * C₃)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = ε * R / 2 := by field_simp
    have h5 : (K₁ + C) * δ₀ * ε ≤ ε * R / 2 := by nlinarith
    simp only [hQ, quadP_add]
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  intro x hx
  have hxcl : x ∈ closure (Ω ∩ ball 0 r₀) := by
    have := isOpen_ball.inter_closure ⟨hx.2, hx.1⟩
    rwa [inter_comm] at this
  have hcl : closure (Ω ∩ ball (0 : E) r₀) ⊆ closure Ω ∩ ball 0 1 := fun y hy => by
    refine ⟨closure_mono inter_subset_left hy, ?_⟩
    have := closure_mono (inter_subset_right (s := Ω) (t := ball (0 : E) r₀)) hy
    rw [closure_ball _ hr₀0.ne'] at this
    exact mem_ball_zero_iff.2 (by linarith [mem_closedBall_zero_iff.1 this])
  have hQc : ContinuousOn Q (closure (Ω ∩ ball 0 r₀)) := by
    have hq := continuous_quadP (A + B)
    have hv := h.cont.mono hcl
    simp only [hQ]
    exact ((hv.sub hq.continuousOn).sub (by fun_prop)).abs
  exact le_on_closure hin hQc continuousOn_const hxcl

end MongeAmpere.BoundaryPointwise

end
