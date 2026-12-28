/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pointwise.QuadraticCorrection
public import MongeAmpere.Boundary.Pointwise.HalfDomainC2Beta

/-!
# The induction of [S] Lemma 7.6

Source: Savin, JAMS 2013 (arXiv 1101.5436), proof of Lemma 7.6 (pp. 33–36). The one-step lemma is
`BoundaryPointwise.exists_iteration_step_of_halfDomainC2Beta` (premise `HalfDomainC2Beta`, Savin Thm
6.4 in the p. 35 shape). Here: at the scale `r = r₀^j` the rescaling `v(x) = (ũ - l_j)(r x)/r²`
satisfies `StepData` with `ε = δ r^α` (`stepData_of_inv`); the update
`P_{j+1} = P_j + P̃_j - r γ̃ q̃ + σ x_n²`, `l_{j+1} = l_j + r γ̃ x_n` keeps the invariants
(`inv_step`); `polynomialApproximation_holds` runs the induction and proves the premise
`PolynomialApproximation`.

Savin's `ε₀` (size of `|ũ - P₀|`) is our `δ`, his `δ₀` (relative size of the data) our `ε`.
-/

public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryExpansion

open MongeAmpere MongeAmpere.BoundaryLocalization MongeAmpere.BoundaryPointwise

variable {m : ℕ}

local notation "F" => EuclideanSpace ℝ (Fin (m + 1))

/-! ### The homothety -/

/-- `x ↦ r x` as a linear equivalence. -/
@[expose] noncomputable def smulCLE (r : ℝ) (hr : r ≠ 0) : F ≃L[ℝ] F :=
  ContinuousLinearEquiv.ofContinuousLinearMap (r • ContinuousLinearMap.id ℝ F)
    (r⁻¹ • ContinuousLinearMap.id ℝ F)
    (ContinuousLinearMap.ext fun x => by simp [smul_smul, hr])
    (ContinuousLinearMap.ext fun x => by simp [smul_smul, hr])

theorem smulCLE_apply {r : ℝ} (hr : r ≠ 0) (x : F) : smulCLE r hr x = r • x := rfl

theorem det_smulCLE_symm {r : ℝ} (hr : r ≠ 0) :
    (((smulCLE r hr).symm : F ≃L[ℝ] F) : F →L[ℝ] F).det = (r⁻¹) ^ (m + 1) := by
  change (r⁻¹ • ContinuousLinearMap.id ℝ F).det = _
  rw [det_smul_clm]
  simp [ContinuousLinearMap.det]

theorem quadP_smul_arg' (A : F →L[ℝ] F) (r : ℝ) (x : F) : quadP A (r • x) = r ^ 2 * quadP A x := by
  simp only [quadP_def, map_smul, real_inner_smul_left, real_inner_smul_right]; ring

/-- `r² (v x - P x - c x_n) = w(rx) - (γ + r c)(rx)_n - P(rx)` for `v x = r⁻² w(rx) - (γ/r) x_n`. -/
theorem scale_identity {r : ℝ} (hr : r ≠ 0) (w : F → ℝ) (γ c : ℝ) (A : F →L[ℝ] F) (e x : F) :
    (r ^ 2)⁻¹ * w (r • x) - γ / r * ⟪x, e⟫ - quadP A x - c * ⟪x, e⟫ =
      (r ^ 2)⁻¹ * (w (r • x) - (γ + r * c) * ⟪r • x, e⟫ - quadP A (r • x)) := by
  rw [quadP_smul_arg', real_inner_smul_left]
  field_simp
  ring

/-! ### Boundary estimates from `PtData` -/

section Bdry

variable {C₀ δ ε α : ℝ} {e : EuclideanSpace ℝ (Fin (m + 1))}
  {D : Set (EuclideanSpace ℝ (Fin (m + 1)))} {w g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
  {A₀ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))}
  {Bq : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}

theorem abs_bq_le (he : ‖e‖ = 1) (Bq : F →L[ℝ] F →L[ℝ] ℝ) (y : F) :
    |Bq (tanPart e y) (tanPart e y)| ≤ ‖Bq‖ * ‖y‖ ^ 2 := by
  have := Bq.le_opNorm₂ (tanPart e y) (tanPart e y)
  rw [Real.norm_eq_abs] at this
  have h4 := norm_tanPart_le he y
  calc _ ≤ ‖Bq‖ * ‖tanPart e y‖ * ‖tanPart e y‖ := this
    _ ≤ ‖Bq‖ * ‖y‖ * ‖y‖ := by gcongr
    _ = _ := by ring

theorem rpow_two_add_le_sq {y α : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) (hα : 0 ≤ α) :
    y ^ (2 + α) ≤ y ^ 2 := by
  rw [rpow_two_add_eq hy hα]
  exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hy hy1 hα)

/-- The boundary is flat: `y_n ≤ 2εδ|y|²` on `∂D ∩ B₁`. -/
theorem PtSetting.flat (H : PtSetting C₀ δ ε α e D w g A₀ Bq) (hα : 0 ≤ α) {y : F}
    (hy : y ∈ frontier D) (hy1 : ‖y‖ < 1) : ⟪y, e⟫ ≤ 2 * ε * δ * ‖y‖ ^ 2 := by
  have h1 := H.bdry_q y hy hy1
  have h3 := abs_bq_le H.norm_e Bq y
  have h5 := rpow_two_add_le_sq (norm_nonneg y) hy1.le hα
  have hεδ : 0 ≤ ε * δ := le_trans (norm_nonneg Bq) H.q_small
  have h6 : ‖Bq‖ * ‖y‖ ^ 2 ≤ ε * δ * ‖y‖ ^ 2 := by gcongr; exact H.q_small
  have h7 : ε * δ * ‖y‖ ^ (2 + α) ≤ ε * δ * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_left h5 hεδ
  rw [abs_le] at h1 h3
  linarith [h1.2, h3.2]

theorem PtSetting.inner_nonneg (H : PtSetting C₀ δ ε α e D w g A₀ Bq) {y : F}
    (hy : y ∈ closure D) : 0 ≤ ⟪y, e⟫ := by
  have hc : IsClosed {x : F | 0 ≤ ⟪x, e⟫} := isClosed_le continuous_const (by fun_prop)
  exact closure_minimal (fun x hx => (H.inner_pos x hx).le) hc hy

/-- `|ũ - l - P| ≤ (2 + 3Λ) εδ |y|^{2+α}` on `∂D ∩ B₁` when `P(x') = P₀(x') - γ q̃(x')`. -/
theorem PtSetting.bdry_est (H : PtSetting C₀ δ ε α e D w g A₀ Bq) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    {γ Lam : ℝ} {A : F →L[ℝ] F} (hγ : |γ| ≤ 1) (hsA : IsSymmOp A) (hAn : ‖A‖ ≤ Lam)
    (htan : ∀ x, quadP A (tanPart e x) =
      quadP A₀ (tanPart e x) - γ * Bq (tanPart e x) (tanPart e x))
    {y : F} (hy : y ∈ frontier D) (hy1 : ‖y‖ < 1) :
    |w y - γ * ⟪y, e⟫ - quadP A y| ≤ (2 + 3 * Lam) * (ε * δ) * ‖y‖ ^ (2 + α) := by
  have he := H.norm_e
  have hεδ : 0 ≤ ε * δ := le_trans (norm_nonneg Bq) H.q_small
  set y' := tanPart e y with hy'
  set t := ⟪y, e⟫ with ht
  have hyy : y = y' + t • e := by rw [hy', tanPart]; abel
  have hbp := H.bdry_p y hy hy1
  have hbq := H.bdry_q y hy hy1
  have htn := htan y
  have ht0 : 0 ≤ t := H.inner_nonneg (frontier_subset_closure hy)
  have htf := H.flat hα hy hy1
  have hty : t ≤ ‖y‖ := by
    have := real_inner_le_norm y e
    rwa [he, mul_one] at this
  have hN := Real.rpow_nonneg (norm_nonneg y) (2 + α)
  -- `P(y) - P(y')`
  have hE3 : |quadP A y - quadP A y'| ≤ 3 * ‖A‖ * (ε * δ) * ‖y‖ ^ (2 + α) := by
    have hd : quadP A y - quadP A y' = t * ⟪A y', e⟫ + t ^ 2 * quadP A e := by
      rw [hyy]
      simp only [quadP_def, map_add, map_smul, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right]
      rw [hsA e y', real_inner_comm e (A y')]
      ring
    have h1 : |⟪A y', e⟫| ≤ ‖A‖ * ‖y‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [he, mul_one]
      exact (A.le_opNorm y').trans (mul_le_mul_of_nonneg_left (norm_tanPart_le he y)
        (norm_nonneg _))
    have h2 : |quadP A e| ≤ ‖A‖ / 2 := by
      have := abs_quadP_le A e
      rwa [he, one_pow, mul_one] at this
    have h3 : ‖y‖ ^ 3 ≤ ‖y‖ ^ (2 + α) := by
      rw [rpow_two_add_eq (norm_nonneg _) hα, pow_succ]
      exact mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one (norm_nonneg _) hy1.le hα1)
        (by positivity)
    rw [hd]
    have hA0 := norm_nonneg A
    calc |t * ⟪A y', e⟫ + t ^ 2 * quadP A e|
        ≤ t * (‖A‖ * ‖y‖) + t ^ 2 * (‖A‖ / 2) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg (sq_nonneg t)]
          gcongr
      _ ≤ (2 * ε * δ * ‖y‖ ^ 2) * (‖A‖ * ‖y‖) + (2 * ε * δ * ‖y‖ ^ 2) * ‖y‖ * (‖A‖ / 2) := by
          have htf' : t ≤ 2 * ε * δ * ‖y‖ ^ 2 := htf
          have htt : t ^ 2 ≤ (2 * ε * δ * ‖y‖ ^ 2) * ‖y‖ := by
            rw [sq]
            exact mul_le_mul htf' hty ht0
              (by have := mul_nonneg hεδ (sq_nonneg ‖y‖); linarith)
          have := mul_le_mul_of_nonneg_right htf' (by positivity : (0 : ℝ) ≤ ‖A‖ * ‖y‖)
          have := mul_le_mul_of_nonneg_right htt (by positivity : (0 : ℝ) ≤ ‖A‖ / 2)
          linarith
      _ = 3 * ‖A‖ * (ε * δ) * ‖y‖ ^ 3 := by ring
      _ ≤ _ := by gcongr
  have hdec : w y - γ * t - quadP A y =
      (w y - ⟪A₀ y', y'⟫ / 2) + γ * (Bq y' y' - t) - (quadP A y - quadP A y') := by
    rw [htn, quadP_def A₀]; ring
  rw [hdec]
  have hb1 : |γ * (Bq y' y' - t)| ≤ 1 * (ε * δ * ‖y‖ ^ (2 + α)) := by
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul hγ hbq (abs_nonneg _) zero_le_one
  have hL : 3 * ‖A‖ * (ε * δ) * ‖y‖ ^ (2 + α) ≤ 3 * Lam * (ε * δ) * ‖y‖ ^ (2 + α) := by
    gcongr
  have htri := abs_sub ((w y - ⟪A₀ y', y'⟫ / 2) + γ * (Bq y' y' - t)) (quadP A y - quadP A y')
  have htri2 := abs_add_le (w y - ⟪A₀ y', y'⟫ / 2) (γ * (Bq y' y' - t))
  linarith

/-! ### `StepData` at the scale `r` -/

/-- **[S] p. 34, (7.5)–(7.7).** If `|ũ - γ x_n - P| ≤ δ r^{2+α}` on `D̄ ∩ B_r`, with
`P(x') = P₀(x') - γ q̃(x')`, `|γ| ≤ 1`, `P ∈ QuadClass`, then `v(x) = r⁻²ũ(rx) - (γ/r) x_n`
satisfies `StepData` with `ε = δ r^α`, `δ₀ ≥ ε`, `K₁ = 2 + 3Λ`. -/
theorem PtSetting.stepData (H : PtSetting C₀ δ ε α e D w g A₀ Bq) (hδ : 0 < δ) (hα : 0 < α)
    (hα1 : α ≤ 1) {δ₀ lam Lam : ℝ} (hεδ₀ : ε ≤ δ₀) {r γ : ℝ} {A : F →L[ℝ] F} (hr : 0 < r)
    (hr1 : r ≤ 1) (hγ : |γ| ≤ 1) (hA : QuadClass lam Lam A) (hAn : ‖A‖ ≤ Lam)
    (htan : ∀ x, quadP A (tanPart e x) =
      quadP A₀ (tanPart e x) - γ * Bq (tanPart e x) (tanPart e x))
    (happ : ∀ y ∈ closure D, ‖y‖ < r → |w y - γ * ⟪y, e⟫ - quadP A y| ≤ δ * r ^ (2 + α)) :
    StepData e lam Lam (2 + 3 * Lam) δ₀ (δ * r ^ α) (smulCLE r hr.ne' ⁻¹' D)
      (fun x => (r ^ 2)⁻¹ * w (smulCLE r hr.ne' x) - γ / r * ⟪x, e⟫) A := by
  set L := smulCLE (m := m) r hr.ne' with hLdef
  have hLx : ∀ x, L x = r • x := fun x => rfl
  have he := H.norm_e
  have hεδ : 0 ≤ ε * δ := le_trans (norm_nonneg Bq) H.q_small
  have hε0 : 0 ≤ ε := nonneg_of_mul_nonneg_left hεδ hδ
  have hLam : 0 ≤ Lam := (norm_nonneg A).trans hAn
  have hrα : r ≤ r ^ α := Real.self_le_rpow_of_le_one hr.le hr1 hα1
  have hrα0 : 0 < r ^ α := Real.rpow_pos_of_pos hr _
  have hcl : closure (L ⁻¹' D) = L ⁻¹' closure D := closure_preimage_cle L D
  have hfr : frontier (L ⁻¹' D) = L ⁻¹' frontier D := frontier_preimage_cle L D
  have hnorm : ∀ x : F, ‖x‖ < 1 → ‖r • x‖ < r := fun x hx => by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr hx
  have hnorm1 : ∀ x : F, ‖x‖ < 1 → ‖r • x‖ < 1 := fun x hx => (hnorm x hx).trans_le hr1
  have hrr : (r ^ 2)⁻¹ * r ^ (2 + α) = r ^ α := by
    rw [rpow_two_add_eq hr.le hα.le, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hα0 := hα.le
  -- the right hand side
  have hrhs : ∀ x ∈ L ⁻¹' D ∩ ball 0 1, |g (L x) - 1| ≤ ε * (δ * r ^ α) := by
    rintro x ⟨hx, hx1⟩
    rw [mem_ball_zero_iff] at hx1
    have h1 := H.rhs (L x) hx (by rw [hLx]; exact hnorm1 x hx1)
    refine h1.trans ?_
    have h2 : ‖L x‖ ^ α ≤ r ^ α := by
      rw [hLx]; exact Real.rpow_le_rpow (norm_nonneg _) (hnorm x hx1).le hα0
    calc ε * δ * ‖L x‖ ^ α ≤ ε * δ * r ^ α := mul_le_mul_of_nonneg_left h2 hεδ
      _ = _ := by ring
  have hκ : ((r ^ 2)⁻¹) ^ (m + 1) *
      ((((L.symm : F ≃L[ℝ] F) : F →L[ℝ] F).det) ^ 2)⁻¹ = 1 := by
    rw [det_smulCLE_symm, ← pow_mul, inv_pow, inv_pow, inv_inv, ← pow_mul, mul_comm 2 (m + 1),
      pow_mul]
    exact inv_mul_cancel₀ (by positivity)
  obtain ⟨hGE, hLE⟩ := transform_det L H.detGE H.detLE (b := γ / r) (inv_pos.2 (by positivity)) hκ
  have hV : IsOpen (L ⁻¹' D ∩ ball 0 1) := (H.isOpen.preimage L.continuous).inter isOpen_ball
  refine
    { isOpen := H.isOpen.preimage L.continuous
      convex := H.convex.linear_preimage (L : F →ₗ[ℝ] F)
      pos := fun x hx => ?_
      quad := hA
      convexOn := ?_
      cont := ?_
      ge := detGE_of_fun hV inter_subset_left hGE fun x hx => ?_
      le := detLE_of_fun hV inter_subset_left hLE fun x hx => ?_
      close := ?_
      bdry_flat := ?_
      bdry_close := ?_ }
  · have := H.inner_pos _ hx
    rw [hLx, real_inner_smul_left] at this
    exact pos_of_mul_pos_right this hr.le
  · have h1 : ConvexOn ℝ (L ⁻¹' D) (fun x => (r ^ 2)⁻¹ * w (L x)) :=
      ((H.convexOn.subset subset_closure H.convex).comp_linearMap (L : F →ₗ[ℝ] F)).smul
        (by positivity)
    refine ⟨h1.1, fun x hx y hy p q hp hq hpq => ?_⟩
    have h2 := h1.2 hx hy hp hq hpq
    simp only [smul_eq_mul] at h2 ⊢
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith
  · rw [hcl]
    refine ContinuousOn.mono ?_ inter_subset_left
    exact ContinuousOn.sub (continuousOn_const.mul (H.continuousOn.comp L.continuous.continuousOn
      (mapsTo_preimage _ _)))
      (continuousOn_const.mul (continuous_id.inner continuous_const).continuousOn)
  · have := hrhs x hx
    rw [abs_le] at this
    have h3 : ε * (δ * r ^ α) ≤ δ₀ * (δ * r ^ α) := by gcongr
    linarith
  · have := hrhs x hx
    rw [abs_le] at this
    have h3 : ε * (δ * r ^ α) ≤ δ₀ * (δ * r ^ α) := by gcongr
    linarith
  · rintro x ⟨hx, hx1⟩
    rw [hcl] at hx
    rw [mem_ball_zero_iff] at hx1
    have h1 := happ (L x) hx (by rw [hLx]; exact hnorm x hx1)
    have h2 := scale_identity hr.ne' w γ 0 A e x
    simp only [mul_zero, add_zero, zero_mul, sub_zero] at h2
    rw [← hLx] at h2
    rw [h2, abs_mul, abs_of_pos (by positivity)]
    calc (r ^ 2)⁻¹ * |w (L x) - γ * ⟪L x, e⟫ - quadP A (L x)| ≤ (r ^ 2)⁻¹ * (δ * r ^ (2 + α)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = δ * r ^ α := by rw [← hrr]; ring
  · rintro x ⟨hx, hx1⟩
    rw [hfr] at hx
    rw [mem_ball_zero_iff] at hx1
    have h1 := H.flat hα0 hx (by rw [hLx]; exact hnorm1 x hx1)
    rw [hLx, real_inner_smul_left] at h1
    have h2 : ‖r • x‖ ^ 2 ≤ r ^ 2 := by
      have := hnorm x hx1
      exact pow_le_pow_left₀ (norm_nonneg _) this.le 2
    have h3 : r * ⟪x, e⟫ ≤ r * (2 * ε * δ * r) := by
      calc r * ⟪x, e⟫ ≤ 2 * ε * δ * ‖r • x‖ ^ 2 := h1
        _ ≤ 2 * ε * δ * r ^ 2 := by
          have : 0 ≤ 2 * ε * δ := by linarith
          exact mul_le_mul_of_nonneg_left h2 this
        _ = _ := by ring
    have h4 := le_of_mul_le_mul_left h3 hr
    have h5 : 2 * ε * δ * r ≤ 2 * δ₀ * (δ * r ^ α) := by
      have : 2 * ε * δ * r ≤ 2 * ε * δ * r ^ α := by
        have : 0 ≤ 2 * ε * δ := by linarith
        exact mul_le_mul_of_nonneg_left hrα this
      have h6 : 2 * ε * δ * r ^ α ≤ 2 * δ₀ * δ * r ^ α := by gcongr
      linarith
    linarith
  · rintro x ⟨hx, hx1⟩
    rw [hfr] at hx
    rw [mem_ball_zero_iff] at hx1
    have h1 := H.bdry_est hα0 hα1 hγ hA.symm hAn htan hx (by rw [hLx]; exact hnorm1 x hx1)
    have h2 := scale_identity hr.ne' w γ 0 A e x
    simp only [mul_zero, add_zero, zero_mul, sub_zero] at h2
    rw [← hLx] at h2
    rw [h2, abs_mul, abs_of_pos (by positivity)]
    have h3 : ‖L x‖ ^ (2 + α) ≤ r ^ (2 + α) := by
      rw [hLx]; exact Real.rpow_le_rpow (norm_nonneg _) (hnorm x hx1).le (by positivity)
    have h4 : 0 ≤ (2 + 3 * Lam) * (ε * δ) := by positivity
    calc (r ^ 2)⁻¹ * |w (L x) - γ * ⟪L x, e⟫ - quadP A (L x)|
        ≤ (r ^ 2)⁻¹ * ((2 + 3 * Lam) * (ε * δ) * r ^ (2 + α)) := by
          gcongr
          exact h1.trans (mul_le_mul_of_nonneg_left h3 h4)
      _ = (2 + 3 * Lam) * ε * (δ * r ^ α) := by rw [← hrr]; ring
      _ ≤ (2 + 3 * Lam) * δ₀ * (δ * r ^ α) := by gcongr


theorem norm_eProj_le {e : F} (he : ‖e‖ = 1) : ‖eProj e‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [eProj_apply, norm_smul, he, mul_one, Real.norm_eq_abs, one_mul]
  have := abs_real_inner_le_norm e x
  rwa [he, one_mul] at this

theorem abs_inner_le_sq (A : F →L[ℝ] F) (x : F) : |⟪A x, x⟫| ≤ ‖A‖ * ‖x‖ ^ 2 := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg _)

/-! ### One step of the induction -/

/-- **The induction step of [S] Lemma 7.6** (pp. 34–36). From the invariants at scale `r` and the
one-step lemma (`hstep`), with the correction `σ` of `det` (`hfix`), produce `l_{j+1} = γ' x_n`,
`P_{j+1}` with the invariants at scale `r ρ₀`. -/
theorem PtSetting.inv_step (H : PtSetting C₀ δ ε α e D w g A₀ Bq) (hδ : 0 < δ) (hα : 0 < α)
    (hα1 : α ≤ 1) (hεδ1 : ε * δ ≤ 1)
    {δ₀ ε₂ C₄ ρ₀ α₂ lam Lam a η₁ : ℝ} (hεδ₀ : ε ≤ δ₀) (hρ₀ : 0 < ρ₀) (_hρ₀1 : ρ₀ ≤ 1)
    (hlam : 0 < lam) (hC₄ : 0 < C₄) (ha : 0 < a)
    (hstep : ∀ (ε' : ℝ) (Ω : Set F) (v : F → ℝ) (A : F →L[ℝ] F),
      StepData e lam Lam (2 + 3 * Lam) δ₀ ε' Ω v A → 0 < ε' → ε' ≤ ε₂ →
      ∃ (γ : ℝ) (B : F →L[ℝ] F), IsSymmOp B ∧ (∀ x, ⟪x, e⟫ = 0 → quadP B x = 0) ∧
        (A + B).det = 1 ∧ |γ| ≤ C₄ * ε' ∧ ‖B‖ ≤ C₄ * ε' ∧
        ∀ x ∈ closure Ω ∩ ball 0 ρ₀, |v x - quadP (A + B) x - γ * ⟪x, e⟫| ≤ ε' * ρ₀ ^ (2 + α₂))
    (hfix : ∀ A X : F →L[ℝ] F, QuadClass (lam / 2) (Lam + lam / 2) A → IsSymmOp X →
      ∀ η : ℝ, 0 ≤ η → η ≤ η₁ → (∀ ξ, |⟪X ξ, ξ⟫| ≤ η * (lam / 2) * ‖ξ‖ ^ 2) →
      ∃ σ : ℝ, |σ| ≤ a * η ∧ (A + X + σ • eProj e).det = 1)
    (hδε₂ : δ ≤ ε₂) (hC4lam : C₄ * δ ≤ lam / 2) (hη : 4 * C₄ * δ ≤ lam * η₁)
    (hgap : ρ₀ ^ (2 + α₂) + ρ₀ ^ 2 * (ε * δ * C₄ * (1 + 2 * a / lam)) ≤ ρ₀ ^ (2 + α))
    {r γ : ℝ} {A : F →L[ℝ] F} (hr : 0 < r) (hr1 : r ≤ 1) (hγ : |γ| ≤ 1)
    (hA : QuadClass lam Lam A) (hAn : ‖A‖ ≤ Lam)
    (htan : ∀ x, quadP A (tanPart e x) =
      quadP A₀ (tanPart e x) - γ * Bq (tanPart e x) (tanPart e x))
    (happ : ∀ y ∈ closure D, ‖y‖ < r → |w y - γ * ⟪y, e⟫ - quadP A y| ≤ δ * r ^ (2 + α)) :
    ∃ (γ' : ℝ) (A' : F →L[ℝ] F), IsSymmOp A' ∧ A'.det = 1 ∧
      |γ' - γ| ≤ C₄ * (δ * r ^ α) ∧ ‖A' - A‖ ≤ C₄ * (3 + 4 * a / lam) * (δ * r ^ α) ∧
      (∀ x, quadP A' (tanPart e x) =
        quadP A₀ (tanPart e x) - γ' * Bq (tanPart e x) (tanPart e x)) ∧
      ∀ y ∈ closure D, ‖y‖ < r * ρ₀ →
        |w y - γ' * ⟪y, e⟫ - quadP A' y| ≤ δ * (r * ρ₀) ^ (2 + α) := by
  have he := H.norm_e
  have hεδ : 0 ≤ ε * δ := le_trans (norm_nonneg Bq) H.q_small
  set ε' := δ * r ^ α with hε'
  have hrα0 : 0 < r ^ α := Real.rpow_pos_of_pos hr _
  have hrα1 : r ^ α ≤ 1 := Real.rpow_le_one hr.le hr1 hα.le
  have hε'0 : 0 < ε' := mul_pos hδ hrα0
  have hε'δ : ε' ≤ δ := mul_le_of_le_one_right hδ.le hrα1
  have hSD := H.stepData hδ hα hα1 hεδ₀ hr hr1 hγ hA hAn htan happ
  obtain ⟨γt, B, hBs, hBt, hdetB, hγt, hBn, happB⟩ :=
    hstep ε' _ _ A hSD hε'0 (hε'δ.trans hδε₂)
  have hC4ε : C₄ * ε' ≤ lam / 2 := (mul_le_mul_of_nonneg_left hε'δ hC₄.le).trans hC4lam
  set τ := r * γt with hτ
  have hτb : |τ| ≤ C₄ * ε' := by
    rw [hτ, abs_mul, abs_of_pos hr]
    calc r * |γt| ≤ 1 * |γt| := by gcongr
      _ ≤ _ := by rw [one_mul]; exact hγt
  set Q := qOp e Bq with hQ
  have hQn : ‖Q‖ ≤ 2 * (ε * δ) := (norm_qOp_le he Bq).trans (by linarith [H.q_small])
  set X := (-τ) • Q with hX
  have hXs : IsSymmOp X := (isSymmOp_qOp e Bq).smul (-τ)
  have hXn : ‖X‖ ≤ C₄ * ε' * (2 * (ε * δ)) := by
    rw [hX, norm_smul, Real.norm_eq_abs, abs_neg]
    exact mul_le_mul hτb hQn (norm_nonneg _) (by positivity)
  have hAB0 := quadClass_add hA hBs hdetB hBn
  have hAB : QuadClass (lam / 2) (Lam + lam / 2) (A + B) :=
    { symm := hAB0.symm
      lower := fun ξ => le_trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
        (hAB0.lower ξ)
      upper := fun ξ => le_trans (hAB0.upper ξ)
        (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      det_eq := hAB0.det_eq }
  set η := 4 * C₄ * ε' * (ε * δ) / lam with hηdef
  have hη0 : 0 ≤ η := by positivity
  have hηlam : η * (lam / 2) = 2 * C₄ * ε' * (ε * δ) := by
    rw [hηdef]; field_simp; ring
  have hηη : η ≤ η₁ := by
    rw [hηdef, div_le_iff₀ hlam]
    have h1 : 4 * C₄ * ε' * (ε * δ) ≤ 4 * C₄ * δ * 1 := by
      have : 0 ≤ 4 * C₄ := by positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left hε'δ this) hεδ1 hεδ (by positivity)
    linarith
  have hXb : ∀ ξ, |⟪X ξ, ξ⟫| ≤ η * (lam / 2) * ‖ξ‖ ^ 2 := fun ξ => by
    refine (abs_inner_le_sq X ξ).trans ?_
    rw [hηlam]
    gcongr
    linarith
  obtain ⟨σ, hσ, hdet⟩ := hfix (A + B) X hAB hXs η hη0 hηη hXb
  refine ⟨γ + τ, A + B + X + σ • eProj e,
    ((hA.symm.add hBs).add hXs).add ((isSymmOp_eProj e).smul σ), hdet, ?_, ?_, ?_, ?_⟩
  · rw [add_sub_cancel_left]; exact hτb
  · have h1 : A + B + X + σ • eProj e - A = B + X + σ • eProj e := by abel
    rw [h1]
    have hE := norm_eProj_le he
    have h2 : ‖σ • eProj e‖ ≤ a * η := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) hE).trans hσ
    have h3 : a * η ≤ C₄ * (4 * a / lam) * ε' := by
      rw [hηdef]
      have : a * (4 * C₄ * ε' * (ε * δ) / lam) = C₄ * (4 * a / lam) * ε' * (ε * δ) := by ring
      rw [this]
      exact mul_le_of_le_one_right (by positivity) hεδ1
    have h4 : C₄ * ε' * (2 * (ε * δ)) ≤ C₄ * ε' * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h5 : C₄ * (3 + 4 * a / lam) * ε' = C₄ * ε' + C₄ * ε' * 2 + C₄ * (4 * a / lam) * ε' := by
      ring
    have h6 := norm_add₃_le (a := B) (b := X) (c := σ • eProj e)
    linarith
  · intro x
    have h0 : ⟪tanPart e x, e⟫ = 0 := inner_tanPart he x
    rw [quadP_add, quadP_add, quadP_add, hBt _ h0, quadP_smul σ (eProj e), quadP_eProj, h0,
      quadP_smul (-τ) Q, hQ, quadP_qOp, tanPart_tanPart he, htan x]
    ring
  · intro y hy hyr
    have hrne : r ≠ 0 := hr.ne'
    set x := r⁻¹ • y with hxdef
    have hxy : r • x = y := by rw [hxdef, smul_smul, mul_inv_cancel₀ hrne, one_smul]
    have hxn : ‖x‖ < ρ₀ := by
      rw [hxdef, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
      rw [inv_mul_lt_iff₀ hr]; exact hyr
    have hxc : x ∈ closure (smulCLE r hrne ⁻¹' D) := by
      rw [closure_preimage_cle]; show r • x ∈ closure D; rw [hxy]; exact hy
    have h1 := happB x ⟨hxc, mem_ball_zero_iff.2 hxn⟩
    simp only [smulCLE_apply] at h1
    rw [hxy] at h1
    have hid := scale_identity hrne w γ γt (A + B + X + σ • eProj e) e x
    rw [hxy] at hid
    have hsplit : (r ^ 2)⁻¹ * w y - γ / r * ⟪x, e⟫ - quadP (A + B + X + σ • eProj e) x -
        γt * ⟪x, e⟫ = ((r ^ 2)⁻¹ * w y - γ / r * ⟪x, e⟫ - quadP (A + B) x - γt * ⟪x, e⟫) -
          quadP X x - σ * quadP (eProj e) x := by
      rw [quadP_add, quadP_add (A + B), quadP_smul σ (eProj e)]; ring
    have hx1 : ‖x‖ ^ 2 ≤ ρ₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxn.le 2
    have hqX : |quadP X x| ≤ C₄ * ε' * (ε * δ) * ρ₀ ^ 2 := by
      rw [hX, quadP_smul, hQ, quadP_qOp, abs_mul, abs_neg]
      have := abs_bq_le he Bq x
      calc |τ| * |Bq (tanPart e x) (tanPart e x)| ≤ (C₄ * ε') * (ε * δ * ρ₀ ^ 2) := by
            refine mul_le_mul hτb (this.trans ?_) (abs_nonneg _) (by positivity)
            exact mul_le_mul H.q_small hx1 (sq_nonneg _) hεδ
        _ = _ := by ring
    have hqE : |σ * quadP (eProj e) x| ≤ a * η * (ρ₀ ^ 2 / 2) := by
      rw [abs_mul, quadP_eProj]
      have : |⟪x, e⟫ ^ 2 / 2| ≤ ρ₀ ^ 2 / 2 := by
        rw [abs_of_nonneg (by positivity)]
        have := real_inner_le_norm x e
        have h2 : ⟪x, e⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
          rw [← sq_abs]
          have := abs_real_inner_le_norm x e
          rw [he, mul_one] at this
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
        linarith
      exact mul_le_mul hσ this (abs_nonneg _) (by positivity)
    have hfin : |(r ^ 2)⁻¹ * w y - γ / r * ⟪x, e⟫ - quadP (A + B + X + σ • eProj e) x -
        γt * ⟪x, e⟫| ≤ ε' * ρ₀ ^ (2 + α) := by
      rw [hsplit]
      have h2 : a * η * (ρ₀ ^ 2 / 2) = ε' * (ρ₀ ^ 2 * (ε * δ * C₄ * (2 * a / lam))) := by
        rw [hηdef]; field_simp; ring
      have h3 : C₄ * ε' * (ε * δ) * ρ₀ ^ 2 = ε' * (ρ₀ ^ 2 * (ε * δ * C₄)) := by ring
      have h4 := mul_le_mul_of_nonneg_left hgap hε'0.le
      have t1 := abs_sub (((r ^ 2)⁻¹ * w y - γ / r * ⟪x, e⟫ - quadP (A + B) x - γt * ⟪x, e⟫) -
        quadP X x) (σ * quadP (eProj e) x)
      have t2 := abs_sub ((r ^ 2)⁻¹ * w y - γ / r * ⟪x, e⟫ - quadP (A + B) x - γt * ⟪x, e⟫)
        (quadP X x)
      have h6 : ε' * (ρ₀ ^ (2 + α₂) + ρ₀ ^ 2 * (ε * δ * C₄ * (1 + 2 * a / lam))) =
          ε' * ρ₀ ^ (2 + α₂) + ε' * (ρ₀ ^ 2 * (ε * δ * C₄)) +
            ε' * (ρ₀ ^ 2 * (ε * δ * C₄ * (2 * a / lam))) := by ring
      rw [h3] at hqX
      rw [h2] at hqE
      linarith [h1, hqX, hqE, h4, h6, t1, t2]
    rw [hid, abs_mul, abs_of_pos (by positivity)] at hfin
    have hr2 : 0 < r ^ 2 := by positivity
    have h5 := mul_le_mul_of_nonneg_left hfin hr2.le
    rw [← mul_assoc, mul_inv_cancel₀ hr2.ne', one_mul] at h5
    refine h5.trans (le_of_eq ?_)
    rw [Real.mul_rpow hr.le hρ₀.le, rpow_two_add_eq hr.le hα.le, hε']
    ring

end Bdry

theorem quadClass_mono {lam Lam lam' Lam' : ℝ} {A : F →L[ℝ] F} (h : QuadClass lam Lam A)
    (hl : lam' ≤ lam) (hL : Lam ≤ Lam') : QuadClass lam' Lam' A where
  symm := h.symm
  lower ξ := le_trans (mul_le_mul_of_nonneg_right hl (sq_nonneg _)) (h.lower ξ)
  upper ξ := le_trans (h.upper ξ) (mul_le_mul_of_nonneg_right hL (sq_nonneg _))
  det_eq := h.det_eq

/-! ### The induction -/

/-- **[S] Lemma 7.6**, for a fixed direction `e`: the induction over the scales `r₀^j`, from the
unconditional one-step lemma `exists_quadratic_improvement`. -/
theorem polynomialApproximation_holds {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {e : F} (he : ‖e‖ = 1) :
    PolynomialApproximation m α e := by
  intro C₀ hC₀
  have hC₀0 : 0 < C₀ := by linarith
  set lamA := (C₀ ^ m)⁻¹ with hlamA
  have hlamA0 : 0 < lamA := by positivity
  set lam := lamA / 2 with hlam
  have hlam0 : 0 < lam := by positivity
  set Lam := C₀ + lamA / 2 with hLam
  have hLam0 : 0 ≤ Lam := by positivity
  set β := (α + 1) / 2 with hβ
  set α₂ := (α + β) / 2 with hα₂
  have hα₂0 : 0 < α₂ := by rw [hα₂, hβ]; linarith
  have hα₂β : α₂ < β := by rw [hα₂, hβ]; linarith
  have hβ1 : β < 1 := by rw [hβ]; linarith
  have hαα₂ : α < α₂ := by rw [hα₂, hβ]; linarith
  obtain ⟨ρ₀, δ₀, ε₂, C₄, hρ₀, hρ₀8, hδ₀, -, hε₂, hC₄, hstep⟩ :=
    exists_quadratic_improvement (n := m + 1) he (lam := lam) (Lam := Lam) (α := α₂) (β := β)
      (K₁ := 2 + 3 * Lam) hlam0 hα₂0 hα₂β hβ1 (by positivity)
  obtain ⟨a, η₁, ha, hη₁, hfix⟩ :=
    exists_det_fix he (lam := lam / 2) (Lam := Lam + lam / 2) (by positivity)
  have hρ₀1 : ρ₀ < 1 := by linarith
  set q := ρ₀ ^ α with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hρ₀ _
  have hq1 : q < 1 := Real.rpow_lt_one hρ₀.le hρ₀1 hα
  have h1q : 0 < 1 - q := by linarith
  set gap := ρ₀ ^ (2 + α) - ρ₀ ^ (2 + α₂) with hgap
  have hgap0 : 0 < gap := by
    rw [hgap, sub_pos]
    exact Real.rpow_lt_rpow_of_exponent_gt hρ₀ hρ₀1 (by linarith)
  set C₅ := C₄ * (3 + 4 * a / lam) with hC₅
  have hC₅0 : 0 < C₅ := by positivity
  set δ := min (min ε₂ 1) (min (min ((1 - q) / C₄) ((1 - q) * lamA / (2 * C₅)))
    (min (lam / (2 * C₄)) (lam * η₁ / (4 * C₄)))) with hδdef
  have hδ0 : 0 < δ := by
    simp only [hδdef, lt_min_iff]
    refine ⟨⟨hε₂, one_pos⟩, ⟨⟨by positivity, by positivity⟩, by positivity, by positivity⟩⟩
  have hδε₂ : δ ≤ ε₂ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ2 : δ ≤ (1 - q) / C₄ :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ3 : δ ≤ (1 - q) * lamA / (2 * C₅) :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ4 : δ ≤ lam / (2 * C₄) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ5 : δ ≤ lam * η₁ / (4 * C₄) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set K := ρ₀ ^ 2 * (δ * C₄ * (1 + 2 * a / lam)) with hK
  have hK0 : 0 < K := by positivity
  set ε := min (min δ₀ 1) (gap / K) with hεdef
  have hε0 : 0 < ε := lt_min (lt_min hδ₀ one_pos) (by positivity)
  have hεδ₀ : ε ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hεK : ε * K ≤ gap := by
    have := min_le_right (min δ₀ 1) (gap / K)
    rw [← hεdef, le_div_iff₀ hK0] at this
    exact this
  have hεδ1 : ε * δ ≤ 1 := by
    have := mul_le_mul hε1 hδ1 hδ0.le zero_le_one
    linarith
  have hgapI : ρ₀ ^ (2 + α₂) + ρ₀ ^ 2 * (ε * δ * C₄ * (1 + 2 * a / lam)) ≤ ρ₀ ^ (2 + α) := by
    have : ρ₀ ^ 2 * (ε * δ * C₄ * (1 + 2 * a / lam)) = ε * K := by rw [hK]; ring
    rw [this]; linarith
  have hC4lam : C₄ * δ ≤ lam / 2 := by
    rw [le_div_iff₀ (by positivity)] at hδ4; linarith
  have hη : 4 * C₄ * δ ≤ lam * η₁ := by
    rw [le_div_iff₀ (by positivity)] at hδ5; linarith
  set Mγ := C₄ * δ / (1 - q) with hMγ
  set MA := C₅ * δ / (1 - q) with hMA
  have hMγ1 : Mγ ≤ 1 := by
    rw [hMγ, div_le_one h1q]; rw [le_div_iff₀ hC₄] at hδ2; linarith
  have hMAle : MA ≤ lamA / 2 := by
    rw [hMA, div_le_iff₀ h1q]; rw [le_div_iff₀ (by positivity)] at hδ3; linarith
  have hMγ0 : 0 ≤ Mγ := by positivity
  have hMA0 : 0 ≤ MA := by positivity
  refine ⟨δ, hδ0, ε, hε0, ρ₀, hρ₀, hρ₀1, ?_⟩
  intro D w g A₀ Bq H
  have hA₀ := quadClass_of_psd hC₀ H.symm H.psd H.norm_le H.det_eq
  have key : ∀ j : ℕ, ∃ (γ : ℝ) (A : F →L[ℝ] F), IsSymmOp A ∧ A.det = 1 ∧
      |γ| ≤ Mγ * (1 - q ^ j) ∧ ‖A - A₀‖ ≤ MA * (1 - q ^ j) ∧
      (∀ x, quadP A (tanPart e x) =
        quadP A₀ (tanPart e x) - γ * Bq (tanPart e x) (tanPart e x)) ∧
      ∀ y ∈ closure D, ‖y‖ < ρ₀ ^ j →
        |w y - γ * ⟪y, e⟫ - quadP A y| ≤ δ * (ρ₀ ^ j) ^ (2 + α) := by
    intro j
    induction j with
    | zero =>
      refine ⟨0, A₀, H.symm, H.det_eq, by simp, by simp, fun x => by ring, ?_⟩
      have hc : ContinuousOn (fun y => |w y - 0 * ⟪y, e⟫ - quadP A₀ y|) (closure D) :=
        ((H.continuousOn.sub (continuousOn_const.mul
          (continuous_id.inner continuous_const).continuousOn)).sub
            (continuous_quadP A₀).continuousOn).abs
      intro y hy hy1
      rw [pow_zero, Real.one_rpow, mul_one]
      refine le_on_closure hc (fun x hx hx1 => ?_) y hy (by rwa [pow_zero] at hy1)
      simpa [quadP_def] using H.close x hx hx1
    | succ j ih =>
      obtain ⟨γ, A, hAs, hAd, hγ, hAn, htan, happ⟩ := ih
      have hqj0 : 0 ≤ q ^ j := by positivity
      have hqj1 : q ^ j ≤ 1 := pow_le_one₀ hq0.le hq1.le
      have hγ1 : |γ| ≤ 1 := hγ.trans ((mul_le_of_le_one_right hMγ0 (by linarith)).trans hMγ1)
      have hAA : ‖A - A₀‖ ≤ lamA / 2 :=
        hAn.trans ((mul_le_of_le_one_right hMA0 (by linarith)).trans hMAle)
      have hAc0 := quadClass_add hA₀ (hAs.sub H.symm) (by rw [add_sub_cancel]; exact hAd) hAA
      rw [add_sub_cancel] at hAc0
      have hAc : QuadClass lam Lam A := quadClass_mono hAc0 (by rw [hlam]; linarith) le_rfl
      have hAnL : ‖A‖ ≤ Lam := by
        have := norm_add_le A₀ (A - A₀)
        rw [add_sub_cancel] at this
        linarith [H.norm_le]
      have hr : 0 < ρ₀ ^ j := pow_pos hρ₀ j
      have hr1 : ρ₀ ^ j ≤ 1 := pow_le_one₀ hρ₀.le hρ₀1.le
      obtain ⟨γ', A', hA's, hA'd, hγ', hA'n, htan', happ'⟩ :=
        H.inv_step hδ0 hα hα1.le hεδ1 hεδ₀ hρ₀ hρ₀1.le hlam0 hC₄ ha hstep hfix hδε₂ hC4lam hη
          hgapI hr hr1 hγ1 hAc hAnL htan happ
      have hrα : (ρ₀ ^ j) ^ α = q ^ j := pow_rpow_comm' hρ₀.le j α
      rw [hrα] at hγ' hA'n
      have hsucc : q ^ (j + 1) = q ^ j * q := pow_succ q j
      refine ⟨γ', A', hA's, hA'd, ?_, ?_, htan', ?_⟩
      · have h1 : |γ'| ≤ |γ' - γ| + |γ| := by
          have := abs_add_le (γ' - γ) γ; rwa [sub_add_cancel] at this
        have h2 : C₄ * (δ * q ^ j) = Mγ * (1 - q) * q ^ j := by
          rw [hMγ]; field_simp
        have h3 : Mγ * (1 - q) * q ^ j + Mγ * (1 - q ^ j) = Mγ * (1 - q ^ j * q) := by ring
        rw [hsucc]; linarith
      · have h1 : ‖A' - A₀‖ ≤ ‖A' - A‖ + ‖A - A₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        have h2 : C₄ * (3 + 4 * a / lam) * (δ * q ^ j) = MA * (1 - q) * q ^ j := by
          rw [hMA, hC₅]; field_simp
        have h3 : MA * (1 - q) * q ^ j + MA * (1 - q ^ j) = MA * (1 - q ^ j * q) := by ring
        rw [hsucc]; linarith
      · intro y hy hyr
        rw [pow_succ]
        exact happ' y hy (by rwa [pow_succ] at hyr)
  intro j
  obtain ⟨γ, A, hAs, hAd, -, -, -, happ⟩ := key j
  exact ⟨γ, A, hAs, hAd, fun x hx hxr => by
    simpa [quadP_def] using happ x (subset_closure hx) hxr⟩

end MongeAmpere.BoundaryExpansion

end
