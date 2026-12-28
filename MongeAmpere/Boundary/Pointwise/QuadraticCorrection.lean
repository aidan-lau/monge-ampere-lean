/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pointwise.AffineRescaling
public import MongeAmpere.Boundary.Pointwise.IterationStep

/-!
# Tools for the induction of [S] Lemma 7.6

Source: Savin, JAMS 2013 (arXiv 1101.5436), proof of Lemma 7.6 (pp. 33–36). Savin's
`P_{m+1} = P_m + P̃_m - r γ̃_m q̃ + σ_m x_n²` needs, besides the one-step lemma
(`BoundaryPointwise.exists_iteration_step_of_halfDomainC2Beta`), the operator of the tangential
quadratic `q̃` and the choice of `σ_m` with `det D²P_{m+1} = 1`.

* `tanOp`, `qOp`: `x ↦ x'` and the symmetric operator with `⟪qOp x, x⟫/2 = q̃(x')`.
* `exists_det_fix`: a small symmetric perturbation of `A ∈ QuadClass` is corrected to
  determinant one by `σ e ⊗ e`, `|σ| ≤ a η` (intermediate value theorem and monotonicity of
  `det`, from `exists_det_rankOne_bounds`).
* `detGE_of_fun`, `detLE_of_fun`: from `det D²v = G` (viscosity, function right hand side) to
  constant bounds on an open subset.
* `quadClass_of_psd`: `P₀` with `det = 1`, `‖D²P₀‖ ≤ C₀` lies in `QuadClass (C₀^{-(n-1)}) C₀`.
* `le_on_closure`: an estimate on `D ∩ B_ρ` extends to `D̄ ∩ B_ρ` by continuity.
-/

public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryExpansion

open MongeAmpere MongeAmpere.BoundaryLocalization MongeAmpere.BoundaryPointwise

variable {m : ℕ}

local notation "F" => EuclideanSpace ℝ (Fin (m + 1))

theorem norm_tanPart_le {e : F} (he : ‖e‖ = 1) (x : F) : ‖tanPart e x‖ ≤ ‖x‖ := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hte : ⟪tanPart e x, e⟫ = 0 := by
    rw [tanPart, inner_sub_left, real_inner_smul_left, hee]; ring
  have h1 : x = tanPart e x + ⟪x, e⟫ • e := by rw [tanPart]; abel
  have h2 := norm_add_sq_real (tanPart e x) (⟪x, e⟫ • e)
  rw [real_inner_smul_right, hte, ← h1] at h2
  have h3 := sq_nonneg ‖⟪x, e⟫ • e‖
  have h4 : ‖tanPart e x‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h4

theorem inner_tanPart {e : F} (he : ‖e‖ = 1) (x : F) : ⟪tanPart e x, e⟫ = 0 := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  rw [tanPart, inner_sub_left, real_inner_smul_left, hee]; ring

theorem tanPart_tanPart {e : F} (he : ‖e‖ = 1) (x : F) : tanPart e (tanPart e x) = tanPart e x := by
  conv_lhs => rw [tanPart]
  rw [inner_tanPart he, zero_smul, sub_zero]

/-- `det` is continuous on `F →L[ℝ] F`. -/
theorem continuous_clm_det : Continuous fun A : F →L[ℝ] F => A.det := by
  let b := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis
  let T : (F →L[ℝ] F) →ₗ[ℝ] Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    (LinearMap.toMatrix b b).toLinearMap ∘ₗ ContinuousLinearMap.coeLM ℝ
  have hT : Continuous T := T.continuous_of_finiteDimensional
  have h := hT.matrix_det
  convert h using 1
  funext A
  simp [T, ContinuousLinearMap.det, LinearMap.det_toMatrix]

/-! ### The operator of `q̃` -/

/-- `x ↦ x' = x - x_n e`. -/
@[expose] noncomputable def tanOp (e : F) : F →L[ℝ] F := ContinuousLinearMap.id ℝ F - eProj e

theorem tanOp_apply (e x : F) : tanOp e x = tanPart e x := by
  rw [tanOp, sub_apply, ContinuousLinearMap.id_apply, eProj_apply, tanPart,
    real_inner_comm]

/-- The symmetric operator `Q` with `⟪Q v, w⟫ = q(v', w') + q(w', v')`. -/
@[expose] noncomputable def qOp (e : F) (Bq : F →L[ℝ] F →L[ℝ] ℝ) : F →L[ℝ] F :=
  InnerProductSpace.continuousLinearMapOfBilin
    (Bq.bilinearComp (tanOp e) (tanOp e) + (Bq.bilinearComp (tanOp e) (tanOp e)).flip)

theorem inner_qOp (e : F) (Bq : F →L[ℝ] F →L[ℝ] ℝ) (v w : F) :
    ⟪qOp e Bq v, w⟫ = Bq (tanPart e v) (tanPart e w) + Bq (tanPart e w) (tanPart e v) := by
  rw [qOp, InnerProductSpace.continuousLinearMapOfBilin_apply]
  simp only [add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.bilinearComp_apply, tanOp_apply]

theorem isSymmOp_qOp (e : F) (Bq : F →L[ℝ] F →L[ℝ] ℝ) : IsSymmOp (qOp e Bq) := fun v w => by
  rw [inner_qOp, real_inner_comm, inner_qOp]; ring

theorem quadP_qOp (e : F) (Bq : F →L[ℝ] F →L[ℝ] ℝ) (x : F) :
    quadP (qOp e Bq) x = Bq (tanPart e x) (tanPart e x) := by
  rw [quadP_def, inner_qOp]; ring

theorem norm_qOp_le {e : F} (he : ‖e‖ = 1) (Bq : F →L[ℝ] F →L[ℝ] ℝ) :
    ‖qOp e Bq‖ ≤ 2 * ‖Bq‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  set y := qOp e Bq x
  have hb : ∀ a b : F, |Bq (tanPart e a) (tanPart e b)| ≤ ‖Bq‖ * ‖a‖ * ‖b‖ := fun a b => by
    have := Bq.le_opNorm₂ (tanPart e a) (tanPart e b)
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    have h1 := norm_tanPart_le he a
    have h2 := norm_tanPart_le he b
    gcongr
  have h1 : ‖y‖ ^ 2 ≤ 2 * ‖Bq‖ * ‖x‖ * ‖y‖ := by
    rw [← real_inner_self_eq_norm_sq, inner_qOp]
    have := hb x y
    have := hb y x
    rw [abs_le] at *
    nlinarith
  rcases (norm_nonneg y).eq_or_lt with h | h
  · rw [← h]; positivity
  · nlinarith

/-! ### Correcting the determinant -/

/-- **`σ_m` of [S] p. 35.** For `A ∈ QuadClass lam Lam` and a symmetric `X` with
`|⟪X ξ, ξ⟫| ≤ η lam |ξ|²`, `η ≤ η₁`, some `σ` with `|σ| ≤ a η` gives
`det(A + X + σ e⊗e) = 1`. -/
theorem exists_det_fix {e : F} (he : ‖e‖ = 1) {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ a η₁ : ℝ, 0 < a ∧ 0 < η₁ ∧ ∀ A X : F →L[ℝ] F, QuadClass lam Lam A → IsSymmOp X →
      ∀ η : ℝ, 0 ≤ η → η ≤ η₁ → (∀ ξ, |⟪X ξ, ξ⟫| ≤ η * lam * ‖ξ‖ ^ 2) →
      ∃ σ : ℝ, |σ| ≤ a * η ∧ (A + X + σ • eProj e).det = 1 := by
  obtain ⟨a, ε₁, ha, hε₁, H⟩ := exists_det_rankOne_bounds (n := m + 1) he hlam (b := 1)
    (by norm_num)
  have hL : 0 < |Lam| + lam := by positivity
  refine ⟨a, min ε₁ (lam / (2 * (|Lam| + lam))), ha, lt_min hε₁ (by positivity), ?_⟩
  intro A X hA hX η hη hη₁ hXb
  have hηε : η ≤ ε₁ := hη₁.trans (min_le_left _ _)
  have hηl : η * (|Lam| + lam) ≤ lam / 2 := by
    have := hη₁.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨hdetP, hposP, hdetM, hposM⟩ := H A hA η hη hηε
  simp only [one_mul] at hdetP hposP hdetM hposM
  have hsA := hA.symm
  have hsE := isSymmOp_eProj e
  have hAup : ∀ ξ : F, ⟪A ξ, ξ⟫ ≤ |Lam| * ‖ξ‖ ^ 2 := fun ξ =>
    (hA.upper ξ).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  -- the two ends
  set φ : ℝ → ℝ := fun σ => (A + X + σ • eProj e).det with hφ
  have hφc : Continuous φ :=
    continuous_clm_det.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hup : 1 ≤ φ (a * η) := by
    have hZ : ((1 - η) • A + (a * η) • eProj e).IsPositive :=
      MongeAmpere.isPositive_of_inner ((hsA.smul _).add (hsE.smul _)).isSelfAdjoint
        fun ξ => le_trans (by positivity) (hposP ξ)
    have hYZ : ((A + X + (a * η) • eProj e) - ((1 - η) • A + (a * η) • eProj e)).IsPositive :=
      MongeAmpere.isPositive_of_inner
        (((hsA.add hX).add (hsE.smul _)).sub ((hsA.smul _).add (hsE.smul _))).isSelfAdjoint
        fun ξ => by
          simp only [sub_apply, add_apply,
            smul_apply, inner_sub_left, inner_add_left, real_inner_smul_left]
          have h1 := hXb ξ
          have h2 := hA.lower ξ
          rw [abs_le] at h1
          nlinarith
    have := MongeAmpere.det_le_det_of_isPositive hZ hYZ
    simp only [hφ]
    linarith
  have hdown : φ (-(a * η)) ≤ 1 := by
    have hY : (A + X + (-(a * η)) • eProj e).IsPositive :=
      MongeAmpere.isPositive_of_inner ((hsA.add hX).add (hsE.smul _)).isSelfAdjoint fun ξ => by
        have h0 := hposM ξ
        simp only [add_apply, sub_apply,
          smul_apply, inner_add_left, inner_sub_left,
          real_inner_smul_left] at h0 ⊢
        have h1 := hXb ξ
        have h3 := hAup ξ
        rw [abs_le] at h1
        have h4 : η * ⟪A ξ, ξ⟫ ≤ η * (|Lam| * ‖ξ‖ ^ 2) := mul_le_mul_of_nonneg_left h3 hη
        have h5 : η * (|Lam| * ‖ξ‖ ^ 2) + η * lam * ‖ξ‖ ^ 2 ≤ lam / 2 * ‖ξ‖ ^ 2 := by
          have := mul_le_mul_of_nonneg_right hηl (sq_nonneg ‖ξ‖)
          linarith
        nlinarith
    have hZY : (((1 + η) • A - (a * η) • eProj e) - (A + X + (-(a * η)) • eProj e)).IsPositive :=
      MongeAmpere.isPositive_of_inner
        (((hsA.smul _).sub (hsE.smul _)).sub ((hsA.add hX).add (hsE.smul _))).isSelfAdjoint
        fun ξ => by
          simp only [sub_apply, add_apply,
            smul_apply, inner_sub_left, inner_add_left, real_inner_smul_left]
          have h1 := hXb ξ
          have h2 := hA.lower ξ
          rw [abs_le] at h1
          nlinarith
    have := MongeAmpere.det_le_det_of_isPositive hY hZY
    simp only [hφ]
    linarith
  have hle : -(a * η) ≤ a * η := by nlinarith
  obtain ⟨σ, hσ, hσ1⟩ := intermediate_value_Icc hle hφc.continuousOn ⟨hdown, hup⟩
  exact ⟨σ, abs_le.2 ⟨hσ.1, hσ.2⟩, hσ1⟩

/-! ### Viscosity bounds, the class of `P₀`, closure -/

theorem detGE_of_fun {U V : Set F} {v G : F → ℝ} {c : ℝ} (hV : IsOpen V) (hVU : V ⊆ U)
    (h : MongeAmpere.DetHessianGEFun U v G) (hc : ∀ x ∈ V, c ≤ G x) : DetHessianGE V v c := by
  intro x hx φ hφ hmax
  have : IsLocalMaxOn (v - φ) U x := (hmax.isLocalMax (hV.mem_nhds hx)).isLocalMaxOn U
  exact (hc x hx).trans (h x (hVU hx) φ hφ this)

theorem detLE_of_fun {U V : Set F} {v G : F → ℝ} {c : ℝ} (hV : IsOpen V) (hVU : V ⊆ U)
    (h : MongeAmpere.DetHessianLEFun U v G) (hc : ∀ x ∈ V, G x ≤ c) : DetHessianLE V v c := by
  intro x hx φ hφ hcv hmin
  have : IsLocalMinOn (v - φ) U x := (hmin.isLocalMin (hV.mem_nhds hx)).isLocalMinOn U
  exact (h x (hVU hx) φ hφ hcv this).trans (hc x hx)

theorem quadClass_of_psd {A : F →L[ℝ] F} {C : ℝ} (hC : 1 ≤ C) (hs : IsSymmOp A)
    (hpsd : ∀ v, 0 ≤ ⟪A v, v⟫) (hn : ‖A‖ ≤ C) (hdet : A.det = 1) :
    QuadClass (C ^ m)⁻¹ C A where
  symm := hs
  lower ξ := by
    have := MongeAmpere.inv_pow_mul_le_inner_of_det_eq_one
      (MongeAmpere.isPositive_of_inner hs.isSelfAdjoint hpsd) hC hn hdet ξ
    simpa using this
  upper ξ := by
    refine (real_inner_le_norm _ _).trans ?_
    have := A.le_opNorm ξ
    calc ‖A ξ‖ * ‖ξ‖ ≤ ‖A‖ * ‖ξ‖ * ‖ξ‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ ≤ C * ‖ξ‖ * ‖ξ‖ := by gcongr
      _ = C * ‖ξ‖ ^ 2 := by ring
  det_eq := hdet

theorem le_on_closure {D : Set F} {φ : F → ℝ} {ρ c : ℝ} (hφ : ContinuousOn φ (closure D))
    (h : ∀ x ∈ D, ‖x‖ < ρ → φ x ≤ c) : ∀ x ∈ closure D, ‖x‖ < ρ → φ x ≤ c := by
  intro x hx hxρ
  have : (𝓝[D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  have ht : Tendsto φ (𝓝[D] x) (𝓝 (φ x)) :=
    ((hφ x hx).mono subset_closure).tendsto
  have hb : ball (0 : F) ρ ∈ 𝓝 x := isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hxρ)
  have hev : ∀ᶠ y in 𝓝[D] x, φ y ≤ c := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hb] with y hy hy1
    exact h y hy (mem_ball_zero_iff.1 hy1)
  exact le_of_tendsto ht hev

end MongeAmpere.BoundaryExpansion

end
