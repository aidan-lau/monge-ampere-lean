/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pointwise.UniformClosenessNearFace
public import MongeAmpere.Boundary.Pointwise.PerturbedQuadratics
public import MongeAmpere.Boundary.Pointwise.LimitTaylorExpansion
public import MongeAmpere.Boundary.Pointwise.RotationInvariance

/-!
# Savin's Lemma 7.5

Source: Savin, arXiv 1101.5436, Lemma 7.5 and its proof, pp. 31–33. The compactness argument:
a sequence of counterexamples with `σ_m → 0` has (after subsequences,
`Boundary/Pointwise/RescaledLimit.lean`) a limit solving the problem of Theorem 6.4 with data
`min(1, p_∞)` on the plane; Theorem 6.4 (`limit_taylor`) gives `γ`, `P_∞`; closeness up to the face
(`Boundary/Pointwise/UniformClosenessNearFace.lean`) and the perturbed polynomials `P_m`
(`Boundary/Pointwise/PerturbedQuadratics.lean`) give the conclusion for large `m`, a contradiction.

* `ptData_of_close`: the estimates of `PtData` for the rescaling `ũ(x) = (w − γx_n)(ϱx)/ϱ²` from
  closeness `|w − γx_n − P| ≤ δϱ²` in `D ∩ B_ϱ` and `P(x') = p(x') − γ q(x')`;
* `quadraticApproximationDir_holds`: Lemma 7.5 for a fixed direction;
* `quadraticApproximation_holds`: `QuadraticApproximation m k α lam Lam ϱp` for `0 ≤ α`,
  `0 < lam ≤ Lam`, `ϱp ≤ 1`.
-/

public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryExpansion.Compactness

open MongeAmpere MongeAmpere.BoundaryPointwise MongeAmpere.BoundaryViscosity MongeAmpere.HalfDomainViscosity

variable {m : ℕ}

local notation "F" => EuclideanSpace ℝ (Fin (m + 1))

theorem tanPart_smul (e x : F) (ϱ : ℝ) : tanPart e (ϱ • x) = ϱ • tanPart e x := by
  simp only [tanPart, inner_smul_left, smul_sub, smul_smul, RCLike.conj_to_real]

theorem norm_smul_rpow_le {ϱ a : ℝ} (hϱ : 0 < ϱ) (hϱ1 : ϱ ≤ 1) (ha : 2 ≤ a) (x : F) :
    ‖ϱ • x‖ ^ a ≤ ϱ ^ 2 * ‖x‖ ^ a := by
  rw [norm_smul, Real.norm_of_nonneg hϱ.le, Real.mul_rpow hϱ.le (norm_nonneg _)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
  have := Real.rpow_le_rpow_of_exponent_ge hϱ hϱ1 ha
  rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this

/-- **The estimates of `PtData` for the rescaling** ([S] p. 32–33). -/
theorem ptData_of_close {k σ α f₀ lam Lam : ℝ} {e : F} {D : Set F} {w g : F → ℝ}
    {Bq Bp : F →L[ℝ] F →L[ℝ] ℝ} (R : RescaledData k σ α f₀ lam Lam e D w g Bq Bp) (hα : 0 ≤ α)
    {C₀ δ ε ϱ γ : ℝ} {A : F →L[ℝ] F} (hϱ : 0 < ϱ) (hϱ1 : ϱ ≤ 1) (hϱk : ϱ ≤ k⁻¹)
    (hσ0 : 0 ≤ σ) (hσ : σ * (1 + |γ|) ≤ ε * δ) (hAs : IsSymmOp A) (hpsd : ∀ v, 0 ≤ ⟪A v, v⟫)
    (hdet : A.det = f₀) (hnorm : ‖A‖ ≤ C₀)
    (hlo : ∀ x, C₀⁻¹ * ‖tanPart e x‖ ^ 2 ≤ ⟪A (tanPart e x), tanPart e x⟫ / 2)
    (hup : ∀ x, ⟪A (tanPart e x), tanPart e x⟫ / 2 ≤ C₀ * ‖tanPart e x‖ ^ 2)
    (hface : ∀ x, ⟪A (tanPart e x), tanPart e x⟫ / 2 =
      Bp (tanPart e x) (tanPart e x) - γ * Bq (tanPart e x) (tanPart e x))
    (hclose : ∀ y ∈ D, ‖y‖ < ϱ → |w y - γ * ⟪y, e⟫ - ⟪A y, y⟫ / 2| ≤ δ * ϱ ^ 2) :
    PtData C₀ δ ε α f₀ e {x | ϱ • x ∈ D} (fun x => (w (ϱ • x) - γ * ⟪ϱ • x, e⟫) / ϱ ^ 2)
      (fun x => g (ϱ • x)) A (ϱ • Bq) := by
  have hσ1 : σ ≤ ε * δ := le_trans (by nlinarith [abs_nonneg γ]) hσ
  have hnx : ∀ x : F, ‖ϱ • x‖ = ϱ * ‖x‖ := fun x => by
    rw [norm_smul, Real.norm_of_nonneg hϱ.le]
  have hfr : ∀ x, x ∈ frontier {x : F | ϱ • x ∈ D} → ϱ • x ∈ frontier D := by
    intro x hx
    have h := (Homeomorph.smulOfNeZero ϱ hϱ.ne' : F ≃ₜ F).preimage_frontier D
    have hx' : x ∈ frontier ((Homeomorph.smulOfNeZero ϱ hϱ.ne' : F ≃ₜ F) ⁻¹' D) := hx
    rw [← h] at hx'
    exact hx'
  have hB : ∀ (B : F →L[ℝ] F →L[ℝ] ℝ) (x : F), B (tanPart e (ϱ • x)) (tanPart e (ϱ • x)) =
      ϱ ^ 2 * B (tanPart e x) (tanPart e x) := fun B x => by
    rw [tanPart_smul]
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
  have hBq := hB Bq
  have hP2 : ∀ x : F, 0 ≤ ‖x‖ ^ (2 + α) := fun x => Real.rpow_nonneg (norm_nonneg _) _
  refine
    { rhs := fun x hx hx1 => ?_
      close := fun x hx hx1 => ?_
      symm := hAs
      psd := hpsd
      det_eq := hdet
      norm_le := hnorm
      p_lower := hlo
      p_upper := hup
      bdry_q := fun x hx hx1 => ?_
      q_small := ?_
      bdry_p := fun x hx hx1 => ?_ }
  · have hxk : ‖ϱ • x‖ ≤ k⁻¹ := by rw [hnx]; nlinarith [norm_nonneg x]
    refine (R.rhs _ hx hxk).trans ?_
    have h1 : ‖ϱ • x‖ ^ α ≤ ‖x‖ ^ α :=
      Real.rpow_le_rpow (norm_nonneg _) (by rw [hnx]; nlinarith [norm_nonneg x]) hα
    calc σ * ‖ϱ • x‖ ^ α ≤ σ * ‖x‖ ^ α := mul_le_mul_of_nonneg_left h1 hσ0
      _ ≤ ε * δ * ‖x‖ ^ α := mul_le_mul_of_nonneg_right hσ1 (Real.rpow_nonneg (norm_nonneg _) _)
  · have hxϱ : ‖ϱ • x‖ < ϱ := by rw [hnx]; nlinarith
    have h1 := hclose _ hx hxϱ
    have h2 : ⟪A (ϱ • x), ϱ • x⟫ = ϱ ^ 2 * ⟪A x, x⟫ := by
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    rw [h2] at h1
    have hϱ2 : 0 < ϱ ^ 2 := by positivity
    have : (w (ϱ • x) - γ * ⟪ϱ • x, e⟫) / ϱ ^ 2 - ⟪A x, x⟫ / 2 =
        (w (ϱ • x) - γ * ⟪ϱ • x, e⟫ - ϱ ^ 2 * ⟪A x, x⟫ / 2) / ϱ ^ 2 := by
      field_simp
    rw [this, abs_div, abs_of_pos hϱ2, div_le_iff₀ hϱ2]
    exact h1
  · have hy := hfr x hx
    have hyk : ‖ϱ • x‖ ≤ k⁻¹ := by rw [hnx]; nlinarith [norm_nonneg x]
    have h1 := R.bdry_q _ hy hyk
    rw [hBq, inner_smul_left, RCLike.conj_to_real] at h1
    have h2 := norm_smul_rpow_le hϱ hϱ1 (by linarith : (2 : ℝ) ≤ 2 + α) x
    have h3 : |ϱ * (⟪x, e⟫ - ϱ * Bq (tanPart e x) (tanPart e x))| ≤ ϱ * (σ * ‖x‖ ^ (2 + α)) := by
      have : ϱ * (⟪x, e⟫ - ϱ * Bq (tanPart e x) (tanPart e x)) =
          ϱ * ⟪x, e⟫ - ϱ ^ 2 * Bq (tanPart e x) (tanPart e x) := by ring
      rw [this]
      refine h1.trans ?_
      calc σ * ‖ϱ • x‖ ^ (2 + α) ≤ σ * (ϱ ^ 2 * ‖x‖ ^ (2 + α)) :=
            mul_le_mul_of_nonneg_left h2 hσ0
        _ = ϱ ^ 2 * (σ * ‖x‖ ^ (2 + α)) := by ring
        _ ≤ ϱ * (σ * ‖x‖ ^ (2 + α)) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg hσ0 (hP2 x))
    rw [abs_mul, abs_of_pos hϱ] at h3
    have h4 := le_of_mul_le_mul_left h3 hϱ
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    exact h4.trans (mul_le_mul_of_nonneg_right hσ1 (hP2 x))
  · rw [norm_smul, Real.norm_of_nonneg hϱ.le]
    calc ϱ * ‖Bq‖ ≤ 1 * σ := mul_le_mul hϱ1 R.q_small (norm_nonneg _) zero_le_one
      _ ≤ ε * δ := by rw [one_mul]; exact hσ1
  · have hy := hfr x hx
    have hyk : ‖ϱ • x‖ ≤ k⁻¹ := by rw [hnx]; nlinarith [norm_nonneg x]
    have h1 := R.bdry_q _ hy hyk
    have h1' := R.bdry_p _ hy hyk
    rw [hBq, inner_smul_left, RCLike.conj_to_real] at h1
    rw [hB Bp] at h1'
    rw [inner_smul_left, RCLike.conj_to_real]
    have h2 := norm_smul_rpow_le hϱ hϱ1 (by linarith : (2 : ℝ) ≤ 2 + α) x
    rw [hface]
    set a := Bp (tanPart e x) (tanPart e x)
    set b := Bq (tanPart e x) (tanPart e x)
    set t := ‖ϱ • x‖ ^ (2 + α)
    have hϱ2 : 0 < ϱ ^ 2 := by positivity
    have key : |w (ϱ • x) - γ * (ϱ * ⟪x, e⟫) - ϱ ^ 2 * (a - γ * b)| ≤ (1 + |γ|) * (σ * t) := by
      have : w (ϱ • x) - γ * (ϱ * ⟪x, e⟫) - ϱ ^ 2 * (a - γ * b) =
          (w (ϱ • x) - ϱ ^ 2 * a) - γ * (ϱ * ⟪x, e⟫ - ϱ ^ 2 * b) := by ring
      rw [this]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have := mul_le_mul_of_nonneg_left h1 (abs_nonneg γ)
      linarith
    have : (w (ϱ • x) - γ * (ϱ * ⟪x, e⟫)) / ϱ ^ 2 - (a - γ * b) =
        (w (ϱ • x) - γ * (ϱ * ⟪x, e⟫) - ϱ ^ 2 * (a - γ * b)) / ϱ ^ 2 := by
      field_simp
    rw [this, abs_div, abs_of_pos hϱ2, div_le_iff₀ hϱ2]
    refine key.trans ?_
    calc (1 + |γ|) * (σ * t) ≤ (1 + |γ|) * (σ * (ϱ ^ 2 * ‖x‖ ^ (2 + α))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hσ0) (by positivity)
      _ = (σ * (1 + |γ|)) * ‖x‖ ^ (2 + α) * ϱ ^ 2 := by ring
      _ ≤ (ε * δ) * ‖x‖ ^ (2 + α) * ϱ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσ (hP2 x)) hϱ2.le

/-- **[S] Lemma 7.5 for a fixed direction** (by compactness, pp. 31–33). -/
theorem quadraticApproximationDir_holds {k α lam Lam ϱp : ℝ} (hk : 0 < k) (hα : 0 ≤ α)
    (hlam : 0 < lam)
    (hLam : lam ≤ Lam) (hϱp : 0 < ϱp) (hϱp1 : ϱp ≤ 1) {e : F} (he : ‖e‖ = 1) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ QuadraticApproximationDir m k α lam Lam ϱp C₀ e := by
  have hab : ϱp ≤ ϱp⁻¹ := hϱp1.trans (by rw [le_inv_comm₀ one_pos hϱp, inv_one]; exact hϱp1)
  obtain ⟨C, hC, c, hc, HT⟩ := limit_taylor (m := m) (kap_pos hk) (kap_le_one hk) hlam hLam
    hϱp hab
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = max (C + 1) (4 / c) := ⟨_, rfl⟩
  have hC₀1 : C + 1 ≤ C₀ := hC₀ ▸ le_max_left _ _
  have hC₀c : C₀⁻¹ ≤ c / 4 := by
    have h4 : 4 / c ≤ C₀ := hC₀ ▸ le_max_right _ _
    have := inv_anti₀ (by positivity) h4
    rwa [inv_div] at this
  refine ⟨C₀, by linarith, ?_⟩
  intro δ ε hδ hε
  -- the radius `ϱ`
  obtain ⟨ϱ, hϱ⟩ : ∃ ϱ : ℝ, ϱ = min (min (kap k / 2) (c / 2)) (δ / (24 * C)) := ⟨_, rfl⟩
  have hκ := kap_pos hk
  have hϱ0 : 0 < ϱ := by
    rw [hϱ]; exact lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hϱk : ϱ ≤ kap k / 2 := by rw [hϱ]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hϱc : 2 * ϱ ≤ c := by
    have : ϱ ≤ c / 2 := by rw [hϱ]; exact (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hϱδ : 8 * C * ϱ ≤ δ / 3 := by
    have : ϱ ≤ δ / (24 * C) := by rw [hϱ]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hϱ1 : ϱ ≤ 1 := by linarith [kap_le_one hk]
  have hϱki : ϱ ≤ k⁻¹ := by linarith [kap_le_inv k]
  -- the size `σ̄`
  have hrad := rad_pos hk
  obtain ⟨σb, hσb⟩ : ∃ σb : ℝ, σb = min (min (1 / 16) (kap k / (32 * rad k ^ 2)))
      (ε * δ / (1 + C)) := ⟨_, rfl⟩
  have hσb0 : 0 < σb := by
    rw [hσb]; exact lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have hσb16 : σb ≤ 1 / 16 := by rw [hσb]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hσbk : σb * (32 * rad k ^ 2) ≤ kap k := by
    have : σb ≤ kap k / (32 * rad k ^ 2) := by
      rw [hσb]; exact (min_le_left _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have hσbε : σb * (1 + C) ≤ ε * δ := by
    have : σb ≤ ε * δ / (1 + C) := by rw [hσb]; exact min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  set σs : ℕ → ℝ := fun j => σb * (1 / ((j : ℝ) + 1)) with hσs
  have hσs0 : ∀ j, 0 < σs j := fun j => by simp only [hσs]; positivity
  have hσsb : ∀ j, σs j ≤ σb := fun j => by
    simp only [hσs]
    refine mul_le_of_le_one_right hσb0.le ?_
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  -- the counterexamples
  by_contra hcon
  have hex : ∀ j : ℕ, ∃ f₀ : ℝ, ∃ D : Set F, ∃ w g : F → ℝ, ∃ Bq Bp : F →L[ℝ] F →L[ℝ] ℝ,
      lam ≤ f₀ ∧ f₀ ≤ Lam ∧ RescaledData k (σs j) α f₀ lam Lam e D w g Bq Bp ∧
      (0 : F) ∈ closure D ∧
      (∀ x, ϱp * ‖tanPart e x‖ ^ 2 ≤ Bp (tanPart e x) (tanPart e x)) ∧
      (∀ x, Bp (tanPart e x) (tanPart e x) ≤ ϱp⁻¹ * ‖tanPart e x‖ ^ 2) ∧
      ¬ ∃ γ : ℝ, |γ| ≤ C₀ ∧ ∃ (A : F →L[ℝ] F) (Bq' : F →L[ℝ] F →L[ℝ] ℝ),
        PtData C₀ δ ε α f₀ e {x | ϱ • x ∈ D}
          (fun x => (w (ϱ • x) - γ * ⟪ϱ • x, e⟫) / ϱ ^ 2) (fun x => g (ϱ • x)) A Bq' := by
    intro j
    by_contra hj
    apply hcon
    refine ⟨σs j, hσs0 j, ϱ, hϱ0, hϱ1, fun f₀ D w g Bq Bp h1 h2 h3 h4 h5 h6 => ?_⟩
    by_contra h7
    exact hj ⟨f₀, D, w, g, Bq, Bp, h1, h2, h3, h4, h5, h6, h7⟩
  choose f₀s Ds ws gs Bqs Bps h1 h2 h3 h4 h5 h6 h7 using hex
  have H : RescaledSeq k α lam Lam e σs f₀s Ds ws gs Bqs Bps :=
    { resc := h3
      zero_mem := h4
      σ_pos := hσs0
      σ_small8 := fun j => by linarith [hσsb j]
      σ_small := fun j => by nlinarith [hσsb j, hσs0 j]
      σ_lim := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul σb
        rwa [mul_zero] at this
      α_nonneg := hα
      lam_pos := hlam
      lam_le := hLam
      f_mem := fun j => ⟨h1 j, h2 j⟩ }
  -- compactness of `f₀` and of the face quadratics
  have hbd : ∀ j, (f₀s j, qOp e (Bps j)) ∈
      Icc lam Lam ×ˢ closedBall (0 : F →L[ℝ] F) (2 * ϱp⁻¹) := fun j =>
    ⟨⟨h1 j, h2 j⟩, mem_closedBall_zero_iff.2 (norm_qOp_le_of_face he hϱp (h5 j) (h6 j))⟩
  obtain ⟨⟨f, Q⟩, ⟨hfI, -⟩, φ, hφ, hφt⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).tendsto_subseq hbd
  have hft : Tendsto (f₀s ∘ φ) atTop (𝓝 f) := (continuous_fst.tendsto _).comp hφt
  have hQt : Tendsto (fun j => qOp e ((Bps ∘ φ) j)) atTop (𝓝 Q) :=
    (continuous_snd.tendsto _).comp hφt
  have H1 := H.comp hφ.tendsto_atTop
  obtain ⟨ψ, Ω, v, hψ, hΩo, hΩc, hin, hΩk, hpos, hv, hdGE, hdLE, hdat, hG⟩ :=
    exists_rescaledSeq_limit H1 hft hQt
  -- properties of `Q`
  have hev : ∀ x y : F, Tendsto (fun j => ⟪qOp e (Bps (φ j)) x, y⟫) atTop (𝓝 ⟪Q x, y⟫) := by
    intro x y
    have := ((ContinuousLinearMap.apply ℝ F x).continuous.tendsto Q).comp hQt
    have h2 : Tendsto (fun j => qOp e (Bps (φ j)) x) atTop (𝓝 (Q x)) := this
    exact h2.inner (tendsto_const_nhds (x := y))
  have hQs : ∀ x y : F, ⟪Q x, y⟫ = ⟪x, Q y⟫ := by
    intro x y
    have h2 : Tendsto (fun j => ⟪qOp e (Bps (φ j)) x, y⟫) atTop (𝓝 ⟪Q y, x⟫) := by
      refine (hev y x).congr fun j => ?_
      rw [isSymmOp_qOp, real_inner_comm]
    rw [tendsto_nhds_unique (hev x y) h2, real_inner_comm]
  have hface : ∀ j (x : F), ⟪x, e⟫ = 0 →
      ⟪qOp e (Bps j) x, x⟫ / 2 = Bps j x x := fun j x hx => by
    rw [← quadP_def, quadP_qOp, tanPart_eq_self hx]
  have hQlo : ∀ x : F, ⟪x, e⟫ = 0 → ϱp * ‖x‖ ^ 2 ≤ ⟪Q x, x⟫ / 2 := by
    intro x hx
    refine ge_of_tendsto ((hev x x).div_const 2) (Eventually.of_forall fun j => ?_)
    rw [hface _ x hx]
    have := h5 (φ j) x
    rwa [tanPart_eq_self hx] at this
  have hQup : ∀ x : F, ⟪x, e⟫ = 0 → ⟪Q x, x⟫ / 2 ≤ ϱp⁻¹ * ‖x‖ ^ 2 := by
    intro x hx
    refine le_of_tendsto ((hev x x).div_const 2) (Eventually.of_forall fun j => ?_)
    rw [hface _ x hx]
    have := h6 (φ j) x
    rwa [tanPart_eq_self hx] at this
  -- Theorem 6.4 on the limit
  obtain ⟨γ, hγ, A, hAs, hAn, hAc, hAf, hAQ, hTay⟩ := HT e Q Ω v f he hQs hQlo hQup hfI.1
    hfI.2 hΩo hΩc hin (fun x hx => (hΩk x hx).trans_le (inv_le_inv_kap hk)) hpos hv hdGE hdLE
    hdat
  have hf0 : 0 < f := hlam.trans_le hfI.1
  -- closeness for large `j`
  have H2 := H1.comp hψ.tendsto_atTop
  have hclose := H2.eventually_close hin hG (hQt.comp hψ.tendsto_atTop) hAs hAQ hC hγ hAn hTay
    (ϱ := ϱ) (β := δ * ϱ ^ 2 / 3) hϱ0 hϱc hϱk (by positivity)
  -- the perturbed polynomials
  have hBq0 : Tendsto (fun j => qOp e (Bqs (φ (ψ j)))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun j => 2 * σs (φ (ψ j))) atTop (𝓝 0) := by
      simpa using (H2.σ_lim.const_mul 2)
    refine squeeze_zero_norm (fun j => ?_) h0
    exact (norm_qOp_le he _).trans (by
      have := (h3 (φ (ψ j))).q_small; linarith)
  have hQst : Tendsto (fun j => qOp e (Bps (φ (ψ j))) - γ • qOp e (Bqs (φ (ψ j)))) atTop
      (𝓝 Q) := by
    have := (hQt.comp hψ.tendsto_atTop).sub (hBq0.const_smul γ)
    rwa [smul_zero, sub_zero] at this
  obtain ⟨As, hAss, hAsQ, hAsdet, hAst⟩ := exists_det_seq he hf0 hc hAs hAc hAf hAQ hQs
    (Qs := fun j => qOp e (Bps (φ (ψ j))) - γ • qOp e (Bqs (φ (ψ j))))
    (fun j => (isSymmOp_qOp _ _).sub ((isSymmOp_qOp _ _).smul γ)) hQst
    (fs := fun j => f₀s (φ (ψ j))) (fun j => hlam.trans_le (h1 _))
    (hft.comp hψ.tendsto_atTop)
  obtain ⟨η₀, hη₀⟩ : ∃ η₀ : ℝ, η₀ = min 1 (min (c / 2) (2 * δ / 3)) := ⟨_, rfl⟩
  have hη₀0 : 0 < η₀ := by
    rw [hη₀]; exact lt_min one_pos (lt_min (by positivity) (by positivity))
  have hnear : ∀ᶠ j in atTop, ‖As j - A‖ ≤ η₀ :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hAst).eventually (ge_mem_nhds hη₀0)
  obtain ⟨j, hj1, hj2, hj3⟩ := (hclose.and (hAsdet.and hnear)).exists
  have hη1 : η₀ ≤ 1 := by rw [hη₀]; exact min_le_left _ _
  have hηc : η₀ ≤ c / 2 := by rw [hη₀]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hηδ : η₀ ≤ 2 * δ / 3 := by rw [hη₀]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hdiff : ∀ z : F, |⟪(As j) z, z⟫ - ⟪A z, z⟫| ≤ η₀ * ‖z‖ ^ 2 := fun z => by
    have : ⟪(As j) z, z⟫ - ⟪A z, z⟫ = ⟪(As j - A) z, z⟫ := by
      rw [ContinuousLinearMap.sub_apply, inner_sub_left]
    rw [this]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (((As j - A).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right hj3 (norm_nonneg _))) (norm_nonneg _)
  have hcoer : ∀ z : F, c / 2 * ‖z‖ ^ 2 ≤ ⟪(As j) z, z⟫ := fun z => by
    have h1 := hdiff z
    have h2 := hAc z
    have h3 : η₀ * ‖z‖ ^ 2 ≤ c / 2 * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right hηc (by positivity)
    rw [abs_le] at h1
    linarith
  have hAsn : ‖As j‖ ≤ C₀ := by
    have := norm_sub_norm_le (As j) A
    linarith
  apply h7 (φ (ψ j))
  refine ⟨γ, hγ.trans (by linarith), As j, ϱ • Bqs (φ (ψ j)), ?_⟩
  refine ptData_of_close (h3 _) hα hϱ0 hϱ1 hϱki (hσs0 _).le ?_ (hAss j)
    (fun z => le_trans (by positivity) (hcoer z)) hj2 hAsn (fun x => ?_) (fun x => ?_)
    (fun x => ?_) (fun y hy hyϱ => ?_)
  · calc σs (φ (ψ j)) * (1 + |γ|) ≤ σb * (1 + C) :=
          mul_le_mul (hσsb _) (by linarith) (by positivity) hσb0.le
      _ ≤ ε * δ := hσbε
  · have := hcoer (tanPart e x)
    have h0 : C₀⁻¹ * ‖tanPart e x‖ ^ 2 ≤ c / 4 * ‖tanPart e x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hC₀c (by positivity)
    linarith
  · have h1 : ⟪(As j) (tanPart e x), tanPart e x⟫ ≤ ‖As j‖ * ‖tanPart e x‖ ^ 2 := by
      refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((As j).le_opNorm _) (norm_nonneg _)
    have h2 : ‖As j‖ * ‖tanPart e x‖ ^ 2 ≤ C₀ * ‖tanPart e x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hAsn (by positivity)
    have h3 : 0 ≤ C₀ * ‖tanPart e x‖ ^ 2 := by
      have : (0 : ℝ) ≤ C₀ := by linarith
      positivity
    linarith
  · rw [hAsQ j _ (inner_tanPart he x), ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, inner_sub_left, real_inner_smul_left, inner_qOp,
      inner_qOp, tanPart_tanPart he]
    ring
  · have h1 := hj1 y hy hyϱ
    simp only [Function.comp_apply] at h1
    have h2 := hdiff y
    have h3 : ‖y‖ ^ 2 ≤ ϱ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyϱ.le 2
    have h4 : η₀ * ‖y‖ ^ 2 ≤ 2 * δ / 3 * ϱ ^ 2 :=
      mul_le_mul hηδ h3 (by positivity) (by positivity)
    have h5 : 8 * C * ϱ ^ 3 ≤ δ / 3 * ϱ ^ 2 := by
      have : 8 * C * ϱ ^ 3 = (8 * C * ϱ) * ϱ ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hϱδ (by positivity)
    rw [abs_le] at h1 h2 ⊢
    constructor <;> nlinarith

/-- **[S] Lemma 7.5** in the shape of `BoundaryExpansion.QuadraticApproximation`. -/
theorem quadraticApproximation_holds {k α lam Lam ϱp : ℝ} (hk : 0 < k) (hα : 0 ≤ α) (hlam : 0 < lam)
    (hLam : lam ≤ Lam) (hϱp1 : ϱp ≤ 1) : QuadraticApproximation m k α lam Lam ϱp := by
  have he : ‖(EuclideanSpace.single 0 1 : F)‖ = 1 := by
    simp
  exact quadraticApproximation_of_dir he fun hϱp => quadraticApproximationDir_holds hk hα hlam hLam hϱp hϱp1 he

end MongeAmpere.BoundaryExpansion.Compactness

end
