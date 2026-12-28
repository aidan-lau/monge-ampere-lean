/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.AdaptedOrthogonalFrame
public import MongeAmpere.Boundary.Localization.ClassDRescaledSection
public import MongeAmpere.Convex.JohnNormalization
public import Mathlib.Analysis.Convex.Measure

/-!
# Normalizing the sections of `u ∈ D⁰_μ(a)` (Savin (5.19)–(5.21))

Savin (p. 21–22): "From John's lemma we know that `S_h` is equivalent to an ellipsoid `E_h` of the
same volume … `x̃*_h + c h^{1/2} A B₁ ⊆ S̃_h ⊆ C h^{1/2} A B₁`, `det A = 1`." For every `h ∈ (0, 1]`
we build a normalizing frame `L` of `S_h` (`NormFrame`,
`Boundary/Localization/ClassDLinearTransport.lean`) whose radii `r, R` depend only on `n` and `μ`
(`IsClassD.exists_normFrame`): John's lemma (`exists_john_normalization`) applied to the compact
convex body `closure S_h`, the frame of `exists_frame`, and a scalar factor fixing
`|det L| = h^{n/2}`, controlled through `μ h^{n/2} ≤ |S_h| ≤ μ⁻¹ h^{n/2}`.
-/

public section

open Set Filter Topology Metric MeasureTheory Module
open scoped RealInnerProductSpace

namespace MongeAmpere.LocalizationClass

open MongeAmpere.BoundaryViscosity

variable {m : ℕ} {μ lam Lam : ℝ} {a : Fin m → EReal} {Ω : Set (Ep m)} {u : Ep m → ℝ}
  {φ : Ep m → EReal} {G : Set (Ep m)}

theorem finSq_wtE_mul (a : Fin m → EReal) (k : ℝ) (lv : Fin m → ℝ) (v : Ep m) :
    finSq (wtE a (fun i => k * lv i)) v = k ^ 2 * finSq (wtE a lv) v := by
  rw [finSq_wtE, finSq_wtE, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

theorem le_of_pow_le {s c : ℝ} {n : ℕ} (hn : n ≠ 0) (hs : 0 ≤ s) (h : c ≤ s ^ n) :
    min 1 c ≤ s := by
  rcases le_or_gt 1 s with h1 | h1
  · exact (min_le_left _ _).trans h1
  · exact (min_le_right _ _).trans (h.trans (pow_le_of_le_one hs h1.le hn))

theorem le_of_le_pow {s C : ℝ} {n : ℕ} (hn : n ≠ 0) (_hs : 0 ≤ s) (h : s ^ n ≤ C) :
    s ≤ max 1 C := by
  rcases le_or_gt s 1 with h1 | h1
  · exact h1.trans (le_max_left _ _)
  · exact (le_self_pow₀ h1.le hn).trans (h.trans (le_max_right _ _))

/-- `|closure S| = |S|` for convex `S`. -/
theorem volume_closure_of_convex {S : Set (Ep m)} (hS : Convex ℝ S) :
    volume (closure S) = volume S := by
  refine le_antisymm ?_ (measure_mono subset_closure)
  calc volume (closure S) ≤ volume (S ∪ frontier S) := by
        refine measure_mono fun x hx => ?_
        by_cases hxS : x ∈ S
        · exact Or.inl hxS
        · exact Or.inr ⟨hx, fun h => hxS (interior_subset h)⟩
    _ ≤ volume S + volume (frontier S) := measure_union_le _ _
    _ = volume S := by rw [Convex.addHaar_frontier volume hS, add_zero]

/-- **Savin (5.19)–(5.21)**: normalizing frames of all the sections, with uniform radii. -/
theorem IsClassD.exists_normFrame (hD : IsClassD μ 0 lam Lam a Ω u φ G) :
    ∃ r R : ℝ, 0 < r ∧ ∀ h, 0 < h → h ≤ 1 →
      ∃ (L : Ep m ≃L[ℝ] Ep m) (wt : Fin m → ℝ) (θ : ℝ), NormFrame a (sect Ω u h) h L wt θ r R := by
  have hμ := hD.μ_pos
  set N : ℝ := ((m + 1 : ℕ) : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast Nat.succ_pos m
  set ω : ℝ := (volume (ball (0 : Ep m) 1)).toReal with hω
  have hωt : volume (ball (0 : Ep m) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hω0 : 0 < ω := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' hωt
  have hωe : ENNReal.ofReal ω = volume (ball (0 : Ep m) 1) := ENNReal.ofReal_toReal hωt
  set smin : ℝ := min 1 (ω * μ) with hsmin
  set smax : ℝ := max 1 (N ^ (m + 1) * ω / μ) with hsmax
  have hsmin0 : 0 < smin := lt_min one_pos (by positivity)
  have hsmax0 : 0 < smax := lt_max_of_lt_left one_pos
  refine ⟨smax⁻¹, 2 * N / smin + 1, inv_pos.2 hsmax0, fun h hh hh1 => ?_⟩
  set S := sect Ω u h with hS
  have hSo : IsOpen S := isOpen_sect hD.isOpen hD.convexOn h
  have hSc : Convex ℝ S := convex_sect hD.convexOn h
  have h0K : (0 : Ep m) ∈ closure S :=
    (hD.mem_Gsec hh1 (isY_zero a) (by simpa [finSq] using hh)).1.2
  have hSne : S.Nonempty := closure_nonempty_iff.1 ⟨0, h0K⟩
  have hK : IsCompact (closure S) :=
    (hD.isBounded.subset (sect_subset Ω u h)).isCompact_closure
  have hSint : S ⊆ interior (closure S) := hSo.subset_interior_iff.2 subset_closure
  have hintK : interior (closure S) = S := by
    rw [hSc.interior_closure_eq_interior_of_nonempty_interior (by rwa [hSo.interior_eq]),
      hSo.interior_eq]
  obtain ⟨A, b, -, hin, hout⟩ :=
    MongeAmpere.exists_john_normalization hK hSc.closure
      (hSne.mono hSint)
  obtain ⟨O, lv, θ₀, hθ₀, hlv, hY1, hY2, hxn, hnorm⟩ := exists_frame a A
  set L₀ : Ep m ≃L[ℝ] Ep m := O.toContinuousLinearEquiv.trans A.symm with hL₀
  have hL₀x : ∀ x, L₀ x = A.symm (O x) := fun x => rfl
  -- the John inclusions in the frame
  have hb : ‖b‖ ≤ N := by
    have := hout ⟨0, h0K, rfl⟩
    simpa [hN] using this
  set c : Ep m := -O.symm b with hc
  have hOc : ∀ x, O (x - c) = O x + b := fun x => by
    rw [hc, sub_neg_eq_add, map_add, LinearIsometryEquiv.apply_symm_apply]
  have hcb : L₀ ⁻¹' closure S ⊆ closedBall c N := fun x hx => by
    have h1 := mem_closedBall_zero_iff.1 (hout ⟨_, hx, rfl⟩)
    have h2 : ‖O x + b‖ ≤ N := by simpa [hL₀x, hN] using h1
    rw [mem_closedBall, dist_eq_norm, ← LinearIsometryEquiv.norm_map O, hOc]
    exact h2
  have hball : ball c 1 ⊆ L₀ ⁻¹' S := by
    have h1 : ball c 1 ⊆ L₀ ⁻¹' closure S := fun x hx => by
      have hy : O x + b ∈ ball (0 : Ep m) 1 := by
        rw [mem_ball_zero_iff, ← hOc, LinearIsometryEquiv.norm_map, ← dist_eq_norm]
        exact hx
      obtain ⟨k, hk, hkx⟩ := hin hy
      have : k = L₀ x := by
        rw [hL₀x, ← add_right_cancel hkx, ContinuousLinearEquiv.symm_apply_apply]
      rw [mem_preimage, ← this]; exact hk
    have h2 := interior_mono h1
    have h3 : interior (L₀ ⁻¹' closure S) = L₀ ⁻¹' interior (closure S) :=
      (L₀.toHomeomorph.preimage_interior _).symm
    rw [isOpen_ball.interior_eq, h3, hintK] at h2
    exact h2
  -- volumes
  set δ : ℝ := |LinearMap.det (L₀.symm : Ep m →ₗ[ℝ] Ep m)| with hδ
  have hfin : finrank ℝ (Ep m) = m + 1 := by simp
  have hvK : volume (L₀ ⁻¹' closure S) = ENNReal.ofReal δ * volume S := by
    rw [Measure.addHaar_preimage_continuousLinearEquiv, volume_closure_of_convex hSc]
  have hv1 : ENNReal.ofReal ω ≤ ENNReal.ofReal δ * volume S := by
    rw [← hvK, hωe]
    calc volume (ball (0 : Ep m) 1) = volume (ball c 1) := by
          rw [Measure.addHaar_ball volume c zero_le_one]; simp
      _ ≤ _ := measure_mono (hball.trans (preimage_mono subset_closure))
  have hv2 : ENNReal.ofReal δ * volume S ≤ ENNReal.ofReal (N ^ (m + 1) * ω) := by
    rw [← hvK, ENNReal.ofReal_mul (by positivity), hωe]
    calc volume (L₀ ⁻¹' closure S) ≤ volume (closedBall c N) := measure_mono hcb
      _ = _ := by rw [Measure.addHaar_closedBall _ _ (by positivity), hfin]
  set e : ℝ := ((m + 1 : ℕ) : ℝ) / 2
  have hlow := hD.vol_lower h hh hh1
  have hup := hD.vol_upper h hh hh1
  have hhe : 0 < h ^ e := Real.rpow_pos_of_pos hh e
  have hδ0 : 0 ≤ δ := abs_nonneg _
  have hX1 : ω * μ ≤ δ * h ^ e := by
    have h4 : ENNReal.ofReal δ * volume S ≤ ENNReal.ofReal δ * ENNReal.ofReal (μ⁻¹ * h ^ e) := by
      gcongr
    have := hv1.trans h4
    rw [← ENNReal.ofReal_mul hδ0, ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    have h2 : ω * μ ≤ δ * (μ⁻¹ * h ^ e) * μ := mul_le_mul_of_nonneg_right this hμ.le
    have h3 : δ * (μ⁻¹ * h ^ e) * μ = δ * h ^ e := by field_simp
    linarith
  have hX2 : δ * h ^ e ≤ N ^ (m + 1) * ω / μ := by
    have h4 : ENNReal.ofReal δ * ENNReal.ofReal (μ * h ^ e) ≤ ENNReal.ofReal δ * volume S := by
      gcongr
    have := h4.trans hv2
    rw [← ENNReal.ofReal_mul hδ0, ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    rw [le_div_iff₀ hμ]
    nlinarith
  -- the scaling
  set X : ℝ := Real.sqrt h ^ (m + 1) * δ with hX
  have hXe : X = δ * h ^ e := by rw [hX, sqrt_pow_eq_rpow hh.le, mul_comm]
  have hX0 : 0 < X := by rw [hXe]; nlinarith
  set s : ℝ := X ^ ((((m + 1 : ℕ) : ℝ))⁻¹) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hX0 _
  have hsX : s ^ (m + 1) = X := Real.rpow_inv_natCast_pow hX0.le (Nat.succ_ne_zero m)
  have hsmin_le : smin ≤ s := le_of_pow_le (Nat.succ_ne_zero m) hs0.le (by rw [hsX, hXe]; exact hX1)
  have hs_le : s ≤ smax := le_of_le_pow (Nat.succ_ne_zero m) hs0.le (by rw [hsX, hXe]; exact hX2)
  set L : Ep m ≃L[ℝ] Ep m := L₀.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 s hs0.ne'))
    with hL
  have hLx : ∀ x, L x = s • A.symm (O x) := fun x => rfl
  have hLs : ∀ x, L x = L₀ (s • x) := fun x => by
    rw [hLx, hL₀x, map_smul, map_smul]
  have hsqrt : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  refine ⟨L, fun i => s / Real.sqrt h * lv i, s * θ₀, ?_⟩
  refine
    { isY_map := fun v hv => by rw [hLx]; exact isY_smul (hY1 v hv) s
      isY_symm := fun v hv => by
        have : L.symm v = s⁻¹ • O.symm (A v) := by
          rw [L.symm_apply_eq, hLx, map_smul, map_smul, LinearIsometryEquiv.apply_symm_apply,
            ContinuousLinearEquiv.symm_apply_apply, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
        rw [this]; exact isY_smul (hY2 v hv) _
      xn_map := fun v => by rw [hLx, xn_smul, hxn]; ring
      θ_pos := mul_pos hs0 hθ₀
      wt_nonneg := fun i => mul_nonneg (div_nonneg hs0.le hsqrt.le) (hlv i)
      norm_sq := fun v hv => by
        rw [hLx, norm_smul, mul_pow, hnorm v hv, finSq_wtE_mul, Real.norm_eq_abs, sq_abs,
          div_pow, Real.sq_sqrt hh.le]
        field_simp
      det := ?_
      ball_sub := ⟨s⁻¹ • c, fun x hx => ?_⟩
      sub_ball := fun x hx => ?_ }
  · have hLL : ((L : Ep m →L[ℝ] Ep m) : Ep m →ₗ[ℝ] Ep m) =
        s • ((L₀ : Ep m →L[ℝ] Ep m) : Ep m →ₗ[ℝ] Ep m) := by
      exact LinearMap.ext fun x => hLx x
    have h1 : (L : Ep m →L[ℝ] Ep m).det = s ^ (m + 1) * (L₀ : Ep m →L[ℝ] Ep m).det := by
      rw [ContinuousLinearMap.det, hLL, LinearMap.det_smul, hfin]
    have h2 : δ = |(L₀ : Ep m →L[ℝ] Ep m).det|⁻¹ := by
      rw [hδ, show LinearMap.det (L₀.symm : Ep m →ₗ[ℝ] Ep m) =
        (L₀.symm : Ep m →L[ℝ] Ep m).det from rfl, L₀.det_coe_symm, abs_inv]
    have h3 : (L₀ : Ep m →L[ℝ] Ep m).det ≠ 0 := by
      intro h0; rw [h0, abs_zero, inv_zero] at h2; rw [h2, mul_zero] at hX; linarith
    rw [h1, abs_mul, abs_pow, abs_of_pos hs0, hsX, hX, h2]
    field_simp
  · rw [mem_preimage, hLs]
    apply hball
    rw [mem_ball, dist_eq_norm] at hx ⊢
    have : s • x - c = s • (x - s⁻¹ • c) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    calc s * ‖x - s⁻¹ • c‖ < s * smax⁻¹ := mul_lt_mul_of_pos_left hx hs0
      _ ≤ s * s⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hs0.ne'
  · rw [mem_preimage, hLs] at hx
    have h1 := hcb (subset_closure hx : L₀ (s • x) ∈ closure S)
    rw [mem_closedBall, dist_eq_norm] at h1
    have hcn : ‖c‖ ≤ N := by rw [hc, norm_neg, LinearIsometryEquiv.norm_map]; exact hb
    have h2 : s * ‖x‖ ≤ 2 * N := by
      have := norm_sub_norm_le (s • x) c
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0] at this
      linarith
    rw [mem_ball, dist_zero_right]
    have h3 : ‖x‖ ≤ 2 * N / smin := by
      rw [le_div_iff₀ hsmin0]
      have := mul_le_mul_of_nonneg_left hsmin_le (norm_nonneg x)
      nlinarith
    linarith

end MongeAmpere.LocalizationClass

end
